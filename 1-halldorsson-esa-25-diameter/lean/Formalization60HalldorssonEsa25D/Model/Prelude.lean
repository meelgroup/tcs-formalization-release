import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Model/Prelude — the paper's vocabulary and the correctness quantity

This file fixes the objects the Guarded Ball Cover is made of and the one
correctness property `th:main` asserts.  It contains definitions and notation
only; every argument about them belongs under `Analysis/`.

The encoding is deliberately mathematical rather than executable: the retained
cover is a `Finset` of guarded ball triplets, `Q` is derived from the cover as
the paper's line 4 defines it, and the exact `MEB` routine is an opaque oracle
parameter carrying exactly the paper's two contract clauses (containment and
`lm:halfspace`).  The paper's only claimed resource is the number of balls held
(`Model/Operations.lean`), so no machine or instruction vocabulary appears here.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| ball is a triplet `(c, r, q)` with guard `q ∈ S` (116–136) | `Ball` |
| closed ball `B(c, r)` (110) | `Ball.carrier` |
| `(1+ε)`-expansion `B(c, (1+ε)r)` (110, 140) | `Ball.expand` |
| deletion threshold `ε² r / 80` (159) | `deletionThreshold` |
| coreset `Q = {p₁} ∪ ⋃_{(c,r,q) ∈ B} {q}` (137–138, 161) | `coreset` |
| initialization `B = {(p₁,0,p₁)}`, `Q = {p₁}` (136–138; AGENTS.md) | `initialState` |
| fold state, ghost deleted-guard set `D`, last created ball, creation history (210–211, 226) | `State` |
| exact MEB with containment and `lm:halfspace` (110, 148, 174–176) | `MEB` |
| `S ⊂ (1+ε)B` read as non-strict containment (254, 258) | `Coverage` |

## Deliberate conventions, recorded rather than assumed away

* The paper writes `S ⊂ (1+ε)B`; `Coverage` is non-strict (closed balls and
  `∈` of a closed-ball carrier).  A strict reading is false for a point
  discarded exactly on the boundary and for `p₁` in the radius-0 expansion.
* `MEB.ball` is totalized over all finite sets.  The two contract fields are
  only asserted for nonempty inputs, which is exactly the paper's domain; the
  algorithm only ever calls the oracle on `Q ∪ {p}`, which contains `p₁`.
  This keeps `Model/Program.lean` free of a nonemptiness proof argument.
* The ghost set `D` and the creation history are proof-only state.  They are
  not part of the paper's stored data and never enter the resource count.
* The initial ball `(p₁,0,p₁)` is fixed directly by `initialState`.  No
  minimality or singleton-normalization property of the oracle is assumed:
  the `MEB` contract is containment plus `lm:halfspace` only.
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D
namespace Model

/-! ## Vocabulary -/

/-- A guarded ball: a center, a radius, and the stream point that guards it.

The paper represents every ball of the cover as such a triplet `(c, r, q)`
with `q ∈ S` (arxiv.tex:136).  The center need not be a stream point. -/
structure Ball (E : Type*) where
  /-- The center of the ball. -/
  center : E
  /-- The radius of the ball. -/
  radius : ℝ
  /-- The stream point guarding the ball. -/
  guard : E

namespace Ball

variable {E : Type*}

/-- The point set of a guarded ball: the closed Euclidean ball of its center
and radius.  Closed because every containment statement of the paper is
non-strict (arxiv.tex:110, 141, 159). -/
def carrier [PseudoMetricSpace E] (B : Ball E) : Set E :=
  Metric.closedBall B.center B.radius

/-- The `(1+ε)`-expansion of a ball: same center and guard, radius scaled by
`1+ε` (arxiv.tex:110, 140). -/
def expand (B : Ball E) (ε : ℝ) : Ball E :=
  ⟨B.center, (1 + ε) * B.radius, B.guard⟩

end Ball

/-! ### The parameter block -/

/-- The deletion threshold of line 3: a pre-existing ball of radius `r'`
survives a creation of radius `r` exactly when `ε² r / 80 ≤ r'`
(arxiv.tex:159).  The constant `80` is literally the one in the paper's bound
`1 + log(80/ε²)/log(1+ε²/8)`. -/
noncomputable def deletionThreshold (ε r : ℝ) : ℝ :=
  ε ^ 2 * r / 80

/-- The coreset of a cover: the first stream point together with the guards of
the balls currently held (arxiv.tex:137–138, 161).  `p₁` is always present. -/
noncomputable def coreset {E : Type*} (p1 : E) (cover : Finset (Ball E)) : Finset E := by
  classical
  exact insert p1 (cover.image Ball.guard)

/-! ### The fold state -/

/-- The state carried by the one-pass fold.

* `cover` is the paper's `𝓑`, a finite set of guarded ball triplets; its
  cardinality is the resource claimed by `th:main`.
* `ghost` is the proof-only deleted-guard set `D` of arxiv.tex:210–211.  It is
  reset at each creation so that `lastBall = MEB(Q ∪ D)` holds from the first
  creation onward.
* `lastBall` is the most recently created ball, a proof device for `lm:expon`.
* `history` records the created balls in creation order, starting with the
  initial radius-0 ball; it is the proof device for the geometric count.

Only `cover` is observable in the headline.  `ghost`, `lastBall` and `history`
are not counted by the paper's space measure and are never projected by
`Model/Theorem.lean`. -/
structure State (E : Type*) where
  /-- The retained cover `𝓑`. -/
  cover : Finset (Ball E)
  /-- Proof-only deleted-guard set `D`. -/
  ghost : Finset E
  /-- The last created ball, or the initial ball before any creation. -/
  lastBall : Ball E
  /-- Created balls in creation order, beginning with `(p₁,0,p₁)`. -/
  history : List (Ball E)

/-- The state after the first stream point: `𝓑 = {(p₁,0,p₁)}`, `Q = {p₁}`,
`D = ∅`, last ball `(p₁,0,p₁)`, and the creation history records that initial
ball (arxiv.tex:136–138 together with AGENTS.md).  The fold then processes the
remaining points. -/
def initialState {E : Type*} (p1 : E) : State E :=
  { cover := {⟨p1, 0, p1⟩}
    ghost := ∅
    lastBall := ⟨p1, 0, p1⟩
    history := [⟨p1, 0, p1⟩] }

/-! ### The exact MEB oracle -/

/-- An exact minimum-enclosing-ball oracle, parameter of the model.

The paper assumes an exact MEB in line 2 (arxiv.tex:110, 148).  Its contract is
recorded here with exactly the two clauses the development uses:

* `contains`: every input point lies in the returned closed ball;
* `halfspace`: the `lm:halfspace` property quoted from Badoiu–Indyk–Hua
  (arxiv.tex:174–176) — every closed half-space through the center contains an
  input point on the boundary sphere.

Radius minimality, singleton normalization and the approximate-MEB variant are
deliberately **not** part of this structure: they are not in the target's
oracle contract, and the initial ball is fixed by `initialState` rather than by
a property of `MEB({p₁})`.

`ball` is total; `contains` and `halfspace` are stated for nonempty `X`, which
is the paper's domain and the only case the algorithm uses. -/
structure MEB (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The center and radius returned on a finite point set. -/
  ball : Finset E → E × ℝ
  /-- Containment of every input point in the returned closed ball. -/
  contains : ∀ (X : Finset E), X.Nonempty → ∀ {x : E}, x ∈ X →
    dist x (ball X).1 ≤ (ball X).2
  /-- The `lm:halfspace` property of the paper (BadoiuHI02, Lemma 2.2). -/
  halfspace : ∀ (X : Finset E), X.Nonempty → ∀ {v : E}, v ≠ 0 →
    ∃ x ∈ X, dist x (ball X).1 = (ball X).2 ∧
      inner ℝ v (x - (ball X).1) ≤ 0

/-! ## The quantity -/

/-- The coverage conclusion of `th:main` (arxiv.tex:240, 254, 258): every point
of the processed prefix lies in the `(1+ε)`-expansion of some ball of the
current cover.  The expansion is closed, so membership is the non-strict
`dist p B.center ≤ (1+ε)·B.radius`.

Stated over an arbitrary list `l`; instantiating `l` with a prefix `l₀.take k`
gives the paper's "at any time" reading. -/
def Coverage {E : Type*} [PseudoMetricSpace E] (ε : ℝ) (l : List E)
    (cover : Finset (Ball E)) : Prop :=
  ∀ p ∈ l, ∃ B ∈ cover, p ∈ (B.expand ε).carrier

end Model
end Formalization60HalldorssonEsa25D
