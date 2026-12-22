import Formalization60HalldorssonEsa25D.Interface.Encoding

/-!
# Interface/Pseudocode — the Guarded Ball Cover in the paper's notation

`Model/Program.lean` is the transcription whose text the executable and cost
seals inspect.  This file is the same algorithm written directly as
mathematics: the branch conditions of `alg:2prime` are propositions over the
current `Finset` cover instead of the program's `Decidable` `Dispatch` bundle,
the coreset is `Model.coreset`, and the per-point update returns a
`Model.State`.  `Interface/Bridge.lean` is the pass that identifies the two.

The file adds no resource currency, no probability, no failure event, no
approximation parameter and no extra pass over the stream.  The only observable
object is the retained cover; `ghost`, `lastBall` and `history` are the same
proof-only state components the model already carries.

## Correspondence ledger

`alg:2prime` is arxiv.tex:152–169; the initialization is arxiv.tex:136–138
with the first point `p₁` fixed by AGENTS.md.  Each entry of the restatement's
`algorithmTranscript` is represented by a declaration here and has a
counterpart in the program.

| transcript step | paper location | declaration here | program counterpart |
|---|---|---|---|
| `init` — `𝓑 = {(p₁,0,p₁)}`, `Q = {p₁}` | 136–138 | `init` | `Model.initialState`, used by `Program.run` |
| `1` — discard `p` if it lies in some `(1+ε)B` of the cover | 141, 155 | `covered` | `Program.Dispatch.inside`, the `if` test of `Program.processOne` |
| `2` — `(c,r) ← MEB(Q ∪ {p})` | 156 | `newBall` | `meb.ball` and `newBall` inside `Program.processOne` |
| `3` — insert `(c,r,p)`, keep `r' ≥ ε²r/80` | 159 | `retained`, `survived`, `nextCover` | `kept`, `newCover` in `Program.processOne` |
| `4` — `Q ← {p₁} ∪ guards` | 161 | `nextCoreset` | `Program.coresetOf` / `Model.coreset` |
| `implicit-else` — a covered `p` is discarded | 141 | `discard` | the identity branch of `Program.processOne` |
| `ghost` — deleted-guard set `D` | 210–211, 226 | `nextGhost` | the `ghost` field assignment of `Program.processOne` |
| `history` — creation order | 203 | `nextHistory` | the `history` field assignment of `Program.processOne` |
| whole run | 152–169 | `step`, `run`, `output` | `Program.processOne`, `Program.run` |

`MODEL:` gaps — none.  Every transcript step has a program counterpart, and the
program's order of the four lines is the paper's order.  The proof-only `ghost`
and `history` components are model additions required by AGENTS.md (they are not
in the paper's algorithm listing), and the program and this file carry them the
same way: `ghost` is the guard image of the strictly deleted balls minus the new
coreset, `history` appends the newly created ball.  The oracle contract in
`Model.MEB` is containment plus `lm:halfspace`, exactly the two clauses the
development uses; it does not assert the paper's word "exact", which is the
author's recorded decision (a weaker oracle hypothesis can only strengthen the
result, never weaken it).

## Why there are two definitions

`Program.run` and `run` here are the same total function on the same
`Model.State` carrier.  They are kept separate because the two consumers need
different terms of it, and neither term is obtainable from the other by
unfolding alone.

The program is the object the executable and cost seals inspect.  To keep its
body free of the `classical` tactic while the paper's comparisons remain exact,
`Program.processOne` threads those comparisons through the explicit
`Program.Dispatch` bundle, and `Program.run` supplies the classical realization
as a default argument.  The branch the program takes is therefore carried by a
`Decidable` value rather than by a hypothesis in the statement.

The correctness argument is stated in the vocabulary of this file.  It needs to
case-split on the proposition that line 1 tests, `covered ε s.cover p`, and on
the proposition that line 3 tests, `deletionThreshold ε r ≤ B.radius`; it also
needs the `Finset` laws (`card_filter`, `card_insert`, `image_union`, …) applied
to the coreset expression the paper writes in line 4.  Those are propositions
and `Finset` terms, so the analysis is performed against `step` and `run` here,
not against the `Dispatch`-bundle body.

The usual rationale for a pseudocode/program split — a charged container that is
ordered rather than extensional, so that two equal sets built by different
histories are different program values — does not apply to this paper.  The only
resource `th:main` claims is the number of balls in the cover, there is no time,
word or bit-space currency, and both the program and this file already hold the
cover as a `Finset`: the extensional quotient is built in on both sides.  So the
pair is not two algorithms, and no representation is being quotiented away.  It
is one algorithm with two terms: the sealed program and the mathematical
object the proof reasons about.  `Interface/Bridge.lean` proves them equal at
the program's canonical `Dispatch`.

## Conventions recorded here

* Coverage is non-strict (closed balls): `covered` uses `dist ≤ (1+ε)·radius`.
  The paper's `⊂` cannot be read strictly; a discarded boundary point has
  distance exactly `(1+ε)r` and `p₁` sits in the radius-0 expansion with
  equality.
* Line 3 keeps the boundary: `retained ε r B` is the non-strict
  `ε²r/80 ≤ radius`, so a pre-existing ball is deleted exactly when its radius
  is strictly smaller than the threshold.
* The initial ball `(p₁,0,p₁)` is fixed by `init`, independent of the oracle.
  It is the unique radius-0 ball.
* `nextGhost` computes `D = guards(deleted) \ Q_new`; this is the transcript's
  requirement that `Q_new ∪ D = Q_pre ∪ {p}` and `p₁ ∉ D`.  `p₁` is always in
  `Q_new`, and `Q_pre` contains `p₁`, so the identity is a set identity, not an
  extra assumption.
* The stream is an ordered `List E` with multiset semantics.  `run` processes it
  in one pass after the first point; duplicates are handled by `covered`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Formalization60HalldorssonEsa25D
namespace Interface
namespace Pseudocode

open Formalization60HalldorssonEsa25D.Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The transcript steps -/

/-- Transcript `init`: the state after the first stream point is the radius-0
ball `(p₁,0,p₁)`, with `Q = {p₁}`, empty ghost set, last ball `(p₁,0,p₁)` and
creation history `[(p₁,0,p₁)]` (arxiv.tex:136–138; AGENTS.md fixes the
initialization, which the algorithm listing omits). -/
def init (p1 : E) : State E :=
  initialState p1

/-- Transcript line 1: the closed `(1+ε)`-membership test of `p` against the
current cover (arxiv.tex:141, 155).  The expansion is closed, so this is the
non-strict `dist ≤ (1+ε)·radius`. -/
def covered (ε : ℝ) (cover : Finset (Ball E)) (p : E) : Prop :=
  ∃ B ∈ cover, dist p B.center ≤ (1 + ε) * B.radius

/-- Transcript `implicit-else`: a point that satisfies `covered` changes neither
the cover nor the coreset, so the state is returned unchanged (arxiv.tex:141). -/
def discard (s : State E) : State E :=
  s

/-- Transcript line 2: query the oracle on the **pre-update** coreset together
with `p`, and guard the returned ball with `p` (arxiv.tex:156).  The coreset is
`{p₁} ∪ guards` of the current cover, exactly line 4's expression. -/
noncomputable def newBall (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) : Ball E := by
  classical
  let cr : E × ℝ := meb.ball (coreset p1 cover ∪ {p})
  exact ⟨cr.1, cr.2, p⟩

/-- Transcript line 3's keep test: a pre-existing ball survives a creation of
radius `r` exactly when `ε² r / 80 ≤ r'` (arxiv.tex:159).  The boundary is
kept; deletion is the strict complement. -/
def retained (ε r : ℝ) (B : Ball E) : Prop :=
  deletionThreshold ε r ≤ B.radius

/-- Transcript line 3's surviving pre-existing balls: the `Finset.filter` of the
current cover by `retained` (arxiv.tex:159). -/
noncomputable def survived (ε r : ℝ) (cover : Finset (Ball E)) : Finset (Ball E) := by
  classical
  exact cover.filter (fun B => retained ε r B)

/-- Transcript line 3: insert the new guarded ball and keep exactly the
pre-existing balls whose radius is at least `ε² r / 80` (arxiv.tex:159).  The
new ball itself is not filtered. -/
noncomputable def nextCover (ε : ℝ) (B : Ball E) (cover : Finset (Ball E)) :
    Finset (Ball E) := by
  classical
  exact insert B (survived ε B.radius cover)

/-- Transcript line 4: recompute the coreset from the surviving cover,
`Q = {p₁} ∪ {guard B : B ∈ 𝓑}` (arxiv.tex:137–138, 161).  It is a derived
expression here rather than a stored state field, exactly as the paper defines
it. -/
noncomputable def nextCoreset (p1 : E) (cover : Finset (Ball E)) : Finset E :=
  coreset p1 cover

/-- Transcript `ghost`: the proof-only deleted-guard set `D` of
arxiv.tex:210–211.  It consists of the guards of the balls deleted at this
creation that are not already in the new coreset, so that
`Q_new ∪ D = Q_pre ∪ {p}` and `p₁ ∉ D`.  It never enters the ball count. -/
noncomputable def nextGhost (p1 : E) (oldCover newCover : Finset (Ball E)) : Finset E := by
  classical
  exact ((oldCover \ newCover).image Ball.guard) \ nextCoreset p1 newCover

/-- Transcript `history`: append the newly created ball to the creation history
(arxiv.tex:203).  Discarded points leave the history unchanged. -/
def nextHistory (s : State E) (B : Ball E) : List (Ball E) :=
  s.history ++ [B]

/-- One full per-point update of `alg:2prime`, in the paper's order: line 1 is
the closed membership test against the whole current cover and returns the
state unchanged on success; otherwise line 2 forms the new guarded ball from the
pre-update coreset, line 3 inserts it and keeps the pre-existing balls with
radius at least `ε² r / 80`, line 4 recomputes the coreset (used by the ghost
component), and the creation history records the new ball (arxiv.tex:152–169). -/
noncomputable def step (meb : MEB E) (ε : ℝ) (p1 : E) (s : State E) (p : E) :
    State E := by
  classical
  exact
    if covered ε s.cover p then
      discard s
    else
      let B : Ball E := newBall meb p1 s.cover p
      let cover : Finset (Ball E) := nextCover ε B s.cover
      { cover := cover
        ghost := nextGhost p1 s.cover cover
        lastBall := B
        history := nextHistory s B }

/-- The paper's one-pass fold over a nonempty stream: initialize at the first
point `p₁` and process the rest in order with `step` (arxiv.tex:136–141,
152–169).  The empty stream is outside the paper's domain and is excluded by the
nonemptiness argument. -/
noncomputable def run (meb : MEB E) (ε : ℝ) (l : List E) (hl : l ≠ []) : State E :=
  match l with
  | [] => absurd rfl hl
  | p1 :: rest => rest.foldl (step meb ε p1) (init p1)

/-- The answer object of the run: the current cover after the one-pass fold.
This is the only component `th:main` observes; the proof-only `ghost`,
`lastBall` and `history` are not part of it. -/
noncomputable def output (meb : MEB E) (ε : ℝ) (l : List E) (hl : l ≠ []) :
    Finset (Ball E) :=
  (run meb ε l hl).cover

end Pseudocode
end Interface
end Formalization60HalldorssonEsa25D
