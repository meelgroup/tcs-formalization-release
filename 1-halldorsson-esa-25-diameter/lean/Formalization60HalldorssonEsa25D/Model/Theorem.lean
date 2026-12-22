import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Program
import Formalization60HalldorssonEsa25D.Meta.ModelClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalization60HalldorssonEsa25D.Analysis.CoverageProof
import Formalization60HalldorssonEsa25D.Analysis.SpaceProof
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Encloses
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Radius
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Proof
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Coreset

/-!
# Model/Theorem — `th:main` of the Guarded Ball Cover

This file states the paper's headline result.  The paper (arxiv.tex:253–265)
claims two things about the state produced by running `alg:2prime`:

1. **coverage** — `S ⊂ (1+ε)𝓑`: every point of the processed stream lies in
   the closed `(1+ε)`-expansion of some ball of the current cover;
2. **size** — `𝓑` contains `O((1/ε²) log(1/ε))` balls, stated here as the exact
   closed form `1 + log(80/ε²)/log(1+ε²/8)` fixed by the author.

They are written as two part theorems and assembled into one capstone.  Both
are stated over an arbitrary nonempty list `l`; instantiating `l` with a
prefix of the stream gives the paper's "at any time" reading, and the last
prefix is the full stream.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| `th:main` second claim, coverage (254, 258) | `formalization60halldorssonesa25d_correct` |
| `th:main` first claim, ball count (254, 257) | `formalization60halldorssonesa25d_space` |
| `th:main` as a conjunction (254) | `formalization60halldorssonesa25d_main` |
| `0 < ε ≤ 1` (105; AGENTS.md) | binders `hε0 : 0 < ε`, `hε1 : ε ≤ 1` |
| nonempty stream `S` (138) | binders `l : List E`, `hl : l ≠ []` |
| `E = ℝ^d` finite-dimensional real inner-product space (105) | `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]` |
| exact MEB oracle with `lm:halfspace` (110, 148, 174–176) | binder `meb : MEB E` |

## Recorded statement decisions

* **Non-strict inclusion.** `S ⊂ (1+ε)𝓑` is formalized as containment in closed
  expansions (`Coverage`, whose carrier is `Metric.closedBall`).  A strict
  reading is false: a point discarded on the boundary has distance exactly
  `(1+ε)r`, and `p₁` lies in the radius-0 expansion with equality.
* **Exact closed form.** The cardinality claim is the exact real inequality
  `1 + log(80/ε²)/log(1+ε²/8)`, not a Big-O object.  The asymptotic
  `O(ε⁻² log(1/ε))` form is a separate proof obligation under `Analysis/`.
* **Current cover.** The count is over the surviving cover after each point,
  not over all balls ever created.
* **Zero radius.** The initial ball `(p₁,0,p₁)` is the only radius-0 ball and is
  deleted at the first positive-radius creation; the all-duplicates stream
  leaves exactly one ball.  This case is proof work, not an extra hypothesis.
* **No extra hypotheses or conclusions.** The statement adds no general
  position, distinctness, dimension, approximation or running-time condition,
  and claims nothing about the paper's applications or lower bound.
* **Source correction (`lm:small`).** arxiv.tex:248 prints "Since `p₁` is in
  `B`", but the intended object is `B_i`, the ball created after the deletion.
  The Analysis proof of `lm:small` must use `p₁ ∈ B_i`, not `p₁ ∈ B̂`, and must
  not add `p₁ ∈ B̂` as a hypothesis.  This correction changes no surface
  statement and is recorded here for the proof side.
* **Proof devices excluded.** `ghost`, `lastBall` and `history` are not
  projected into the headline; only `cover` is observed.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Formalization60HalldorssonEsa25D

open Formalization60HalldorssonEsa25D.Model

/-- `th:main`, coverage part: after the one-pass fold, every point of the
processed list lies in the closed `(1+ε)`-expansion of a ball of the current
cover (arxiv.tex:254, 258).

Stated for an arbitrary nonempty `l`; applying it to `l := full.take k` for
`1 ≤ k ≤ full.length` gives the paper's per-prefix "at any time" claim. -/
theorem formalization60halldorssonesa25d_correct
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    Coverage ε l (Program.run meb ε l hl).cover := by
    exact Formalization60HalldorssonEsa25D.Analysis.coverageProof _hprior (E := E) meb ε hε0 hε1 l hl

/-- `th:main`, size part: after the one-pass fold, the current cover holds at
most `1 + log(80/ε²)/log(1+ε²/8)` balls (arxiv.tex:254, 257; the exact closed
form is the author-fixed strengthening of `O(ε⁻² log(1/ε))`). -/
theorem formalization60halldorssonesa25d_space
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    CardBound ε (Program.run meb ε l hl).cover := by
    exact Formalization60HalldorssonEsa25D.Analysis.spaceProof _hprior (E := E) meb ε hε0 hε1 l hl

/-- The paper's `th:main`: the Guarded Ball Cover run on a nonempty stream
simultaneously `(1+ε)`-covers every processed point and keeps at most
`1 + log(80/ε²)/log(1+ε²/8)` balls in the current cover (arxiv.tex:254).

This is the single headline declaration; its proof is only the assembly of the
two part theorems above. -/
theorem formalization60halldorssonesa25d_main
    (hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    Coverage ε l (Program.run meb ε l hl).cover ∧
      CardBound ε (Program.run meb ε l hl).cover :=
  ⟨formalization60halldorssonesa25d_correct hprior meb ε hε0 hε1 l hl,
   formalization60halldorssonesa25d_space hprior meb ε hε0 hε1 l hl⟩

/-!
## `cor:new4` — the last created ball encloses the stream within `√2 + 2ε`

The corollary at arxiv.tex:392 claims a `(√2+ε)`-coreset.  The live proof
(arxiv.tex:352–375) establishes the enclosing-ball bound `dist y B.center ≤
(√2+2ε) · B.radius` for the last created ball `B`; the `√2+ε` constant would
need the rescaling sentence that lives inside the `\iffalse` block
(arxiv.tex:388) and is not formalized here.  The paper's literal `coreset(S)`
(arxiv.tex:112) speaks about `MEB(Q)` of the stored set, but `B` is the oracle
ball of `Q_pre ∪ {p}` and input points can be deleted in the same creation step
(they become `State.ghost`), so `MEB(Q)` need not equal `B`; the statement below
is the author's enclosing-ball form about `State.lastBall` and makes no claim
about `MEB(Q)`.  Part 2 additionally needs `[Nontrivial E]`: in the zero space
`MEB.halfspace` is vacuous, the oracle may return an arbitrary nonnegative
radius, and radius optimality is false.

The paper's space half `O((1/ε²) log(1/ε))` is `th:main`, already proved as
`formalization60halldorssonesa25d_space`, and is not repeated here.
-/

/-- `cor:new4`, enclosing part: every point of the stream lies within
`(√2+2ε)` times the radius of the last created ball, measured from its center
(arxiv.tex:356–357, 374).  No nontriviality of `E` is assumed; part 1 holds in
the zero space as well. -/
theorem formalization60halldorssonesa25d_cornew4_encloses
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    ∀ y ∈ l, dist y (Program.run meb ε l hl).lastBall.center ≤
      (Real.sqrt 2 + 2 * ε) * (Program.run meb ε l hl).lastBall.radius := by
    exact Formalization60HalldorssonEsa25D.Analysis.cornew4_encloses_proof _hprior (E := E) meb ε hε0 hε1 l hl

/-- `cor:new4`, radius part: the last created ball's radius is at most the
radius of every closed ball containing the whole stream (arxiv.tex:355).

`[Nontrivial E]` is required: in the zero space `MEB.halfspace` is vacuous and
the oracle can return an arbitrary nonnegative radius.  `r'` is not assumed
nonnegative; nonnegativity follows from the nonempty stream (`l ≠ []`).  The
paper justifies this part by minimality of the exact MEB, which `MEB` does not
carry; the proof must instead use `MEB.halfspace`. -/
theorem formalization60halldorssonesa25d_cornew4_radius
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    ∀ (c' : E) (r' : ℝ), (∀ y ∈ l, dist y c' ≤ r') →
      (Program.run meb ε l hl).lastBall.radius ≤ r' := by
    exact Formalization60HalldorssonEsa25D.Analysis.cornew4_radius_proof _hprior (E := E) meb ε hε0 hε1 l hl

/-- `cor:new4` (arxiv.tex:392–394) in the author's enclosing-ball form: for the
last created ball `B` of the Guarded Ball Cover,

1. every stream point `y` satisfies `dist y B.center ≤ (√2+2ε) · B.radius`;
2. in a nontrivial ambient space, `B.radius` is at most the radius `r'` of any
   closed ball containing the whole stream.

Part 1 is kept unconditional; `Nontrivial E` appears only as the hypothesis of
part 2, so the zero-space case of part 1 is not lost.  This is the assembly of
the two part theorems above, not a separate proof. -/
theorem formalization60halldorssonesa25d_cornew4
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    (∀ y ∈ l, dist y (Program.run meb ε l hl).lastBall.center ≤
        (Real.sqrt 2 + 2 * ε) * (Program.run meb ε l hl).lastBall.radius) ∧
      (Nontrivial E → ∀ (c' : E) (r' : ℝ),
        (∀ y ∈ l, dist y c' ≤ r') →
          (Program.run meb ε l hl).lastBall.radius ≤ r') :=
  Formalization60HalldorssonEsa25D.Analysis.cornew4_proof _hprior (E := E) meb ε hε0 hε1 l hl

/-- `cor:new4`, rescaled last-ball form: running the Guarded Ball Cover at
parameter `ε/2` reaches the paper's printed `(√2+ε)` enclosure of the last
created ball (arxiv.tex:357, 388, 392).  This is the paper's "Scaling down `ε`
by 2" step; the boundary condition `0 < ε ≤ 1` guarantees `0 < ε/2 ≤ 1`. -/
theorem formalization60halldorssonesa25d_cornew4_rescaled
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    ∀ y ∈ l, dist y (Program.run meb (ε / 2) l hl).lastBall.center ≤
      (Real.sqrt 2 + ε) * (Program.run meb (ε / 2) l hl).lastBall.radius := by
  exact Formalization60HalldorssonEsa25D.Analysis.sc_encloses_run_rescaled
    (E := E) meb hε0 hε1 l hl

/-- `cor:new4`, source-coreset bridge: for the run on `p₁ :: rest`, the last
created ball is the oracle's exact MEB of the stored coreset
`Model.coreset p₁ 𝓑` together with the proof-only ghost set; every stored
coreset point lies in the last ball; and every ghost point is within
`ε² r_m / 40` of `p₁` (`lm:close`, arxiv.tex:182–197, 210–211).  This is the
relation between the proof-only `lastBall` and the source coreset. -/
theorem formalization60halldorssonesa25d_cornew4_source
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    let s : State E := Program.run meb ε (p1 :: rest) (List.cons_ne_nil p1 rest)
    (s.lastBall.radius = 0 ∨
      (s.lastBall.center, s.lastBall.radius) =
        meb.ball (@Union.union (Finset E) (@Finset.instUnion E (Classical.decEq E))
          (Model.coreset p1 s.cover) s.ghost)) ∧
    (∀ q ∈ Model.coreset p1 s.cover, dist q s.lastBall.center ≤ s.lastBall.radius) ∧
    (∀ x ∈ s.ghost, dist x p1 ≤ ε ^ 2 * s.lastBall.radius / 40) := by
  exact Formalization60HalldorssonEsa25D.Analysis.sc_run_lastBall_bridge
    (E := E) meb hε0 hε1 p1 rest

/-- `cor:new4`, coreset form: running the algorithm at internal parameter
`ε/4`, the stored coreset `Q = Model.coreset p₁ 𝓑` is a `(√2+ε)`-coreset of the
whole stream in the paper's sense (arxiv.tex:112, 392): every stream point lies
in the `(√2+ε)`-expansion of the oracle MEB of `Q`.  The internal parameter
`ε/4` leaves room for the last-ball/coreset comparison while keeping the exact
space bound `CardBound (ε/4)`, which is still `O((1/ε)² log(1/ε))`. -/
theorem formalization60halldorssonesa25d_cornew4_coreset
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    (∀ x ∈ Model.coreset p1
        (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover,
        x ∈ (p1 :: rest)) ∧
      ∀ y ∈ (p1 :: rest),
        dist y (meb.ball (Model.coreset p1
          (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover)).1 ≤
          (Real.sqrt 2 + ε) *
            (meb.ball (Model.coreset p1
              (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover)).2 :=
  ⟨Analysis.sc_coreset_subset_run (E := E) meb (ε / 4) p1 rest,
    Analysis.sc_coreset_run (E := E) meb hε0 hε1 p1 rest⟩

/-- `cor:new4` in full, for the same run at internal parameter `ε/4`: the
current cover satisfies the exact space bound `CardBound (ε/4)` (still
`O((1/ε)² log(1/ε))`, the paper's asymptotic form) and the stored coreset `Q`
`(√2+ε)`-covers the whole stream in the oracle MEB of `Q` (arxiv.tex:392–394).
This is the space conclusion and the coreset conclusion together on one run. -/
theorem formalization60halldorssonesa25d_cornew4_coreset_space
    (_hprior : Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    CardBound (ε / 4)
        (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover ∧
      ∀ y ∈ (p1 :: rest),
        dist y (meb.ball (Model.coreset p1
          (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover)).1 ≤
          (Real.sqrt 2 + ε) *
            (meb.ball (Model.coreset p1
              (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover)).2 :=
  ⟨Analysis.sc_card_bound_run _hprior meb ε hε0 hε1 p1 rest,
    Analysis.sc_coreset_run (E := E) meb hε0 hε1 p1 rest⟩

-- The headline statement stays under `Model/` (or an admitted library).
#modelClosureOfType Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_main

-- The headline's axioms: only the ambient ones once the parts are proved.
#print axioms Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_main

-- Nothing in `Model/` sits outside the reach of the claims.
#surplusIn Formalization60HalldorssonEsa25D.Model from Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_main Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_correct
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_space
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_main
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_encloses
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_radius
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_rescaled
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_source
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_coreset
  Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_coreset_space

-- `cor:new4` shares the closure and axiom checks of the first headline.
#modelClosureOfType Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4
#print axioms Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4

end Formalization60HalldorssonEsa25D

/-!
HANDOFF NOTES
Review observations only; these notes do not change theorem status.
Statement match: paper — maintains (sqrt 2 + ε)-coreset(S) (cor:new4,
arxiv.tex:392), obtained from sqrt 2 + 2ε by 'Scaling down ε by 2' in the setup
paragraph.; Lean — Part 1 states dist ... ≤ (Real.sqrt 2 + 2 * ε) * radius — the
pre-rescaling constant; no ε → ε/2 rescaling is performed.
Statement match: paper — coreset(S) — per the source docstring the guarantee
concerns MEB(Q) of the stored guards (the paper's coreset).; Lean — The
statement is about State.lastBall = MEB(Q_pre ∪ {p}); the docstring explicitly
says it 'makes no claim about MEB(Q)', and no bridge from lastBall to MEB(Q) is
exhibited.
Proof trust: 2 trusted-code-base item(s), starting with Custom meta
elaborators/commands #modelClosure, #modelClosureOfType, #surplusIn in
Meta/ModelClosure.lean and #programSeal, #executableModule in
Meta/CostSeal.lean: build-time closure/executability checks. Disclosed in the
HANDOFF NOTES; they are not in the selected theorem's kernel dependency closure.
Audit surface
(Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_encloses):
Uses the un-rescaled (√2+2ε) rather than the paper's final (√2+ε); the rescaling
step is not applied.. Lean claims: Every y∈l satisfies dist y lastBall.center ≤
(√2 + 2ε) · lastBall.radius.. Paper: cor:new4 claims (√2+ε)-coreset(S); the
setup paragraph first reaches (√2+2ε) and then rescales ε by 2 to obtain (√2+ε).
Audit surface
(Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4):
Weaker constant (2ε vs ε, no rescaling); the object is the proof-only lastBall
(MEB(Q_pre∪{p})), explicitly not MEB(Q), whereas the paper's coreset(S) concerns
the stored coreset; and the space conjunct is absent from this declaration
(proved separately by _space/_main on the same run).. Lean claims: (√2+2ε)
enclosure of the stream about lastBall.center, together with (Nontrivial E →
radius of lastBall ≤ r' for every enclosing ball). No storage bound appears..
Paper: cor:new4 (arxiv.tex:392): maintains (√2+ε)-coreset(S) with
O((1/ε)²log(1/ε)) stored points.
-/
