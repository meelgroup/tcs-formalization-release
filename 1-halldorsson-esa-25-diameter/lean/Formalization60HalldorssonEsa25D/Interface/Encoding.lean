import Formalization60HalldorssonEsa25D.Model.Prelude
import Formalization60HalldorssonEsa25D.Model.Operations
import Formalization60HalldorssonEsa25D.Model.Program

/-!
# Interface/Encoding — definitional handles for the Guarded Ball Cover

This is the first of three interface files.  It records, as *definitional*
equalities only, the vocabulary that `Model/` and the later analysis both speak:
closed-ball membership, the `(1+ε)`-expansion, the deletion threshold, the two
conclusions of `th:main`, the initial state and the first step of the fold, and
the bridge from the program's computable `Program.coresetOf` to the model's
`Model.coreset`.  Every declaration below is `rfl` (or `Iff.rfl` for a
propositional equality); nothing here proves anything about the paper's claim.
The bridge to the pseudocode and the branch lemmas that are *not* definitional
(such as the two cases of `processOne`) belong to the later interface files.

## Correspondence with the algorithm transcript

The paper's `alg:2prime` (arxiv.tex:152–169), initialized as in
arxiv.tex:136–138, is transcribed in `Model/Program.lean`.  The transcript steps
appear here only through the definitional facts that let a proof name them.

| transcript step | `Model/` or `Program/` declaration | handle in this file |
|---|---|---|
| `init`: `𝓑 = {(p₁,0,p₁)}`, `Q = {p₁}`, `D = ∅` (136–138) | `Model.initialState` | `initialState_cover`, `initialState_ghost`, `initialState_lastBall`, `initialState_history` |
| line 1: closed `(1+ε)` membership test (141, 155) | `Program.Dispatch.inside`; `Model.Coverage` | `coverage_iff`, `ball_mem_expand_carrier` |
| line 2: `(c,r) ← MEB(Q ∪ {p})` (156) | `Model.MEB.ball`; `Program.coresetOf` | `coresetOf_classical` |
| line 3: keep `r' ≥ ε²r/80` (159) | `Model.deletionThreshold`; `Program.Dispatch.thin` | `deletionThreshold_eq` |
| line 4: `Q ← {p₁} ∪ guards of 𝓑` (161) | `Model.coreset`; `Program.coresetOf` | `coresetOf_classical` |
| implicit else: covered `p` leaves no trace (141) | identity branch of `Program.processOne` | — (not definitional; later file) |
| ghost `D`, last ball, history (210–211, 226) | `Model.State.ghost`, `lastBall`, `history` | `initialState_ghost`, `initialState_lastBall`, `initialState_history` |
| the whole run over the stream | `Program.run` | `run_cons`, `run_singleton` |

## Conventions fixed here

* Coverage is **non-strict**, in closed balls: `coverage_iff` rewrites
  `Model.Coverage` to `∀ p ∈ l, ∃ B ∈ cover, dist p B.center ≤ (1+ε)·B.radius`.
  This is the reading the paper's proof produces; the paper's `S ⊂ (1+ε)𝓑`
  cannot be read strictly, since a point discarded exactly on the boundary has
  distance exactly `(1+ε)r` and `p₁` sits in the radius-0 expansion with
  equality.
* The ball count is the exact real inequality of `Model.CardBound`;
  `cardBound_iff` exposes it as `(cover.card : ℝ) ≤ 1 + log(80/ε²)/log(1+ε²/8)`.
* `Model.coreset` is `noncomputable` (it uses classical decidable equality),
  while the algorithm needs a computable twin.  `coresetOf_classical` is the
  definitional bridge at `Classical.decEq`; it is the instance used by
  `Program.run`'s default `Dispatch`.
* `classicalDispatch` names that default `Dispatch`.  It is *not* a new
  assumption: `Dispatch` is a bundle of `Decidable` values, so the branch it
  selects is forced, and `run_eq_run_classical` is `rfl`.  Naming it lets the
  analysis work against one fixed, explicit decision procedure instead of the
  elaborated default term.

## What this file deliberately does not do

It creates no charge, introduces no probability, seed or failure event, and
introduces no hypothesis.  It does not state or restate `th:main`; it only
exposes the model's own predicates and state equations.  Nothing here is meant
to be mentioned by a headline statement.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

namespace Formalization60HalldorssonEsa25D
namespace Interface

open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Program

/-! ## The ball vocabulary -/

section BallLemmas

variable {E : Type*}

/-- The point set of a guarded ball is the closed ball of its center and
radius (arxiv.tex:110). -/
@[simp] theorem ball_carrier_eq [PseudoMetricSpace E] (B : Ball E) :
    B.carrier = Metric.closedBall B.center B.radius := rfl

/-- Membership in a guarded ball is the non-strict distance bound
(arxiv.tex:110, 141). -/
@[simp] theorem ball_mem_carrier [PseudoMetricSpace E] (B : Ball E) (x : E) :
    x ∈ B.carrier ↔ dist x B.center ≤ B.radius := Iff.rfl

/-- The `(1+ε)`-expansion keeps the center (arxiv.tex:110, 140). -/
@[simp] theorem ball_expand_center (B : Ball E) (ε : ℝ) :
    (B.expand ε).center = B.center := rfl

/-- The `(1+ε)`-expansion scales the radius by `1+ε` (arxiv.tex:110, 140). -/
@[simp] theorem ball_expand_radius (B : Ball E) (ε : ℝ) :
    (B.expand ε).radius = (1 + ε) * B.radius := rfl

/-- The `(1+ε)`-expansion keeps the guard (arxiv.tex:110, 140). -/
@[simp] theorem ball_expand_guard (B : Ball E) (ε : ℝ) :
    (B.expand ε).guard = B.guard := rfl

/-- The point set of an expansion, as a closed ball. -/
@[simp] theorem ball_expand_carrier [PseudoMetricSpace E] (B : Ball E) (ε : ℝ) :
    (B.expand ε).carrier = Metric.closedBall B.center ((1 + ε) * B.radius) := rfl

/-- Membership in the `(1+ε)`-expansion is the paper's line-1 test:
`dist p B.center ≤ (1+ε)·B.radius` (arxiv.tex:141, 155). -/
@[simp] theorem ball_mem_expand_carrier [PseudoMetricSpace E]
    (B : Ball E) (ε : ℝ) (x : E) :
    x ∈ (B.expand ε).carrier ↔ dist x B.center ≤ (1 + ε) * B.radius := Iff.rfl

end BallLemmas

/-! ## The parameter and the resource -/

/-- The deletion threshold of line 3, `ε²r/80` (arxiv.tex:159). -/
@[simp] theorem deletionThreshold_eq (ε r : ℝ) :
    deletionThreshold ε r = ε ^ 2 * r / 80 := rfl

/-- The paper's space measure is the cardinality of the retained cover
(arxiv.tex:136, 254). -/
@[simp] theorem retainedBalls_eq {E : Type*} (cover : Finset (Ball E)) :
    retainedBalls cover = cover.card := rfl

/-- The exact closed-form cardinality bound of `th:main`
(arxiv.tex:254; natural logarithm). -/
@[simp] theorem cardBound_eq (ε : ℝ) :
    cardBound ε = 1 + Real.log (80 / ε ^ 2) / Real.log (1 + ε ^ 2 / 8) := rfl

/-! ## The specification's views of a run

`Program.run` returns `Model.State E` directly, with public `cover`, `ghost`,
`lastBall` and `history` fields; there is no sealed carrier to open.  The
specification's views of a run are therefore the two predicates below, together
with the definitional state equations of the next section.  No alias structure
wrapping the cover is introduced: it would hold a second copy of state the
program already carries, which is exactly the kind of duplication that hides an
error rather than exposing it. -/

/-- `th:main`'s coverage conclusion, in the analysis' distance form: every point
of the processed list lies in the closed `(1+ε)`-expansion of a ball of the
current cover (arxiv.tex:254, 258). -/
@[simp] theorem coverage_iff {E : Type*} [PseudoMetricSpace E] (ε : ℝ) (l : List E)
    (cover : Finset (Ball E)) :
    Coverage ε l cover ↔
      ∀ p ∈ l, ∃ B ∈ cover, dist p B.center ≤ (1 + ε) * B.radius :=
  Iff.rfl

/-- `th:main`'s size conclusion, in the analysis' real-valued form
(arxiv.tex:254). -/
@[simp] theorem cardBound_iff {E : Type*} (ε : ℝ) (cover : Finset (Ball E)) :
    CardBound ε cover ↔
      (cover.card : ℝ) ≤ 1 + Real.log (80 / ε ^ 2) / Real.log (1 + ε ^ 2 / 8) :=
  Iff.rfl

/-! ## The initial state and the fold -/

/-- The initial cover is the radius-0 ball `(p₁,0,p₁)` (arxiv.tex:136–138;
AGENTS.md fixes the initialization). -/
@[simp] theorem initialState_cover {E : Type*} (p1 : E) :
    (initialState p1).cover = {⟨p1, 0, p1⟩} := rfl

/-- The ghost set starts empty. -/
@[simp] theorem initialState_ghost {E : Type*} (p1 : E) :
    (initialState p1).ghost = ∅ := rfl

/-- The last created ball starts as the initial radius-0 ball. -/
@[simp] theorem initialState_lastBall {E : Type*} (p1 : E) :
    (initialState p1).lastBall = ⟨p1, 0, p1⟩ := rfl

/-- The creation history starts with the initial ball (arxiv.tex:203). -/
@[simp] theorem initialState_history {E : Type*} (p1 : E) :
    (initialState p1).history = [⟨p1, 0, p1⟩] := rfl

/-- The model's coreset and the program's computable twin agree at the
`Classical.decEq` instance used by `Program.run`'s default `Dispatch`.  The
paper's line 4 is `Q = {p₁} ∪ ⋃_{(c,r,q) ∈ 𝓑} {q}` (arxiv.tex:137–138, 161). -/
@[simp] theorem coresetOf_classical {E : Type*} (p1 : E) (cover : Finset (Ball E)) :
    @Program.coresetOf E (Classical.decEq E) p1 cover = Model.coreset p1 cover := rfl

/-! ## Collapsing the `Dispatch` indirection

`Program.processOne` takes its exact real comparisons as a `Dispatch` bundle.
`Program.run` supplies the classical bundle as a default argument.  The two
declarations below name that bundle and record that the public call is
definitionally the call at the named bundle. -/

section RunLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The classical `Dispatch` used by `Program.run`'s default argument. -/
noncomputable def classicalDispatch (ε : ℝ) : Dispatch ε E :=
  { eqE := Classical.decEq E
    eqBall := Classical.decEq (Ball E)
    thin := fun _ _ => Classical.propDecidable _
    inside := fun _ _ => Classical.propDecidable _ }

/-- Unfolding of the canonical `Dispatch`. -/
@[simp] theorem classicalDispatch_eq (ε : ℝ) :
    (classicalDispatch (E := E) ε : Dispatch ε E) =
      { eqE := Classical.decEq E
        eqBall := Classical.decEq (Ball E)
        thin := fun _ _ => Classical.propDecidable _
        inside := fun _ _ => Classical.propDecidable _ } := rfl

/-- The public call `Program.run meb ε l hl` is the run at `classicalDispatch`:
the default argument is that term. -/
theorem run_eq_run_classical (meb : MEB E) (ε : ℝ) (l : List E) (hl : l ≠ []) :
    Program.run meb ε l hl = Program.run meb ε l hl (classicalDispatch (E := E) ε) := rfl

/-- The fold's first step: on `p₁ :: rest`, `run` starts from `initialState p₁`
and folds `processOne` over `rest` (arxiv.tex:152–169, 178). -/
@[simp] theorem run_cons (meb : MEB E) (ε : ℝ) (disp : Dispatch ε E)
    (p1 : E) (rest : List E) (hl : p1 :: rest ≠ []) :
    Program.run meb ε (p1 :: rest) hl disp =
      rest.foldl (processOne meb ε disp p1) (initialState p1) := rfl

/-- A singleton stream leaves the initial state unchanged. -/
@[simp] theorem run_singleton (meb : MEB E) (ε : ℝ) (disp : Dispatch ε E)
    (p1 : E) (hl : [p1] ≠ []) :
    Program.run meb ε [p1] hl disp = initialState p1 := rfl

end RunLemmas

end Interface
end Formalization60HalldorssonEsa25D
