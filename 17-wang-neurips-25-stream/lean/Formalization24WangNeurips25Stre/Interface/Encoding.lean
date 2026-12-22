import Formalization24WangNeurips25Stre.Model.Prelude
import Formalization24WangNeurips25Stre.Model.Operations
import Formalization24WangNeurips25Stre.Model.Program
import Formalization24WangNeurips25Stre.Model.Run

/-!
# Encoding: interface views and definitional handles on the model

This file is the first of the three interface files.  It creates the
noncomputable, specification-side views of the charged STORM++ program and
names the subterms of `Model/` definitions that later proofs want to mention.
Every lemma below is definitional (`rfl` or `Iff.rfl`); it introduces no charge,
no arithmetic or tail bound, and nothing here is mentioned by a headline
statement.

Paper correspondence ledger
---------------------------
* `algo/streamingparallel.tex:14-20` (initialize empty histories, visit
  counter, guess set, and one STORM(g,k) copy per guess) -> `initStormView`,
  `initParallelView`.
* `algo/StreamAlgWhole.tex:9-21` and `algo/streamingparallel.tex:25-30`
  (per-arrival active-set update and `ν` replacement test in every guess
  copy) -> `stormArrivalView`.
* `algo/StreamAlgWhole.tex:22-27` (inner visit argmax, deactivation,
  internal output history; `none` for an exhausted copy) -> `stormVisitView`,
  `stormVisitStateView`, `stormVisitOutputView`.
* `algo/streamingparallel.tex:32-39` (outer visit argmax over producing
  guesses relative to previous STORM++ outputs, immediate return) ->
  `parallelStepView`, `parallelStepStateView`, `parallelStepOutputView`,
  `parallelStepWorkView`.
* `algo/streamingparallel.tex:14-41` (sequential online fold over the stream)
  -> `runStormPPView`, `runStateView`, `runOutputsView`,
  `runResponsesView`.
* `neurips_2025.tex:286-303` and `appendix.tex:35-41, 497-519` (closed-form
  `f`, marginal `f(A|B)`, prefix-truncated `ν`) -> `streamCoverage_eq`,
  `streamNu_eq`, `nu_eq`, `prefixBefore_eq`, `marginalGain_eq`,
  `marginalCopy_eq`.
* `neurips_2025.tex:575-579` (guess list) -> `guessValue`, `guessList_eq`.
* `neurips_2025.tex:348-407` and `neurips_2025.tex:587-592` (visit-tagged
  offline feasibility, `OPT`, multiplicative comparison) ->
  `offlineVisitTag`, `chosenAtVisit`, `feasible_iff`,
  `offlineFeasibleValues`, `offlineOPT_eq`, `competitiveInequality_iff`.

Interface conventions
---------------------
* **Currency.** `Model/Program.lean` already speaks the project-local currency
  `Model.Operations.Op` and storage kind `Model.Operations.Cell` directly,
  through the two abbreviations `Program.CostOp` and `Program.StoreCell`.
  The program does not use arlib's `StdOp`/`Cell` operation classes, so there
  is no class indirection to collapse; the two rfl lemmas
  `costOp_eq` and `storeCell_eq` record the definitional identification
  between the abbreviations and the currency types.
* **Views.** The charged program is a `Charged` value, whose `val` field is
  `noncomputable` and specification-only.  For every charged primitive and
  for the whole run, `...View` names the value inside the `Charged` carrier;
  the accompanying `..._val` lemma rewrites the `.val` of the program
  expression to that view.  These views are for stating invariants and
  transporting correctness; they are never called by the algorithm.
* **Subterm handles.** `candidateSet`, `stormPrevUnion`, `partitionCopy`,
  `tagVisitCopy`, `tagOutputList_eq`, `responsePerCopy`,
  `responseProducing`, `visitResponseWork_eq`, `offlineVisitTag`,
  `chosenAtVisit`, `offlineFeasibleValues` and `guessValue` merely name
  subterms already present in `Model/`, connected back by `rfl` lemmas.
* **Stream record.** The paper's two printed tuple orders
  `(V_i, p_i, a_i)` and `(collect, access, p)` are both represented by
  `StreamEntry` with the named fields `item`, `probability`, `access`.  The
  program reads `access` to schedule visits and the real-valued oracle
  `Model.Run.oracle` reads `item` and `probability` through `copyCovers` and
  `copyProb`; the views below keep this record order explicit.
-/

set_option autoImplicit false

namespace Formalization24WangNeurips25Stre.Interface

open Formalization24WangNeurips25Stre
open Formalization24WangNeurips25Stre.Model
open Formalization24WangNeurips25Stre.Model.Operations
open Formalization24WangNeurips25Stre.Program

/-! ## Currency abbreviations -/

/-- `Program.CostOp` is the project-local abstract operation currency. -/
theorem costOp_eq : CostOp = Op := rfl

/-- `Program.StoreCell` is the project-local abstract storage kind. -/
theorem storeCell_eq : StoreCell = Cell := rfl

/-! ## Views of charged program primitives -/

/-- Specification-side value of `argminNu`. -/
noncomputable def argminNuView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (context : Finset (Copy N))
    (residents : List (Copy N)) : Option (Copy N × Score) :=
  (argminNu oracle context residents).val

@[simp] theorem argminNu_val {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (context : Finset (Copy N))
    (residents : List (Copy N)) :
    (argminNu oracle context residents).val =
      argminNuView oracle context residents := rfl

/-- Specification-side value of `argmaxIndex`. -/
noncomputable def argmaxIndexView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (s : StormState N) : Option (ℕ × Score) :=
  (argmaxIndex oracle s).val

@[simp] theorem argmaxIndex_val {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (s : StormState N) :
    (argmaxIndex oracle s).val = argmaxIndexView oracle s := rfl

/-- Specification-side value of `argmaxOutput`. -/
noncomputable def argmaxOutputView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (prevUnion : Finset (Copy N))
    (currentOutputs : List (Finset (Copy N))) :
    Option (Finset (Copy N) × Score) :=
  (argmaxOutput oracle prevUnion currentOutputs).val

@[simp] theorem argmaxOutput_val {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (prevUnion : Finset (Copy N))
    (currentOutputs : List (Finset (Copy N))) :
    (argmaxOutput oracle prevUnion currentOutputs).val =
      argmaxOutputView oracle prevUnion currentOutputs := rfl

/-- Specification-side value of `initStorm`: one `STORM(g,k)` copy with `g`
empty candidate sets and active indices `{0, ..., g-1}`. -/
noncomputable def initStormView {N : ℕ} (g : ℕ) : StormState N :=
  (initStorm (N := N) g).val

@[simp] theorem initStorm_val {N : ℕ} (g : ℕ) :
    (initStorm (N := N) g).val = initStormView (N := N) g := rfl

/-- Specification-side value of `initParallel`: one STORM copy for every entry
of `guessList U δ`, empty global output history and visit counter zero. -/
noncomputable def initParallelView {N : ℕ} (U k δ : ℕ) : ParallelState N :=
  (initParallel (N := N) U k δ).val

@[simp] theorem initParallel_val {N : ℕ} (U k δ : ℕ) :
    (initParallel (N := N) U k δ).val =
      initParallelView (N := N) U k δ := rfl

/-- Specification-side value of `stormArrival`. -/
noncomputable def stormArrivalView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N) (s : StormState N) :
    StormState N :=
  (stormArrival oracle k i s).val

@[simp] theorem stormArrival_val {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N) (s : StormState N) :
    (stormArrival oracle k i s).val = stormArrivalView oracle k i s := rfl

/-- Specification-side value of `stormVisit`. -/
noncomputable def stormVisitView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    StormState N × Option (Finset (Copy N)) :=
  (stormVisit oracle visitIdx s).val

/-- State component of `stormVisitView`. -/
noncomputable def stormVisitStateView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    StormState N :=
  (stormVisit oracle visitIdx s).val.1

/-- Current-visit output component of `stormVisitView` (`none` for an
exhausted STORM copy). -/
noncomputable def stormVisitOutputView {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    Option (Finset (Copy N)) :=
  (stormVisit oracle visitIdx s).val.2

@[simp] theorem stormVisit_val {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    (stormVisit oracle visitIdx s).val =
      stormVisitView oracle visitIdx s := rfl

@[simp] theorem stormVisitView_fst {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    (stormVisitView oracle visitIdx s).1 =
      stormVisitStateView oracle visitIdx s := rfl

@[simp] theorem stormVisitView_snd {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    (stormVisitView oracle visitIdx s).2 =
      stormVisitOutputView oracle visitIdx s := rfl

/-- Specification-side value of `parallelStep`. -/
noncomputable def parallelStepView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    ParallelState N × Option (Finset (Copy N)) × ℕ :=
  (parallelStep oracle k i entry state).val

/-- State component of `parallelStepView`. -/
noncomputable def parallelStepStateView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    ParallelState N :=
  (parallelStep oracle k i entry state).val.1

/-- Output component of `parallelStepView`. -/
noncomputable def parallelStepOutputView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    Option (Finset (Copy N)) :=
  (parallelStep oracle k i entry state).val.2.1

/-- Response-work component of `parallelStepView`. -/
noncomputable def parallelStepWorkView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    ℕ :=
  (parallelStep oracle k i entry state).val.2.2

@[simp] theorem parallelStep_val {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    (parallelStep oracle k i entry state).val =
      parallelStepView oracle k i entry state := rfl

@[simp] theorem parallelStepView_fst {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    (parallelStepView oracle k i entry state).1 =
      parallelStepStateView oracle k i entry state := rfl

@[simp] theorem parallelStepView_snd_fst {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    (parallelStepView oracle k i entry state).2.1 =
      parallelStepOutputView oracle k i entry state := rfl

@[simp] theorem parallelStepView_snd_snd {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    (parallelStepView oracle k i entry state).2.2 =
      parallelStepWorkView oracle k i entry state := rfl

/-- Specification-side value of `runStormPP`. -/
noncomputable def runStormPPView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) : StormPPResult N :=
  (runStormPP oracle U k δ entries).val

/-- Final STORM++ state view of the run. -/
noncomputable def runStateView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) : ParallelState N :=
  (runStormPP oracle U k δ entries).val.state

/-- Returned output history view of the run. -/
noncomputable def runOutputsView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) : List (Finset (Copy N)) :=
  (runStormPP oracle U k δ entries).val.state.outputs

/-- Per-visit response trace view of the run. -/
noncomputable def runResponsesView {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) : List ℕ :=
  (runStormPP oracle U k δ entries).val.responses

@[simp] theorem runStormPP_val {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) :
    (runStormPP oracle U k δ entries).val =
      runStormPPView oracle U k δ entries := rfl

@[simp] theorem runStormPPView_state {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) :
    (runStormPPView oracle U k δ entries).state =
      runStateView oracle U k δ entries := rfl

@[simp] theorem runStateView_outputs {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) :
    (runStateView oracle U k δ entries).outputs =
      runOutputsView oracle U k δ entries := rfl

@[simp] theorem runStormPPView_responses {Topic : Type} {N : ℕ} {Score : Type}
    [LinearOrder Score] [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) :
    (runStormPPView oracle U k δ entries).responses =
      runResponsesView oracle U k δ entries := rfl

/-! ## The concrete run in `Model/Run.lean` -/

/-- The exact real-valued oracle on marginal queries. -/
@[simp] theorem oracle_marginal {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (A B : Finset (Copy N)) :
    oracle stream (Query.marginal A B) =
      marginalGain (streamCoverage stream) A B := rfl

/-- The exact real-valued oracle on prefix-truncated `ν` queries. -/
@[simp] theorem oracle_nu {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (A : Finset (Copy N)) (e : Copy N) :
    oracle stream (Query.nu A e) = streamNu stream A e := rfl

/-- The run result is the value view of `runStormPP` at the stream oracle. -/
@[simp] theorem stormppResult_eq_runStormPPView {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    stormppResult stream U k δ =
      runStormPPView (oracle stream) U k δ (streamEntries stream) := rfl

/-- The returned history is the output view of the run. -/
@[simp] theorem stormppReturned_eq_runOutputsView {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    stormppReturned stream U k δ =
      runOutputsView (oracle stream) U k δ (streamEntries stream) := rfl

/-- The returned union is the union of the output view of the run. -/
@[simp] theorem returnedUnion_eq_runOutputsView {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    returnedUnion stream U k δ =
      unionOutputs (runOutputsView (oracle stream) U k δ (streamEntries stream)) := rfl

/-- The response trace is the response view of the run. -/
@[simp] theorem stormppResponses_eq_runResponsesView {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    stormppResponses stream U k δ =
      runResponsesView (oracle stream) U k δ (streamEntries stream) := rfl

/-- The point-mass law is `pure` of the deterministic run result. -/
@[simp] theorem stormppLaw_eq {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    stormppLaw stream U k δ = PMF.pure (stormppResult stream U k δ) := rfl

/-! ## Handles on `Model/Prelude.lean` subterms -/

/-- Unfolding of the tagged-copy coverage objective at the stream. -/
@[simp] theorem streamCoverage_eq {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (S : Finset (Copy N)) :
    streamCoverage stream S =
      coverage (copyCovers stream) (copyProb stream) S := rfl

/-- Unfolding of the stream prefix-truncated marginal `ν`. -/
@[simp] theorem streamNu_eq {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (A : Finset (Copy N)) (e : Copy N) :
    streamNu stream A e = nu (streamCoverage stream) A e := rfl

/-- Unfolding of `ν` into the marginal gain over the prefix before `e`. -/
@[simp] theorem nu_eq {N : ℕ} (cov : Finset (Copy N) → ℝ)
    (A : Finset (Copy N)) (e : Copy N) :
    nu cov A e = marginalGain cov {e} (prefixBefore A e) := rfl

/-- Unfolding of `prefixBefore` into the filter by the declared copy order. -/
@[simp] theorem prefixBefore_eq {N : ℕ} (A : Finset (Copy N)) (e : Copy N) :
    prefixBefore A e = A.filter (fun x => copyBefore x e = true) := rfl

/-- Unfolding of set marginal gain `f(A | B) = f(A ∪ B) - f(B)`. -/
@[simp] theorem marginalGain_eq {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ)
    (A B : Finset ι) :
    marginalGain f A B = f (A ∪ B) - f B := rfl

/-- Unfolding of single-copy marginal gain `f(e | B)`. -/
@[simp] theorem marginalCopy_eq {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ)
    (e : ι) (B : Finset ι) :
    marginalCopy f e B = f (insert e B) - f B := rfl

/-- The per-index guess value `δ * (i + 1)` appearing in `guessList`. -/
noncomputable def guessValue (δ i : ℕ) : ℕ := δ * (i + 1)

/-- Unfolding of `guessList` through the named guess value. -/
@[simp] theorem guessList_eq (U δ : ℕ) :
    guessList U δ = (List.range (guessCount U δ)).map (guessValue δ) := rfl

/-- Unfolding of the guess set `P` as the finset of `guessList`. -/
@[simp] theorem guesses_eq (U δ : ℕ) :
    guesses U δ = (guessList U δ).toFinset := rfl

/-- Unfolding of the summed guess sizes. -/
@[simp] theorem sumGuessSizes_eq (U δ : ℕ) :
    sumGuessSizes U δ = (guessList U δ).sum := rfl

/-- The canonical visit tag used by the offline feasible family. -/
noncomputable def offlineVisitTag (t : ℕ) : Placement := Placement.visit t 0 0

@[simp] theorem offlineVisitTag_eq (t : ℕ) :
    offlineVisitTag t = Placement.visit t 0 0 := rfl

/-- The copies of an offline selection tagged at visit `t`. -/
noncomputable def chosenAtVisit {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) (O : Finset (Copy N))
    (t : Fin (visitCount stream)) : Finset (Copy N) :=
  O.filter (fun e => e.placement = offlineVisitTag t.val)

/-- Unfolding of offline feasibility through the named visit tag and the
per-visit selection `chosenAtVisit`. -/
@[simp] theorem feasible_iff {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) (k : ℕ) (O : Finset (Copy N)) :
    Feasible stream k O ↔
      (∀ e ∈ O, ∃ t : Fin (visitCount stream),
        e.placement = offlineVisitTag t.val ∧
          e.arrival.val ≤ (visitPos stream t).val) ∧
      (∀ t : Fin (visitCount stream), (chosenAtVisit stream O t).card ≤ k) :=
  Iff.rfl

/-- The finite family of feasible offline values whose supremum is `OPT`. -/
noncomputable def offlineFeasibleValues {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (k : ℕ) : Set ℝ :=
  { y : ℝ | ∃ O : Finset (Copy N),
    Feasible stream k O ∧ y = streamCoverage stream O }

/-- Unfolding of `offlineOPT` as the supremum over `offlineFeasibleValues`. -/
@[simp] theorem offlineOPT_eq {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (k : ℕ) :
    offlineOPT stream k = sSup (offlineFeasibleValues stream k) := rfl

/-- The multiplicative competitive inequality unfolded to the coverage
comparison. -/
@[simp] theorem competitiveInequality_iff {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (k δ : ℕ) (returned : Finset (Copy N)) :
    competitiveInequality stream k δ returned ↔
      streamCoverage stream returned ≥
        offlineOPT stream k / (8 * (δ : ℝ)) :=
  Iff.rfl

/-- The output union of an empty list is empty. -/
@[simp] theorem unionOutputs_nil {N : ℕ} :
    unionOutputs ([] : List (Finset (Copy N))) = ∅ := rfl

/-- The output union of a cons is the union of the head with the tail's union. -/
@[simp] theorem unionOutputs_cons {N : ℕ} (s : Finset (Copy N))
    (l : List (Finset (Copy N))) :
    unionOutputs (s :: l) = s ∪ unionOutputs l := rfl

/-! ## Handles on `Model/Program.lean` subterms -/

/-- The candidate set stored at index `j`, viewed as a `Finset`; this is the
subterm `(s.candidates.getD j []).toFinset` of `argmaxIndex`. -/
noncomputable def candidateSet {N : ℕ} (s : StormState N) (j : ℕ) :
    Finset (Copy N) :=
  (s.candidates.getD j []).toFinset

@[simp] theorem candidateSet_eq {N : ℕ} (s : StormState N) (j : ℕ) :
    candidateSet s j = (s.candidates.getD j []).toFinset := rfl

/-- The union of a STORM copy's previous internal outputs, the `prevUnion`
subterm of `argmaxIndex`. -/
noncomputable def stormPrevUnion {N : ℕ} (s : StormState N) :
    Finset (Copy N) :=
  unionOutputs s.outputs

@[simp] theorem stormPrevUnion_eq {N : ℕ} (s : StormState N) :
    stormPrevUnion s = unionOutputs s.outputs := rfl

/-- The tagged candidate-partition copy constructed at arrival `i` for guess
`guess` and candidate index `j`; this is the subterm appearing in both branches
of `stormArrival`. -/
noncomputable def partitionCopy {N : ℕ} (i : Fin N) (guess j : ℕ) : Copy N :=
  { arrival := i, placement := Placement.partition guess j }

@[simp] theorem partitionCopy_arrival {N : ℕ} (i : Fin N) (guess j : ℕ) :
    (partitionCopy i guess j).arrival = i := rfl

@[simp] theorem partitionCopy_placement {N : ℕ} (i : Fin N) (guess j : ℕ) :
    (partitionCopy i guess j).placement = Placement.partition guess j := rfl

/-- Re-tagging one copy of a selected candidate set with the visit tag; this
is the map function inside `tagOutputList`. -/
noncomputable def tagVisitCopy {N : ℕ} (visitIdx guess candidate : ℕ) (e : Copy N) : Copy N :=
  { e with placement := Placement.visit visitIdx guess candidate }

/-- Unfolding of `tagOutputList` through the named visit re-tagging. -/
@[simp] theorem tagOutputList_eq {N : ℕ} (visitIdx guess candidate : ℕ)
    (S : List (Copy N)) :
    tagOutputList visitIdx guess candidate S =
      (S.map (tagVisitCopy visitIdx guess candidate)).toFinset := rfl

/-- The per-copy inner-scan subterm of `visitResponseWork`. -/
noncomputable def responsePerCopy {N : ℕ} (state : ParallelState N) : ℕ :=
  (state.copies.map (fun s =>
    if s.active.card = 0 then 0 else 2 * s.active.card + 1)).sum

/-- The producing-copy count subterm of `visitResponseWork`. -/
noncomputable def responseProducing {N : ℕ} (state : ParallelState N) : ℕ :=
  (state.copies.filter (fun s => s.active.card != 0)).length

/-- Unfolding of `visitResponseWork` through its named subterms. -/
@[simp] theorem visitResponseWork_eq {N : ℕ} (state : ParallelState N) :
    visitResponseWork state =
      responsePerCopy state +
        (if responseProducing state = 0 then 0 else 2 * responseProducing state) :=
  rfl

end Formalization24WangNeurips25Stre.Interface
