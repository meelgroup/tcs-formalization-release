import Formalization15YangSat25Counting.Model.Prior
import Formalization15YangSat25Counting.Model.Prelude
import Formalization15YangSat25Counting.Model.Program
import Formalization15YangSat25Counting.Meta.ModelClosure
import Formalization15YangSat25Counting.Analysis.CountPBMC_terminates_owner
import Formalization15YangSat25Counting.Analysis.CountPBMC_correct_owner

/-!
# Theorem: total deterministic correctness of the PBMC model counter

This module states the paper's result labelled `batch:pbmc` at
`batch-root.tex:352-354`:

> For any pseudo-Boolean formula `F`, the top-down PBMC model counter of
> Algorithm 1, including its recursive Count procedure and cache, returns exactly the
> number of Boolean assignments to the variables of `F` satisfying `F`.

## Correspondence ledger

* `batch-root.tex:105-116` (general PB syntax, variables of `F`, WLOG normalization,
  gap) -> `PBFormula`, `GeneralPBConstraint`, `PBRelation`, `PBFormula.varSet`,
  `PBConstraint`, `PBConstraint.gap`.
  The input domain in the statement is every finite general PB formula (finite
  constraint-id set, finite term lists, `>=`/`=`/`<=` and integer coefficients/degrees).
  Normalization is performed by the concrete `Program.preprocess`, not assumed as a
  restriction on the input.
* `batch-root.tex:132-146` (Algorithm 1, `CountPBMC`) -> `Program.countPBMC`,
  `Program.countPBMCOutcome`, `Program.preprocess`, `Program.outcomeResult`.
  A normal root completion returns the root cache entry; a top-level unresolvable
  conflict returns `0` through the `.exitZero` outcome of the same run.
* `batch-root.tex:152-182` (Algorithm 2, `Count`) -> `Program.count`, with explicit
  cache lookup/store, propagation, conflict analysis, Backjump/ExitReturnZero control
  outcomes, component splitting, branching and satisfying leaf.
* `batch-root.tex:184-189` (VCIS variable ordering and phase preference) ->
  `Program.pickNextLit`.
  Coverage note: the statement does not claim VCIS score computation, tie-breaking or
  zero-degree behavior. `pickNextLit` is a documented deterministic selector (least
  residual variable, positive phase); correctness of the counting result is
  independent of which unassigned residual variable is selected.
* `batch-root.tex:191-213` (cache key and gap saturation) -> `ComponentKey`,
  `Component.key`, `Cache`, `Program.cacheLookup`, `Program.cacheStore`,
  `Program.clearRelatedCache`.
  Coverage note: compressed cache-ID bit formats and the optional gap-saturation
  optimization are not formalized; they are implementation details and their
  soundness is not claimed. The cache key records residual variable IDs, unresolved
  constraint IDs and current gaps.
* `batch-root.tex:352-354` (headline) -> `formalization15yangsat25counting_terminates`,
  `formalization15yangsat25counting_correct`, and the capstone
  `formalization15yangsat25counting_main`.

## Statement decisions and proof obligations

* The counted assignment space is total Boolean assignments on `F.varSet`, the finite
  set of variables syntactically occurring in `F`; ambient unused variables are never
  quantified over.
* Empty constraint families and empty variable sets are admitted, with empty-formula
  model count `1` and variable-free counts determined by constraint truth.
* The statement adds `[LinearOrder VarID]` to the identifier typeclasses so that the
  executable deterministic selector `pickNextLit` and forced-literal choice can select
  a least variable from a finite set. This is a representation choice (paper variable
  identifiers are ordered integers), not a mathematical restriction on formulas; it
  is visible in the headline binders.
* The paper's external Preprocess techniques (YM24/PBCount), its unspecified exact
  propagation/conflict-analysis/Backjump/related-cache-clearing rules, its exact
  `SplitComponent` graph algorithm, and exact VCIS scoring are replaced by the
  concrete executable routines in `Model/Program.lean`; their soundness is an internal
  proof obligation for `Analysis/`, never a field of `Prior` and never a hypothesis of
  the headline.
* `Prior` is empty: no borrowed fact is currently assumed. The total-correctness proof
  (including Preprocess preservation, propagation/conflict soundness, split
  multiplicativity, cache soundness, termination without fuel exhaustion and pruning
  soundness) remains a proof-side obligation.
* No time, space, bit-complexity, probability or machine-instruction claim is made;
  this is a deterministic exact-count correctness theorem with `Nat` output.
-/

set_option autoImplicit false

namespace Formalization15YangSat25Counting

/-- First headline claim: for every finite pseudo-Boolean formula `F`, the
deterministic `CountPBMC` run terminates with a natural-number result. -/
theorem formalization15yangsat25counting_terminates (hprior : Prior)
    {VarID Cid : Type} [LinearOrder VarID] [DecidableEq VarID] [DecidableEq Cid]
    (F : PBFormula VarID Cid) :
    ∃ r : Nat, Program.countPBMC (VarID := VarID) (Cid := Cid) F = r := by
    exact Formalization15YangSat25Counting.Analysis.countPBMC_terminates_owner hprior (VarID := VarID) (Cid := Cid) F

/-- Second headline claim: the value returned by `CountPBMC` equals the exact number
of Boolean assignments to the variables of `F` satisfying `F`. -/
theorem formalization15yangsat25counting_correct (hprior : Prior)
    {VarID Cid : Type} [LinearOrder VarID] [DecidableEq VarID] [DecidableEq Cid]
    (F : PBFormula VarID Cid) :
    Program.countPBMC (VarID := VarID) (Cid := Cid) F = modelCount F := by
    exact Formalization15YangSat25Counting.Analysis.countPBMC_correct_owner hprior (VarID := VarID) (Cid := Cid) F

/-- The paper's result `batch:pbmc`: total deterministic correctness of the top-down
PBMC model counter, including its recursive `Count`, preprocessing, propagation,
conflict handling with Backjump/ExitReturnZero, component splitting, branching and
cache, on every finite pseudo-Boolean formula. -/
theorem formalization15yangsat25counting_main (hprior : Prior)
    {VarID Cid : Type} [LinearOrder VarID] [DecidableEq VarID] [DecidableEq Cid]
    (F : PBFormula VarID Cid) :
    (∃ r : Nat, Program.countPBMC (VarID := VarID) (Cid := Cid) F = r) ∧
      Program.countPBMC (VarID := VarID) (Cid := Cid) F = modelCount F :=
  ⟨formalization15yangsat25counting_terminates hprior F,
   formalization15yangsat25counting_correct hprior F⟩

end Formalization15YangSat25Counting

#modelClosureOfType Formalization15YangSat25Counting.formalization15yangsat25counting_main
#print axioms Formalization15YangSat25Counting.formalization15yangsat25counting_main

#surplusIn Formalization15YangSat25Counting.Model from Formalization15YangSat25Counting.formalization15yangsat25counting_main
