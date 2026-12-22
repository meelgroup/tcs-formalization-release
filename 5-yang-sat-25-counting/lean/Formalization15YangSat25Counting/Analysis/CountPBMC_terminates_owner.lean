import Formalization15YangSat25Counting.Model.Prior
import Formalization15YangSat25Counting.Model.Prelude
import Formalization15YangSat25Counting.Model.Program
import Formalization15YangSat25Counting.Meta.ModelClosure

/-- Proof-side owner for `Formalization15YangSat25Counting.formalization15yangsat25counting_terminates`; its statement is fixed by the proof charter.

PAPER: batch-root.tex:352-354
`countPBMC` is a total `Nat`-valued definition, so the existential output
statement holds by introducing that value directly. -/
theorem Formalization15YangSat25Counting.Analysis.countPBMC_terminates_owner (hprior : Formalization15YangSat25Counting.Prior) {VarID Cid : Type} [LinearOrder VarID] [DecidableEq VarID] [DecidableEq Cid] (F : Formalization15YangSat25Counting.PBFormula VarID Cid) : ∃ r : Nat, Formalization15YangSat25Counting.Program.countPBMC (VarID := VarID) (Cid := Cid) F = r := by
  exact ⟨Formalization15YangSat25Counting.Program.countPBMC (VarID := VarID) (Cid := Cid) F, rfl⟩
