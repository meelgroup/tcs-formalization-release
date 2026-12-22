import Formalization31DuretlutzCav26Ltl.Model.Theorem

set_option autoImplicit false

open Formalization31DuretlutzCav26Ltl
open Analysis.RepresentativePolicies
namespace Paper31Tests

universe u
variable {P : Type u} [Fintype P] [LinearOrder P] (ι : Formula P)

/-- Project just the two requested conclusions, with neither a selector
hypothesis nor a prior argument. -/
theorem paper (hi : IsO ι) :
    IsMTDWA (canonicalTranslation ι) ∧ formulaLang ι = autLang (canonicalTranslation ι) := by
  have full := formalization31duretlutzcav26ltl_full P ι hi
  exact ⟨full.1, full.2.1⟩

/-- Recover the exact unreduced translation in the earlier statement. -/
theorem original (hi : IsO ι) :
    IsMTDWA (Program.translation ι) ∧ formulaLang ι = autLang (Program.translation ι) := by
  obtain ⟨_, _, _, _, _, _, _, selected, all⟩ :=
    formalization31duretlutzcav26ltl_full P ι hi
  exact (all _ selected.toFaithful).1.mp selected

/-- When representatives are obligation formulas, testing their labels
only on returning keys is necessary and sufficient, including after reduction. -/
theorem characterize (hi : IsO ι) (choose : Formula P → Formula P)
    (faithful : Faithful ι choose)
    (grammar : ∀ r, RawLeaf ι choose r → IsO (choose r)) :
    let D := (Program.translateWith ι choose).reduce
    LabelTest ι choose ↔ IsMTDWA D ∧ formulaLang ι = autLang D := by
  obtain ⟨_, _, _, _, _, _, _, _, all⟩ :=
    formalization31duretlutzcav26ltl_full P ι hi
  exact Iff.trans ⟨fun labels => ⟨faithful, grammar, labels⟩, Policy.labels⟩ (all choose faithful).2

/-- Any two nodes, including roots, are shared if all letter evaluations agree. -/
theorem shared (hi : IsO ι) :
    let D := canonicalTranslation ι
    ∀ s ∈ D.nodes, ∀ t ∈ D.nodes, (∀ v, s.eval v = t.eval v) → s = t := by
  obtain ⟨_, _, _, _, _, _, share, _, _⟩ :=
    formalization31duretlutzcav26ltl_full P ι hi
  exact share

#print axioms paper
#print axioms original
#print axioms characterize
#print axioms shared
#print axioms formalization31duretlutzcav26ltl_full
#print axioms diagnose_reuse
#print axioms formalization31duretlutzcav26ltl_unrestricted_counterexample
end Paper31Tests
