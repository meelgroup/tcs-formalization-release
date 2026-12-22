import Formalization4CariEsa26Nfa.Interface.Pseudocode
import Formalization4CariEsa26Nfa.Interface.ProgramModel
import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Model.Program
import Formalization4CariEsa26Nfa.Analysis.CfPartition
import Formalization4CariEsa26Nfa.Analysis.FrameworkAccepts
import Formalization4CariEsa26Nfa.Analysis.RestrictReachable
import Formalization4CariEsa26Nfa.Analysis.CfUnambiguous
import Formalization4CariEsa26Nfa.Analysis.CfIsomorphism
import Formalization4CariEsa26Nfa.Analysis.CfProgramCorrect
import Formalization4CariEsa26Nfa.Analysis.CfProgramTime

/-!
# The proof-side root

This module is created when `Interface/` is finished.  A successful
correctness reduction writes the pseudocode-side capstone here; until then the
decomposition may build its direct proof underneath `Analysis/`.

It also holds the assembly of the capstone `ufa_disambiguation_cf` of
`Model/Theorem.lean` (`theo:UFA-disambiguation`) from the part lemmas
`cfFramework_isUnambiguous_proof`, `cfFramework_iso_of_isUnambiguous_proof`,
`cfProgram_correct_proof` and `cfProgram_time_proof`, so that the audit surface closes
the capstone with a single `exact`.
-/

namespace Formalization4CariEsa26Nfa

namespace Analysis

/-- Assembly of `theo:UFA-disambiguation` (disambiguationConditions-new.tex:44-47): the
conjunction of part (1), part (2) and part (3), the latter with correctness and time of the
same run under one constant `C`. Same statement as `ufa_disambiguation_cf` in
`Model/Theorem.lean`. -/
theorem ufa_disambiguation_cf_proof.{u, v} (hprior : Prior) :
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ),
      IsUnambiguous (framework M (cfOracle M)) ∧
        IsUnambiguous (restrictReachable (framework M (cfOracle M)))) ∧
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ), IsUnambiguous M →
      (∀ q, q ∈ reachableStates M) →
        Nonempty (NFAIso M (restrictReachable (framework M (cfOracle M))))) ∧
    (∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A),
      (∀ p q : σ, (p, q) ∈ (Program.cfProgram A L).val.toFinset ↔ commonFuture A.toNFA p q) ∧
        Arlib.Computation.Charged.steps Model.Operations.unitRate (Program.cfProgram A L) ≤
          C * A.size ^ 2 + C) := by
  obtain ⟨C, hC⟩ := cfProgram_time_proof hprior
  exact ⟨fun M => cfFramework_isUnambiguous_proof hprior M,
    fun M hU hreach => cfFramework_iso_of_isUnambiguous_proof hprior M hU hreach,
    ⟨C, fun α σ _ _ _ A L =>
      ⟨fun p q => cfProgram_correct_proof hprior A L p q, hC α σ A L⟩⟩⟩

/-- Both common-future constructions preserve the language of the input. -/
theorem cfOracle_language.{u, v} (hprior : Prior) {α : Type u} {σ : Type v} (M : NFA α σ) :
    (∀ S, IsPartitionOf S (cfOracle M S)) ∧
      (framework M (cfOracle M)).accepts = M.accepts ∧
      (restrictReachable (framework M (cfOracle M))).accepts = M.accepts := by
  have parts := cfOracle_partition M
  exact ⟨parts, framework_accepts_eq_proof hprior M (cfOracle M) parts,
    framework_restrictReachable_accepts_eq_proof hprior M (cfOracle M) parts⟩

end Analysis

end Formalization4CariEsa26Nfa
