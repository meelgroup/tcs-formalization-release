import Formalization4CariEsa26Nfa.Model.Theorem

open Formalization4CariEsa26Nfa

/-- Recover the precise original three-part statement without a prior assumption. -/
theorem recover_original.{u, v} :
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
  have h := ufa_disambiguation_cf_full.{u, v} ⟨⟩
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Recover the existing oracle statement for every input and listing. -/
theorem recover_efficiency :
    ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A) (S : Finset σ) (LS : Program.StateListing S),
      {B : Set σ | ∃ R ∈ (Program.cfOracleProgram A L S LS).val.toList, B = ↑R.toFinset}
          = cfOracle A.toNFA ↑S ∧
        Arlib.Computation.Charged.steps Model.Operations.unitRate
          (Program.cfOracleProgram A L S LS) ≤ C * A.size ^ 2 + C := by
  exact (ufa_disambiguation_cf_full.{0, 0} ⟨⟩).2.2.2.1

/-- Language preservation has no oracle postulate. -/
theorem recover_language.{u, v} {α : Type u} {σ : Type v} (M : NFA α σ) :
    (framework M (cfOracle M)).accepts = M.accepts ∧
    (restrictReachable (framework M (cfOracle M))).accepts = M.accepts := by
  exact ((ufa_disambiguation_cf_full.{u, v} ⟨⟩).2.2.2.2 M).2

#print axioms recover_original
#print axioms recover_efficiency
#print axioms recover_language

#print axioms Formalization4CariEsa26Nfa.ufa_disambiguation_cf_full
