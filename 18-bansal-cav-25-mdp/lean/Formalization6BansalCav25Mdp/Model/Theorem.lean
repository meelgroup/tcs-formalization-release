import Formalization6BansalCav25Mdp.Analysis.InterleaveCorrectnessProof

open Formalization6BansalCav25Mdp
theorem audited_interleave_counterexample :
    ¬ ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S] [DecidableEq A]
      (M : MDP S A) (B : Finset (S × A)) (_hB : SubMDP M B) (_hMEC : MECClosed M B)
      (G : Graph S A) (_hG : G = graph M B) (start : Option S)
      (_hStart : LegalStart G start) (pick : Pick S A),
      ∃ O : Finset (Graph S A), Program.run G start pick = .ok O ∧
        ∀ H, H ∈ O ↔ H ∈ Target M (states B) := by
  intro h
  exact Formalization6BansalCav25Mdp.Analysis.interleaveCorrectnessProof_false (fun _ => @h)
#print axioms audited_interleave_counterexample
#print axioms Formalization6BansalCav25Mdp.Analysis.CycleSink.run_invalidStart

/-- The claimed correctness proposition at the small types of the witness.
Any universe-polymorphic proof would in particular prove this instance. -/
def interleavePublicType : Prop :=
  ∀ (_prior : Prior) {S A : Type} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] [DecidableEq A] (M : MDP S A) (B : Finset (S × A))
    (_hB : SubMDP M B) (_hMEC : MECClosed M B) (G : Graph S A)
    (_hG : G = graph M B) (start : Option S) (_hStart : LegalStart G start)
    (pick : Pick S A),
      ∃ O : Finset (Graph S A), Program.run G start pick = .ok O ∧
        ∀ H, H ∈ O ↔ H ∈ Target M (states B)

theorem audited_negation_of_public_type : ¬ interleavePublicType :=
  Formalization6BansalCav25Mdp.Analysis.interleaveCorrectnessProof_false
#print axioms audited_negation_of_public_type

#modelClosureOfType audited_negation_of_public_type
