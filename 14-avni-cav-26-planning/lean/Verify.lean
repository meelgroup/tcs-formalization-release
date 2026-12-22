import Formalization51AvniCav26Planning.Model.Theorem
open Formalization51AvniCav26Planning
theorem audited_no_universal_scheduler :
    ∃ G : InitializedDigraph, ∀ σ : Scheduler, ∃ B₁ B₂ : Set G.V,
      (Φ G B₁ ∩ Φ G B₂).Nonempty ∧
      ∃ π₁ : DetPolicy G 0, ∃ π₂ : DetPolicy G 1,
        solo π₁ ∈ Φ G B₁ ∧ solo π₂ ∈ Φ G B₂ ∧
        ¬ AS σ π₁ π₂ (Φ G B₁ ∩ Φ G B₂) :=
  no_universal_buchi_scheduler ⟨⟩
#print axioms audited_no_universal_scheduler
#print axioms Formalization51AvniCav26Planning.Analysis.FiniteStarts.connectedWitness

#print axioms Formalization51AvniCav26Planning.no_universal_buchi_scheduler
