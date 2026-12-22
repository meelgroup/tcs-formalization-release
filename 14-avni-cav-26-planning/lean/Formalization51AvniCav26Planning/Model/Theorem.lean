import Formalization51AvniCav26Planning.Model.Prelude
import Formalization51AvniCav26Planning.Model.Prior
import Formalization51AvniCav26Planning.Meta.ModelClosure
import Formalization51AvniCav26Planning.Analysis.NoUniversalBuchiProof

/-!
# No stochastic scheduler for uncoordinated Büchi policies

The joint path, the two solo executions and the composed law share the same graph
and accepting sets. Keeping these clauses under one set of binders ensures that
the policies succeeding alone are exactly the ones used in the probability claim.

The stronger connected witness remains to be verified using both arms in the figures
(main.tex, lines 172–195 and appendix1.tex, lines 112–147). Even identifying v with v₀,
the edge list at appendix1.tex, line 74 leaves a₂ stuck and b₂ unreachable.

The probability proof must handle positive lock mass as well as two null locks.
In the latter case the fixed-time estimate in appendix1.tex, lines 161–178 does
not control a random attempt start. The schedule with alternating runs of lengths
1, 1, 2, 2, 3, 3, … has no lock but gives arbitrarily long certain blocks at suitable
times under its Dirac law. Bounding all possible starts of each attempt using the
earlier delays, then choosing a common delay on that finite range, remains proof work.
-/

namespace Formalization51AvniCav26Planning

/-- Schedulers_non_existence.tex, lines 7–10, `thm:no univ buchi scheduler`.
One graph works for every scheduler. The common path may visit the two accepting
sets at different times. Only the scheduled composition is tested in probability. -/
theorem no_universal_buchi_scheduler (hprior : Prior) :
    ∃ G : InitializedDigraph, ∀ σ : Scheduler, ∃ B₁ B₂ : Set G.V,
      (Φ G B₁ ∩ Φ G B₂).Nonempty ∧
      ∃ π₁ : DetPolicy G 0, ∃ π₂ : DetPolicy G 1,
        solo π₁ ∈ Φ G B₁ ∧
        solo π₂ ∈ Φ G B₂ ∧
        ¬ AS σ π₁ π₂ (Φ G B₁ ∩ Φ G B₂) := by
    exact Formalization51AvniCav26Planning.Analysis.noUniversalBuchiViaFiniteStarts hprior

#modelClosureOfType no_universal_buchi_scheduler
#print axioms no_universal_buchi_scheduler

end Formalization51AvniCav26Planning

#surplusIn Formalization51AvniCav26Planning.Model from Formalization51AvniCav26Planning.no_universal_buchi_scheduler
