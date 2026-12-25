import Formalization37PertsevaCav25Smt.Model.Prior
import Formalization37PertsevaCav25Smt.Model.Prelude
import Formalization37PertsevaCav25Smt.Meta.ModelClosure
import Formalization37PertsevaCav25Smt.Analysis.SoundnessProof

/-!
# Soundness of the refutation calculus

For every variable type `X`, every valid configuration `C` (with all active
moduli at least `2` and no constraints on inactive moduli), and every closed
derivation tree rooted at `C` under the active calculus rules, `C` is
unsatisfiable in `T_Int`: there is no integer valuation satisfying its bounds,
its integer constraints, and its active modular constraints.

This is the single headline claim of the formalization; there are no cost,
probability, termination, or completeness claims here.
-/

namespace Formalization37PertsevaCav25Smt

/-- Soundness: if `T` is a closed derivation tree rooted at the configuration
`C`, then no integer valuation satisfies `C`. -/
theorem formalization37pertsevacav25smt_soundness (hprior : Prior)
    {X : Type} (C : Config X) (hC : ValidConfig C)
    (hT : ClosedTree (Node.config C)) : ¬ Satisfiable C := by
    exact Formalization37PertsevaCav25Smt.Analysis.soundness_proof hprior (X := X) C hC hT

#modelClosureOfType formalization37pertsevacav25smt_soundness
#print axioms formalization37pertsevacav25smt_soundness

end Formalization37PertsevaCav25Smt

#surplusIn Formalization37PertsevaCav25Smt.Model from Formalization37PertsevaCav25Smt.formalization37pertsevacav25smt_soundness
