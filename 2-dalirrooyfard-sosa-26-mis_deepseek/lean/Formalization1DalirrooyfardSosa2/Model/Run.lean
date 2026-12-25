import Formalization1DalirrooyfardSosa2.Model.Program
import Formalization1DalirrooyfardSosa2.Meta.ModelClosure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

open scoped BigOperators ENNReal

/-!
# The random permutation law and the expected direct-call count

The paper samples one permutation `π : V ≃ Fin (Fintype.card V)` uniformly from
all bijections and uses that single sample for every top-level invocation
`RGMIS(u, π)` and every recursive call (main.tex:81-82). This module defines
that finite uniform law and the expectation of `directCallCount` over it.

The law is a `PMF` on the finite type of permutations with constant mass
`1 / n!`; the normalization proof is part of the definition. The expected
direct-call count is the finite sum over all permutations weighted by this PMF.
No additional randomness (such as a random root) and no failure parameter are
introduced.
-/

namespace Formalization1DalirrooyfardSosa2

/-- Uniform probability mass function on the finite type of bijections
`V ≃ Fin (Fintype.card V)`. -/
noncomputable def uniformPermutationPMF (V : Type*) [Fintype V] [DecidableEq V] :
    PMF (V ≃ Fin (Fintype.card V)) :=
  PMF.ofFintype
    (fun _ => ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ≥0∞))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : 0 < Fintype.card (V ≃ Fin (Fintype.card V)) :=
        Fintype.card_pos_iff.mpr ⟨Fintype.equivFin V⟩
      have hne_nat : Fintype.card (V ≃ Fin (Fintype.card V)) ≠ 0 :=
        Nat.ne_of_gt hpos
      have hne : ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast hne_nat
      exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _))

/-- Expectation over the single uniform permutation `π` of the direct-call
multiplicity `Program.directCallCount G π a b`, summed over all top-level
invocations rooted at `u ∈ V`. -/
noncomputable def expectedDirectCallCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℝ :=
  ∑ π : V ≃ Fin (Fintype.card V),
    (uniformPermutationPMF V π).toReal * (Program.directCallCount G π a b : ℝ)

end Formalization1DalirrooyfardSosa2

#modelClosure Formalization1DalirrooyfardSosa2.uniformPermutationPMF
#modelClosure Formalization1DalirrooyfardSosa2.expectedDirectCallCount
