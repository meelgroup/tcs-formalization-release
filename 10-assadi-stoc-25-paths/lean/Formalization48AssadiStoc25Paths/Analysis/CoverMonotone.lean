import Formalization48AssadiStoc25Paths.Model.Prelude
import Formalization48AssadiStoc25Paths.Model.Prior
import Formalization48AssadiStoc25Paths.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- Proof-side owner for `Formalization48AssadiStoc25Paths.thm_lb_m_cover`; its statement is fixed by the proof charter.

INTERNAL: Transfer the exclusion at one budget exponent to every smaller positive exponent.
TEXLINE: main.tex:244-246
-/
theorem Formalization48AssadiStoc25Paths.Analysis.proveCoverMonotone (hprior : Formalization48AssadiStoc25Paths.Prior) {ε₀ ε a : ℝ} {n : ℕ}
    {G : Formalization48AssadiStoc25Paths.WeightedDigraph (Fin n) ℕ} (hε : 0 < ε) (hle : ε ≤ ε₀)
    (hexclude : ∀ (g : ℕ) (D : Fin g → Formalization48AssadiStoc25Paths.WeightedDigraph (Fin n) ℝ),
      Formalization48AssadiStoc25Paths.IsExactDAGCover G D →
      (g : ℝ) < a * (n : ℝ) ^ (1 / 6 : ℝ) →
      ((Formalization48AssadiStoc25Paths.edges G).card : ℝ) ^ (1 + ε₀) < ((Formalization48AssadiStoc25Paths.extra G D).card : ℝ)) :
    ∀ (g : ℕ) (D : Fin g → Formalization48AssadiStoc25Paths.WeightedDigraph (Fin n) ℝ),
      Formalization48AssadiStoc25Paths.IsExactDAGCover G D →
      ((Formalization48AssadiStoc25Paths.extra G D).card : ℝ) ≤ ((Formalization48AssadiStoc25Paths.edges G).card : ℝ) ^ (1 + ε) →
      a * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (g : ℝ) := by
  clear hprior
  intro g D hcover hbudget
  apply le_of_not_gt
  intro hsmall
  have hstrict := hexclude g D hcover hsmall
  refine not_lt_of_ge (hbudget.trans ?_) hstrict
  by_cases hm : (Formalization48AssadiStoc25Paths.edges G).card = 0
  · have h₁ : 0 < 1 + ε := add_pos zero_lt_one hε
    have h₂ : 0 < 1 + ε₀ := h₁.trans_le (add_le_add le_rfl hle)
    rw [hm, Nat.cast_zero, Real.zero_rpow h₁.ne', Real.zero_rpow h₂.ne']
  · apply Real.rpow_le_rpow_of_exponent_le _ (add_le_add le_rfl hle)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
