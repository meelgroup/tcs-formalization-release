import Formalization48AssadiStoc25Paths.Model.Theorem
open Formalization48AssadiStoc25Paths

theorem audited_dag_cover_lower_bound :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ a : ℝ, 0 < a ∧
    ∃ B : ℕ, ∀ L : ℕ, ∃ n : ℕ, max 2 L ≤ n ∧
    ∃ G : WeightedDigraph (Fin n) ℕ,
      (∀ u v, G.support.Adj u v → 1 ≤ G.w u v ∧ G.w u v ≤ n ^ B) ∧
      let m := (edges G).card
      ∀ (g : ℕ) (D : Fin g → WeightedDigraph (Fin n) ℝ),
        IsExactDAGCover G D →
        ((extra G D).card : ℝ) ≤ (m : ℝ) ^ (1 + ε) →
        a * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (g : ℝ) :=
  thm_lb_m ⟨⟩
#print axioms audited_dag_cover_lower_bound
#print axioms Formalization48AssadiStoc25Paths.thm_lb_m
