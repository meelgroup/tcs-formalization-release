import Formalization48AssadiStoc25Paths.Analysis.CoverMonotone
import Formalization48AssadiStoc25Paths.Analysis.FamilyExclusion

namespace Formalization48AssadiStoc25Paths.Analysis

/-- Use the same family for every positive exponent up to the exclusion threshold.
TEXLINE: main.tex:244-246 -/
theorem proveThmLbM (hprior : Prior) :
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
        a * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (g : ℝ) := by
  obtain ⟨ε₀, h₀, a, ha, B, family⟩ := proveFamilyExclusion hprior
  refine ⟨ε₀, h₀, fun ε hε hle => ⟨a, ha, B, fun L => ?_⟩⟩
  obtain ⟨n, hn, G, hw, hexclude⟩ := family L
  exact ⟨n, hn, G, hw, proveCoverMonotone hprior hε hle hexclude⟩

end Formalization48AssadiStoc25Paths.Analysis
