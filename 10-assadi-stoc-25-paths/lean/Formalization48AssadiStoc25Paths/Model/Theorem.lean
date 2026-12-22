import Formalization48AssadiStoc25Paths.Model.Prelude
import Formalization48AssadiStoc25Paths.Model.Prior
import Formalization48AssadiStoc25Paths.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Formalization48AssadiStoc25Paths.Analysis.CoverMonotone
import Formalization48AssadiStoc25Paths.Analysis.FamilyExclusion
import Formalization48AssadiStoc25Paths.Analysis.TheoremProof

/-!
# The lower bound with a global additional-edge budget

The two claims of thm:lb_m (main.tex:244–246) must use the same graphs.
The family therefore witnesses an exclusion at one positive exponent.
The cover bound applies that exclusion to each eligible collection for
`0 < ε ≤ ε₀`. Here `n` is the final order `N` of m_edges.tex:1116.

The construction still needs a bound for general shortcuts. In particular,
the reachability premise in m_edges.tex:995 about the original arcs of a
completed DAG is absent from the cover definition in main.tex:169–184.
-/

namespace Formalization48AssadiStoc25Paths

/-- Arbitrarily large polynomially weighted graphs on which every exact
cover with too few members exceeds the budget at a fixed positive exponent. -/
theorem thm_lb_m_family (hprior : Prior) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∃ a : ℝ, 0 < a ∧
    ∃ B : ℕ, ∀ L : ℕ, ∃ n : ℕ, max 2 L ≤ n ∧
    ∃ G : WeightedDigraph (Fin n) ℕ,
      (∀ u v, G.support.Adj u v → 1 ≤ G.w u v ∧ G.w u v ≤ n ^ B) ∧
      ∀ (g : ℕ) (D : Fin g → WeightedDigraph (Fin n) ℝ),
        IsExactDAGCover G D →
        (g : ℝ) < a * (n : ℝ) ^ (1 / 6 : ℝ) →
        ((edges G).card : ℝ) ^ (1 + ε₀) < ((extra G D).card : ℝ) := by
    exact Formalization48AssadiStoc25Paths.Analysis.proveFamilyExclusion hprior

/-- Every eligible cover on a family witness obeys the size bound throughout
the exponent interval. Budget monotonicity also needs the zero-edge case. -/
theorem thm_lb_m_cover (hprior : Prior) {ε₀ ε a : ℝ} {n : ℕ}
    {G : WeightedDigraph (Fin n) ℕ} (hε : 0 < ε) (hle : ε ≤ ε₀)
    (hexclude : ∀ (g : ℕ) (D : Fin g → WeightedDigraph (Fin n) ℝ),
      IsExactDAGCover G D →
      (g : ℝ) < a * (n : ℝ) ^ (1 / 6 : ℝ) →
      ((edges G).card : ℝ) ^ (1 + ε₀) < ((extra G D).card : ℝ)) :
    ∀ (g : ℕ) (D : Fin g → WeightedDigraph (Fin n) ℝ),
      IsExactDAGCover G D →
      ((extra G D).card : ℝ) ≤ ((edges G).card : ℝ) ^ (1 + ε) →
      a * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (g : ℝ) := by
    exact Formalization48AssadiStoc25Paths.Analysis.proveCoverMonotone hprior (ε₀ := ε₀) (ε := ε) (a := a) (n := n) (G := G) hε hle hexclude

/-- Theorem thm:lb_m. For each sufficiently small fixed positive exponent,
one lower-bound constant and one polynomial degree work at unbounded orders.
Each witness works simultaneously for all exact covers. A cover may mix
short and long additions under one budget on distinct ordered pairs. -/
theorem thm_lb_m (hprior : Prior) :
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
  exact Analysis.proveThmLbM hprior

#modelClosureOfType thm_lb_m
#print axioms thm_lb_m

end Formalization48AssadiStoc25Paths

#surplusIn Formalization48AssadiStoc25Paths.Model from Formalization48AssadiStoc25Paths.thm_lb_m
