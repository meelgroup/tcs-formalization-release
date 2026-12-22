import Formalization8ChechikIcalp26Stre.Model.Prior
import Formalization8ChechikIcalp26Stre.Model.Program
import Formalization8ChechikIcalp26Stre.Meta.ModelClosure
import Formalization8ChechikIcalp26Stre.Analysis.OneEdgeProof

open Formalization8ChechikIcalp26Stre
open Formalization8ChechikIcalp26Stre.Program

/-- The one-edge graph already violates the requested output budget.
No assumptions on passes, computation or workspace are needed. -/
theorem audited_one_edge (η : ℝ) (hη : 0 < η ∧ η < 1) :
    let G : SimpleGraph (Fin 2) := ⊤
    let σ : List (Sym2 (Fin 2)) := [s(0, 1)]
    Presents G σ ∧ G.maxDegree = 1 ∧ palette η G.maxDegree = 1 ∧
    ∀ out, ¬ Success G (palette η G.maxDegree) out :=
  Formalization8ChechikIcalp26Stre.Analysis.oneEdgeProof η hη

#print axioms audited_one_edge

open Formalization8ChechikIcalp26Stre.Model.Operations

theorem audited_no_all_degree_algorithm (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ¬ ∃ A : Procedure,
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (σ : List (Sym2 (Fin n))), Presents G σ →
          Success G (palette η G.maxDegree) (run A n σ).val) ∧
      (∃ (Cp : ℝ) (Δ₀ : ℕ), 0 < Cp ∧ 2 ≤ Δ₀ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (σ : List (Sym2 (Fin n))), Presents G σ → Δ₀ ≤ G.maxDegree →
            (passes (run A n σ) : ℝ) ≤ Cp * Real.sqrt (Real.logb 2 G.maxDegree) / η) ∧
      (∃ (Cs : ℝ) (b n₀ : ℕ), 0 < Cs ∧ 2 ≤ n₀ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (σ : List (Sym2 (Fin n))), Presents G σ → n₀ ≤ n →
            (peakBits n (run A n σ) : ℝ) ≤ Cs * n * Real.logb 2 n ^ b) := by
  rintro ⟨A, works, _⟩
  obtain ⟨presented, _, _, impossible⟩ := audited_one_edge η hη
  exact impossible _ (works 2 ⊤ [s(0, 1)] presented)
#print axioms audited_no_all_degree_algorithm

/-- All-degree coloring with the simultaneous pass and space bounds
from intro.tex, using the downward rounding convention of prelim.tex. -/
def coloringPublicType : Prop :=
  ∀ (_prior : Prior) (η : ℝ), 0 < η ∧ η < 1 →
    ∃ A : Procedure,
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (σ : List (Sym2 (Fin n))), Presents G σ →
          Success G (palette η G.maxDegree) (run A n σ).val) ∧
      (∃ (Cp : ℝ) (Δ₀ : ℕ), 0 < Cp ∧ 2 ≤ Δ₀ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (σ : List (Sym2 (Fin n))), Presents G σ → Δ₀ ≤ G.maxDegree →
            (passes (run A n σ) : ℝ) ≤ Cp * Real.sqrt (Real.logb 2 G.maxDegree) / η) ∧
      (∃ (Cs : ℝ) (b n₀ : ℕ), 0 < Cs ∧ 2 ≤ n₀ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (σ : List (Sym2 (Fin n))), Presents G σ → n₀ ≤ n →
            (peakBits n (run A n σ) : ℝ) ≤ Cs * n * Real.logb 2 n ^ b)

theorem audited_negation_of_vertex_coloring : ¬ coloringPublicType := by
  intro h
  exact audited_no_all_degree_algorithm (1/2) (by norm_num) (h ⟨⟩ (1/2) (by norm_num))
#print axioms audited_negation_of_vertex_coloring

#modelClosureOfType audited_negation_of_vertex_coloring
