import Formalization1DalirrooyfardSosa2.Analysis.PotentialBoundary
import Formalization1DalirrooyfardSosa2.Analysis.TerminalQueryCount
import Formalization1DalirrooyfardSosa2.Model.Run

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

-- INTERNAL: identification of `prefFiber` with a function-equality filter.
-- TEXLINE: main.tex:136-153
lemma prefFiber_eq_filter_prefOf (t : ℕ) (ht : t ≤ Fintype.card V)
    (σ : Fin t → V) :
    prefFiber t ht σ =
      Finset.univ.filter (fun π : V ≃ Fin (Fintype.card V) =>
        prefOf π t ht = σ) := by
  ext π
  rw [mem_prefFiber]
  constructor
  · intro h
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, funext ?_⟩
    intro i
    exact h i
  · intro h
    rw [Finset.mem_filter] at h
    intro i
    exact congrArg (fun f : Fin t → V => f i) h.2

-- INTERNAL: one-step bound on each prefix fiber.
-- TEXLINE: main.tex:290-324, main.tex:328-501
lemma fiber_sum_step_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) {t : ℕ} (htn : t < Fintype.card V) (σ : Fin t → V) :
    ∑ π ∈ prefFiber t (le_of_lt htn) σ, potentialAt G π (t + 1) a b ≤
      ∑ π ∈ prefFiber t (le_of_lt htn) σ, potentialAt G π t a b := by
  classical
  let ht : t ≤ Fintype.card V := le_of_lt htn
  let F := prefFiber t ht σ
  have hstep := fiber_potential_step G htn σ a b
  by_cases hF : F.Nonempty
  · let π0 := Classical.choose hF
    have hπ0 : π0 ∈ F := Classical.choose_spec hF
    have hPhi : prefixPotential G a b t ht σ = potentialAt G π0 t a b :=
      prefixPotential_eq_of_mem G hπ0 a b
    have hsum : ∑ π ∈ F, potentialAt G π t a b =
        (F.card : ℝ) * potentialAt G π0 t a b := by
      have hconst : ∀ π ∈ F, potentialAt G π t a b = potentialAt G π0 t a b := by
        intro π hπ
        exact potentialAt_congr_prefix G ht (prefAgree_of_mem_prefFiber hπ hπ0) a b
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    change ∑ π ∈ F, potentialAt G π (t + 1) a b ≤
      ∑ π ∈ F, potentialAt G π t a b
    rw [hsum]
    rw [← hPhi]
    exact hstep
  · have hempty : F = ∅ := by
      by_contra hne
      exact hF (Finset.nonempty_iff_ne_empty.mpr hne)
    change ∑ π ∈ F, potentialAt G π (t + 1) a b ≤
      ∑ π ∈ F, potentialAt G π t a b
    rw [hempty]
    simp

-- INTERNAL: summing the fiber bound over all prefixes.
-- TEXLINE: main.tex:290-324, main.tex:328-501
lemma sum_potentialAt_succ_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) {t : ℕ} (htn : t < Fintype.card V) :
    ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π (t + 1) a b ≤
      ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π t a b := by
  classical
  let ht : t ≤ Fintype.card V := le_of_lt htn
  have hstep_all : ∀ σ : Fin t → V,
      ∑ π ∈ prefFiber t ht σ, potentialAt G π (t + 1) a b ≤
        ∑ π ∈ prefFiber t ht σ, potentialAt G π t a b :=
    fun σ => fiber_sum_step_le G a b htn σ
  have hsum_le := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Fin t → V))) =>
    hstep_all σ)
  have hpart : ∀ (f : (V ≃ Fin (Fintype.card V)) → ℝ),
      ∑ σ : Fin t → V, ∑ π ∈ prefFiber t ht σ, f π =
        ∑ π : V ≃ Fin (Fintype.card V), f π := by
    intro f
    have h := Finset.sum_fiberwise
      (s := (Finset.univ : Finset (V ≃ Fin (Fintype.card V))))
      (g := fun π => prefOf π t ht) (f := f)
    rw [← h]
    apply Finset.sum_congr rfl
    intro σ _
    rw [prefFiber_eq_filter_prefOf t ht σ]
  have hL := hpart (fun π => potentialAt G π (t + 1) a b)
  have hR := hpart (fun π => potentialAt G π t a b)
  rw [← hL, ← hR]
  exact hsum_le

-- INTERNAL: telescope the one-step potential bound down to time 0.
-- TEXLINE: main.tex:290-324
lemma sum_potentialAt_le_initial (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (t : ℕ) (ht : t ≤ Fintype.card V) :
    ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π t a b ≤
      ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π 0 a b := by
  induction t with
  | zero => exact le_refl _
  | succ t ih =>
      have htn : t < Fintype.card V := Nat.lt_of_succ_le ht
      exact le_trans (sum_potentialAt_succ_le G a b htn) (ih (le_of_lt htn))

-- INTERNAL: sum of the initial potential over all permutations.
-- TEXLINE: main.tex:298-311
lemma sum_potentialAt_zero_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : G.Adj a b) :
    ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π 0 a b =
      (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) * (1 / 2) := by
  calc ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π 0 a b
      = ∑ _π : V ≃ Fin (Fintype.card V), (1 / 2 : ℝ) := by
          apply Finset.sum_congr rfl
          intro π _
          exact potentialAt_zero_eq_half G π a b hab
    _ = (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

-- INTERNAL: terminal potential is the direct-call count, summed over permutations.
-- TEXLINE: main.tex:318-324
lemma sum_potentialAt_card_eq_sum_directCallCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π (Fintype.card V) a b =
      ∑ π : V ≃ Fin (Fintype.card V),
        (Program.directCallCount G π a b : ℝ) := by
  apply Finset.sum_congr rfl
  intro π _
  rw [potentialAt_card_eq_queryPathCountAt G π a b]
  have hq := terminal_queryPathCountAt_eq G π a b
  have hd := directCallCount_eq_terminalQueryPathCount G π a b
  rw [hq, hd]

-- INTERNAL: evaluation of the uniform permutation PMF on a permutation.
-- TEXLINE: main.tex:80-85
lemma uniformPermutationPMF_apply_toReal (V : Type*) [Fintype V] [DecidableEq V]
    (π : V ≃ Fin (Fintype.card V)) :
    (uniformPermutationPMF V π).toReal =
      ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℕ) : ℝ)⁻¹ := by
  classical
  unfold uniformPermutationPMF
  rw [PMF.ofFintype_apply]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

-- INTERNAL: positivity of the number of permutations.
lemma permCard_pos (V : Type*) [Fintype V] [DecidableEq V] :
    0 < Fintype.card (V ≃ Fin (Fintype.card V)) := by
  have hne : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
  exact Fintype.card_pos_iff.mpr hne

-- INTERNAL: rewrite the expectation as the average over all permutations.
-- TEXLINE: main.tex:80-85
lemma expectedDirectCallCount_eq_inv_card_mul_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    expectedDirectCallCount G a b =
      ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℕ) : ℝ)⁻¹ *
        ∑ π : V ≃ Fin (Fintype.card V),
          (Program.directCallCount G π a b : ℝ) := by
  unfold expectedDirectCallCount
  calc ∑ π : V ≃ Fin (Fintype.card V),
        (uniformPermutationPMF V π).toReal * (Program.directCallCount G π a b : ℝ)
      = ∑ π : V ≃ Fin (Fintype.card V),
          ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℕ) : ℝ)⁻¹ *
            (Program.directCallCount G π a b : ℝ) := by
          apply Finset.sum_congr rfl
          intro π _
          rw [uniformPermutationPMF_apply_toReal V π]
    _ = ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℕ) : ℝ)⁻¹ *
          ∑ π : V ≃ Fin (Fintype.card V),
            (Program.directCallCount G π a b : ℝ) := by
          rw [Finset.mul_sum]

-- INTERNAL: the main expectation bound assembled from the potential telescope.
-- PAPER: main.tex:80-85
lemma expectedDirectCallCount_le_half (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : G.Adj a b) :
    expectedDirectCallCount G a b ≤ (1 / 2 : ℝ) := by
  classical
  let C : ℕ := Fintype.card (V ≃ Fin (Fintype.card V))
  have hCnat : 0 < C := permCard_pos V
  have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCnat
  rw [expectedDirectCallCount_eq_inv_card_mul_sum G a b]
  have hsum_eq :
      (∑ π : V ≃ Fin (Fintype.card V),
        (Program.directCallCount G π a b : ℝ)) =
      ∑ π : V ≃ Fin (Fintype.card V),
        potentialAt G π (Fintype.card V) a b :=
    (sum_potentialAt_card_eq_sum_directCallCount G a b).symm
  rw [hsum_eq]
  have hle := sum_potentialAt_le_initial G a b (Fintype.card V) (le_refl _)
  calc ((C : ℝ)⁻¹) *
        ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π (Fintype.card V) a b
      ≤ ((C : ℝ)⁻¹) *
          ∑ π : V ≃ Fin (Fintype.card V), potentialAt G π 0 a b := by
        apply mul_le_mul_of_nonneg_left hle
        exact inv_nonneg.mpr (le_of_lt hC)
    _ = ((C : ℝ)⁻¹) * ((C : ℝ) * (1 / 2)) := by
        rw [sum_potentialAt_zero_eq G a b hab]
    _ = (1 / 2 : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC), one_mul]

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
