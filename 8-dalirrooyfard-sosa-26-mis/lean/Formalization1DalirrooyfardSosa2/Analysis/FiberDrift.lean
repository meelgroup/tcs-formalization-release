import Formalization1DalirrooyfardSosa2.Analysis.PrefixSums

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma potentialAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (a b : V) :
    potentialAt G π t a b = potentialAt G π' t a b := by
  unfold potentialAt
  rw [queryPathCountAt_congr_prefix G ht h a b,
    dangerousPathCountAt_congr_prefix G ht h a b]

lemma prefAgree_of_mem_prefFiber {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} {π π' : V ≃ Fin (Fintype.card V)}
    (hπ : π ∈ prefFiber t ht σ) (hπ' : π' ∈ prefFiber t ht σ) :
    ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i := by
  intro i
  have h1 := (mem_prefFiber t ht σ π).mp hπ i
  have h2 := (mem_prefFiber t ht σ π').mp hπ' i
  exact h1.trans h2.symm

noncomputable def prefixPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (t : ℕ) (ht : t ≤ Fintype.card V) (σ : Fin t → V) : ℝ := by
  classical
  exact if h : (prefFiber t ht σ).Nonempty then
    potentialAt G (Classical.choose h) t a b else 0

lemma prefixPotential_eq_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} {ht : t ≤ Fintype.card V} {σ : Fin t → V}
    {π : V ≃ Fin (Fintype.card V)} (hπ : π ∈ prefFiber t ht σ) (a b : V) :
    prefixPotential G a b t ht σ = potentialAt G π t a b := by
  classical
  unfold prefixPotential
  have hne : (prefFiber t ht σ).Nonempty := ⟨π, hπ⟩
  simp only [dif_pos hne]
  have hchoose : Classical.choose hne ∈ prefFiber t ht σ := Classical.choose_spec hne
  exact potentialAt_congr_prefix G ht (prefAgree_of_mem_prefFiber hchoose hπ) a b

noncomputable def driftBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b v : V) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ R ∈ (dangerousPathsAt G π t a b).filter
        (fun R => penult? R = some v), ((AR G π t R).card : ℝ)) +
    (1 / 2 : ℝ) *
      ((((dangerousPathsAt G π t a b).filter
        (fun R => penult? R = some v)).card : ℕ) : ℝ) -
    (1 / 2 : ℝ) *
      ((((dangerousPathsAt G π t a b).filter
        (fun R => R.getLast? = some v)).card : ℕ) : ℝ) -
    (1 / 2 : ℝ) *
      ((((dangerousPathsAt G π t a b).filter
        (fun R => v ∈ AR G π t R)).card : ℕ) : ℝ)

lemma driftBound_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (a b v : V) :
    driftBound G π t a b v = driftBound G π' t a b v := by
  unfold driftBound
  rw [dangerousPathsAt_congr_prefix G ht h a b]
  have hsum : (∑ R ∈ (dangerousPathsAt G π' t a b).filter
        (fun R => penult? R = some v), ((AR G π t R).card : ℝ)) =
      ∑ R ∈ (dangerousPathsAt G π' t a b).filter
        (fun R => penult? R = some v), ((AR G π' t R).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro R _
    rw [AR_congr_prefix G ht h R]
  have hfiltA3 :
      (dangerousPathsAt G π' t a b).filter (fun R => v ∈ AR G π t R) =
      (dangerousPathsAt G π' t a b).filter (fun R => v ∈ AR G π' t R) := by
    apply Finset.filter_congr
    intro R _
    rw [AR_congr_prefix G ht h R]
  rw [hsum, hfiltA3]

lemma potential_step_le_driftBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    (htn : t < Fintype.card V) (a b : V) :
    potentialAt G π (t + 1) a b - potentialAt G π t a b ≤
      driftBound G π t a b (nextV π t htn) := by
  classical
  let S := dangerousPathsAt G π t a b
  let v := nextV π t htn
  let A1 := S.filter (fun R => penult? R = some v)
  let A2 := S.filter (fun R => R.getLast? = some v)
  let A3 := S.filter (fun R => v ∈ AR G π t R)
  have hQ := queryIncrement_card_eq G π ht a b
  have hQ' : queryPathCountAt G π (t + 1) a b =
      queryPathCountAt G π t a b + A1.card := by
    simpa [S, v, A1] using hQ
  have hQcast : (queryPathCountAt G π (t + 1) a b : ℝ) =
      (queryPathCountAt G π t a b : ℝ) + (A1.card : ℝ) := by
    exact_mod_cast hQ'
  have hD := dangerousDrift_step_bound G π ht a b
  have hD' : (dangerousPathCountAt G π (t + 1) a b : ℝ) -
        (dangerousPathCountAt G π t a b : ℝ) ≤
      (∑ R ∈ A1, ((AR G π t R).card : ℕ) : ℝ) -
        ((A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ)) := by
    simpa [S, v, A1, A2, A3] using hD
  unfold potentialAt driftBound
  rw [hQcast]
  simp only [A1, A2, A3, S, v] at hD' ⊢
  linarith [hD']

lemma sum_driftBound_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ) (a b : V) :
    ∑ v ∈ unusedVerts t σ, driftBound G π t a b v = 0 := by
  classical
  let S := dangerousPathsAt G π t a b
  have hSpen := sum_penult_filter_card_eq G π hπ a b
  have hSlast := sum_last_filter_card_eq G π hπ a b
  have hSar1 := sum_penult_ar_card_eq G π hπ a b
  have hSar2 := sum_ar_membership_card_eq G π hπ a b
  have hSar1R : (∑ v ∈ unusedVerts t σ,
      ∑ R ∈ S.filter (fun R => penult? R = some v),
        ((AR G π t R).card : ℝ)) =
      ∑ R ∈ S, ((AR G π t R).card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hSar1
    simpa [S, Nat.cast_sum] using hcast
  have hSar2R : (∑ v ∈ unusedVerts t σ,
      (((S.filter (fun R => v ∈ AR G π t R)).card : ℕ) : ℝ)) =
      ∑ R ∈ S, ((AR G π t R).card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hSar2
    simpa [S, Nat.cast_sum] using hcast
  have hSpenR : (∑ v ∈ unusedVerts t σ,
      (((S.filter (fun R => penult? R = some v)).card : ℕ) : ℝ)) =
      (S.card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hSpen
    simpa [S, Nat.cast_sum] using hcast
  have hSlastR : (∑ v ∈ unusedVerts t σ,
      (((S.filter (fun R => R.getLast? = some v)).card : ℕ) : ℝ)) =
      (S.card : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hSlast
    simpa [S, Nat.cast_sum] using hcast
  unfold driftBound
  simp only [S, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hSar1R, hSpenR, hSlastR, hSar2R]
  ring

lemma fiber_card_eq_unused_mul_param (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (htn : t < Fintype.card V) {σ : Fin t → V}
    (hNe : (prefFiber t (le_of_lt htn) σ).Nonempty)
    {v0 : V} (hv0 : v0 ∈ unusedVerts t σ) :
    (prefFiber t (le_of_lt htn) σ).card =
      (unusedVerts t σ).card * (nextFiber t htn σ v0).card := by
  classical
  let ht : t ≤ Fintype.card V := le_of_lt htn
  let Fiber := prefFiber t ht σ
  have hσ : Function.Injective σ := by
    obtain ⟨π0, hπ0⟩ := hNe
    intro i j hij
    apply prefOf_injective π0 t ht
    have hi := (mem_prefFiber t ht σ π0).mp hπ0 i
    have hj := (mem_prefFiber t ht σ π0).mp hπ0 j
    rw [hi, hj, hij]
  have hmap : ∀ π ∈ Fiber, nextV π t htn ∈ unusedVerts t σ := by
    intro π hπ
    rw [mem_unusedVerts]
    exact nextV_not_mem_usedVerts hπ
  have hPart : (∑ v ∈ unusedVerts t σ,
      ∑ π ∈ Fiber.filter (fun π => nextV π t htn = v), (1 : ℕ)) = Fiber.card := by
    rw [Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))]
    simp
  have hPart2 : (∑ v ∈ unusedVerts t σ, (nextFiber t htn σ v).card) = Fiber.card := by
    rw [← hPart]
    apply Finset.sum_congr rfl
    intro v _
    have hfilt : Fiber.filter (fun π => nextV π t htn = v) =
        nextFiber t htn σ v := rfl
    rw [hfilt]
    simp
  have hcards : ∀ v ∈ unusedVerts t σ,
      (nextFiber t htn σ v).card = (nextFiber t htn σ v0).card := by
    intro v hv
    have hv' : v ∉ usedVerts t σ := (mem_unusedVerts t σ v).mp hv
    have hv0' : v0 ∉ usedVerts t σ := (mem_unusedVerts t σ v0).mp hv0
    exact nextFiber_card_eq hv' hv0'
  rw [← hPart2]
  rw [Finset.sum_congr rfl hcards]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma fiber_potential_step (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (htn : t < Fintype.card V) (σ : Fin t → V) (a b : V) :
    ∑ π ∈ prefFiber t (le_of_lt htn) σ, potentialAt G π (t + 1) a b ≤
      ((prefFiber t (le_of_lt htn) σ).card : ℝ) *
        prefixPotential G a b t (le_of_lt htn) σ := by
  classical
  let ht : t ≤ Fintype.card V := le_of_lt htn
  let Fiber := prefFiber t ht σ
  let unused := unusedVerts t σ
  by_cases hF : Fiber.Nonempty
  · let π0 := Classical.choose hF
    have hπ0 : π0 ∈ Fiber := Classical.choose_spec hF
    have hPhi : prefixPotential G a b t ht σ = potentialAt G π0 t a b :=
      prefixPotential_eq_of_mem G hπ0 a b
    rw [hPhi]
    have hmap : ∀ π ∈ Fiber, nextV π t htn ∈ unused := by
      intro π hπ
      rw [mem_unusedVerts]
      exact nextV_not_mem_usedVerts hπ
    have hPart : (∑ π ∈ Fiber, potentialAt G π (t + 1) a b) =
        ∑ v ∈ unused, ∑ π ∈ nextFiber t htn σ v,
          potentialAt G π (t + 1) a b := by
      have h := Finset.sum_fiberwise_of_maps_to (s := Fiber) (t := unused)
        (g := fun π => nextV π t htn) hmap
        (fun π => potentialAt G π (t + 1) a b)
      rw [← h]
      apply Finset.sum_congr rfl
      intro v _
      have hfilt : Fiber.filter (fun π => nextV π t htn = v) =
          nextFiber t htn σ v := rfl
      rw [hfilt]
    rw [hPart]
    have hstep : ∀ v ∈ unused,
        ∑ π ∈ nextFiber t htn σ v, potentialAt G π (t + 1) a b ≤
          ∑ π ∈ nextFiber t htn σ v,
            (potentialAt G π0 t a b + driftBound G π0 t a b v) := by
      intro v hv
      apply Finset.sum_le_sum
      intro π hπv
      rw [mem_nextFiber] at hπv
      have hπF : π ∈ Fiber := (mem_prefFiber t ht σ π).mpr hπv.1
      have hpref := prefAgree_of_mem_prefFiber hπF hπ0
      have hpt := potential_step_le_driftBound G π (Nat.succ_le_of_lt htn) htn a b
      rw [hπv.2] at hpt
      have hPhiT : potentialAt G π t a b = potentialAt G π0 t a b :=
        potentialAt_congr_prefix G ht hpref a b
      have hB : driftBound G π t a b v = driftBound G π0 t a b v :=
        driftBound_congr_prefix G ht hpref a b v
      linarith
    have hσ : Function.Injective σ := by
      intro i j hij
      apply prefOf_injective π0 t ht
      have hi := (mem_prefFiber t ht σ π0).mp hπ0 i
      have hj := (mem_prefFiber t ht σ π0).mp hπ0 j
      rw [hi, hj, hij]
    obtain ⟨v0, hv0⟩ := unusedVerts_nonempty hσ htn
    let c0 : ℕ := (nextFiber t htn σ v0).card
    have hcardR : ∀ v ∈ unused, ((nextFiber t htn σ v).card : ℝ) = (c0 : ℝ) := by
      intro v hv
      have hv' : v ∉ usedVerts t σ := (mem_unusedVerts t σ v).mp hv
      have hv0' : v0 ∉ usedVerts t σ := (mem_unusedVerts t σ v0).mp hv0
      have h := nextFiber_card_eq (htn := htn) hv' hv0'
      simp [c0, h]
    have hFiberCard : Fiber.card = unused.card * c0 :=
      fiber_card_eq_unused_mul_param G htn hF hv0
    calc ∑ v ∈ unused, ∑ π ∈ nextFiber t htn σ v,
          potentialAt G π (t + 1) a b
        ≤ ∑ v ∈ unused, ∑ π ∈ nextFiber t htn σ v,
          (potentialAt G π0 t a b + driftBound G π0 t a b v) :=
            Finset.sum_le_sum hstep
      _ = ∑ v ∈ unused, ((nextFiber t htn σ v).card : ℝ) *
            (potentialAt G π0 t a b + driftBound G π0 t a b v) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ v ∈ unused, (c0 : ℝ) *
            (potentialAt G π0 t a b + driftBound G π0 t a b v) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hcardR v hv]
      _ = (c0 : ℝ) * ∑ v ∈ unused,
            (potentialAt G π0 t a b + driftBound G π0 t a b v) := by
          rw [Finset.mul_sum]
      _ = (c0 : ℝ) * ((unused.card : ℝ) * potentialAt G π0 t a b +
            ∑ v ∈ unused, driftBound G π0 t a b v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (c0 : ℝ) * ((unused.card : ℝ) * potentialAt G π0 t a b) := by
          rw [sum_driftBound_eq_zero G π0 hπ0 a b]
          ring
      _ = (Fiber.card : ℝ) * potentialAt G π0 t a b := by
          rw [hFiberCard]
          push_cast
          ring
  · have hempty : Fiber = ∅ := by
      by_contra hne
      exact hF (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [show prefFiber t ht σ = Fiber from rfl, hempty]
    simp [prefixPotential]

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
