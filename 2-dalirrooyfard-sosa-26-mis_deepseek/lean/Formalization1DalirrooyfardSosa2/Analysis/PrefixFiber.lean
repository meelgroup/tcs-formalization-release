import Formalization1DalirrooyfardSosa2.Analysis.PotentialSetup
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Prefixes of permutations and agreement of path predicates -/

def prefOf (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (ht : t ≤ Fintype.card V)
    (i : Fin t) : V :=
  π.symm ⟨i.val, lt_of_lt_of_le i.isLt ht⟩

lemma prefOf_rank (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (ht : t ≤ Fintype.card V)
    (i : Fin t) : rank π (prefOf π t ht i) = i.val + 1 := by
  unfold prefOf rank permRank
  simp

lemma prefOf_injective (π : V ≃ Fin (Fintype.card V)) (t : ℕ)
    (ht : t ≤ Fintype.card V) : Function.Injective (prefOf π t ht) := by
  intro i j hij
  unfold prefOf at hij
  have h := congrArg π hij
  simp only [Equiv.apply_symm_apply] at h
  exact Fin.ext (by simpa using congrArg Fin.val h)

lemma exists_prefOf_eq_of_rank_le (π : V ≃ Fin (Fintype.card V))
    {t : ℕ} (ht : t ≤ Fintype.card V) {v : V} (hv : rank π v ≤ t) :
    ∃ i : Fin t, prefOf π t ht i = v := by
  have hpos : 0 < rank π v := Nat.pos_of_ne_zero (rank_ne_zero π v)
  refine ⟨⟨rank π v - 1, by omega⟩, ?_⟩
  unfold prefOf
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  unfold rank permRank at hpos hv ⊢
  simp only
  omega

lemma pref_rank_eq_of_le {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ}
    (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i)
    {v : V} (hv : rank π v ≤ t) : rank π' v = rank π v := by
  obtain ⟨i, hi⟩ := exists_prefOf_eq_of_rank_le π ht hv
  have hvi : prefOf π' t ht i = v := by
    rw [← h i, hi]
  calc rank π' v = rank π' (prefOf π' t ht i) := by rw [hvi]
    _ = i.val + 1 := prefOf_rank π' t ht i
    _ = rank π (prefOf π t ht i) := (prefOf_rank π t ht i).symm
    _ = rank π v := by rw [hi]

lemma pref_rank_le_iff {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ}
    (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) {v : V} :
    rank π v ≤ t ↔ rank π' v ≤ t := by
  constructor
  · intro hv
    rw [pref_rank_eq_of_le ht h hv]; exact hv
  · intro hv
    have h' : ∀ i : Fin t, prefOf π' t ht i = prefOf π t ht i := fun i => (h i).symm
    rw [pref_rank_eq_of_le ht h' hv]; exact hv

lemma step_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t s : ℕ}
    (ht : t ≤ Fintype.card V) (hst : s < t)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i)
    (hI : IOf G π s = IOf G π' s) :
    step G π (IOf G π s) s = step G π' (IOf G π' s) s := by
  have hsn : s < Fintype.card V := lt_of_lt_of_le hst ht
  let j : Fin t := ⟨s, hst⟩
  have hv : prefOf π t ht j = prefOf π' t ht j := h j
  have hv_eq1 : π.symm ⟨s, hsn⟩ = prefOf π t ht j := by
    unfold prefOf
    rfl
  have hv_eq2 : π'.symm ⟨s, hsn⟩ = prefOf π' t ht j := by
    unfold prefOf
    rfl
  have hranku : rank π (prefOf π t ht j) = s + 1 := by
    simpa [j] using prefOf_rank π t ht j
  have hranku' : rank π' (prefOf π' t ht j) = s + 1 := by
    simpa [j] using prefOf_rank π' t ht j
  have hpred : ∀ w : V,
      (G.Adj (prefOf π t ht j) w ∧
        rank π w < rank π (prefOf π t ht j) ∧ w ∈ IOf G π s) ↔
      (G.Adj (prefOf π' t ht j) w ∧
        rank π' w < rank π' (prefOf π' t ht j) ∧ w ∈ IOf G π' s) := by
    intro w
    have hadj : G.Adj (prefOf π t ht j) w ↔ G.Adj (prefOf π' t ht j) w := by
      rw [hv]
    constructor
    · rintro ⟨ha, hlt, hmem⟩
      refine ⟨hadj.mp ha, ?_, ?_⟩
      · have hwle : rank π w ≤ t := by
          rw [hranku] at hlt; omega
        have hweq : rank π' w = rank π w := pref_rank_eq_of_le ht h hwle
        rw [hranku', hweq, ← hranku]
        exact hlt
      · rw [← hI]; exact hmem
    · rintro ⟨ha, hlt, hmem⟩
      refine ⟨hadj.mpr ha, ?_, ?_⟩
      · have hwle : rank π' w ≤ t := by
          rw [hranku'] at hlt; omega
        have h' : ∀ i : Fin t, prefOf π' t ht i = prefOf π t ht i := fun i => (h i).symm
        have hweq : rank π w = rank π' w := pref_rank_eq_of_le ht h' hwle
        have hlt' : rank π' w < s + 1 := by rw [hranku'] at hlt; exact hlt
        rw [hweq, hranku]
        exact hlt'
      · rw [hI]; exact hmem
  have hfilter : (Finset.univ.filter (fun w : V =>
      G.Adj (prefOf π t ht j) w ∧
        rank π w < rank π (prefOf π t ht j) ∧ w ∈ IOf G π s)) =
      (Finset.univ.filter (fun w : V =>
      G.Adj (prefOf π' t ht j) w ∧
        rank π' w < rank π' (prefOf π' t ht j) ∧ w ∈ IOf G π' s)) := by
    apply Finset.filter_congr
    intro w _
    exact hpred w
  unfold step
  simp only [hsn, dite_true, hv_eq1, hv_eq2]
  rw [hfilter, hI, hv]

lemma IOf_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) :
    ∀ s : ℕ, s ≤ t → IOf G π s = IOf G π' s := by
  intro s
  induction s with
  | zero =>
      intro _
      simp [IOf]
  | succ s ih =>
      intro hs
      have hst : s < t := by omega
      have hst_le : s ≤ t := by omega
      rw [IOf, IOf, step_congr_prefix G ht hst h (ih hst_le)]

lemma queryEdge_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i)
    {u v : V} (hu : rank π u ≤ t) :
    QueryEdge G π u v ↔ QueryEdge G π' u v := by
  have hu' : rank π' u = rank π u := pref_rank_eq_of_le ht h hu
  have hu'_le : rank π' u ≤ t := by omega
  have hI : IOf G π t = IOf G π' t := IOf_congr_prefix G ht h t (le_refl t)
  constructor
  · rintro ⟨hadj, hlt, hno⟩
    refine ⟨hadj, ?_, ?_⟩
    · by_cases hv : rank π v ≤ t
      · have hveq : rank π' v = rank π v := pref_rank_eq_of_le ht h hv
        omega
      · have hv' : ¬ rank π' v ≤ t := by
          intro hle'; exact hv ((pref_rank_le_iff ht h).mpr hle')
        omega
    · intro w hadjv hlt' hmem'
      have hwle' : rank π' w ≤ t := by omega
      have hwle : rank π w ≤ t := (pref_rank_le_iff ht h (v := w)).mpr hwle'
      have hweq : rank π w = rank π' w := (pref_rank_eq_of_le ht h hwle).symm
      have hltπ : rank π w < rank π u := by omega
      have hmem_t' : w ∈ IOf G π' t := (IOf_stable_ge G π' ht hwle').mpr hmem'
      have hmem_t : w ∈ IOf G π t := by
        rw [hI]; exact hmem_t'
      have hmem_π : w ∈ IOf G π (Fintype.card V) :=
        (IOf_stable_ge G π ht hwle).mp hmem_t
      exact hno w hadjv hltπ hmem_π
  · rintro ⟨hadj, hlt, hno⟩
    refine ⟨hadj, ?_, ?_⟩
    · by_cases hv' : rank π' v ≤ t
      · have hveq : rank π v = rank π' v :=
          pref_rank_eq_of_le ht (fun i => (h i).symm) hv'
        omega
      · have hv : ¬ rank π v ≤ t := by
          intro hle; exact hv' ((pref_rank_le_iff ht h).mp hle)
        omega
    · intro w hadjv hlt hmem
      have hwle : rank π w ≤ t := by omega
      have hwle' : rank π' w ≤ t := (pref_rank_le_iff ht h (v := w)).mp hwle
      have hweq : rank π' w = rank π w := pref_rank_eq_of_le ht h hwle
      have hlt' : rank π' w < rank π' u := by omega
      have hmem_t : w ∈ IOf G π t := (IOf_stable_ge G π ht hwle).mpr hmem
      have hmem_t' : w ∈ IOf G π' t := by
        rw [← hI]; exact hmem_t
      have hmem_π' : w ∈ IOf G π' (Fintype.card V) :=
        (IOf_stable_ge G π' ht hwle').mp hmem_t'
      exact hno w hadjv hlt' hmem_π'

lemma queryPathAux_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) :
    ∀ L : List V, QueryPathAux G π t L ↔ QueryPathAux G π' t L := by
  intro L
  induction L with
  | nil => simp [QueryPathAux]
  | cons b L ih =>
      cases L with
      | nil => simp [QueryPathAux]
      | cons a rest =>
          simp only [QueryPathAux]
          constructor
          · rintro ⟨hedge, hra, hrest⟩
            have hra' := (pref_rank_le_iff ht h (v := a)).mp hra
            have hedge' := (queryEdge_congr_prefix G ht h hra).mp hedge
            refine ⟨hedge', hra', ?_⟩
            rcases hrest with hnil | htail
            · exact Or.inl hnil
            · exact Or.inr (ih.mp htail)
          · rintro ⟨hedge', hra', hrest⟩
            have h' : ∀ i : Fin t, prefOf π' t ht i = prefOf π t ht i :=
              fun i => (h i).symm
            have hra := (pref_rank_le_iff ht h (v := a)).mpr hra'
            have hedge := (queryEdge_congr_prefix G ht h hra).mpr hedge'
            refine ⟨hedge, hra, ?_⟩
            rcases hrest with hnil | htail
            · exact Or.inl hnil
            · exact Or.inr (ih.mpr htail)

lemma queryPathAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) {P : List V} :
    QueryPathAt G π t P ↔ QueryPathAt G π' t P := by
  unfold QueryPathAt
  exact queryPathAux_congr_prefix G ht h P.reverse

lemma dangerousAux_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) :
    ∀ L : List V, DangerousAux G π t L ↔ DangerousAux G π' t L := by
  have hI : IOf G π t = IOf G π' t := IOf_congr_prefix G ht h t (le_refl t)
  intro L
  induction L with
  | nil => simp [DangerousAux]
  | cons z L ih =>
      cases L with
      | nil => simp [DangerousAux]
      | cons u rest =>
          simp only [DangerousAux]
          have hrank_u : t < rank π u ↔ t < rank π' u := by
            have := pref_rank_le_iff ht h (v := u)
            constructor <;> intro hh <;> by_contra hcon <;> omega
          have hrank_z : t < rank π z ↔ t < rank π' z := by
            have := pref_rank_le_iff ht h (v := z)
            constructor <;> intro hh <;> by_contra hcon <;> omega
          have hnn : (∀ v, G.Adj z v → rank π v ≤ t → v ∉ IOf G π t) ↔
              (∀ v, G.Adj z v → rank π' v ≤ t → v ∉ IOf G π' t) := by
            constructor
            · intro hh v hadj hle
              have hleπ : rank π v ≤ t := (pref_rank_le_iff ht h (v := v)).mpr hle
              have hnot := hh v hadj hleπ
              rw [← hI]
              exact hnot
            · intro hh v hadj hle
              have hleπ' : rank π' v ≤ t := (pref_rank_le_iff ht h (v := v)).mp hle
              have hnot := hh v hadj hleπ'
              rw [hI]
              exact hnot
          constructor
          · rintro ⟨hadj, hru, hrz, hrest, hno⟩
            refine ⟨hadj, hrank_u.mp hru, hrank_z.mp hrz, ?_, hnn.mp hno⟩
            rcases hrest with hnil | htail
            · exact Or.inl hnil
            · exact Or.inr (queryPathAux_congr_prefix G ht h (u :: rest) |>.mp htail)
          · rintro ⟨hadj, hru, hrz, hrest, hno⟩
            refine ⟨hadj, hrank_u.mpr hru, hrank_z.mpr hrz, ?_, hnn.mpr hno⟩
            rcases hrest with hnil | htail
            · exact Or.inl hnil
            · exact Or.inr (queryPathAux_congr_prefix G ht h (u :: rest) |>.mpr htail)

lemma dangerousAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) {P : List V} :
    DangerousAt G π t P ↔ DangerousAt G π' t P := by
  unfold DangerousAt
  exact dangerousAux_congr_prefix G ht h P.reverse

/-! ## Prefix fibers, unused vertices and next-vertex symmetry -/

noncomputable def prefFinset (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ) :
    Finset (Fin t → V) := by
  classical
  exact Finset.univ.filter (fun σ => Function.Injective σ)

lemma mem_prefFinset (t : ℕ) {σ : Fin t → V} :
    σ ∈ prefFinset V t ↔ Function.Injective σ := by
  classical
  simp [prefFinset]

noncomputable def prefFiber (t : ℕ) (ht : t ≤ Fintype.card V) (σ : Fin t → V) :
    Finset (V ≃ Fin (Fintype.card V)) := by
  classical
  exact Finset.univ.filter (fun π => ∀ i : Fin t, prefOf π t ht i = σ i)

lemma mem_prefFiber (t : ℕ) (ht : t ≤ Fintype.card V) (σ : Fin t → V)
    (π : V ≃ Fin (Fintype.card V)) :
    π ∈ prefFiber t ht σ ↔ ∀ i : Fin t, prefOf π t ht i = σ i := by
  classical
  simp [prefFiber]

noncomputable def nextV (π : V ≃ Fin (Fintype.card V)) (t : ℕ)
    (htn : t < Fintype.card V) : V :=
  π.symm ⟨t, htn⟩

lemma rank_nextV (π : V ≃ Fin (Fintype.card V)) (t : ℕ)
    (htn : t < Fintype.card V) : rank π (nextV π t htn) = t + 1 := by
  unfold nextV rank permRank
  simp

lemma prefOf_succ_last (π : V ≃ Fin (Fintype.card V)) (t : ℕ)
    (ht : t + 1 ≤ Fintype.card V) :
    prefOf π (t + 1) ht ⟨t, Nat.lt_succ_self t⟩ =
      nextV π t (Nat.lt_of_succ_le ht) := by
  unfold prefOf nextV
  rfl

noncomputable def nextFiber (t : ℕ) (htn : t < Fintype.card V) (σ : Fin t → V)
    (v : V) : Finset (V ≃ Fin (Fintype.card V)) :=
  (prefFiber t (le_of_lt htn) σ).filter (fun π => nextV π t htn = v)

lemma mem_nextFiber (t : ℕ) (htn : t < Fintype.card V) (σ : Fin t → V) (v : V)
    (π : V ≃ Fin (Fintype.card V)) :
    π ∈ nextFiber t htn σ v ↔
      (∀ i : Fin t, prefOf π t (le_of_lt htn) i = σ i) ∧ nextV π t htn = v := by
  classical
  simp [nextFiber, mem_prefFiber]

noncomputable def usedVerts (t : ℕ) (σ : Fin t → V) : Finset V :=
  (Finset.univ : Finset (Fin t)).image σ

lemma mem_usedVerts (t : ℕ) (σ : Fin t → V) (v : V) :
    v ∈ usedVerts t σ ↔ ∃ i : Fin t, σ i = v := by
  simp [usedVerts]

noncomputable def unusedVerts (t : ℕ) (σ : Fin t → V) : Finset V :=
  Finset.univ \ usedVerts t σ

lemma mem_unusedVerts (t : ℕ) (σ : Fin t → V) (v : V) :
    v ∈ unusedVerts t σ ↔ v ∉ usedVerts t σ := by
  simp [unusedVerts]

lemma mem_usedVerts_of_mem_prefFiber {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} {π : V ≃ Fin (Fintype.card V)}
    (hπ : π ∈ prefFiber t ht σ) {v : V} :
    v ∈ usedVerts t σ ↔ rank π v ≤ t := by
  constructor
  · intro hv
    rcases (mem_usedVerts t σ v).mp hv with ⟨i, rfl⟩
    rw [← (mem_prefFiber t ht σ π).mp hπ i]
    rw [prefOf_rank]
    omega
  · intro hv
    obtain ⟨i, hi⟩ := exists_prefOf_eq_of_rank_le π ht hv
    rw [mem_usedVerts]
    refine ⟨i, ?_⟩
    rw [← hi]
    exact ((mem_prefFiber t ht σ π).mp hπ i).symm

lemma nextV_not_mem_usedVerts {t : ℕ} {htn : t < Fintype.card V}
    {σ : Fin t → V} {π : V ≃ Fin (Fintype.card V)}
    (hπ : π ∈ prefFiber t (le_of_lt htn) σ) :
    nextV π t htn ∉ usedVerts t σ := by
  intro hv
  have hle : rank π (nextV π t htn) ≤ t :=
    (mem_usedVerts_of_mem_prefFiber hπ).mp hv
  rw [rank_nextV] at hle
  omega

lemma unusedVerts_nonempty {t : ℕ} {σ : Fin t → V}
    (hσ : Function.Injective σ) (htn : t < Fintype.card V) :
    (unusedVerts t σ).Nonempty := by
  have hused : (usedVerts t σ).card = t := by
    unfold usedVerts
    rw [Finset.card_image_of_injective]
    · simp
    · exact hσ
  have hlt : (usedVerts t σ).card < (Finset.univ : Finset V).card := by
    rw [hused, Finset.card_univ]
    exact htn
  by_contra hne
  have hsub : Finset.univ ⊆ usedVerts t σ := by
    intro v _
    by_contra hv
    exact hne ⟨v, (mem_unusedVerts t σ v).mpr hv⟩
  have huniv : usedVerts t σ = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) hsub
  have hcard : (usedVerts t σ).card = (Finset.univ : Finset V).card := by rw [huniv]
  omega

def swapRanks (v w : V) (π : V ≃ Fin (Fintype.card V)) :
    V ≃ Fin (Fintype.card V) :=
  (Equiv.swap v w).trans π

lemma swapRanks_symm (v w : V) (π : V ≃ Fin (Fintype.card V)) :
    (swapRanks v w π).symm = π.symm.trans (Equiv.swap v w) := by
  unfold swapRanks
  rw [Equiv.symm_trans, Equiv.symm_swap]

lemma swapRanks_invol (v w : V) (π : V ≃ Fin (Fintype.card V)) :
    swapRanks v w (swapRanks v w π) = π := by
  unfold swapRanks
  rw [← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]

lemma swapRanks_mem_prefFiber {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} {π : V ≃ Fin (Fintype.card V)}
    (hπ : π ∈ prefFiber t ht σ) {v w : V}
    (hv : v ∉ usedVerts t σ) (hw : w ∉ usedVerts t σ) :
    swapRanks v w π ∈ prefFiber t ht σ := by
  rw [mem_prefFiber] at hπ ⊢
  intro i
  unfold prefOf
  rw [swapRanks_symm, Equiv.trans_apply]
  have hpi : π.symm ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = σ i := hπ i
  rw [hpi]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hv ((mem_usedVerts t σ v).mpr ⟨i, h⟩)
  · intro h
    exact hw ((mem_usedVerts t σ w).mpr ⟨i, h⟩)

lemma swapRanks_nextV {t : ℕ} {htn : t < Fintype.card V}
    {π : V ≃ Fin (Fintype.card V)} {v w : V}
    (hnext : nextV π t htn = v) :
    nextV (swapRanks v w π) t htn = w := by
  unfold nextV at hnext ⊢
  rw [swapRanks_symm, Equiv.trans_apply, hnext,
    Equiv.swap_apply_left]

lemma swapRanks_mem_nextFiber {t : ℕ} {htn : t < Fintype.card V}
    {σ : Fin t → V} {v w : V} {π : V ≃ Fin (Fintype.card V)}
    (hv : v ∉ usedVerts t σ) (hw : w ∉ usedVerts t σ)
    (hπ : π ∈ nextFiber t htn σ v) :
    swapRanks v w π ∈ nextFiber t htn σ w := by
  rw [mem_nextFiber] at hπ ⊢
  refine ⟨?_, swapRanks_nextV (v := v) (w := w) hπ.2⟩
  have hpref : π ∈ prefFiber t (le_of_lt htn) σ :=
    (mem_prefFiber _ _ σ π).mpr hπ.1
  exact (mem_prefFiber _ _ σ _).mp (swapRanks_mem_prefFiber hpref hv hw)

lemma nextFiber_card_eq {t : ℕ} {htn : t < Fintype.card V}
    {σ : Fin t → V} {v w : V}
    (hv : v ∉ usedVerts t σ) (hw : w ∉ usedVerts t σ) :
    (nextFiber t htn σ v).card = (nextFiber t htn σ w).card := by
  refine Finset.card_bij (fun π _ => swapRanks v w π) ?mem ?inj ?surj
  · intro π hπ
    exact swapRanks_mem_nextFiber hv hw hπ
  · intro π₁ _ π₂ _ heq
    have h := congrArg (swapRanks v w) heq
    simpa [swapRanks_invol] using h
  · intro π hπ
    refine ⟨swapRanks w v π, ?_, ?_⟩
    · exact swapRanks_mem_nextFiber hw hv hπ
    · have hcomm : swapRanks v w = swapRanks w v := by
        funext ρ
        unfold swapRanks
        rw [Equiv.swap_comm v w]
      rw [hcomm, swapRanks_invol]

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
