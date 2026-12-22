import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Formalization7KrapivinSat26Cnf.Analysis.EdgeCapacity
import Formalization7KrapivinSat26Cnf.Analysis.PartsCeil
import Formalization7KrapivinSat26Cnf.Analysis.PartSizeCeil
import Formalization7KrapivinSat26Cnf.Analysis.CeilSqrtCeil
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Auxiliary-variable count of `ME_n`

Proves `multipartite_aux_proof`: `auxCount (ME n) = √(2n) + O(n^{1/3})`, two-sided
(main.tex:365, "the number of auxiliary variables is `pq + p·O(√q) + O(p^{2/3}) =
√(2n) + O(∛n)`").

Exact count (`meAux_eq`): with `p = parts n`, `q = partSize n` and `N` the number of
*used* vertices (`Program.UsedVertex`; the model discards unused vertices, as the paper
does),
`auxCount (ME n) = N + p + Σ_k auxCount (AMOInd m_k) + auxCount (GPE2 p)`.

* Upper bound: `N ≤ pq` (`usedVertex_card_le`); `auxCount (AMOInd m) ≤ 6⌈√m⌉`
  (`amoIndAux_le`, through `auxCount (PE m) ≤ 2m`, `peAux_le`) and `m_k ≤ q`, so the
  `AMO'` copies contribute `≤ 6p⌈√q⌉`; `auxCount (GPE2 m) ≤ 3m²` (`gpeAux_le`), far
  cruder than the paper's `O(p^{2/3})` but enough since `p² = O(n^{1/3})`.
* Lower bound: the `n` assigned edges are distinct cross-part pairs of used vertices,
  so `2n ≤ N²` (`two_mul_le_usedVertex_sq`), i.e. `N ≥ √(2n)`. The paper does not
  argue the lower bound; it is needed for the two-sided reading of the statement.
* Asymptotics: with `t = n^{1/6} ≥ 1`, `p < t + 2`, `q < √2 t² + 1`, `⌈√q⌉ ≤ 2t + 1`,
  so `0 ≤ auxCount − √2 t³ ≤ 100 t²`.

Uses `edge_capacity_proof`, `parts_eq_paper_proof`, `partSize_eq_paper_proof`,
`ceilSqrt_eq_paper_proof` (statements fixed elsewhere).
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf.Analysis.MEAuxCount

open Formalization7KrapivinSat26Cnf Program

/-- INTERNAL: one-step unfolding of the auxiliary count of `PE`.
TEXLINE: main.tex:306-310 -/
theorem peAux_eq (m : ℕ) : (PE m).auxCount =
    if m ≤ 4 then 0 else if ceilSqrt m < m ∧ m ≤ ceilSqrt m * ceilSqrt m then
      2 * ceilSqrt m + 2 * (PE (ceilSqrt m)).auxCount else 0 := by
  rw [PE.eq_1]
  split_ifs with h1 h2
  · exact Fintype.card_eq_zero_iff.2 (show IsEmpty Empty from inferInstance)
  · simp only [Enc.auxCount]
    calc _ = Fintype.card (Fin (ceilSqrt m) ⊕ Fin (ceilSqrt m) ⊕ (PE (ceilSqrt m)).Aux ⊕
          (PE (ceilSqrt m)).Aux) := Fintype.card_congr (Equiv.refl _)
      _ = _ := by simp [Fintype.card_sum]; ring
  · exact Fintype.card_eq_zero_iff.2 (show IsEmpty Empty from inferInstance)

/-- INTERNAL: unfolding of the auxiliary count of `AMOInd`.
TEXLINE: appendix/amo_proofs.tex:5-9 -/
theorem amoIndAux_eq (m : ℕ) : (AMOInd m).auxCount =
    if m ≤ ceilSqrt m * ceilSqrt m then
      2 * ceilSqrt m + 2 * (PE (ceilSqrt m)).auxCount else 0 := by
  unfold AMOInd
  split_ifs with h1
  · simp only [Enc.auxCount]
    calc _ = Fintype.card (Fin (ceilSqrt m) ⊕ Fin (ceilSqrt m) ⊕ (PE (ceilSqrt m)).Aux ⊕
          (PE (ceilSqrt m)).Aux) := Fintype.card_congr (Equiv.refl _)
      _ = _ := by simp [Fintype.card_sum]; ring
  · exact Fintype.card_eq_zero_iff.2 (show IsEmpty Empty from inferInstance)

/-- INTERNAL: one-step unfolding of the auxiliary count of `GPE2`.
TEXLINE: main.tex:492-501 -/
theorem gpeAux_eq (m : ℕ) : (GPE2 m).auxCount =
    if m ≤ 9 then 0 else
      if ceilCbrt m * ceilCbrt m < m ∧ m ≤ ceilCbrt m * ceilCbrt m * ceilCbrt m then
        3 * (ceilCbrt m * ceilCbrt m) + 3 * (GPE2 (ceilCbrt m * ceilCbrt m)).auxCount
      else 0 := by
  rw [GPE2.eq_1]
  split_ifs with h1 h2
  · exact Fintype.card_eq_zero_iff.2 (show IsEmpty Empty from inferInstance)
  · simp only [Enc.auxCount]
    calc _ = Fintype.card (Fin (ceilCbrt m * ceilCbrt m) ⊕ Fin (ceilCbrt m * ceilCbrt m) ⊕
          Fin (ceilCbrt m * ceilCbrt m) ⊕ (GPE2 (ceilCbrt m * ceilCbrt m)).Aux ⊕
          (GPE2 (ceilCbrt m * ceilCbrt m)).Aux ⊕ (GPE2 (ceilCbrt m * ceilCbrt m)).Aux) :=
          Fintype.card_congr (Equiv.refl _)
      _ = _ := by simp [Fintype.card_sum]; ring
  · exact Fintype.card_eq_zero_iff.2 (show IsEmpty Empty from inferInstance)

/-- INTERNAL: characterisation of the bounded search `ceilSqrt`. -/
theorem ceilSqrt_le_iff (m n : ℕ) : ceilSqrt m ≤ n ↔ m ≤ n * n := by
  unfold ceilSqrt leastUpTo
  cases hf : (List.range (m + 1)).find? (fun s => decide (m ≤ s * s)) with
  | none =>
    rw [List.find?_range_eq_none] at hf
    have := hf m (Nat.lt_succ_self m)
    simp [Nat.le_mul_self m] at this
  | some a =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨ha, -, hmin⟩ := hf
    simp only [decide_eq_true_eq] at ha
    simp only [Option.getD_some]
    constructor
    · intro h
      exact ha.trans (Nat.mul_self_le_mul_self h)
    · intro h
      by_contra hlt
      have := hmin n (lt_of_not_ge hlt)
      simp [h] at this

/-- INTERNAL: characterisation of the bounded search `ceilCbrt`. -/
theorem ceilCbrt_le_iff (m n : ℕ) : ceilCbrt m ≤ n ↔ m ≤ n * n * n := by
  unfold ceilCbrt leastUpTo
  cases hf : (List.range (m + 1)).find? (fun s => decide (m ≤ s * s * s)) with
  | none =>
    rw [List.find?_range_eq_none] at hf
    have := hf m (Nat.lt_succ_self m)
    have h2 : m ≤ m * m * m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · nlinarith [Nat.le_mul_self m]
    simp [h2] at this
  | some a =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨ha, -, hmin⟩ := hf
    simp only [decide_eq_true_eq] at ha
    simp only [Option.getD_some]
    constructor
    · intro h
      exact ha.trans (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
    · intro h
      by_contra hlt
      have := hmin n (lt_of_not_ge hlt)
      simp [h] at this

/-- INTERNAL: `ceilSqrt` is monotone. -/
theorem ceilSqrt_mono {a b : ℕ} (hab : a ≤ b) : ceilSqrt a ≤ ceilSqrt b := by
  rw [ceilSqrt_le_iff]
  exact hab.trans ((ceilSqrt_le_iff b _).1 le_rfl)

/-- INTERNAL: Chen's product encoding has at most `2m` auxiliaries (crude, uniform in `m`).
TEXLINE: main.tex:306-310 -/
theorem peAux_le (m : ℕ) : (PE m).auxCount ≤ 2 * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [peAux_eq]
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · set s := ceilSqrt m with hs
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h] at h2; omega
      · exact h
    have hmin : ¬ ceilSqrt m ≤ s - 1 := by omega
    rw [ceilSqrt_le_iff] at hmin
    by_cases h5 : s ≤ 4
    · rw [peAux_eq s, if_pos h5]; omega
    · have := ih s h2.1
      have hm : (s - 1) * (s - 1) + 1 ≤ m := by omega
      obtain ⟨j, hj⟩ : ∃ j, s = j + 5 := ⟨s - 5, by omega⟩
      rw [hj] at hm this ⊢
      have : (j + 5 - 1) = j + 4 := by omega
      rw [this] at hm
      nlinarith
  · exact Nat.zero_le _

/-- INTERNAL: the `AMO'` encoding on `m` inputs has at most `6⌈√m⌉` auxiliaries; this is
the `O(√m)` auxiliary bound of lem-amo-indicator, with an explicit constant.
TEXLINE: main.tex:344-349 -/
theorem amoIndAux_le (m : ℕ) : (AMOInd m).auxCount ≤ 6 * ceilSqrt m := by
  rw [amoIndAux_eq]
  split_ifs
  · have := peAux_le (ceilSqrt m); omega
  · exact Nat.zero_le _

/-- INTERNAL: the generalized product encoding of `AtMost_2` on `m` inputs has at most
`3m²` auxiliaries (far cruder than the paper's `O(m^{2/3})`, enough for `thm:am1`).
TEXLINE: main.tex:492-505 -/
theorem gpeAux_le (m : ℕ) : (GPE2 m).auxCount ≤ 3 * (m * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [gpeAux_eq]
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · set s := ceilCbrt m with hs
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h] at h2; omega
      · exact h
    have hmin : ¬ ceilCbrt m ≤ s - 1 := by omega
    rw [ceilCbrt_le_iff] at hmin
    by_cases h9 : s * s ≤ 9
    · rw [gpeAux_eq (s * s), if_pos h9]; nlinarith
    · have ih' := ih (s * s) h2.1
      have hs4 : 4 ≤ s := by
        by_contra hc
        have : s ≤ 3 := by omega
        have : s * s ≤ 3 * 3 := Nat.mul_le_mul this this
        omega
      obtain ⟨j, hj⟩ : ∃ j, s = j + 4 := ⟨s - 4, by omega⟩
      have hm : (j + 3) * (j + 3) * (j + 3) + 1 ≤ m := by
        have : s - 1 = j + 3 := by omega
        rw [this] at hmin; omega
      rw [hj] at ih' ⊢
      have key : 3 * ((j + 4) * (j + 4)) + 3 * (3 * ((j + 4) * (j + 4) * ((j + 4) * (j + 4))))
          ≤ 3 * (((j + 3) * (j + 3) * (j + 3) + 1) * ((j + 3) * (j + 3) * (j + 3) + 1)) := by
        ring_nf; nlinarith [Nat.zero_le j, Nat.zero_le (j^2), Nat.zero_le (j^3)]
      have hmm : ((j + 3) * (j + 3) * (j + 3) + 1) * ((j + 3) * (j + 3) * (j + 3) + 1) ≤ m * m :=
        Nat.mul_le_mul hm hm
      omega
  · exact Nat.zero_le _

/-- INTERNAL: exact auxiliary count of one multipartite level: used vertices `v_w`, part
variables `z_k`, the `AMO'` copies and the `GPE2` copy.
TEXLINE: main.tex:357, 365 -/
theorem meAux_eq {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : (meLevel h).auxCount =
    Fintype.card (UsedVertex h) + p + ∑ k : Fin p, (AMOInd (partVertices h k).length).auxCount
      + (GPE2 p).auxCount := by
  simp only [Enc.auxCount, meLevel]
  show Fintype.card (UsedVertex h ⊕ Fin p ⊕
    (Σ k : Fin p, (AMOInd (partVertices h k).length).Aux) ⊕ (GPE2 p).Aux) = _
  simp [Fintype.card_sum, Fintype.card_sigma]; ring

/-- INTERNAL: at most `pq` vertices are used. -/
theorem usedVertex_card_le {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    Fintype.card (UsedVertex h) ≤ p * q := by
  calc Fintype.card (UsedVertex h) ≤ Fintype.card (Vertex p q) := Fintype.card_subtype_le _
    _ = p * q := by simp

/-- INTERNAL: the `p` copies of `AMO'` together have at most `6p⌈√q⌉` auxiliaries
(the paper's `p · O(√q)`, main.tex:365). -/
theorem amoSum_le {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    ∑ k : Fin p, (AMOInd (partVertices h k).length).auxCount ≤ p * (6 * ceilSqrt q) := by
  calc ∑ k : Fin p, (AMOInd (partVertices h k).length).auxCount
      ≤ ∑ _k : Fin p, 6 * ceilSqrt q := by
        apply Finset.sum_le_sum
        intro k _
        refine (amoIndAux_le _).trans (Nat.mul_le_mul_left _ (ceilSqrt_mono ?_))
        unfold partVertices
        exact (List.length_filterMap_le _ _).trans (by simp)
    _ = p * (6 * ceilSqrt q) := by simp

/-- INTERNAL: the vertex list has no duplicates. -/
theorem vertexList_nodup (p q : ℕ) : (vertexList p q).Nodup :=
  (List.nodup_finRange p).product (List.nodup_finRange q)

/-- INTERNAL: every cross-part edge is listed once. -/
theorem crossEdges_nodup (p q : ℕ) : (crossEdges p q).Nodup := by
  unfold crossEdges
  rw [List.nodup_flatMap]
  constructor
  · intro u _
    exact ((vertexList_nodup p q).filter _).map (fun a b hab => by simpa using hab)
  · refine (vertexList_nodup p q).imp ?_
    intro u u' huu' e he he'
    simp only [List.mem_map] at he he'
    obtain ⟨w, -, rfl⟩ := he
    obtain ⟨w', -, hw'⟩ := he'
    exact huu' (congrArg Prod.fst hw').symm

/-- INTERNAL: a listed edge `(u, w)` has `u` in an earlier part than `w`. -/
theorem crossEdges_lt {p q : ℕ} {e : Vertex p q × Vertex p q} (he : e ∈ crossEdges p q) :
    e.1.1 < e.2.1 := by
  unfold crossEdges at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨u, -, w, ⟨-, hw⟩, rfl⟩ := he
  exact hw

/-- INTERNAL: the edge assigned to an input is ordered by part. -/
theorem edgeOf_lt {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (a : Fin n) :
    (edgeOf h a).1.1 < (edgeOf h a).2.1 :=
  crossEdges_lt (List.get_mem _ _)

/-- INTERNAL: distinct inputs get distinct edges (main.tex:355, "distinct edges"). -/
theorem edgeOf_injective {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    Function.Injective (edgeOf h) := by
  intro a b hab
  unfold edgeOf at hab
  rw [(crossEdges_nodup p q).get_inj_iff] at hab
  exact Fin.castLE_injective h hab

/-- INTERNAL: `n` distinct edges among `N` used vertices force `2n ≤ N²`; this gives the
lower bound `N ≥ √(2n)` that the two-sided count needs (not argued in the paper). -/
theorem two_mul_le_usedVertex_sq {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    2 * n ≤ Fintype.card (UsedVertex h) * Fintype.card (UsedVertex h) := by
  let F : Fin n ⊕ Fin n → UsedVertex h × UsedVertex h := fun x =>
    match x with
    | Sum.inl a => (⟨(edgeOf h a).1, a, Or.inl rfl⟩, ⟨(edgeOf h a).2, a, Or.inr rfl⟩)
    | Sum.inr a => (⟨(edgeOf h a).2, a, Or.inr rfl⟩, ⟨(edgeOf h a).1, a, Or.inl rfl⟩)
  have hF : Function.Injective F := by
    rintro (a | a) (b | b) hab
    · simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at hab
      exact congrArg Sum.inl (edgeOf_injective h (Prod.ext hab.1 hab.2))
    · simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at hab
      have h1 := edgeOf_lt h a
      have h2 := edgeOf_lt h b
      rw [hab.1, hab.2] at h1
      exact absurd (h1.trans h2) (lt_irrefl _)
    · simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at hab
      have h1 := edgeOf_lt h a
      have h2 := edgeOf_lt h b
      rw [hab.1, hab.2] at h1
      exact absurd (h1.trans h2) (lt_irrefl _)
    · simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at hab
      exact congrArg Sum.inr (edgeOf_injective h (Prod.ext hab.2 hab.1))
  have := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_sum, Fintype.card_prod, two_mul] using this

/-- INTERNAL: pointwise two-sided bound `|auxCount (ME n) − √(2n)| ≤ 100 n^{1/3}` for
`n ≥ 1`.
TEXLINE: main.tex:365 -/
theorem aux_bound (n : ℕ) (hn : 1 ≤ n) :
    |((ME n).auxCount : ℝ) - Real.sqrt (2 * (n : ℝ))| ≤ 100 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have h := Analysis.edge_capacity_proof n
  rw [show ME n = meLevel h from dif_pos h, meAux_eq]
  set p := parts n with hp
  set q := partSize n with hq
  set N := Fintype.card (UsedVertex h)
  set S := ∑ k : Fin p, (AMOInd (partVertices h k).length).auxCount
  set G := (GPE2 p).auxCount
  have hN := usedVertex_card_le h
  have hN2 := two_mul_le_usedVertex_sq h
  have hS := amoSum_le h
  have hG := gpeAux_le p
  -- real parameters
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with ht
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have ht2 : t ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have ht6 : t ^ 6 = (n : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  set r : ℝ := Real.sqrt 2 with hr
  have hr1 : 1 < r := Real.one_lt_sqrt_two
  have hr2 : r < 3 / 2 := Real.sqrt_two_lt_three_halves
  have hsq : Real.sqrt (2 * (n : ℝ)) = r * t ^ 3 := by
    rw [Real.sqrt_mul (by norm_num), ← ht6, show t ^ 6 = (t ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  -- p < t + 2
  have hpR : (p : ℝ) < t + 2 := by
    rw [hp, Analysis.parts_eq_paper_proof n]
    push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t by positivity)
    rw [ht] at this ⊢; linarith
  -- q < r t² + 1
  have hqR : (q : ℝ) < r * t ^ 2 + 1 := by
    rw [hq, Analysis.partSize_eq_paper_proof n, ht2]
    exact Nat.ceil_lt_add_one (by positivity)
  -- ⌈√q⌉ ≤ 2t + 1
  have hcR : (ceilSqrt q : ℝ) ≤ 2 * t + 1 := by
    rw [Analysis.ceilSqrt_eq_paper_proof q]
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (q : ℝ))
    have h2 : Real.sqrt (q : ℝ) ≤ 2 * t := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  -- cast the natural-number facts
  have hNR : (N : ℝ) ≤ (p : ℝ) * q := by exact_mod_cast hN
  have hN2R : 2 * (n : ℝ) ≤ (N : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hN2
  have hSR : (S : ℝ) ≤ (p : ℝ) * (6 * ceilSqrt q) := by exact_mod_cast hS
  have hGR : (G : ℝ) ≤ 3 * ((p : ℝ) * p) := by exact_mod_cast hG
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hc0 : (0 : ℝ) ≤ ceilSqrt q := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  -- lower bound: √(2n) ≤ N
  have hlow : Real.sqrt (2 * (n : ℝ)) ≤ N := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]; exact hN2R
  -- upper bound pieces
  have hpq : (p : ℝ) * q ≤ (t + 2) * (r * t ^ 2 + 1) :=
    mul_le_mul hpR.le hqR.le hq0 (by positivity)
  have hpc : (p : ℝ) * (6 * ceilSqrt q) ≤ (t + 2) * (6 * (2 * t + 1)) :=
    mul_le_mul hpR.le (by linarith) (by positivity) (by positivity)
  have hpp : (p : ℝ) * p ≤ (t + 2) * (t + 2) :=
    mul_le_mul hpR.le hpR.le hp0 (by positivity)
  have hrt : r * t ^ 2 ≤ 3 / 2 * t ^ 2 := by nlinarith [sq_nonneg t]
  rw [← ht2]
  push_cast
  rw [abs_le]
  constructor
  · nlinarith
  · rw [hsq]
    nlinarith

end Formalization7KrapivinSat26Cnf.Analysis.MEAuxCount

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.multipartite_aux`; its statement is fixed by the proof charter.
PAPER: main.tex:365 (auxiliary-variable count in the proof of thm:am1; claim at main.tex:196) -/
theorem Formalization7KrapivinSat26Cnf.Analysis.multipartite_aux_proof (hprior : Prior) : (fun n : ℕ => ((Formalization7KrapivinSat26Cnf.Program.ME n).auxCount : ℝ) - Real.sqrt (2 * (n : ℝ))) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) := by
  refine Asymptotics.IsBigO.of_bound 100 (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact Formalization7KrapivinSat26Cnf.Analysis.MEAuxCount.aux_bound n hn

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `multipartite_aux_proof` closed with local count lemmas (two-sided, via `2n ≤ N²`)
-/
