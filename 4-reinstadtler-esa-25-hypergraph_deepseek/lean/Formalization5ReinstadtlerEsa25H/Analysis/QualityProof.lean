import Formalization5ReinstadtlerEsa25H.Model.Prior
import Formalization5ReinstadtlerEsa25H.Model.Program
import Formalization5ReinstadtlerEsa25H.Analysis.MatchingProof
import Formalization5ReinstadtlerEsa25H.Meta.ModelClosure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proof-side owner for the quality lemma

This file proves

`W wt Mstar ≤ (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) * W wt (run edge wt alpha stream).M`

for every matching `Mstar` of stream edges, following the author's invariant plan
rather than the paper's trail-and-charge proof (paper.tex:707-759).  The two
invariants maintained over prefixes `p` are

* `I1`: `alpha * W wt s.D ≤ W wt s.M`;
* `I2`: `W wt (Mstar ∩ p.toFinset) ≤
     (1 + alpha) * (∑_{c ∈ s.M} |edge c ∩ A p| * wt c + (d - 1) * W wt s.D)`

where `A p` is the vertex set of the seen edges of `Mstar`.  The paper's charging
case split at paper.tex:732-733 misses an optimal edge inserted and later
replaced, and its `t ∩ e` attribution at paper.tex:744-746 can be vacuous; the
invariant `I2` covers all four step cases instead.  The final summation is
paper.tex:747-754.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Formalization5ReinstadtlerEsa25H.Analysis

open Formalization5ReinstadtlerEsa25H

/-- INTERNAL: `A p`, the set of vertices of the edges of `Mstar` that have been
seen in the prefix `p` (author instruction; paper's charging scheme, paper.tex:737). -/
def Aseen {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (p : List I) (Mstar : Finset I) : Finset V :=
  (p.toFinset ∩ Mstar).biUnion edge

/-- INTERNAL: the right-hand side potential of invariant `I2`: the seen-`Mstar`
accounting term plus the `(d - 1) * W(D)` slack (author instruction). -/
def chargeSum {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (wt : I → ℝ) (d : ℕ) (p : List I) (Mstar : Finset I)
    (s : State I) : ℝ :=
  (∑ c ∈ s.M, (((edge c ∩ Aseen edge p Mstar).card : ℕ) : ℝ) * wt c) +
    (((d : ℝ) - 1) * W wt s.D)

/-- INTERNAL: the prefix invariant maintained by the run: `I1`, `I2`, and the
containment, disjointness and matching side conditions needed to step them. -/
structure Inv {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ) (Mstar : Finset I)
    (p : List I) (s : State I) : Prop where
  hI1 : alpha * W wt s.D ≤ W wt s.M
  hI2 : W wt (Mstar ∩ p.toFinset) ≤ (1 + alpha) * chargeSum edge wt d p Mstar s
  hDsub : s.D ⊆ p.toFinset
  hMsub : s.M ⊆ p.toFinset
  hdisj : Disjoint s.M s.D
  hMatching : PairwiseDisjoint edge s.M

/-! ## Elementary facts about `W` -/

lemma W_nonneg {I : Type} (wt : I → ℝ) (hw : ∀ i, 0 < wt i) (S : Finset I) :
    0 ≤ W wt S :=
  Finset.sum_nonneg (fun i _ => le_of_lt (hw i))

lemma W_mono {I : Type} (wt : I → ℝ) (hw : ∀ i, 0 < wt i) {S T : Finset I}
    (h : S ⊆ T) : W wt S ≤ W wt T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => le_of_lt (hw i))

lemma W_empty {I : Type} (wt : I → ℝ) : W wt (∅ : Finset I) = 0 := by
  simp [W]

lemma W_insert {I : Type} [DecidableEq I] (wt : I → ℝ) (a : I) (S : Finset I)
    (ha : a ∉ S) : W wt (insert a S) = wt a + W wt S := by
  simp only [W]
  rw [Finset.sum_insert ha]

lemma W_union {I : Type} [DecidableEq I] (wt : I → ℝ) {S T : Finset I}
    (h : Disjoint S T) : W wt (S ∪ T) = W wt S + W wt T := by
  simp only [W]
  rw [Finset.sum_union h]

lemma W_sdiff {I : Type} [DecidableEq I] (wt : I → ℝ) {S T : Finset I}
    (h : S ⊆ T) : W wt (T \ S) + W wt S = W wt T := by
  simp only [W]
  rw [Finset.sum_sdiff h]

/-! ## Membership in `Aseen` -/

lemma mem_Aseen {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (p : List I) (Mstar : Finset I) {v : V} :
    v ∈ Aseen edge p Mstar ↔ ∃ f ∈ p.toFinset ∩ Mstar, v ∈ edge f := by
  simp [Aseen, Finset.mem_biUnion]

/-- An edge of `Mstar` not yet seen is vertex-disjoint from `Aseen`. -/
lemma disjoint_edge_Aseen {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (Mstar : Finset I) (p : List I) {e : I}
    (hMstar : PairwiseDisjoint edge Mstar) (he : e ∈ Mstar) (hep : e ∉ p.toFinset) :
    Disjoint (edge e) (Aseen edge p Mstar) := by
  rw [Finset.disjoint_left]
  intro v hv hvA
  rw [mem_Aseen] at hvA
  obtain ⟨f, hf, hvf⟩ := hvA
  rw [Finset.mem_inter] at hf
  have hfe : f ≠ e := by
    intro h
    exact hep (h ▸ hf.1)
  exact (Finset.disjoint_left.mp (hMstar f hf.2 e he hfe)) hvf hv

lemma toFinset_append_singleton {I : Type} [DecidableEq I] (p : List I) (e : I) :
    (p ++ [e]).toFinset = p.toFinset ∪ {e} := by
  rw [List.toFinset_append]
  simp

/-- When `e ∈ Mstar` has not been seen, `Aseen` grows by exactly `edge e`. -/
lemma Aseen_succ_of_mem {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (p : List I) (Mstar : Finset I) {e : I}
    (he : e ∈ Mstar) :
    Aseen edge (p ++ [e]) Mstar = Aseen edge p Mstar ∪ edge e := by
  have htf : (p ++ [e]).toFinset = p.toFinset ∪ {e} := toFinset_append_singleton p e
  ext v
  rw [Finset.mem_union, mem_Aseen, mem_Aseen]
  constructor
  · rintro ⟨f, hf, hv⟩
    rw [htf, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton] at hf
    obtain ⟨hfp | hfe, hfM⟩ := hf
    · exact Or.inl ⟨f, Finset.mem_inter.mpr ⟨hfp, hfM⟩, hv⟩
    · exact Or.inr (hfe ▸ hv)
  · rintro (⟨f, hf, hv⟩ | hv)
    · rw [Finset.mem_inter] at hf
      refine ⟨f, ?_, hv⟩
      rw [htf, Finset.mem_inter]
      exact ⟨Finset.mem_union_left _ hf.1, hf.2⟩
    · refine ⟨e, ?_, hv⟩
      rw [htf, Finset.mem_inter]
      exact ⟨Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl), he⟩

/-- When `e ∉ Mstar`, `Aseen` is unchanged by seeing `e`. -/
lemma Aseen_succ_of_not_mem {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (p : List I) (Mstar : Finset I) {e : I}
    (he : e ∉ Mstar) :
    Aseen edge (p ++ [e]) Mstar = Aseen edge p Mstar := by
  have htf : (p ++ [e]).toFinset = p.toFinset ∪ {e} := toFinset_append_singleton p e
  have hsingle : ({e} : Finset I) ∩ Mstar = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty]
    rw [Finset.disjoint_left]
    intro x hx hxM
    rw [Finset.mem_singleton] at hx
    exact he (hx ▸ hxM)
  unfold Aseen
  rw [htf, Finset.union_inter_distrib_right, hsingle, Finset.union_empty]

/-- `edge c ∩ A` misses at least the vertex `v ∈ edge c`, so it has at most
`d - 1` vertices when `v ∉ A` and `|edge c| ≤ d`. -/
lemma card_inter_le_pred_of_not_mem {V I : Type} [DecidableEq V]
    (edge : I → Finset V) (c : I) (v : V) (A : Finset V) (d : ℕ)
    (hv : v ∈ edge c) (hvA : v ∉ A) (hcardc : (edge c).card ≤ d) :
    (edge c ∩ A).card ≤ d - 1 := by
  have hsub : edge c ∩ A ⊆ (edge c).erase v := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_erase]
    exact ⟨by rintro rfl; exact hvA hx.2, hx.1⟩
  calc (edge c ∩ A).card ≤ ((edge c).erase v).card := Finset.card_le_card hsub
    _ = (edge c).card - 1 := Finset.card_erase_of_mem hv
    _ ≤ d - 1 := Nat.sub_le_sub_right hcardc 1

/-- If `c` meets `e`, then `edge c ∩ A` is controlled by the vertices of
`edge c ∩ edge e ∩ A` plus an extra `d - 1` (author instruction, replacing the
paper's unsound `t ∩ e` cut at paper.tex:744-746). -/
lemma card_inter_le_pred_add {V I : Type} [DecidableEq V]
    (edge : I → Finset V) (e c : I) (A : Finset V) (d : ℕ)
    (hcardc : (edge c).card ≤ d) (hmeet : (edge c ∩ edge e).Nonempty) :
    (edge c ∩ A).card ≤ (edge c ∩ edge e ∩ A).card + (d - 1) := by
  obtain ⟨v, hv⟩ := hmeet
  rw [Finset.mem_inter] at hv
  have hsub : edge c ∩ A ⊆ (edge c ∩ edge e ∩ A) ∪ (edge c \ edge e) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    by_cases hxe : x ∈ edge e
    · rw [Finset.mem_union]
      left
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, hxe⟩, hx.2⟩
    · rw [Finset.mem_union]
      right
      exact Finset.mem_sdiff.mpr ⟨hx.1, hxe⟩
  have hZ : (edge c \ edge e).card ≤ d - 1 := by
    have hsub2 : edge c \ edge e ⊆ (edge c).erase v := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_erase]
      exact ⟨by rintro rfl; exact hx.2 hv.2, hx.1⟩
    calc (edge c \ edge e).card ≤ ((edge c).erase v).card := Finset.card_le_card hsub2
      _ = (edge c).card - 1 := Finset.card_erase_of_mem hv.1
      _ ≤ d - 1 := Nat.sub_le_sub_right hcardc 1
  calc (edge c ∩ A).card ≤ ((edge c ∩ edge e ∩ A) ∪ (edge c \ edge e)).card :=
        Finset.card_le_card hsub
    _ ≤ (edge c ∩ edge e ∩ A).card + (edge c \ edge e).card := Finset.card_union_le _ _
    _ ≤ (edge c ∩ edge e ∩ A).card + (d - 1) := Nat.add_le_add_left hZ _

/-! ## Counting helpers for the step invariant -/

/-- INTERNAL: `|edge c ∩ A| ≤ d` as a real number, from `|edge c| ≤ d`. -/
lemma card_inter_cast_le {V I : Type} [DecidableEq V]
    (edge : I → Finset V) (A : Finset V) (c : I) (d : ℕ)
    (hcard : (edge c).card ≤ d) :
    (((edge c ∩ A).card : ℕ) : ℝ) ≤ (d : ℝ) := by
  have h : (edge c ∩ A).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_left).trans hcard
  exact_mod_cast h

/-- INTERNAL: the first summand of `chargeSum` is at most `d * W(M)`, since each
edge has at most `d` vertices and `A` only removes vertices. -/
lemma sum_card_mul_le_d_mul_W {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (wt : I → ℝ) (A : Finset V) (M : Finset I) (d : ℕ)
    (hcard : ∀ i, (edge i).card ≤ d) (hw : ∀ i, 0 < wt i) :
    (∑ c ∈ M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) ≤ (d : ℝ) * W wt M := by
  have h1 : (∑ c ∈ M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ ∑ c ∈ M, (d : ℝ) * wt c := by
    apply Finset.sum_le_sum
    intro c _
    have hle : (((edge c ∩ A).card : ℕ) : ℝ) ≤ (d : ℝ) :=
      card_inter_cast_le edge A c d (hcard c)
    have hw' : (0 : ℝ) ≤ wt c := le_of_lt (hw c)
    nlinarith [hle, hw']
  calc (∑ c ∈ M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ ∑ c ∈ M, (d : ℝ) * wt c := h1
    _ = (d : ℝ) * W wt M := by rw [W, Finset.mul_sum]

/-- INTERNAL: the number of vertices of `A` covered by the conflict edges, and
lying inside `edge e`, is at most `|edge e ∩ A|`.  This is the disjointness
count replacing the paper's unsound `t ∩ e` cut at paper.tex:744-746. -/
lemma sum_card_inter_edge_le_card {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (e : I) (A : Finset V) (M C : Finset I)
    (hC : C ⊆ M) (hM : PairwiseDisjoint edge M) :
    (∑ c ∈ C, ((edge c ∩ edge e ∩ A).card : ℕ)) ≤ (edge e ∩ A).card := by
  have hdisj : ((C : Finset I) : Set I).PairwiseDisjoint (fun c => edge c ∩ edge e ∩ A) := by
    intro a ha b hb hab
    have hMa : a ∈ M := hC ha
    have hMb : b ∈ M := hC hb
    have hd : Disjoint (edge a) (edge b) := hM a hMa b hMb hab
    refine Disjoint.mono ?_ ?_ hd
    · intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact hx.1.1
    · intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact hx.1.1
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨c, _, hxc⟩ := hx
  rw [Finset.mem_inter] at hxc ⊢
  exact ⟨(Finset.mem_inter.mp hxc.1).2, hxc.2⟩

/-- INTERNAL: a conflict edge that meets an unseen `Mstar` edge gains at least
one new vertex of `A` when that edge arrives. -/
lemma card_inter_union_ge_succ {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (e c : I) (A : Finset V)
    (hAe : edge e ∩ A = ∅) (hmeet : (edge c ∩ edge e).Nonempty) :
    (edge c ∩ A).card + 1 ≤ (edge c ∩ (A ∪ edge e)).card := by
  have hdisj : Disjoint (edge c ∩ A) (edge c ∩ edge e) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_inter] at hx hx2
    have hmem : x ∈ edge e ∩ A := Finset.mem_inter.mpr ⟨hx2.2, hx.2⟩
    rw [hAe] at hmem
    simp at hmem
  have hunion : edge c ∩ (A ∪ edge e) = (edge c ∩ A) ∪ (edge c ∩ edge e) :=
    Finset.inter_union_distrib_left _ _ _
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hpos : 0 < (edge c ∩ edge e).card := Finset.card_pos.mpr hmeet
  omega

/-- INTERNAL: a conflicting edge does not meet `e`, so its intersection with
`A ∪ edge e` is the same as with `A`. -/
lemma inter_union_of_inter_empty {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (c : I) (A : Finset V) {e : I}
    (h : edge c ∩ edge e = ∅) :
    edge c ∩ (A ∪ edge e) = edge c ∩ A := by
  rw [Finset.inter_union_distrib_left, h, Finset.union_empty]

/-- INTERNAL: for an unseen `Mstar` edge `e`, `edge e ∩ (A ∪ edge e) = edge e`. -/
lemma inter_union_self_of_inter_empty {V I : Type} [DecidableEq V]
    (edge : I → Finset V) (e : I) (A : Finset V) (h : edge e ∩ A = ∅) :
    edge e ∩ (A ∪ edge e) = edge e := by
  rw [Finset.inter_union_distrib_left, h, Finset.inter_self, Finset.empty_union]

/-- INTERNAL: an edge of the current matching that is not in the conflict set
does not meet the arriving edge. -/
lemma inter_eq_empty_of_not_mem_conflict {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (M : Finset I) {e c : I}
    (hcM : c ∈ M) (hcC : c ∉ conflict edge M e) :
    edge c ∩ edge e = ∅ := by
  rw [conflict, Finset.mem_filter] at hcC
  exact Finset.not_nonempty_iff_eq_empty.mp (fun hne => hcC ⟨hcM, hne⟩)

/-- INTERNAL: `I2` is preserved when the arriving edge is not in `Mstar` and is
rejected (the state is unchanged and `Aseen` does not move). -/
lemma I2_notmem_reject {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (p : List I) (s : State I) (e : I)
    (hInv : Inv edge wt alpha d Mstar p s) (heM : e ∉ Mstar) :
    W wt (Mstar ∩ (p ++ [e]).toFinset) ≤
      (1 + alpha) * chargeSum edge wt d (p ++ [e]) Mstar s := by
  have hfilt : Mstar ∩ (p ++ [e]).toFinset = Mstar ∩ p.toFinset := by
    rw [toFinset_append_singleton]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxM, hxp | hxe⟩
      · exact ⟨hxM, hxp⟩
      · exact absurd (hxe ▸ hxM) heM
    · rintro ⟨hxM, hxp⟩
      exact ⟨hxM, Or.inl hxp⟩
  have hCS : chargeSum edge wt d (p ++ [e]) Mstar s =
      chargeSum edge wt d p Mstar s := by
    rw [chargeSum, chargeSum, Aseen_succ_of_not_mem edge p Mstar heM]
  rw [hfilt, hCS]
  exact hInv.hI2

/-- INTERNAL: `I2` is preserved when the arriving edge is in `Mstar` and is
accepted.  The old within-`A` charge of the replaced edges is bounded by the
`(d-1)` slack, and `e` contributes its whole vertex set to `A`. -/
lemma I2_mem_accept {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (p : List I) (s : State I) (e : I)
    (hd : 1 ≤ d) (halpha : 0 < alpha) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d) (hw : ∀ i, 0 < wt i)
    (hInv : Inv edge wt alpha d Mstar p s) (hep : e ∉ p.toFinset)
    (hMstarPw : PairwiseDisjoint edge Mstar)
    (heM : e ∈ Mstar) (hacc : wt e ≥ (1 + alpha) * Phi wt edge s.M e) :
    W wt (Mstar ∩ (p ++ [e]).toFinset) ≤
      (1 + alpha) * chargeSum edge wt d (p ++ [e]) Mstar
        { M := (s.M \ conflict edge s.M e) ∪ {e}, D := s.D ∪ conflict edge s.M e } := by
  set C : Finset I := conflict edge s.M e with hCdef
  set A : Finset V := Aseen edge p Mstar with hAdef
  have hCsub : C ⊆ s.M := by rw [hCdef]; exact Finset.filter_subset _ _
  have hAeq : Aseen edge (p ++ [e]) Mstar = A ∪ edge e := by
    rw [hAdef]; exact Aseen_succ_of_mem edge p Mstar heM
  have hAeD : Disjoint (edge e) A := by
    rw [hAdef]; exact disjoint_edge_Aseen edge Mstar p hMstarPw heM hep
  have hAeI : edge e ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hAeD
  have heMnot : e ∉ s.M := fun h => hep (hInv.hMsub h)
  have haccW : wt e ≥ (1 + alpha) * W wt C := by
    have := hacc
    rw [Phi, ← hCdef] at this
    exact this
  have hfilt : Mstar ∩ (p ++ [e]).toFinset = insert e (Mstar ∩ p.toFinset) := by
    rw [toFinset_append_singleton]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨hxM, hxp | hxe⟩
      · exact Or.inr ⟨hxM, hxp⟩
      · exact Or.inl hxe
    · rintro (hxe | ⟨hxM, hxp⟩)
      · exact ⟨hxe ▸ heM, Or.inr hxe⟩
      · exact ⟨hxM, Or.inl hxp⟩
  have hnotin : e ∉ Mstar ∩ p.toFinset := by
    rw [Finset.mem_inter]; exact fun h => hep h.2
  have hWseen : W wt (Mstar ∩ (p ++ [e]).toFinset) =
      wt e + W wt (Mstar ∩ p.toFinset) := by
    rw [hfilt, W_insert wt e _ hnotin]
  have hWD : W wt (s.D ∪ C) = W wt s.D + W wt C := by
    apply W_union
    exact Disjoint.mono le_rfl hCsub hInv.hdisj.symm
  have hCS : chargeSum edge wt d (p ++ [e]) Mstar
        { M := (s.M \ C) ∪ {e}, D := s.D ∪ C }
      = (∑ c ∈ ((s.M \ C) ∪ {e}), (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c)
        + ((d : ℝ) - 1) * W wt (s.D ∪ C) := by
    rw [chargeSum, hAeq]
  have hdisjU : Disjoint (s.M \ C) {e} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_singleton] at hx2
    exact heMnot (hx2 ▸ hx.1)
  have hUnew : (∑ c ∈ ((s.M \ C) ∪ {e}),
        (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c)
      = (∑ c ∈ s.M \ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        + ((edge e).card : ℝ) * wt e := by
    rw [Finset.sum_union hdisjU, Finset.sum_singleton]
    congr 1
    · apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mem_sdiff] at hc
      have hinter : edge c ∩ edge e = ∅ := by
        have hcC : c ∉ C := hc.2
        rw [hCdef] at hcC
        exact inter_eq_empty_of_not_mem_conflict edge s.M hc.1 hcC
      rw [inter_union_of_inter_empty edge c A hinter]
    · rw [inter_union_self_of_inter_empty edge e A hAeI]
  have hUold : (∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      = (∑ c ∈ s.M \ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        + (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) :=
    (Finset.sum_sdiff hCsub).symm
  have hSC : (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ ((d : ℝ) - 1) * W wt C := by
    have h1 : (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        ≤ ∑ c ∈ C, (((d : ℝ) - 1) * wt c) := by
      apply Finset.sum_le_sum
      intro c hc
      have hcmeet : (edge c ∩ edge e).Nonempty := by
        have hc' : c ∈ conflict edge s.M e := by rwa [hCdef] at hc
        exact (Finset.mem_filter.mp hc').2
      obtain ⟨v, hv⟩ := hcmeet
      rw [Finset.mem_inter] at hv
      have hvA : v ∉ A := fun hva => (Finset.disjoint_left.mp hAeD) hv.2 hva
      have hcardle : (edge c ∩ A).card ≤ d - 1 :=
        card_inter_le_pred_of_not_mem edge c v A d hv.1 hvA (hcard c)
      have hcast : (((edge c ∩ A).card : ℕ) : ℝ) ≤ ((d : ℝ) - 1) := by
        have h : (((edge c ∩ A).card : ℕ) : ℝ) ≤ (((d - 1 : ℕ)) : ℝ) :=
          Nat.cast_le.mpr hcardle
        rw [Nat.cast_sub hd] at h
        simp only [Nat.cast_one] at h
        exact h
      have hw' : (0 : ℝ) ≤ wt c := le_of_lt (hw c)
      nlinarith [hcast, hw']
    calc (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        ≤ ∑ c ∈ C, (((d : ℝ) - 1) * wt c) := h1
      _ = ((d : ℝ) - 1) * W wt C := by rw [W, Finset.mul_sum]
  have hI2old : W wt (Mstar ∩ p.toFinset)
      ≤ (1 + alpha) * ((∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
          + ((d : ℝ) - 1) * W wt s.D) := by
    have := hInv.hI2
    rw [chargeSum, ← hAdef] at this
    exact this
  have hSe : (1 : ℝ) ≤ ((edge e).card : ℝ) := by
    have hpos : 0 < (edge e).card := Finset.card_pos.mpr (hne e)
    have h1 : 1 ≤ (edge e).card := hpos
    exact_mod_cast h1
  rw [hUold] at hI2old
  rw [hWseen, hCS, hUnew, hWD]
  have hnn : (0 : ℝ) ≤ 1 + alpha := by linarith
  have hSC' : (1 + alpha) * (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ (1 + alpha) * (((d : ℝ) - 1) * W wt C) :=
    mul_le_mul_of_nonneg_left hSC hnn
  have hSE' : wt e ≤ (1 + alpha) * (((edge e).card : ℝ) * wt e) := by
    have hwpos : 0 < wt e := hw e
    have hcard0 : (0 : ℝ) ≤ ((edge e).card : ℝ) := by positivity
    have hc1 : (1 : ℝ) ≤ (1 + alpha) * ((edge e).card : ℝ) := by
      nlinarith [hSe, halpha, mul_nonneg (le_of_lt halpha) hcard0]
    have hmul := mul_le_mul_of_nonneg_right hc1 (le_of_lt hwpos)
    nlinarith [hmul]
  nlinarith [hI2old, hSC', hSE']

/-- INTERNAL: `I2` is preserved when the arriving edge is in `Mstar` and is
rejected.  The new vertices of `A` contributed by `e` cover the weight of the
conflict set, which dominates `wt e` at rejection. -/
lemma I2_mem_reject {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (p : List I) (s : State I) (e : I)
    (halpha : 0 < alpha) (hw : ∀ i, 0 < wt i)
    (hInv : Inv edge wt alpha d Mstar p s) (hep : e ∉ p.toFinset)
    (hMstarPw : PairwiseDisjoint edge Mstar)
    (heM : e ∈ Mstar) (hrej : ¬ (wt e ≥ (1 + alpha) * Phi wt edge s.M e)) :
    W wt (Mstar ∩ (p ++ [e]).toFinset) ≤
      (1 + alpha) * chargeSum edge wt d (p ++ [e]) Mstar s := by
  set C : Finset I := conflict edge s.M e with hCdef
  set A : Finset V := Aseen edge p Mstar with hAdef
  have hCsub : C ⊆ s.M := by rw [hCdef]; exact Finset.filter_subset _ _
  have hAeq : Aseen edge (p ++ [e]) Mstar = A ∪ edge e := by
    rw [hAdef]; exact Aseen_succ_of_mem edge p Mstar heM
  have hAeD : Disjoint (edge e) A := by
    rw [hAdef]; exact disjoint_edge_Aseen edge Mstar p hMstarPw heM hep
  have hAeI : edge e ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hAeD
  have hlt : wt e < (1 + alpha) * W wt C := by
    have := (not_le.mp hrej)
    rw [Phi, ← hCdef] at this
    exact this
  have hfilt : Mstar ∩ (p ++ [e]).toFinset = insert e (Mstar ∩ p.toFinset) := by
    rw [toFinset_append_singleton]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨hxM, hxp | hxe⟩
      · exact Or.inr ⟨hxM, hxp⟩
      · exact Or.inl hxe
    · rintro (hxe | ⟨hxM, hxp⟩)
      · exact ⟨hxe ▸ heM, Or.inr hxe⟩
      · exact ⟨hxM, Or.inl hxp⟩
  have hnotin : e ∉ Mstar ∩ p.toFinset := by
    rw [Finset.mem_inter]; exact fun h => hep h.2
  have hWseen : W wt (Mstar ∩ (p ++ [e]).toFinset) =
      wt e + W wt (Mstar ∩ p.toFinset) := by
    rw [hfilt, W_insert wt e _ hnotin]
  have hCS : chargeSum edge wt d (p ++ [e]) Mstar s
      = (∑ c ∈ s.M, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c)
        + ((d : ℝ) - 1) * W wt s.D := by
    rw [chargeSum, hAeq]
  have hUgain : (∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) + W wt C
      ≤ (∑ c ∈ s.M, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c) := by
    have hsplitNew : (∑ c ∈ s.M, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c)
        = (∑ c ∈ s.M \ C, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c)
          + (∑ c ∈ C, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c) :=
      (Finset.sum_sdiff hCsub).symm
    have hsplitOld : (∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        = (∑ c ∈ s.M \ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
          + (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) :=
      (Finset.sum_sdiff hCsub).symm
    have hleft : (∑ c ∈ s.M \ C, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c)
        = (∑ c ∈ s.M \ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mem_sdiff] at hc
      have hinter : edge c ∩ edge e = ∅ := by
        have hcC : c ∉ C := hc.2
        rw [hCdef] at hcC
        exact inter_eq_empty_of_not_mem_conflict edge s.M hc.1 hcC
      rw [inter_union_of_inter_empty edge c A hinter]
    have hright : (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) + (∑ c ∈ C, wt c)
        ≤ (∑ c ∈ C, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c) := by
      have hpoint : ∀ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c + wt c
          ≤ (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c := by
        intro c hc
        have hmeet : (edge c ∩ edge e).Nonempty := by
          have hc' : c ∈ conflict edge s.M e := by rwa [hCdef] at hc
          exact (Finset.mem_filter.mp hc').2
        have hcardg := card_inter_union_ge_succ edge e c A hAeI hmeet
        have hcast : ((edge c ∩ A).card : ℝ) + 1
            ≤ ((edge c ∩ (A ∪ edge e)).card : ℝ) := by
          have h : (((edge c ∩ A).card + 1 : ℕ) : ℝ)
              ≤ (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcardg
          push_cast at h
          exact h
        have hw' : (0 : ℝ) ≤ wt c := le_of_lt (hw c)
        have hmul := mul_le_mul_of_nonneg_right hcast hw'
        nlinarith [hmul]
      have hsum := Finset.sum_le_sum hpoint
      rw [Finset.sum_add_distrib] at hsum
      exact hsum
    have hWC : (∑ c ∈ C, wt c) = W wt C := rfl
    linarith [hsplitNew, hsplitOld, hleft, hright, hWC]
  have hI2old : W wt (Mstar ∩ p.toFinset)
      ≤ (1 + alpha) * ((∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
          + ((d : ℝ) - 1) * W wt s.D) := by
    have := hInv.hI2
    rw [chargeSum, ← hAdef] at this
    exact this
  rw [hWseen, hCS]
  have hnn : (0 : ℝ) ≤ 1 + alpha := by linarith
  have hUgain' : (1 + alpha) * ((∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) + W wt C)
      ≤ (1 + alpha) * (∑ c ∈ s.M, (((edge c ∩ (A ∪ edge e)).card : ℕ) : ℝ) * wt c) :=
    mul_le_mul_of_nonneg_left hUgain hnn
  nlinarith [hI2old, hUgain', hlt]

/-- INTERNAL: `I2` is preserved when the arriving edge is not in `Mstar` and is
accepted.  The old matching is replaced by `(M \ C) ∪ {e}`; the charges of the
conflict set are absorbed by the new edge's vertices in `A` together with the
`(d-1)` slack for each replaced edge. -/
lemma I2_notmem_accept {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (p : List I) (s : State I) (e : I)
    (hd : 1 ≤ d) (halpha : 0 < alpha)
    (hcard : ∀ i, (edge i).card ≤ d) (hw : ∀ i, 0 < wt i)
    (hInv : Inv edge wt alpha d Mstar p s) (hep : e ∉ p.toFinset)
    (heM : e ∉ Mstar) (hacc : wt e ≥ (1 + alpha) * Phi wt edge s.M e) :
    W wt (Mstar ∩ (p ++ [e]).toFinset) ≤
      (1 + alpha) * chargeSum edge wt d (p ++ [e]) Mstar
        { M := (s.M \ conflict edge s.M e) ∪ {e}, D := s.D ∪ conflict edge s.M e } := by
  set C : Finset I := conflict edge s.M e with hCdef
  set A : Finset V := Aseen edge p Mstar with hAdef
  have hCsub : C ⊆ s.M := by rw [hCdef]; exact Finset.filter_subset _ _
  have hAeq : Aseen edge (p ++ [e]) Mstar = A := by
    rw [hAdef]; exact Aseen_succ_of_not_mem edge p Mstar heM
  have haccW : wt e ≥ (1 + alpha) * W wt C := by
    have := hacc
    rw [Phi, ← hCdef] at this
    exact this
  have hfilt : Mstar ∩ (p ++ [e]).toFinset = Mstar ∩ p.toFinset := by
    rw [toFinset_append_singleton]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxM, hxp | hxe⟩
      · exact ⟨hxM, hxp⟩
      · exact absurd (hxe ▸ hxM) heM
    · rintro ⟨hxM, hxp⟩
      exact ⟨hxM, Or.inl hxp⟩
  have hWseen : W wt (Mstar ∩ (p ++ [e]).toFinset) = W wt (Mstar ∩ p.toFinset) := by
    rw [hfilt]
  have hSC : (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ ((d : ℝ) - 1) * W wt C + (((edge e ∩ A).card : ℕ) : ℝ) * wt e := by
    have hstep1 : (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        ≤ (∑ c ∈ C,
            ((((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) + ((d : ℝ) - 1)) * wt c) := by
      apply Finset.sum_le_sum
      intro c hc
      have hmeet : (edge c ∩ edge e).Nonempty := by
        have hc' : c ∈ conflict edge s.M e := by rwa [hCdef] at hc
        exact (Finset.mem_filter.mp hc').2
      have hcardle : (edge c ∩ A).card ≤ (edge c ∩ edge e ∩ A).card + (d - 1) :=
        card_inter_le_pred_add edge e c A d (hcard c) hmeet
      have hcast : (((edge c ∩ A).card : ℕ) : ℝ)
          ≤ (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) + ((d : ℝ) - 1) := by
        have h : (((edge c ∩ A).card : ℕ) : ℝ)
            ≤ ((((edge c ∩ edge e ∩ A).card + (d - 1) : ℕ)) : ℝ) :=
          Nat.cast_le.mpr hcardle
        push_cast at h
        rw [Nat.cast_sub hd] at h
        simp only [Nat.cast_one] at h
        exact h
      have hw' : (0 : ℝ) ≤ wt c := le_of_lt (hw c)
      have hmul := mul_le_mul_of_nonneg_right hcast hw'
      nlinarith [hmul]
    have hstep2 : (∑ c ∈ C,
          ((((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) + ((d : ℝ) - 1)) * wt c)
        = (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c)
          + ((d : ℝ) - 1) * W wt C := by
      calc (∑ c ∈ C, ((((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) + ((d : ℝ) - 1)) * wt c)
          = ∑ c ∈ C, ((((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c
              + ((d : ℝ) - 1) * wt c) := by
            apply Finset.sum_congr rfl
            intro c _; ring
        _ = (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c)
              + ∑ c ∈ C, ((d : ℝ) - 1) * wt c := Finset.sum_add_distrib
        _ = (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c)
              + ((d : ℝ) - 1) * W wt C := by rw [W, Finset.mul_sum]
    have hstep3 : (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c)
        ≤ (((edge e ∩ A).card : ℕ) : ℝ) * wt e := by
      have hcardle_nat := sum_card_inter_edge_le_card edge e A s.M C hCsub hInv.hMatching
      have hcardle : (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ))
          ≤ (((edge e ∩ A).card : ℕ) : ℝ) := by
        have h : (((∑ c ∈ C, (edge c ∩ edge e ∩ A).card : ℕ)) : ℝ)
            ≤ (((edge e ∩ A).card : ℕ) : ℝ) := Nat.cast_le.mpr hcardle_nat
        push_cast at h
        exact h
      calc (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c)
          ≤ ∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt e := by
            apply Finset.sum_le_sum
            intro c hc
            have hwcW : wt c ≤ W wt C :=
              Finset.single_le_sum (fun i _ => le_of_lt (hw i)) hc
            have hWnonneg : (0 : ℝ) ≤ W wt C := W_nonneg wt hw C
            have hprod : (0 : ℝ) ≤ alpha * W wt C :=
              mul_nonneg (le_of_lt halpha) hWnonneg
            have hwt : wt c ≤ wt e := by nlinarith [hwcW, haccW, hprod]
            have hnn : (0 : ℝ) ≤ (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hwt hnn
            nlinarith [hmul]
        _ = (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ)) * wt e := by
            rw [Finset.sum_mul]
        _ ≤ (((edge e ∩ A).card : ℕ) : ℝ) * wt e :=
            mul_le_mul_of_nonneg_right hcardle (le_of_lt (hw e))
    calc (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        ≤ (∑ c ∈ C,
            ((((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) + ((d : ℝ) - 1)) * wt c) := hstep1
      _ = (∑ c ∈ C, (((edge c ∩ edge e ∩ A).card : ℕ) : ℝ) * wt c)
            + ((d : ℝ) - 1) * W wt C := hstep2
      _ ≤ (((edge e ∩ A).card : ℕ) : ℝ) * wt e + ((d : ℝ) - 1) * W wt C := by
            linarith [hstep3]
      _ = ((d : ℝ) - 1) * W wt C + (((edge e ∩ A).card : ℕ) : ℝ) * wt e := by ring
  have hdisjU : Disjoint (s.M \ C) {e} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_singleton] at hx2
    exact (fun h => hep (hInv.hMsub h)) (hx2 ▸ hx.1)
  have hUnew : (∑ c ∈ ((s.M \ C) ∪ {e}), (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      = (∑ c ∈ s.M \ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        + (((edge e ∩ A).card : ℕ) : ℝ) * wt e := by
    rw [Finset.sum_union hdisjU, Finset.sum_singleton]
  have hUold : (∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      = (∑ c ∈ s.M \ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        + (∑ c ∈ C, (((edge c ∩ A).card : ℕ) : ℝ) * wt c) :=
    (Finset.sum_sdiff hCsub).symm
  have hUle : (∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ (∑ c ∈ ((s.M \ C) ∪ {e}), (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        + ((d : ℝ) - 1) * W wt C := by
    rw [hUnew, hUold]
    linarith [hSC]
  have hWD : W wt (s.D ∪ C) = W wt s.D + W wt C := by
    apply W_union
    exact Disjoint.mono le_rfl hCsub hInv.hdisj.symm
  have hI2old : W wt (Mstar ∩ p.toFinset)
      ≤ (1 + alpha) * ((∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
          + ((d : ℝ) - 1) * W wt s.D) := by
    have := hInv.hI2
    rw [chargeSum, ← hAdef] at this
    exact this
  have hCS : chargeSum edge wt d (p ++ [e]) Mstar
        { M := (s.M \ C) ∪ {e}, D := s.D ∪ C }
      = (∑ c ∈ ((s.M \ C) ∪ {e}), (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
        + ((d : ℝ) - 1) * W wt (s.D ∪ C) := by
    rw [chargeSum, hAeq]
  rw [hWseen, hCS, hWD]
  have hnn : (0 : ℝ) ≤ 1 + alpha := by linarith
  have hUle' : (1 + alpha) * (∑ c ∈ s.M, (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
      ≤ (1 + alpha) * ((∑ c ∈ ((s.M \ C) ∪ {e}), (((edge c ∩ A).card : ℕ) : ℝ) * wt c)
          + ((d : ℝ) - 1) * W wt C) :=
    mul_le_mul_of_nonneg_left hUle hnn
  nlinarith [hI2old, hUle']

/-- INTERNAL: `I1` is preserved on an accepting swap:
`alpha * (W(D) + W(C)) ≤ W(M) - W(C) + wt e` because `wt e ≥ (1+alpha) W(C)`. -/
lemma I1_step_accept {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (s : State I) (e : I)
    (hI1 : alpha * W wt s.D ≤ W wt s.M)
    (hdisj : Disjoint s.M s.D) (heMnot : e ∉ s.M)
    (hacc : wt e ≥ (1 + alpha) * Phi wt edge s.M e) :
    alpha * W wt (s.D ∪ conflict edge s.M e) ≤
      W wt ((s.M \ conflict edge s.M e) ∪ {e}) := by
  set C : Finset I := conflict edge s.M e with hCdef
  have hCsub : C ⊆ s.M := by rw [hCdef]; exact Finset.filter_subset _ _
  have haccW : wt e ≥ (1 + alpha) * W wt C := by
    have := hacc
    rw [Phi, ← hCdef] at this
    exact this
  have hWD : W wt (s.D ∪ C) = W wt s.D + W wt C := by
    apply W_union
    exact Disjoint.mono le_rfl hCsub hdisj.symm
  have hWM : W wt ((s.M \ C) ∪ {e}) = W wt (s.M \ C) + wt e := by
    have henot : e ∉ s.M \ C := fun h => heMnot (Finset.mem_sdiff.mp h).1
    rw [Finset.union_comm, ← Finset.insert_eq, W_insert wt e (s.M \ C) henot]
    ring
  have hsplit : W wt (s.M \ C) + W wt C = W wt s.M := W_sdiff wt hCsub
  rw [hWD, hWM]
  nlinarith [hI1, haccW, hsplit]

/-- INTERNAL: the disjointness side condition of `Inv` after an accepting swap. -/
lemma Inv_step_hdisj {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (p : List I) (s : State I) (e : I) (C : Finset I)
    (hCsub : C ⊆ s.M) (hdisj : Disjoint s.M s.D)
    (hDsub : s.D ⊆ p.toFinset) (hMsub : s.M ⊆ p.toFinset) (hep : e ∉ p.toFinset) :
    Disjoint ((s.M \ C) ∪ {e}) (s.D ∪ C) := by
  rw [Finset.disjoint_left]
  intro x hxM hxD
  rw [Finset.mem_union] at hxM hxD
  rcases hxM with hxM | hxe2
  · have hxMs : x ∈ s.M := (Finset.mem_sdiff.mp hxM).1
    have hxMC : x ∉ C := (Finset.mem_sdiff.mp hxM).2
    rcases hxD with hxD | hxC'
    · exact (Finset.disjoint_left.mp hdisj) hxMs hxD
    · exact hxMC hxC'
  · have hxe : x = e := Finset.mem_singleton.mp hxe2
    subst x
    rcases hxD with hxD | hxC'
    · exact hep (hDsub hxD)
    · exact (fun h => hep (hMsub h)) (hCsub hxC')

/-- INTERNAL: one `Program.step` preserves all fields of the prefix invariant
`Inv`.  The four cases (`e ∈ Mstar`/not, accepted/rejected) are discharged by the
three branch lemmas above; the side conditions and `I1` are direct set algebra. -/
lemma Inv_step {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (p : List I) (s : State I) (e : I)
    (hd : 1 ≤ d) (halpha : 0 < alpha) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d) (hw : ∀ i, 0 < wt i)
    (hInv : Inv edge wt alpha d Mstar p s) (hep : e ∉ p.toFinset)
    (hMstarPw : PairwiseDisjoint edge Mstar) :
    Inv edge wt alpha d Mstar (p ++ [e]) (Program.step edge wt alpha s e) := by
  set C : Finset I := conflict edge s.M e with hCdef
  have hCsub : C ⊆ s.M := by rw [hCdef]; exact Finset.filter_subset _ _
  have heMnot : e ∉ s.M := fun h => hep (hInv.hMsub h)
  have hpsub : p.toFinset ⊆ (p ++ [e]).toFinset := by
    rw [toFinset_append_singleton]
    exact Finset.subset_union_left
  by_cases heM : e ∈ Mstar
  · by_cases hacc : wt e ≥ (1 + alpha) * Phi wt edge s.M e
    · have hs' : Program.step edge wt alpha s e =
          { M := (s.M \ C) ∪ {e}, D := s.D ∪ C } := by
        rw [Program.step, if_pos hacc, ← hCdef]
      rw [hs']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hCdef] using
          I1_step_accept edge wt alpha s e hInv.hI1 hInv.hdisj heMnot hacc
      · simpa only [hCdef] using
          I2_mem_accept edge wt alpha d Mstar p s e hd halpha hne hcard hw hInv hep
            hMstarPw heM hacc
      · exact Finset.union_subset (hInv.hDsub.trans hpsub)
          (hCsub.trans (hInv.hMsub.trans hpsub))
      · apply Finset.union_subset
        · exact Finset.sdiff_subset.trans (hInv.hMsub.trans hpsub)
        · rw [Finset.singleton_subset_iff, toFinset_append_singleton]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self e)
      · exact Inv_step_hdisj edge p s e C hCsub hInv.hdisj hInv.hDsub hInv.hMsub hep
      · have h := step_pairwiseDisjoint edge wt alpha s e hInv.hMatching
        rwa [hs'] at h
    · have hs' : Program.step edge wt alpha s e = s := by
        rw [Program.step, if_neg hacc]
      rw [hs']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hInv.hI1
      · exact I2_mem_reject edge wt alpha d Mstar p s e halpha hw hInv hep hMstarPw heM hacc
      · exact hInv.hDsub.trans hpsub
      · exact hInv.hMsub.trans hpsub
      · exact hInv.hdisj
      · exact hInv.hMatching
  · by_cases hacc : wt e ≥ (1 + alpha) * Phi wt edge s.M e
    · have hs' : Program.step edge wt alpha s e =
          { M := (s.M \ C) ∪ {e}, D := s.D ∪ C } := by
        rw [Program.step, if_pos hacc, ← hCdef]
      rw [hs']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hCdef] using
          I1_step_accept edge wt alpha s e hInv.hI1 hInv.hdisj heMnot hacc
      · simpa only [hCdef] using
          I2_notmem_accept edge wt alpha d Mstar p s e hd halpha hcard hw hInv hep heM hacc
      · exact Finset.union_subset (hInv.hDsub.trans hpsub)
          (hCsub.trans (hInv.hMsub.trans hpsub))
      · apply Finset.union_subset
        · exact Finset.sdiff_subset.trans (hInv.hMsub.trans hpsub)
        · rw [Finset.singleton_subset_iff, toFinset_append_singleton]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self e)
      · exact Inv_step_hdisj edge p s e C hCsub hInv.hdisj hInv.hDsub hInv.hMsub hep
      · have h := step_pairwiseDisjoint edge wt alpha s e hInv.hMatching
        rwa [hs'] at h
    · have hs' : Program.step edge wt alpha s e = s := by
        rw [Program.step, if_neg hacc]
      rw [hs']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hInv.hI1
      · exact I2_notmem_reject edge wt alpha d Mstar p s e hInv heM
      · exact hInv.hDsub.trans hpsub
      · exact hInv.hMsub.trans hpsub
      · exact hInv.hdisj
      · exact hInv.hMatching

/-- INTERNAL: final `I2` estimate, combining the per-edge `d` bound on the
`A`-weighted sum with `I1`'s `alpha * W(D) ≤ W(M)` to obtain the paper's
constant `((d-1)/alpha + d)` (paper.tex:747-754). -/
lemma chargeSum_le {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (p : List I) (s : State I)
    (hI1 : alpha * W wt s.D ≤ W wt s.M)
    (hd : 1 ≤ d) (halpha : 0 < alpha)
    (hcard : ∀ i, (edge i).card ≤ d) (hw : ∀ i, 0 < wt i) :
    chargeSum edge wt d p Mstar s ≤ (((d : ℝ) - 1) / alpha + (d : ℝ)) * W wt s.M := by
  have hsum := sum_card_mul_le_d_mul_W edge wt (Aseen edge p Mstar) s.M d hcard hw
  have hWD : W wt s.D ≤ W wt s.M / alpha := by
    rw [le_div_iff₀ halpha, mul_comm]
    exact hI1
  have hcoef : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hWDmul : ((d : ℝ) - 1) * W wt s.D ≤ ((d : ℝ) - 1) * (W wt s.M / alpha) :=
    mul_le_mul_of_nonneg_left hWD hcoef
  have hcharge : chargeSum edge wt d p Mstar s
      ≤ (d : ℝ) * W wt s.M + ((d : ℝ) - 1) * (W wt s.M / alpha) := by
    rw [chargeSum]
    linarith [hsum, hWDmul]
  have halg : (d : ℝ) * W wt s.M + ((d : ℝ) - 1) * (W wt s.M / alpha)
      = (((d : ℝ) - 1) / alpha + (d : ℝ)) * W wt s.M := by
    field_simp
    ring
  rw [halg] at hcharge
  exact hcharge

/-- INTERNAL: the prefix invariant holds for every duplicate-free prefix. -/
lemma Inv_runPrefix {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (d : ℕ)
    (Mstar : Finset I) (hd : 1 ≤ d) (halpha : 0 < alpha)
    (hne : ∀ i, (edge i).Nonempty) (hcard : ∀ i, (edge i).card ≤ d)
    (hw : ∀ i, 0 < wt i) (hMstarPw : PairwiseDisjoint edge Mstar) :
    ∀ q : List I, q.Nodup → Inv edge wt alpha d Mstar q (Program.runPrefix edge wt alpha q) := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
      intro _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Program.runPrefix, W_empty]
      · simp [Program.runPrefix, chargeSum, W_empty]
      · simp [Program.runPrefix]
      · simp [Program.runPrefix]
      · simp [Program.runPrefix]
      · simp [Program.runPrefix, PairwiseDisjoint]
  | append_singleton p e ih =>
      intro hq
      have hp : p.Nodup := (List.nodup_append.mp hq).1
      have hep : e ∉ p.toFinset := by
        rw [List.mem_toFinset]
        intro he
        have hdisj := (List.nodup_append.mp hq).2.2
        exact (hdisj e he e (by simp)) rfl
      have ihp := ih hp
      have hstep : Program.runPrefix edge wt alpha (p ++ [e]) =
          Program.step edge wt alpha (Program.runPrefix edge wt alpha p) e := by
        simp [Program.runPrefix, List.foldl_append]
      rw [hstep]
      exact Inv_step edge wt alpha d Mstar p (Program.runPrefix edge wt alpha p) e
        hd halpha hne hcard hw ihp hep hMstarPw

end Formalization5ReinstadtlerEsa25H.Analysis

/-- Proof-side owner for `Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_correct_quality`.

PAPER: paper.tex:698-706 (quality lemma), with the constant at paper.tex:695
and the final summation at paper.tex:747-754.  The paper states the bound for an
optimal matching `M*`; the Lean statement is universally quantified over every
matching `M*` of the stream, which implies the paper's instance. -/
theorem Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_correct_quality_proof (hprior : Formalization5ReinstadtlerEsa25H.Prior) {V I : Type} [DecidableEq V] [DecidableEq I] (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha) (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty) (hcard : ∀ i, (edge i).card ≤ d) (wt : I → ℝ) (hw : ∀ i, 0 < wt i) (stream : List I) (hstream : stream.Nodup) : ∀ Mstar : Finset I, Formalization5ReinstadtlerEsa25H.IsMatchingOfStream edge stream Mstar → Formalization5ReinstadtlerEsa25H.W wt Mstar ≤ (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) * Formalization5ReinstadtlerEsa25H.W wt (Formalization5ReinstadtlerEsa25H.Program.run edge wt alpha stream).M := by
  intro Mstar hMstar
  have hsub : Mstar ⊆ stream.toFinset := hMstar.1
  have hPw : Formalization5ReinstadtlerEsa25H.PairwiseDisjoint edge Mstar := hMstar.2
  have hInv := Formalization5ReinstadtlerEsa25H.Analysis.Inv_runPrefix edge wt alpha d Mstar hd halpha hne hcard hw hPw stream hstream
  have hfilt : Mstar ∩ stream.toFinset = Mstar := Finset.inter_eq_left.mpr hsub
  have hI2 : Formalization5ReinstadtlerEsa25H.W wt Mstar
      ≤ (1 + alpha) * Formalization5ReinstadtlerEsa25H.Analysis.chargeSum edge wt d stream Mstar
          (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream) := by
    have := hInv.hI2
    rwa [hfilt] at this
  have hch := Formalization5ReinstadtlerEsa25H.Analysis.chargeSum_le edge wt alpha d Mstar stream
    (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream) hInv.hI1 hd halpha hcard hw
  have hnn : (0 : ℝ) ≤ 1 + alpha := by linarith
  have hmain : Formalization5ReinstadtlerEsa25H.W wt Mstar
      ≤ (1 + alpha) * ((((d : ℝ) - 1) / alpha + (d : ℝ)) *
          Formalization5ReinstadtlerEsa25H.W wt
            (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream).M) := by
    calc Formalization5ReinstadtlerEsa25H.W wt Mstar
        ≤ (1 + alpha) * Formalization5ReinstadtlerEsa25H.Analysis.chargeSum edge wt d stream Mstar
            (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream) := hI2
      _ ≤ (1 + alpha) * ((((d : ℝ) - 1) / alpha + (d : ℝ)) *
            Formalization5ReinstadtlerEsa25H.W wt
              (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream).M) :=
          mul_le_mul_of_nonneg_left hch hnn
  simpa [Formalization5ReinstadtlerEsa25H.Program.run, mul_assoc] using hmain

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · closed `formalization5reinstadtleresa25h_correct_quality_proof`
  by the prefix invariant `Inv`: `I1` (`alpha * W(D) ≤ W(M)`) and `I2`
  (seen-`Mstar` weight bounded by the `A`-weighted sum plus `(d-1) * W(D)`),
  stepped in the four cases `e ∈ Mstar`/not and accepted/rejected.  The
  paper's charging defects at paper.tex:732-733 and paper.tex:744-746 are
  replaced by the `A`-counting in `I2`.
* r1 · partial · defined `Aseen`, `chargeSum`, `Inv` and proved the elementary
  `W`/`Aseen`/cardinality helpers.
-/
