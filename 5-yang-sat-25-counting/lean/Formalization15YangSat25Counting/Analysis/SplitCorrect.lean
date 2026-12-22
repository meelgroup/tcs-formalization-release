import Formalization15YangSat25Counting.Analysis.PropagateCorrect
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Component splitting correctness

This file proves the geometric and counting facts about `SplitComponent`:
closed connected components partition the residual variable set, assign each
constraint wholly to one child, are strictly smaller when there is more than one
child, and multiply to the parent model count.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program

section Closure

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

/-- Two variables are adjacent in a component if they occur in a common active
constraint. -/
def adj (φ : Component VarID Cid) (u v : VarID) : Prop :=
  ∃ i ∈ φ.cstrIds, u ∈ constraintVars VarID (φ.cstr i) ∧
    v ∈ constraintVars VarID (φ.cstr i)

lemma adj_symm {φ : Component VarID Cid} {u v : VarID} (h : adj φ u v) : adj φ v u := by
  obtain ⟨i, hi, hu, hv⟩ := h
  exact ⟨i, hi, hv, hu⟩

lemma constraintVars_subset_vars {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {i : Cid} (hi : i ∈ φ.cstrIds) :
    constraintVars VarID (φ.cstr i) ⊆ φ.vars := by
  intro v hv
  simp only [constraintVars, Finset.mem_image] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  exact hTV i hi t ht

lemma mem_closureStep_iff {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {S : Finset VarID} (hS : S ⊆ φ.vars) {u : VarID} :
    u ∈ closureStep VarID Cid φ S ↔ u ∈ S ∨ ∃ w ∈ S, adj φ w u := by
  unfold closureStep
  rw [Finset.mem_union]
  constructor
  · rintro (huS | huTouch)
    · exact Or.inl huS
    · simp only [Finset.mem_inter] at huTouch
      obtain ⟨huTouched, huVars⟩ := huTouch
      simp only [Finset.mem_biUnion] at huTouched
      obtain ⟨i, hi, huI⟩ := huTouched
      by_cases hpos : 0 < (constraintVars VarID (φ.cstr i) ∩ S).card
      · rw [if_pos hpos] at huI
        have hnonempty : (constraintVars VarID (φ.cstr i) ∩ S).Nonempty :=
          Finset.card_pos.mp hpos
        obtain ⟨w, hw⟩ := hnonempty
        rw [Finset.mem_inter] at hw
        refine Or.inr ⟨w, hw.2, i, hi, hw.1, huI⟩
      · rw [if_neg hpos] at huI
        simpa using huI
  · rintro (huS | ⟨w, hwS, i, hi, hwi, hui⟩)
    · exact Or.inl huS
    · refine Or.inr ?_
      rw [Finset.mem_inter]
      refine ⟨?_, constraintVars_subset_vars hTV hi hui⟩
      simp only [Finset.mem_biUnion]
      refine ⟨i, hi, ?_⟩
      have hinter : w ∈ constraintVars VarID (φ.cstr i) ∩ S :=
        Finset.mem_inter.mpr ⟨hwi, hwS⟩
      have hpos : 0 < (constraintVars VarID (φ.cstr i) ∩ S).card :=
        Finset.card_pos.mpr ⟨w, hinter⟩
      rw [if_pos hpos]
      exact hui

/-- Iterated closure expansion. -/
def closureIter (φ : Component VarID Cid) (n : Nat) (S : Finset VarID) : Finset VarID :=
  (List.range n).foldl (fun T _ => closureStep VarID Cid φ T) S

lemma closureOf_eq_iter (φ : Component VarID Cid) (v : VarID) :
    closureOf VarID Cid φ v = closureIter φ (φ.vars.card + 1) {v} := rfl

lemma closureIter_succ (φ : Component VarID Cid) (n : Nat) (S : Finset VarID) :
    closureIter φ (n + 1) S = closureStep VarID Cid φ (closureIter φ n S) := by
  unfold closureIter
  rw [List.range_succ, List.foldl_append]
  simp

lemma closureStep_extensive (φ : Component VarID Cid) (S : Finset VarID) :
    S ⊆ closureStep VarID Cid φ S := by
  intro u hu
  unfold closureStep
  exact Finset.mem_union_left _ hu

lemma closureStep_mono (φ : Component VarID Cid) {S T : Finset VarID} (h : S ⊆ T) :
    closureStep VarID Cid φ S ⊆ closureStep VarID Cid φ T := by
  intro u hu
  unfold closureStep at hu ⊢
  rw [Finset.mem_union] at hu ⊢
  rcases hu with huS | huTouched
  · exact Or.inl (h huS)
  · right
    simp only [Finset.mem_inter] at huTouched ⊢
    obtain ⟨huTouch, huVars⟩ := huTouched
    refine ⟨?_, huVars⟩
    simp only [Finset.mem_biUnion] at huTouch ⊢
    obtain ⟨i, hi, huI⟩ := huTouch
    refine ⟨i, hi, ?_⟩
    by_cases hposS : 0 < (constraintVars VarID (φ.cstr i) ∩ S).card
    · rw [if_pos hposS] at huI
      have hposT : 0 < (constraintVars VarID (φ.cstr i) ∩ T).card := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hposS
        rw [Finset.mem_inter] at hw
        exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw.1, h hw.2⟩⟩
      rw [if_pos hposT]
      exact huI
    · rw [if_neg hposS] at huI
      simpa using huI

lemma closureStep_subset_vars (φ : Component VarID Cid) {S : Finset VarID}
    (hS : S ⊆ φ.vars) : closureStep VarID Cid φ S ⊆ φ.vars := by
  intro u hu
  unfold closureStep at hu
  rw [Finset.mem_union] at hu
  rcases hu with huS | huTouched
  · exact hS huS
  · exact (Finset.mem_inter.mp huTouched).2

lemma closureIter_subset_vars (φ : Component VarID Cid) {S : Finset VarID}
    (hS : S ⊆ φ.vars) (n : Nat) : closureIter φ n S ⊆ φ.vars := by
  induction n with
  | zero => simpa [closureIter] using hS
  | succ n ih =>
    rw [closureIter_succ]
    exact closureStep_subset_vars φ ih

lemma closureIter_mono_step (φ : Component VarID Cid) (n : Nat) (S : Finset VarID) :
    closureIter φ n S ⊆ closureIter φ (n + 1) S := by
  rw [closureIter_succ]
  exact closureStep_extensive φ _

lemma closureIter_extensive (φ : Component VarID Cid) (n : Nat) (S : Finset VarID) :
    S ⊆ closureIter φ n S := by
  induction n with
  | zero => simp [closureIter]
  | succ n ih =>
    exact ih.trans (closureIter_mono_step φ n S)

lemma closureIter_mono_le (φ : Component VarID Cid) {n m : Nat} (h : n ≤ m) (S : Finset VarID) :
    closureIter φ n S ⊆ closureIter φ m S := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (closureIter_mono_step φ _ S)

lemma closureIter_card_growth (φ : Component VarID Cid) (S : Finset VarID)
    {n : Nat}
    (hsub : ∀ k, closureIter φ k S ⊆ φ.vars)
    (hstrict : ∀ k < n, closureIter φ (k + 1) S ≠ closureIter φ k S) :
    S.card + n ≤ (closureIter φ n S).card := by
  induction n with
  | zero => simp [closureIter]
  | succ n ih =>
    have hprev : S.card + n ≤ (closureIter φ n S).card :=
      ih (fun k hk => hstrict k (by omega))
    have hlt : (closureIter φ n S).card < (closureIter φ (n + 1) S).card := by
      have hsub' := closureIter_mono_step φ n S
      have hne := hstrict n (by omega)
      by_contra hnot
      have hle : (closureIter φ (n + 1) S).card ≤ (closureIter φ n S).card :=
        le_of_not_gt hnot
      have heq : closureIter φ (n + 1) S = closureIter φ n S :=
        (Finset.eq_of_subset_of_card_le hsub' hle).symm
      exact hne heq
    omega

lemma closureOf_contains (φ : Component VarID Cid) (v : VarID) :
    v ∈ closureOf VarID Cid φ v := by
  rw [closureOf_eq_iter]
  exact closureIter_extensive φ _ {v} (by simp)

lemma closureOf_subset_vars {φ : Component VarID Cid} {v : VarID} (hv : v ∈ φ.vars) :
    closureOf VarID Cid φ v ⊆ φ.vars := by
  rw [closureOf_eq_iter]
  apply closureIter_subset_vars
  simpa using hv

lemma closureOf_fixed {φ : Component VarID Cid} {v : VarID} (hv : v ∈ φ.vars) :
    closureStep VarID Cid φ (closureOf VarID Cid φ v) = closureOf VarID Cid φ v := by
  rw [closureOf_eq_iter]
  set m := φ.vars.card + 1
  have hsub : ∀ k, closureIter φ k {v} ⊆ φ.vars := by
    intro k
    apply closureIter_subset_vars
    simpa using hv
  by_contra hne
  have hstrict : ∀ k < m, closureIter φ (k + 1) {v} ≠ closureIter φ k {v} := by
    intro k hk hEq
    have hfixk : closureStep VarID Cid φ (closureIter φ k {v}) = closureIter φ k {v} := by
      have hs := closureIter_succ φ k {v}
      rw [hEq] at hs
      exact hs.symm
    have hlater : ∀ j, closureIter φ (k + j) {v} = closureIter φ k {v} := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show k + (j + 1) = (k + j) + 1 by omega, closureIter_succ, ih, hfixk]
    have hm : m = k + (m - k) := by omega
    have hmeq : closureIter φ m {v} = closureIter φ k {v} := by
      rw [hm]
      exact hlater (m - k)
    apply hne
    rw [hmeq]
    exact hfixk
  have hcard := closureIter_card_growth φ {v} hsub hstrict
  have hle : (closureIter φ m {v}).card ≤ φ.vars.card := Finset.card_le_card (hsub m)
  have hbase : ({v} : Finset VarID).card = 1 := by simp
  rw [hbase] at hcard
  omega

lemma closureIter_subset_connected {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {v : VarID} (hv : v ∈ φ.vars) :
    ∀ (k : Nat) {u : VarID}, u ∈ closureIter φ k {v} →
      Relation.ReflTransGen (adj φ) v u := by
  intro k
  induction k with
  | zero =>
    intro u hu
    simp [closureIter] at hu
    subst hu
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro u hu
    rw [closureIter_succ] at hu
    have hS : closureIter φ k {v} ⊆ φ.vars :=
      closureIter_subset_vars φ (by simpa using hv) k
    rcases (mem_closureStep_iff hTV hS).mp hu with hmem | ⟨w, hw, hadj⟩
    · exact ih hmem
    · exact (ih hw).tail hadj

lemma closureOf_closed_under_constraint {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {v : VarID} (hv : v ∈ φ.vars) {i : Cid} (hi : i ∈ φ.cstrIds)
    {w : VarID} (hwv : w ∈ closureOf VarID Cid φ v)
    (hwi : w ∈ constraintVars VarID (φ.cstr i)) :
    constraintVars VarID (φ.cstr i) ⊆ closureOf VarID Cid φ v := by
  intro u hui
  have hfix := closureOf_fixed hv
  have hsub := closureOf_subset_vars hv
  have hadj : adj φ w u := ⟨i, hi, hwi, hui⟩
  have hmem : u ∈ closureStep VarID Cid φ (closureOf VarID Cid φ v) := by
    rw [mem_closureStep_iff hTV hsub]
    exact Or.inr ⟨w, hwv, hadj⟩
  rwa [hfix] at hmem

lemma connected_subset_closureOf {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {v u : VarID} (hv : v ∈ φ.vars)
    (hreach : Relation.ReflTransGen (adj φ) v u) :
    u ∈ closureOf VarID Cid φ v := by
  induction hreach with
  | refl => exact closureOf_contains φ v
  | tail hprev hadj ih =>
    obtain ⟨i, hi, hbi, hci⟩ := hadj
    exact closureOf_closed_under_constraint hTV hv hi ih hbi hci

lemma closureOf_iff_connected {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {v u : VarID} (hv : v ∈ φ.vars) :
    u ∈ closureOf VarID Cid φ v ↔
      u ∈ φ.vars ∧ Relation.ReflTransGen (adj φ) v u := by
  constructor
  · intro hu
    have hsub := closureOf_subset_vars (v := v) hv
    have hconn : u ∈ closureIter φ (φ.vars.card + 1) {v} := by
      rwa [← closureOf_eq_iter]
    exact ⟨hsub hu, closureIter_subset_connected hTV hv _ hconn⟩
  · rintro ⟨_, hreach⟩
    exact connected_subset_closureOf hTV hv hreach

lemma reflTransGen_symm {α : Type} {r : α → α → Prop}
    (hsymm : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact (Relation.ReflTransGen.single (hsymm _ _ hbc)).trans ih

lemma closureOf_eq_of_mem_inter {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {u v w : VarID} (hu : u ∈ φ.vars) (hv : v ∈ φ.vars)
    (hwu : w ∈ closureOf VarID Cid φ u) (hwv : w ∈ closureOf VarID Cid φ v) :
    closureOf VarID Cid φ u = closureOf VarID Cid φ v := by
  have hwvars : w ∈ φ.vars := closureOf_subset_vars hu hwu
  have hwu' := (closureOf_iff_connected hTV hu).mp hwu
  have hwv' := (closureOf_iff_connected hTV hv).mp hwv
  have huv : Relation.ReflTransGen (adj φ) u v := by
    have hrev := reflTransGen_symm (fun _ _ h => adj_symm h) hwv'.2
    exact hwu'.2.trans hrev
  have hvu : Relation.ReflTransGen (adj φ) v u := by
    have hrev := reflTransGen_symm (fun _ _ h => adj_symm h) hwu'.2
    exact hwv'.2.trans hrev
  ext x
  constructor
  · intro hx
    have hx' := (closureOf_iff_connected hTV hu).mp hx
    exact (closureOf_iff_connected hTV hv).mpr ⟨hx'.1, hvu.trans hx'.2⟩
  · intro hx
    have hx' := (closureOf_iff_connected hTV hv).mp hx
    exact (closureOf_iff_connected hTV hu).mpr ⟨hx'.1, huv.trans hx'.2⟩

end Closure

section BuildComponents

variable {VarID : Type} [DecidableEq VarID] [LinearOrder VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma buildComponentsAux_spec {φ : Component VarID Cid} (hTV : TermsInVars φ) :
    ∀ (fuel : Nat) (unvisited : Finset VarID),
      unvisited ⊆ φ.vars →
      (∀ u ∈ unvisited, closureOf VarID Cid φ u ⊆ unvisited) →
      unvisited.card ≤ fuel →
      let blocks := buildComponentsAux VarID Cid φ fuel unvisited
      (∀ c ∈ blocks, ∃ v ∈ unvisited,
        c = childComponent VarID Cid φ (closureOf VarID Cid φ v)) ∧
      (∀ c ∈ blocks, c.vars.Nonempty) ∧
      (∀ c ∈ blocks, c.vars ⊆ unvisited) ∧
      (∀ c₁ ∈ blocks, ∀ c₂ ∈ blocks, c₁ ≠ c₂ →
        ∀ w, w ∈ c₁.vars → w ∈ c₂.vars → False) ∧
      (∀ v ∈ unvisited, ∃ c ∈ blocks, v ∈ c.vars) ∧
      blocks.Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro unvisited hsub hclosed hfuel
    have hempty : unvisited = ∅ := by
      apply Finset.card_eq_zero.mp
      omega
    simp only [buildComponentsAux]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c₁ hc₁; simp at hc₁
    · intro v hv; rw [hempty] at hv; simp at hv
    · simp
  | succ n ih =>
    intro unvisited hsub hclosed hfuel
    cases hmin : Finset.min unvisited with
    | top =>
      have hempty : unvisited = ∅ := Finset.min_eq_top.mp hmin
      have hblocks : buildComponentsAux VarID Cid φ (n + 1) unvisited = [] := by
        unfold buildComponentsAux
        simp only [hmin]
      rw [hblocks]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; simp at hc
      · intro c hc; simp at hc
      · intro c hc; simp at hc
      · intro c₁ hc₁; simp at hc₁
      · intro v hv; rw [hempty] at hv; simp at hv
      · simp
    | coe v =>
      have hvU : v ∈ unvisited := Finset.mem_of_min hmin
      have hvVars : v ∈ φ.vars := hsub hvU
      let block := closureOf VarID Cid φ v
      let c := childComponent VarID Cid φ block
      let unvisited' := unvisited.filter fun u => u ∉ block
      have hblockSub : block ⊆ unvisited := hclosed v hvU
      have hvBlock : v ∈ block := closureOf_contains φ v
      have hblockVars : block ⊆ φ.vars := hblockSub.trans hsub
      have hblockNonempty : block.Nonempty := ⟨v, hvBlock⟩
      have hsub' : unvisited' ⊆ φ.vars := by
        intro u hu
        simp only [unvisited', Finset.mem_filter] at hu
        exact hsub hu.1
      have hclosed' : ∀ u ∈ unvisited', closureOf VarID Cid φ u ⊆ unvisited' := by
        intro u hu w hw
        simp only [unvisited', Finset.mem_filter] at hu ⊢
        obtain ⟨huU, huNot⟩ := hu
        have hwU : w ∈ unvisited := hclosed u huU hw
        refine ⟨hwU, ?_⟩
        intro hwBlock
        have huVars : u ∈ φ.vars := hsub huU
        have hEq := closureOf_eq_of_mem_inter hTV huVars hvVars hw hwBlock
        apply huNot
        change u ∈ closureOf VarID Cid φ v
        exact hEq ▸ closureOf_contains φ u
      have hfuel' : unvisited'.card ≤ n := by
        have hv_not : v ∉ unvisited' := by
          simp only [unvisited', Finset.mem_filter]
          intro h; exact h.2 hvBlock
        have hsubIns : insert v unvisited' ⊆ unvisited := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hvU
          · simp only [unvisited', Finset.mem_filter] at hx
            exact hx.1
        have hcardIns : (insert v unvisited').card = unvisited'.card + 1 :=
          Finset.card_insert_of_notMem hv_not
        have hle := Finset.card_le_card hsubIns
        rw [hcardIns] at hle
        omega
      have hblocks : buildComponentsAux VarID Cid φ (n + 1) unvisited
          = c :: buildComponentsAux VarID Cid φ n unvisited' := by
        simp [buildComponentsAux, hmin, block, c, unvisited']
      have ih' := ih unvisited' hsub' hclosed' hfuel'
      rw [hblocks]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd
        rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · refine ⟨v, hvU, ?_⟩
          rfl
        · obtain ⟨v', hv'U', hd'⟩ := ih'.1 d hd
          simp only [unvisited', Finset.mem_filter] at hv'U'
          exact ⟨v', hv'U'.1, hd'⟩
      · intro d hd
        rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hblockNonempty
        · exact ih'.2.1 d hd
      · intro d hd
        rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hblockSub
        · intro w hw
          have hw' := ih'.2.2.1 d hd hw
          simp only [unvisited', Finset.mem_filter] at hw'
          exact hw'.1
      · intro d₁ hd₁ d₂ hd₂ hne w hw₁ hw₂
        rw [List.mem_cons] at hd₁ hd₂
        rcases hd₁ with rfl | hd₁
        · rcases hd₂ with rfl | hd₂
          · exact hne rfl
          · have hw₂' := ih'.2.2.1 d₂ hd₂ hw₂
            simp only [unvisited', Finset.mem_filter] at hw₂'
            exact hw₂'.2 hw₁
        · rcases hd₂ with rfl | hd₂
          · have hw₁' := ih'.2.2.1 d₁ hd₁ hw₁
            simp only [unvisited', Finset.mem_filter] at hw₁'
            exact hw₁'.2 hw₂
          · exact ih'.2.2.2.1 d₁ hd₁ d₂ hd₂ hne w hw₁ hw₂
      · intro u huU
        by_cases huB : u ∈ block
        · refine ⟨c, by simp, ?_⟩
          simpa [c, childComponent] using huB
        · have huU' : u ∈ unvisited' := by
            simp only [unvisited', Finset.mem_filter]
            exact ⟨huU, huB⟩
          obtain ⟨d, hd, hud⟩ := ih'.2.2.2.2.1 u huU'
          exact ⟨d, by simp [hd], hud⟩
      · apply List.nodup_cons.mpr
        refine ⟨?_, ih'.2.2.2.2.2⟩
        intro hcmem
        have hsubTail : c.vars ⊆ unvisited' := ih'.2.2.1 c hcmem
        have hvTail : v ∈ c.vars := by simpa [c, childComponent] using hvBlock
        have hvU' := hsubTail hvTail
        simp only [unvisited', Finset.mem_filter] at hvU'
        exact hvU'.2 hvBlock

lemma childComponent_cstrIds_subset (φ : Component VarID Cid) (S : Finset VarID) :
    (childComponent VarID Cid φ S).cstrIds ⊆ φ.cstrIds := by
  intro i hi
  simp only [childComponent, childConstraintIds, Finset.mem_filter] at hi
  exact hi.1

lemma childComponent_cstr_eq_of_mem {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {u : VarID} (hu : u ∈ φ.vars) {i : Cid}
    (hi : i ∈ (childComponent VarID Cid φ (closureOf VarID Cid φ u)).cstrIds) :
    (childComponent VarID Cid φ (closureOf VarID Cid φ u)).cstr i = φ.cstr i := by
  have hiPhi : i ∈ φ.cstrIds := childComponent_cstrIds_subset φ _ hi
  have hpos : 0 < (constraintVars VarID (φ.cstr i) ∩ closureOf VarID Cid φ u).card := by
    simp only [childComponent, childConstraintIds, Finset.mem_filter] at hi
    exact hi.2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_inter] at hw
  have hsub := closureOf_closed_under_constraint hTV hu hiPhi hw.2 hw.1
  apply pbConstraint_eq_of_terms_degree
  · ext t
    simp only [childComponent, Finset.mem_filter]
    constructor
    · intro ht
      exact ht.1
    · intro ht
      refine ⟨ht, ?_⟩
      apply hsub
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
  · rfl

end BuildComponents

section ProductDecomposition

variable {VarID : Type} [DecidableEq VarID] [LinearOrder VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma list_prod_map_eq_fin_prod {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    change f a * (l.map f).prod = ∏ i : Fin (l.length + 1), f ((a :: l).get i)
    rw [Fin.prod_univ_succ]
    simp only [List.get_cons_zero]
    rw [ih]
    congr 1

lemma isReach_child_of_closure {R φ : Component VarID Cid} (hR : IsReach R φ) (hu : u ∈ φ.vars) :
    IsReach R (childComponent VarID Cid φ (closureOf VarID Cid φ u)) :=
  isReach_childComponent hR (closureOf_subset_vars hu)

lemma part_restrict_satisfied {φ : Component VarID Cid} (hTV : TermsInVars φ)
    {u : VarID} (hu : u ∈ φ.vars)
    (f : (↑φ.vars : Type) → Bool)
    (hsat : componentSatisfied φ (extendOnSet φ.vars f))
    {i : Cid}
    (hi : i ∈ (childComponent VarID Cid φ (closureOf VarID Cid φ u)).cstrIds) :
    PBSat ((childComponent VarID Cid φ (closureOf VarID Cid φ u)).cstr i)
      (extendOnSet (closureOf VarID Cid φ u)
        (fun x : (↑(closureOf VarID Cid φ u) : Type) =>
          f ⟨x.1, closureOf_subset_vars hu x.2⟩)) := by
  have hiPhi : i ∈ φ.cstrIds := childComponent_cstrIds_subset φ _ hi
  have hc := childComponent_cstr_eq_of_mem hTV hu hi
  rw [hc]
  rw [PBSat_congr_on_terms (φ.cstr i)]
  · exact hsat i hiPhi
  · intro t ht
    have hpos : 0 < (constraintVars VarID (φ.cstr i) ∩ closureOf VarID Cid φ u).card := by
      simp only [childComponent, childConstraintIds, Finset.mem_filter] at hi
      exact hi.2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hw
    have hclosed := closureOf_closed_under_constraint hTV hu hiPhi hw.2 hw.1
    have hwIn : t.lit.var ∈ closureOf VarID Cid φ u :=
      hclosed (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    have hwPhi : t.lit.var ∈ φ.vars := hTV i hiPhi t ht
    rw [extendOnSet_agree _ _ hwIn, extendOnSet_agree _ _ hwPhi]

lemma depFun_apply_eq_of_index_eq {VarID : Type} [DecidableEq VarID]
    {Cid : Type} [DecidableEq Cid] [LinearOrder VarID]
    (parts : List (Component VarID Cid))
    (H : ∀ idx : Fin parts.length, (↑(parts.get idx).vars : Type) → Bool)
    {i j : Fin parts.length} (h : i = j) {y : VarID}
    (hi : y ∈ (parts.get i).vars) (hj : y ∈ (parts.get j).vars) :
    H i ⟨y, hi⟩ = H j ⟨y, hj⟩ := by
  cases h
  exact congrArg (H i) (Subtype.ext rfl)

noncomputable def partsAssignmentEquiv {φ : Component VarID Cid} (hTV : TermsInVars φ)
    (parts : List (Component VarID Cid))
    (hchild : ∀ c ∈ parts, ∃ u ∈ φ.vars,
      c = childComponent VarID Cid φ (closureOf VarID Cid φ u))
    (hcover : ∀ v ∈ φ.vars, ∃ c ∈ parts, v ∈ c.vars)
    (hdisj : ∀ c₁ ∈ parts, ∀ c₂ ∈ parts, c₁ ≠ c₂ →
      ∀ w, w ∈ c₁.vars → w ∈ c₂.vars → False)
    (hnodup : parts.Nodup)
    (hnonempty : ∀ i ∈ φ.cstrIds, (constraintVars VarID (φ.cstr i)).Nonempty)
    : {f : (↑φ.vars : Type) → Bool //
        componentSatisfied φ (extendOnSet φ.vars f)}
      ≃ (∀ idx : Fin parts.length,
        {g : (↑(parts.get idx).vars : Type) → Bool //
          componentSatisfied (parts.get idx)
            (extendOnSet (parts.get idx).vars g)}) := by
  classical
  have hpart_subset : ∀ idx : Fin parts.length,
      (parts.get idx).vars ⊆ φ.vars := by
    intro idx
    obtain ⟨u, hu, hc⟩ := hchild (parts.get idx) (List.get_mem ..)
    rw [hc]
    exact closureOf_subset_vars hu
  have hpart_child : ∀ idx : Fin parts.length,
      ∃ u ∈ φ.vars, parts.get idx =
        childComponent VarID Cid φ (closureOf VarID Cid φ u) :=
    fun idx => hchild (parts.get idx) (List.get_mem ..)
  have hcoverFin : ∀ x : ↑φ.vars,
      ∃ idx : Fin parts.length, x.1 ∈ (parts.get idx).vars := by
    intro x
    obtain ⟨c, hc, hxc⟩ := hcover x.1 x.2
    rw [List.mem_iff_get] at hc
    obtain ⟨idx, hget⟩ := hc
    refine ⟨idx, ?_⟩
    rw [hget]
    exact hxc
  let partIndex : (↑φ.vars : Type) → Fin parts.length :=
    fun x => Classical.choose (hcoverFin x)
  have partIndex_spec : ∀ x : ↑φ.vars,
      x.1 ∈ (parts.get (partIndex x)).vars :=
    fun x => Classical.choose_spec (hcoverFin x)
  have partIndex_unique : ∀ (x : ↑φ.vars) (idx : Fin parts.length),
      x.1 ∈ (parts.get idx).vars → partIndex x = idx := by
    intro x idx hx
    by_contra hne
    have hne' : parts.get (partIndex x) ≠ parts.get idx := by
      intro heq
      exact hne ((hnodup.get_inj_iff).mp heq)
    exact hdisj _ (List.get_mem ..) _ (List.get_mem ..) hne' x.1
      (partIndex_spec x) hx
  let partRestrict : ((↑φ.vars : Type) → Bool) →
      (idx : Fin parts.length) → (↑(parts.get idx).vars : Type) → Bool :=
    fun f idx x => f ⟨x.1, hpart_subset idx x.2⟩
  let partExtend : (∀ idx : Fin parts.length,
      (↑(parts.get idx).vars : Type) → Bool) → (↑φ.vars : Type) → Bool :=
    fun G x => G (partIndex x) ⟨x.1, partIndex_spec x⟩
  refine
    { toFun := fun f idx =>
        ⟨partRestrict f.1 idx, by
          intro i hi
          obtain ⟨u, hu, hc⟩ := hpart_child idx
          have hiChild : i ∈
              (childComponent VarID Cid φ (closureOf VarID Cid φ u)).cstrIds := by
            rw [hc] at hi
            exact hi
          have hcstrParts : (parts.get idx).cstr i = φ.cstr i := by
            rw [hc]
            exact childComponent_cstr_eq_of_mem hTV hu hiChild
          have hiPhi : i ∈ φ.cstrIds := childComponent_cstrIds_subset φ _ hiChild
          have hpos : 0 <
              (constraintVars VarID (φ.cstr i) ∩ closureOf VarID Cid φ u).card := by
            simp only [childComponent, childConstraintIds, Finset.mem_filter] at hiChild
            exact hiChild.2
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_inter] at hw
          have hclosed := closureOf_closed_under_constraint hTV hu hiPhi hw.2 hw.1
          have hvarsEq : (parts.get idx).vars = closureOf VarID Cid φ u := by
            rw [hc]
            rfl
          rw [hcstrParts]
          apply (PBSat_congr_on_terms (φ.cstr i)
            (extendOnSet (parts.get idx).vars (partRestrict f.1 idx))
            (extendOnSet φ.vars f.1) ?_).mpr (f.2 i hiPhi)
          intro t ht
          have hyCl : t.lit.var ∈ closureOf VarID Cid φ u :=
            hclosed (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
          have hyPhi : t.lit.var ∈ φ.vars := hTV i hiPhi t ht
          have hyPart : t.lit.var ∈ (parts.get idx).vars := by
            rw [hvarsEq]
            exact hyCl
          rw [extendOnSet_agree _ _ hyPart, extendOnSet_agree _ _ hyPhi]⟩
      invFun := fun G =>
        ⟨partExtend (fun idx => (G idx).1), by
          intro i hi
          obtain ⟨v0, hv0⟩ := hnonempty i hi
          have hv0vars : v0 ∈ φ.vars := constraintVars_subset_vars hTV hi hv0
          let x0 : ↑φ.vars := ⟨v0, hv0vars⟩
          let idx0 : Fin parts.length := partIndex x0
          have hv0part : v0 ∈ (parts.get idx0).vars := partIndex_spec x0
          obtain ⟨u0, hu0, hc0⟩ := hpart_child idx0
          have hvarsEq0 : (parts.get idx0).vars = closureOf VarID Cid φ u0 := by
            rw [hc0]
            rfl
          have hiChild : i ∈
              (childComponent VarID Cid φ (closureOf VarID Cid φ u0)).cstrIds := by
            simp only [childComponent, childConstraintIds, Finset.mem_filter]
            refine ⟨hi, Finset.card_pos.mpr ⟨v0, ?_⟩⟩
            rw [Finset.mem_inter]
            refine ⟨hv0, ?_⟩
            exact hvarsEq0 ▸ hv0part
          have hiPart : i ∈ (parts.get idx0).cstrIds := by
            have htmp := hiChild
            rw [← hc0] at htmp
            exact htmp
          have hcstrParts : (parts.get idx0).cstr i = φ.cstr i := by
            rw [hc0]
            exact childComponent_cstr_eq_of_mem hTV hu0 hiChild
          have hiPhi : i ∈ φ.cstrIds := childComponent_cstrIds_subset φ _ hiChild
          have hpos : 0 <
              (constraintVars VarID (φ.cstr i) ∩ closureOf VarID Cid φ u0).card := by
            simp only [childComponent, childConstraintIds, Finset.mem_filter] at hiChild
            exact hiChild.2
          obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_inter] at hw0
          have hclosed := closureOf_closed_under_constraint hTV hu0 hiPhi hw0.2 hw0.1
          have hsat := (G idx0).2 i hiPart
          have hsat_phi0 : PBSat (φ.cstr i)
              (extendOnSet (parts.get idx0).vars (G idx0).1) := by
            rw [← hcstrParts]
            exact hsat
          apply (PBSat_congr_on_terms (φ.cstr i)
            (extendOnSet φ.vars (partExtend (fun idx => (G idx).1)))
            (extendOnSet (parts.get idx0).vars (G idx0).1) ?_).mpr hsat_phi0
          intro t ht
          have hyCl : t.lit.var ∈ closureOf VarID Cid φ u0 :=
            hclosed (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
          have hyPhi : t.lit.var ∈ φ.vars := hTV i hi t ht
          have hyPart : t.lit.var ∈ (parts.get idx0).vars := by
            rw [hvarsEq0]
            exact hyCl
          have hidx : partIndex ⟨t.lit.var, hyPhi⟩ = idx0 :=
            partIndex_unique ⟨t.lit.var, hyPhi⟩ idx0 hyPart
          rw [extendOnSet_agree _ _ hyPhi, extendOnSet_agree _ _ hyPart]
          change (G (partIndex ⟨t.lit.var, hyPhi⟩)).1
              ⟨t.lit.var, partIndex_spec ⟨t.lit.var, hyPhi⟩⟩ =
            (G idx0).1 ⟨t.lit.var, hyPart⟩
          exact depFun_apply_eq_of_index_eq parts (fun idx => (G idx).1) hidx
            (partIndex_spec ⟨t.lit.var, hyPhi⟩) hyPart⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        change f.1 ⟨x.1, hpart_subset (partIndex x) (partIndex_spec x)⟩ = f.1 x
        exact congrArg f.1 (Subtype.ext rfl)
      right_inv := by
        intro G
        funext idx
        apply Subtype.ext
        funext x
        have hidx : partIndex ⟨x.1, hpart_subset idx x.2⟩ = idx :=
          partIndex_unique ⟨x.1, hpart_subset idx x.2⟩ idx x.2
        change (G (partIndex ⟨x.1, hpart_subset idx x.2⟩)).1
            ⟨x.1, partIndex_spec ⟨x.1, hpart_subset idx x.2⟩⟩ = (G idx).1 x
        exact depFun_apply_eq_of_index_eq parts (fun j => (G j).1) hidx
          (partIndex_spec ⟨x.1, hpart_subset idx x.2⟩) x.2 }

lemma componentModelCount_list_prod {φ : Component VarID Cid} (hTV : TermsInVars φ)
    (parts : List (Component VarID Cid))
    (hchild : ∀ c ∈ parts, ∃ u ∈ φ.vars,
      c = childComponent VarID Cid φ (closureOf VarID Cid φ u))
    (hcover : ∀ v ∈ φ.vars, ∃ c ∈ parts, v ∈ c.vars)
    (hdisj : ∀ c₁ ∈ parts, ∀ c₂ ∈ parts, c₁ ≠ c₂ →
      ∀ w, w ∈ c₁.vars → w ∈ c₂.vars → False)
    (hnodup : parts.Nodup)
    (hnonempty : ∀ i ∈ φ.cstrIds, (constraintVars VarID (φ.cstr i)).Nonempty) :
    componentModelCount φ = (parts.map componentModelCount).prod := by
  classical
  have hcard := Fintype.card_congr
    (partsAssignmentEquiv hTV parts hchild hcover hdisj hnodup hnonempty)
  unfold componentModelCount at hcard ⊢
  rw [hcard, Fintype.card_pi]
  let f : Component VarID Cid → Nat := fun c =>
    Fintype.card {g : (↑c.vars : Type) → Bool //
      componentSatisfied c (extendOnSet c.vars g)}
  change (∏ idx : Fin parts.length, f (parts.get idx)) = (parts.map f).prod
  exact (list_prod_map_eq_fin_prod parts f).symm

lemma splitComponent_length_gt_one_props {R φ : Component VarID Cid}
    (hR : IsReach R φ)
    (hnonempty : ∀ i ∈ φ.cstrIds, (constraintVars VarID (φ.cstr i)).Nonempty)
    (hlarge : 1 < (splitComponent VarID Cid φ).length) :
    let parts := splitComponent VarID Cid φ
    (∀ c ∈ parts, ∃ u ∈ φ.vars,
      c = childComponent VarID Cid φ (closureOf VarID Cid φ u)) ∧
    (∀ c ∈ parts, c.vars.Nonempty) ∧
    (∀ c ∈ parts, c.vars ⊆ φ.vars) ∧
    (∀ c₁ ∈ parts, ∀ c₂ ∈ parts, c₁ ≠ c₂ →
      ∀ w, w ∈ c₁.vars → w ∈ c₂.vars → False) ∧
    (∀ v ∈ φ.vars, ∃ c ∈ parts, v ∈ c.vars) ∧
    parts.Nodup ∧
    (∀ c ∈ parts, c.vars.card < φ.vars.card) ∧
    (∀ c ∈ parts, IsReach R c) ∧
    componentModelCount φ = (parts.map componentModelCount).prod := by
  classical
  have hTV : TermsInVars φ := hR.termsInVars
  have hcard : ¬ φ.vars.card ≤ 1 := by
    intro hle
    unfold splitComponent at hlarge
    simp [hle] at hlarge
  have hblocks_large : 1 <
      (buildComponentsAux VarID Cid φ (φ.vars.card + 1) φ.vars).length := by
    unfold splitComponent at hlarge
    simp only [hcard, if_false] at hlarge
    by_cases hbl : 1 <
        (buildComponentsAux VarID Cid φ (φ.vars.card + 1) φ.vars).length
    · exact hbl
    · rw [if_neg hbl] at hlarge
      simp at hlarge
  have hblocks_def : splitComponent VarID Cid φ =
      buildComponentsAux VarID Cid φ (φ.vars.card + 1) φ.vars := by
    unfold splitComponent
    rw [if_neg hcard, if_pos hblocks_large]
  have hspec := buildComponentsAux_spec (φ := φ) hTV (φ.vars.card + 1) φ.vars
    (Finset.Subset.refl _) (fun u hu => closureOf_subset_vars hu) (by omega)
  have hparts_eq : splitComponent VarID Cid φ =
      buildComponentsAux VarID Cid φ (φ.vars.card + 1) φ.vars := hblocks_def
  have hchild : ∀ c ∈ splitComponent VarID Cid φ, ∃ u ∈ φ.vars,
      c = childComponent VarID Cid φ (closureOf VarID Cid φ u) := by
    intro c hc
    rw [hparts_eq] at hc
    exact hspec.1 c hc
  have hnon : ∀ c ∈ splitComponent VarID Cid φ, c.vars.Nonempty := by
    intro c hc
    rw [hparts_eq] at hc
    exact hspec.2.1 c hc
  have hsubset : ∀ c ∈ splitComponent VarID Cid φ, c.vars ⊆ φ.vars := by
    intro c hc
    rw [hparts_eq] at hc
    exact hspec.2.2.1 c hc
  have hdisj : ∀ c₁ ∈ splitComponent VarID Cid φ, ∀ c₂ ∈ splitComponent VarID Cid φ,
      c₁ ≠ c₂ → ∀ w, w ∈ c₁.vars → w ∈ c₂.vars → False := by
    intro c₁ hc₁ c₂ hc₂ hne w hw₁ hw₂
    rw [hparts_eq] at hc₁ hc₂
    exact hspec.2.2.2.1 c₁ hc₁ c₂ hc₂ hne w hw₁ hw₂
  have hcover : ∀ v ∈ φ.vars, ∃ c ∈ splitComponent VarID Cid φ, v ∈ c.vars := by
    intro v hv
    have hcov := hspec.2.2.2.2.1 v hv
    obtain ⟨c, hc, hvc⟩ := hcov
    exact ⟨c, by rw [hparts_eq]; exact hc, hvc⟩
  have hnodup : (splitComponent VarID Cid φ).Nodup := by
    rw [hparts_eq]
    exact hspec.2.2.2.2.2
  have hsmall : ∀ c ∈ splitComponent VarID Cid φ, c.vars.card < φ.vars.card := by
    intro c hc
    have hother : ∃ d ∈ splitComponent VarID Cid φ, d ≠ c := by
      have hcget : ∃ i : Fin (splitComponent VarID Cid φ).length,
          (splitComponent VarID Cid φ).get i = c := by
        rw [← List.mem_iff_get]
        exact hc
      obtain ⟨i, hi⟩ := hcget
      have hlen : 1 < (splitComponent VarID Cid φ).length := hlarge
      let j : Fin (splitComponent VarID Cid φ).length :=
        if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hji : j ≠ i := by
        intro hEq
        by_cases h0 : i.1 = 0
        · have hj : j.1 = 1 := by simp [j, h0]
          have hv := congrArg Fin.val hEq
          rw [hj] at hv
          omega
        · have hj : j.1 = 0 := by simp [j, h0]
          have hv := congrArg Fin.val hEq
          rw [hj] at hv
          omega
      refine ⟨(splitComponent VarID Cid φ).get j, List.get_mem .., ?_⟩
      intro hEq
      have hjc : (splitComponent VarID Cid φ).get j =
          (splitComponent VarID Cid φ).get i := by rw [hEq, hi]
      exact hji ((hnodup.get_inj_iff).mp hjc)
    obtain ⟨d, hd, hdne⟩ := hother
    have hsub : c.vars ⊆ φ.vars := hsubset c hc
    have hne : c.vars ≠ φ.vars := by
      intro hEq
      obtain ⟨w, hw⟩ := hnon d hd
      have hwφ : w ∈ φ.vars := hsubset d hd hw
      have hwC : w ∈ c.vars := by rw [hEq]; exact hwφ
      exact hdisj c hc d hd hdne.symm w hwC hw
    have hssub : c.vars ⊂ φ.vars := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact Finset.card_lt_card hssub
  have hreach : ∀ c ∈ splitComponent VarID Cid φ, IsReach R c := by
    intro c hc
    obtain ⟨u, hu, hcEq⟩ := hchild c hc
    rw [hcEq]
    exact isReach_childComponent hR (closureOf_subset_vars hu)
  have hprod : componentModelCount φ =
      ((splitComponent VarID Cid φ).map componentModelCount).prod :=
    componentModelCount_list_prod hTV (splitComponent VarID Cid φ)
      hchild hcover hdisj hnodup hnonempty
  exact ⟨hchild, hnon, hsubset, hdisj, hcover, hnodup, hsmall, hreach, hprod⟩

end ProductDecomposition

section PickNext

variable {VarID : Type} [DecidableEq VarID] [LinearOrder VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma pickNextLit_eq_none_iff (φ : Component VarID Cid) (σ : PartialAssignment VarID) :
    pickNextLit VarID Cid φ σ = none ↔ φ.vars = ∅ := by
  unfold pickNextLit
  cases hmin : Finset.min φ.vars with
  | top =>
    constructor
    · intro _; exact Finset.min_eq_top.mp hmin
    · intro _; simp [hmin]
  | coe v =>
    have hv : v ∈ φ.vars := Finset.mem_of_min hmin
    constructor
    · intro h
      simp [hmin] at h
    · intro hempty
      rw [hempty] at hv
      simp at hv

lemma pickNextLit_some_mem (φ : Component VarID Cid) (σ : PartialAssignment VarID)
    {l : Literal VarID} (h : pickNextLit VarID Cid φ σ = some l) :
    l.var ∈ φ.vars := by
  unfold pickNextLit at h
  cases hmin : Finset.min φ.vars with
  | top => simp [hmin] at h
  | coe v =>
    have hv : v ∈ φ.vars := Finset.mem_of_min hmin
    simp [hmin] at h
    rw [← h]
    exact hv

end PickNext

end Formalization15YangSat25Counting.Analysis
