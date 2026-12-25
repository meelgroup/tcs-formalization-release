import Formalization1DalirrooyfardSosa2.Model.Prelude
import Formalization1DalirrooyfardSosa2.Model.Program
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Chain

set_option autoImplicit false

/-!
# Proof-side sequential greedy MIS system and query paths

This file introduces the proof-side definitions used in the analysis of the paper's
`thm:main-edge-query`.  They are independent of the executable local `Program`
definitions except for sharing `permRank`, and are used to prove the deterministic
bridge and the supermartingale drift.
-/

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local alias for the paper's 1-based rank. -/
abbrev rank (π : V ≃ Fin (Fintype.card V)) (v : V) : ℕ := permRank π v

lemma rank_le_card (π : V ≃ Fin (Fintype.card V)) (v : V) :
    rank π v ≤ Fintype.card V := by
  unfold rank permRank
  have h : (π v).val < Fintype.card V := (π v).isLt
  omega

lemma rank_ne_zero (π : V ≃ Fin (Fintype.card V)) (v : V) : rank π v ≠ 0 := by
  unfold rank permRank
  omega

lemma rank_injective {π : V ≃ Fin (Fintype.card V)} : Function.Injective (rank π) := by
  intro a b h
  unfold rank permRank at h
  apply π.injective
  apply Fin.ext
  omega

lemma rank_lt_iff {π : V ≃ Fin (Fintype.card V)} {a b : V} :
    rank π a < rank π b ↔ π a < π b := by
  unfold rank permRank
  simp only [Fin.lt_def]
  omega

/-- One reveal step of the sequential greedy MIS process (without neighbor ordering). -/
def step (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (I : Finset V) (s : ℕ) : Finset V :=
  if h : s < Fintype.card V then
    let v : V := π.symm ⟨s, h⟩
    if (Finset.univ.filter
        (fun w => G.Adj v w ∧ rank π w < rank π v ∧ w ∈ I)).card = 0
    then I ∪ {v} else I
  else I

/-- The sequence `I_0, I_1, ...` of greedy MIS states. -/
def IOf (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) : ℕ → Finset V
  | 0 => ∅
  | s + 1 => step G π (IOf G π s) s

lemma step_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (I : Finset V) (s : ℕ) :
    I ⊆ step G π I s := by
  intro x hx
  unfold step
  split
  · dsimp only
    split
    · exact Finset.mem_union_left _ hx
    · exact hx
  · exact hx

lemma IOf_step_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (s : ℕ) :
    IOf G π s ⊆ IOf G π (s + 1) :=
  step_subset G π (IOf G π s) s

lemma IOf_mono_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (s : ℕ) :
    ∀ k : ℕ, IOf G π s ⊆ IOf G π (s + k)
  | 0 => by simp
  | k + 1 => by
      have h1 := IOf_mono_add G π s k
      have h2 := IOf_step_subset G π (s + k)
      have h3 := Finset.Subset.trans h1 h2
      simpa [Nat.add_assoc] using h3

lemma IOf_mono_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {s t : ℕ} (h : s ≤ t) :
    IOf G π s ⊆ IOf G π t := by
  have h1 := IOf_mono_add G π s (t - s)
  rwa [Nat.add_sub_of_le h] at h1

lemma mem_step_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (I : Finset V) (s : ℕ) (x : V) :
    x ∈ step G π I s ↔
      x ∈ I ∨
        ∃ h : s < Fintype.card V,
          x = π.symm ⟨s, h⟩ ∧
          (Finset.univ.filter
            (fun w => G.Adj (π.symm ⟨s, h⟩) w ∧
              rank π w < rank π (π.symm ⟨s, h⟩) ∧ w ∈ I)).card = 0 := by
  unfold step
  split
  · next h =>
      dsimp only
      split
      · next hzero =>
          constructor
          · intro hx
            rcases Finset.mem_union.mp hx with hx | hx
            · exact Or.inl hx
            · right
              refine ⟨h, ?_, hzero⟩
              simpa using hx
          · intro hx
            rcases hx with hx | ⟨h', hxeq, _⟩
            · exact Finset.mem_union_left _ hx
            · have : x = π.symm ⟨s, h⟩ := hxeq
              subst this
              exact Finset.mem_union_right _ (by simp)
      · next hne =>
          constructor
          · intro hx; exact Or.inl hx
          · intro hx
            rcases hx with hx | ⟨_, _, hzero⟩
            · exact hx
            · exact False.elim (hne hzero)
  · next h =>
      constructor
      · intro hx; exact Or.inl hx
      · intro hx
        rcases hx with hx | ⟨h', _, _⟩
        · exact hx
        · exact False.elim (h h')

lemma IOf_mem_rank_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) :
    ∀ (s : ℕ) (x : V), x ∈ IOf G π s → rank π x ≤ s
  | 0, x, hx => by
      simp [IOf] at hx
  | s + 1, x, hx => by
      rw [IOf] at hx
      rw [mem_step_iff] at hx
      rcases hx with hx | ⟨h, rfl, _⟩
      · have hle := IOf_mem_rank_le G π s x hx
        omega
      · unfold rank permRank
        simp

lemma IOf_stable_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (s : ℕ) {x : V} (hx : rank π x ≤ s) :
    x ∈ IOf G π s ↔ x ∈ IOf G π (s + 1) := by
  constructor
  · exact fun h => IOf_step_subset G π s h
  · intro h
    rw [IOf] at h
    rw [mem_step_iff] at h
    rcases h with h | ⟨hlt, hxeq, _⟩
    · exact h
    · exfalso
      have hrank : rank π x = s + 1 := by
        subst hxeq
        unfold rank permRank
        simp
      omega

lemma IOf_stable_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {s t : ℕ} (hst : s ≤ t) {x : V}
    (hx : rank π x ≤ s) :
    x ∈ IOf G π s ↔ x ∈ IOf G π t := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
      have hx' : rank π x ≤ t := le_trans hx hst
      exact ih.trans (IOf_stable_succ G π t hx')

lemma mem_IOf_rank (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {x : V} :
    x ∈ IOf G π (rank π x) ↔ x ∈ IOf G π (Fintype.card V) :=
  IOf_stable_ge (G := G) (π := π) (x := x) (s := rank π x)
    (t := Fintype.card V) (rank_le_card π x) (le_refl _)

lemma IOf_final_step_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (x : V) :
    x ∈ IOf G π (Fintype.card V) ↔
      x ∈ IOf G π (rank π x) := by
  symm
  exact mem_IOf_rank G π

lemma IOf_selected_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (x : V) :
    x ∈ IOf G π (Fintype.card V) ↔
      ∀ w, G.Adj x w → rank π w < rank π x →
        w ∉ IOf G π (Fintype.card V) := by
  constructor
  · intro hx w hadj hlt hw
    have hxpos := rank_ne_zero π x
    set s := rank π x - 1 with hs
    have hsx : s + 1 = rank π x := by omega
    have hst_n : s ≤ Fintype.card V := by
      have := rank_le_card π x
      omega
    have hxadd : x ∈ step G π (IOf G π s) s := by
      have hxmem : x ∈ IOf G π (s + 1) := by
        rw [hsx]
        exact (mem_IOf_rank G π).mpr hx
      simpa only [IOf] using hxmem
    rw [mem_step_iff] at hxadd
    rcases hxadd with hxold | ⟨hltcard, hxeq, hzero⟩
    · -- x was already present before its own rank: impossible by rank bound
      have := IOf_mem_rank_le G π s x hxold
      omega
    · -- the filter at step s is empty
      have hwrank : rank π w ≤ s := by omega
      have hwmem_s : w ∈ IOf G π s ↔ w ∈ IOf G π (Fintype.card V) :=
        IOf_stable_ge G π hst_n hwrank
      have hwmem_false : w ∉ IOf G π s := by
        intro hws
        have hfil : w ∈ Finset.univ.filter
            (fun w => G.Adj (π.symm ⟨s, hltcard⟩) w ∧
              rank π w < rank π (π.symm ⟨s, hltcard⟩) ∧ w ∈ IOf G π s) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hws⟩
          · have hxv : π.symm ⟨s, hltcard⟩ = x := hxeq.symm
            rw [hxv]; exact hadj
          · have hxv : π.symm ⟨s, hltcard⟩ = x := hxeq.symm
            rw [hxv]
            change rank π w < rank π x
            omega
        have hpos : 0 < (Finset.univ.filter
            (fun w => G.Adj (π.symm ⟨s, hltcard⟩) w ∧
              rank π w < rank π (π.symm ⟨s, hltcard⟩) ∧ w ∈ IOf G π s)).card :=
          Finset.card_pos.mpr ⟨w, hfil⟩
        omega
      exact hwmem_false (hwmem_s.mpr hw)
  · intro hall
    by_contra hxnot
    have hxrankmem : x ∉ IOf G π (rank π x) := by
      intro h
      exact hxnot ((mem_IOf_rank G π).mp h)
    have hxpos := rank_ne_zero π x
    set s := rank π x - 1 with hs
    have hsx : s + 1 = rank π x := by omega
    have hltcard : s < Fintype.card V := by
      have := rank_le_card π x
      omega
    have hst_n : s ≤ Fintype.card V := le_of_lt hltcard
    -- at its own step, x was not added, so some earlier neighbor was in I_s
    have hstep : x ∉ step G π (IOf G π s) s := by
      intro h
      apply hxrankmem
      have hxmem : x ∈ IOf G π (s + 1) := by
        simpa only [IOf] using h
      rw [hsx] at hxmem
      exact hxmem
    rw [mem_step_iff] at hstep
    have hxeq_true : x = π.symm ⟨s, hltcard⟩ := by
      have hfin : (⟨s, hltcard⟩ : Fin (Fintype.card V)) = π x := by
        apply Fin.ext
        dsimp
        have hv : (π x).val + 1 = s + 1 := hsx
        omega
      calc x = π.symm (π x) := (Equiv.symm_apply_apply π x).symm
        _ = π.symm ⟨s, hltcard⟩ := by rw [hfin]
    have hnot : ¬ (∃ h : s < Fintype.card V,
        x = π.symm ⟨s, h⟩ ∧
          (Finset.univ.filter
            (fun w => G.Adj (π.symm ⟨s, h⟩) w ∧
              rank π w < rank π (π.symm ⟨s, h⟩) ∧ w ∈ IOf G π s)).card = 0) := by
      intro hh
      exact hstep (Or.inr hh)
    have hnotzero : (Finset.univ.filter
        (fun w => G.Adj (π.symm ⟨s, hltcard⟩) w ∧
          rank π w < rank π (π.symm ⟨s, hltcard⟩) ∧ w ∈ IOf G π s)).card ≠ 0 := by
      intro hz
      exact hnot ⟨hltcard, hxeq_true, hz⟩
    obtain ⟨w, hwfil⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnotzero)
    rw [Finset.mem_filter] at hwfil
    rcases hwfil with ⟨_, hadj, hlt, hwmem⟩
    have hv : π.symm ⟨s, hltcard⟩ = x := hxeq_true.symm
    rw [hv] at hadj hlt
    have hwrank : rank π w ≤ s := by
      have : rank π w < rank π x := hlt
      omega
    have hwfull : w ∈ IOf G π (Fintype.card V) :=
      (IOf_stable_ge G π hst_n hwrank).mp hwmem
    exact hall w hadj hlt hwfull

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
