import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Mathlib.Data.Fintype.Sum

/-!
# The alternating walk behind `|OPT| <= |M| + |Starts OPT M|`

This file proves the one genuinely combinatorial fact used by
`Formalization3KonradEsa26Matchin.Analysis.optCardLeCardAddStartsCard`: the
"terminal injection"

`{a ∈ A(OPT) : a ∉ A(M), a ∉ S} ↪ {a' ∈ A(M) : a' ∉ A(OPT)}`.

For an `A`-vertex `a` covered by `OPT` but not by `M`, follow the alternating
walk `a --OPT-- b --M-- a' --OPT-- ...`.  Its successor on the `A` side is
`succ`.  If the walk stopped at a `B`-vertex unmatched in `M`, its finite
prefix would be an explicit augmenting path (`AugPath OPT M _`) starting at
`a`, contradicting `a ∉ Starts OPT M`.  Hence it stops at an `A`-vertex that is
matched in `M` but not in `OPT`, which is the terminal.  The successor is
injective on the moving set and `a` (unmatched in `M`) is not in its image, so
the walk cannot cycle; consequently distinct starts have distinct terminals.

This is the paper's step `|M| + |A| = |OPT|`
(main.tex:238), replaced by the correct inequality.  The paper does not prove
the equality; it fails when `OPT` is not maximum, and the inequality proved
here needs no maximality.

## Main results

* `exists_injective_terminal_of_not_starts` — the terminal injection.

## Provenance

The paper states neither the walk nor this injection; it is the missing proof of
its unproved `|M| + |A| = |OPT|` step, so everything here is `INTERNAL`.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-! ## `A`- and `B`-endpoint membership -/

theorem mem_Averts {M : Finset (A × B)} {a : A} :
    a ∈ Averts M ↔ ∃ b, (a, b) ∈ M := by
  unfold Averts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e.2, by rw [← h]; exact he⟩
  · rintro ⟨b, hb⟩
    exact ⟨(a, b), hb, rfl⟩

theorem mem_Bverts {M : Finset (A × B)} {b : B} :
    b ∈ Bverts M ↔ ∃ a, (a, b) ∈ M := by
  unfold Bverts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e.1, by rw [← h]; exact he⟩
  · rintro ⟨a, ha⟩
    exact ⟨(a, b), ha, rfl⟩

/-! ## Partner maps -/

/-- The `OPT`-partner of `a`: the unique `b` with `(a,b) ∈ OPT` when it exists,
and an arbitrary default otherwise. -/
noncomputable def optMate [Nonempty B] (OPT : Finset (A × B)) (a : A) : B :=
  if h : ∃ b, (a, b) ∈ OPT then h.choose else Classical.arbitrary B

theorem optMate_mem [Nonempty B] (OPT : Finset (A × B)) (a : A)
    (h : ∃ b, (a, b) ∈ OPT) : (a, optMate OPT a) ∈ OPT := by
  rw [optMate, dif_pos h]
  exact h.choose_spec

theorem optMate_eq [Nonempty B] {E OPT : Finset (A × B)} (hOPT : IsMatching E OPT)
    {a : A} {b : B} (hb : (a, b) ∈ OPT) : optMate OPT a = b := by
  have h : ∃ b, (a, b) ∈ OPT := ⟨b, hb⟩
  have hm := optMate_mem OPT a h
  have hch : optMate OPT a = h.choose := by rw [optMate, dif_pos h]
  rw [hch] at hm ⊢
  exact hOPT.2.1 a h.choose b hm hb

/-- The `M`-partner of `b`: the unique `a` with `(a,b) ∈ M` when it exists,
and an arbitrary default otherwise. -/
noncomputable def mMate [Nonempty A] (M : Finset (A × B)) (b : B) : A :=
  if h : ∃ a, (a, b) ∈ M then h.choose else Classical.arbitrary A

theorem mMate_mem [Nonempty A] (M : Finset (A × B)) (b : B)
    (h : ∃ a, (a, b) ∈ M) : (mMate M b, b) ∈ M := by
  rw [mMate, dif_pos h]
  exact h.choose_spec

theorem mMate_eq [Nonempty A] {E M : Finset (A × B)} (hM : IsMatching E M)
    {a : A} {b : B} (hb : (a, b) ∈ M) : mMate M b = a := by
  have h : ∃ a, (a, b) ∈ M := ⟨a, hb⟩
  have hm := mMate_mem M b h
  have hch : mMate M b = h.choose := by rw [mMate, dif_pos h]
  rw [hch] at hm ⊢
  exact hM.2.2 h.choose a b hm hb

theorem optMate_eq_of_mem_Averts [Nonempty B] {E OPT : Finset (A × B)}
    (hOPT : IsMatching E OPT) {a : A} (ha : a ∈ Averts OPT) :
    (a, optMate OPT a) ∈ OPT :=
  optMate_mem OPT a (mem_Averts.mp ha)

theorem mMate_eq_of_mem_Bverts [Nonempty A] {E M : Finset (A × B)}
    (hM : IsMatching E M) {b : B} (hb : b ∈ Bverts M) :
    (mMate M b, b) ∈ M :=
  mMate_mem M b (mem_Bverts.mp hb)

/-! ## The alternating successor -/

/-- The moving set: `a` is covered by `OPT` and its `OPT`-partner is covered by
`M`.  On this set the alternating walk takes a step. -/
def P [Nonempty B] (OPT M : Finset (A × B)) (a : A) : Prop :=
  a ∈ Averts OPT ∧ optMate OPT a ∈ Bverts M

/-- The alternating successor on the `A` side: from `a` follow its `OPT`-edge
and then the `M`-edge of the `B`-endpoint.  Outside the moving set it is the
identity, so its iterates eventually reach a fixed point. -/
noncomputable def succ [Nonempty A] [Nonempty B]
    (OPT M : Finset (A × B)) (a : A) : A :=
  if ha : a ∈ Averts OPT then
    if hb : optMate OPT a ∈ Bverts M then mMate M (optMate OPT a) else a
  else a

theorem succ_eq_self_of_not_P [Nonempty A] [Nonempty B]
    {OPT M : Finset (A × B)} {a : A} (h : ¬ P OPT M a) : succ OPT M a = a := by
  unfold succ P at *
  by_cases ha : a ∈ Averts OPT
  · by_cases hb : optMate OPT a ∈ Bverts M
    · exact absurd ⟨ha, hb⟩ h
    · rw [dif_pos ha, dif_neg hb]
  · rw [dif_neg ha]

theorem succ_eq_of_P [Nonempty A] [Nonempty B]
    {OPT M : Finset (A × B)} {a : A} (h : P OPT M a) :
    succ OPT M a = mMate M (optMate OPT a) := by
  obtain ⟨ha, hb⟩ := h
  unfold succ
  rw [dif_pos ha, dif_pos hb]

theorem succ_mem_Averts [Nonempty A] [Nonempty B]
    {E OPT M : Finset (A × B)} (hM : IsMatching E M) {a : A} (h : P OPT M a) :
    succ OPT M a ∈ Averts M := by
  obtain ⟨ha, hb⟩ := h
  rw [succ_eq_of_P ⟨ha, hb⟩]
  exact mem_Averts.mpr ⟨optMate OPT a, mMate_eq_of_mem_Bverts hM hb⟩

/-- The successor is injective on the moving set. -/
theorem succ_inj_of_P [Nonempty A] [Nonempty B]
    {E OPT M : Finset (A × B)} (hOPT : IsMatching E OPT) (hM : IsMatching E M)
    {a a' : A} (ha : P OPT M a) (ha' : P OPT M a')
    (h : succ OPT M a = succ OPT M a') : a = a' := by
  obtain ⟨haA, haB⟩ := ha
  obtain ⟨haA', haB'⟩ := ha'
  rw [succ_eq_of_P ⟨haA, haB⟩, succ_eq_of_P ⟨haA', haB'⟩] at h
  have hb1 : (mMate M (optMate OPT a), optMate OPT a) ∈ M :=
    mMate_eq_of_mem_Bverts hM haB
  have hb2 : (mMate M (optMate OPT a'), optMate OPT a') ∈ M :=
    mMate_eq_of_mem_Bverts hM haB'
  rw [← h] at hb2
  have hbeq : optMate OPT a = optMate OPT a' := hM.2.1 _ _ _ hb1 hb2
  have hopta : (a, optMate OPT a) ∈ OPT := optMate_eq_of_mem_Averts hOPT haA
  have hopta' : (a', optMate OPT a) ∈ OPT := by
    rw [hbeq]; exact optMate_eq_of_mem_Averts hOPT haA'
  exact hOPT.2.2 a a' (optMate OPT a) hopta hopta'

/-! ## The orbit is simple until it stops -/

theorem iterate_step [Nonempty A] [Nonempty B] (OPT M : Finset (A × B)) (n : ℕ)
    (a : A) : (succ OPT M)^[n + 1] a = succ OPT M ((succ OPT M)^[n] a) := by
  rw [← Nat.succ_eq_add_one n, Function.iterate_succ_apply']

/-- Along the moving set the orbit of `succ` never repeats: the first index of a
repeat must be `0` (giving `a ∈ Averts M`, impossible) or leads to a smaller
repeat by injectivity of `succ` on the moving set. -/
theorem orbit_ne [Nonempty A] [Nonempty B] {E OPT M : Finset (A × B)}
    (hOPT : IsMatching E OPT) (hM : IsMatching E M) {a : A}
    (haM : a ∉ Averts M) :
    ∀ n : ℕ, (∀ k < n, P OPT M ((succ OPT M)^[k] a)) →
      ∀ k < n, (succ OPT M)^[k] a ≠ (succ OPT M)^[n] a := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hP k hk
    intro heq
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- `k = 0`: the orbit value is `a`, but `succ` of a moving point is in `Averts M`
      have hnpos : 0 < n := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      subst hm
      have hstep : (succ OPT M)^[m.succ] a = succ OPT M ((succ OPT M)^[m] a) :=
        Function.iterate_succ_apply' (succ OPT M) m a
      have hinP : P OPT M ((succ OPT M)^[m] a) := hP m (by omega)
      have haeq : a = succ OPT M ((succ OPT M)^[m] a) := by
        rw [hk0] at heq
        rw [Function.iterate_zero_apply] at heq
        calc a = (succ OPT M)^[m.succ] a := heq
          _ = succ OPT M ((succ OPT M)^[m] a) := hstep
      have : succ OPT M ((succ OPT M)^[m] a) ∈ Averts M := succ_mem_Averts hM hinP
      rw [← haeq] at this
      exact haM this
    · -- `k > 0`: peel one `succ` from both sides and use injectivity, then the IH
      have hnpos : 0 < n := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      subst hm
      have hstepk : (succ OPT M)^[k] a = succ OPT M ((succ OPT M)^[k - 1] a) := by
        have := iterate_step OPT M (k - 1) a
        rwa [show (k - 1) + 1 = k by omega] at this
      have hstepn : (succ OPT M)^[m.succ] a = succ OPT M ((succ OPT M)^[m] a) :=
        Function.iterate_succ_apply' (succ OPT M) m a
      have hPk : P OPT M ((succ OPT M)^[k - 1] a) := hP (k - 1) (by omega)
      have hPn : P OPT M ((succ OPT M)^[m] a) := hP m (by omega)
      have hpred : (succ OPT M)^[k - 1] a = (succ OPT M)^[m] a := by
        apply succ_inj_of_P hOPT hM hPk hPn
        rw [← hstepk, ← hstepn]
        exact heq
      -- the IH at `m` refutes `hpred`
      exact ih m (by omega) (fun j hj => hP j (by omega)) (k - 1) (by omega) hpred

/-- The orbit must stop: otherwise its first `card A + 1` values are distinct, a
pigeonhole contradiction. -/
theorem exists_stop [Nonempty A] [Nonempty B] {E OPT M : Finset (A × B)}
    (hOPT : IsMatching E OPT) (hM : IsMatching E M) {a : A}
    (haM : a ∉ Averts M) :
    ∃ n, ¬ P OPT M ((succ OPT M)^[n] a) := by
  by_contra h
  push_neg at h
  have hinj : Set.InjOn (fun n => (succ OPT M)^[n] a)
      ↑(Finset.range (Fintype.card A + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (orbit_ne hOPT hM haM j (fun k _ => h k) i hlt)
    · exact heq
    · exact absurd hij.symm (orbit_ne hOPT hM haM i (fun k _ => h k) j hgt)
  have hcard : ((Finset.range (Fintype.card A + 1)).image
      (fun n => (succ OPT M)^[n] a)).card = Fintype.card A + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : ((Finset.range (Fintype.card A + 1)).image
      (fun n => (succ OPT M)^[n] a)).card ≤ Fintype.card A := by
    calc _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card A := Finset.card_univ
  omega

/-- The orbit stops within `card A` steps. -/
theorem exists_stop_le [Nonempty A] [Nonempty B] {E OPT M : Finset (A × B)}
    (hOPT : IsMatching E OPT) (hM : IsMatching E M) {a : A}
    (haM : a ∉ Averts M) :
    ∃ n, n ≤ Fintype.card A ∧ ¬ P OPT M ((succ OPT M)^[n] a) := by
  by_contra h
  push_neg at h
  have hall : ∀ k ≤ Fintype.card A, P OPT M ((succ OPT M)^[k] a) :=
    fun k hk => h k hk
  have hinj : Set.InjOn (fun n => (succ OPT M)^[n] a)
      ↑(Finset.range (Fintype.card A + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (orbit_ne hOPT hM haM j (fun k hk => hall k (by omega)) i hlt)
    · exact heq
    · exact absurd hij.symm (orbit_ne hOPT hM haM i (fun k hk => hall k (by omega)) j hgt)
  have hcard : ((Finset.range (Fintype.card A + 1)).image
      (fun n => (succ OPT M)^[n] a)).card = Fintype.card A + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : ((Finset.range (Fintype.card A + 1)).image
      (fun n => (succ OPT M)^[n] a)).card ≤ Fintype.card A := by
    calc _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card A := Finset.card_univ
  omega

/-- A vertex of `A(OPT)` unmatched in `M` that is not a start lies on the moving
set: its `OPT`-partner must be matched in `M`, otherwise the single edge is an
augmenting path of length `1` starting at it. -/
theorem mem_P_of_not_mem_Averts_not_starts [Nonempty A] [Nonempty B]
    {OPT M : Finset (A × B)} {a : A}
    (haA : a ∈ Averts OPT) (haM : a ∉ Averts M) (haS : a ∉ Starts OPT M) :
    P OPT M a := by
  refine ⟨haA, ?_⟩
  by_contra hb
  have hbM : ∀ a' : A, (a', optMate OPT a) ∉ M :=
    fun a' h => hb (mem_Bverts.mpr ⟨a', h⟩)
  have hopt : (a, optMate OPT a) ∈ OPT :=
    optMate_mem OPT a (mem_Averts.mp haA)
  have ha_not : ∀ b' : B, (a, b') ∉ M := by
    intro b' h
    exact haM (mem_Averts.mpr ⟨b', h⟩)
  let P0 : AugPath OPT M 0 :=
    { a := fun _ => a
      b := fun _ => optMate OPT a
      a_inj := by intro i j _; exact Fin.ext (by omega)
      b_inj := by intro i j _; exact Fin.ext (by omega)
      opt_edge := by intro i; exact hopt
      m_edge := by intro i; exact i.elim0
      first_unmatched := by intro b'; exact ha_not b'
      last_unmatched := by intro a'; exact hbM a' }
  have haS' : a ∈ Starts OPT M := by
    rw [mem_starts]
    exact ⟨haA, 0, P0, rfl⟩
  exact haS haS'

/-- If the orbit from `a` stops at an `A`-vertex that is still covered by `OPT`,
then the finite alternating prefix is an explicit augmenting path starting at `a`,
so `a ∈ Starts OPT M`.  Contrapositively, a vertex of `U` has a terminal not in
`A(OPT)`. -/
theorem starts_of_bad_terminal [Nonempty A] [Nonempty B]
    {E OPT M : Finset (A × B)} (hOPT : IsMatching E OPT) (hM : IsMatching E M)
    {a : A} (haA : a ∈ Averts OPT) (haM : a ∉ Averts M) (haS : a ∉ Starts OPT M)
    (n0 : ℕ) (hn0pos : 0 < n0)
    (hn0min : ∀ m < n0, P OPT M ((succ OPT M)^[m] a))
    (hn0bad : ¬ P OPT M ((succ OPT M)^[n0] a))
    (htA : (succ OPT M)^[n0] a ∈ Averts OPT) : False := by
  let f := succ OPT M
  let aa : Fin (n0 + 1) → A := fun i => f^[i.val] a
  let bb : Fin (n0 + 1) → B := fun i => optMate OPT (aa i)
  have haa_mem_Averts : ∀ i : Fin (n0 + 1), aa i ∈ Averts OPT := by
    intro i
    have hle : i.val ≤ n0 := Nat.le_of_lt_succ i.isLt
    rcases lt_or_eq_of_le hle with hi | hi
    · exact (hn0min i.val hi).1
    · have : aa i = f^[n0] a := by
        show f^[i.val] a = f^[n0] a
        rw [hi]
      rw [this]; exact htA
  have hopt_edge : ∀ i : Fin (n0 + 1), (aa i, bb i) ∈ OPT := by
    intro i
    exact optMate_mem OPT (aa i) (mem_Averts.mp (haa_mem_Averts i))
  have haa_inj : Function.Injective aa := by
    intro i j hij
    change f^[i.val] a = f^[j.val] a at hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij (orbit_ne hOPT hM haM j.val (fun k hk => hn0min k (by omega)) i.val hlt)
    · exact absurd hij.symm (orbit_ne hOPT hM haM i.val (fun k hk => hn0min k (by omega)) j.val hgt)
  have hbb_inj : Function.Injective bb := by
    intro i j hij
    change optMate OPT (aa i) = optMate OPT (aa j) at hij
    have hopti : (aa i, optMate OPT (aa i)) ∈ OPT :=
      optMate_mem OPT (aa i) (mem_Averts.mp (haa_mem_Averts i))
    have hoptj : (aa j, optMate OPT (aa i)) ∈ OPT := by
      rw [hij]
      exact optMate_mem OPT (aa j) (mem_Averts.mp (haa_mem_Averts j))
    exact haa_inj (hOPT.2.2 (aa i) (aa j) (optMate OPT (aa i)) hopti hoptj)
  have hm_edge : ∀ i : Fin n0, (aa i.succ, bb i.castSucc) ∈ M := by
    intro i
    have hP : P OPT M (aa i.castSucc) := by
      show P OPT M (f^[i.val] a)
      exact hn0min i.val i.isLt
    have hsucc : aa i.succ = succ OPT M (aa i.castSucc) := by
      show f^[i.succ.val] a = succ OPT M (f^[i.val] a)
      rw [show i.succ.val = i.val + 1 by simp [Fin.val_succ]]
      rw [iterate_step OPT M i.val a]
    have hm : (succ OPT M (aa i.castSucc), optMate OPT (aa i.castSucc)) ∈ M := by
      rw [succ_eq_of_P hP]
      exact mMate_eq_of_mem_Bverts hM hP.2
    show (aa i.succ, optMate OPT (aa i.castSucc)) ∈ M
    rw [hsucc]
    exact hm
  have hfirst : ∀ b' : B, (aa ⟨0, Nat.succ_pos n0⟩, b') ∉ M := by
    intro b' h
    have haa0 : aa ⟨0, Nat.succ_pos n0⟩ = a := by
      show f^[0] a = a
      rw [Function.iterate_zero_apply]
    rw [haa0] at h
    exact haM (mem_Averts.mpr ⟨b', h⟩)
  have hlast : ∀ a' : A, (a', bb (Fin.last n0)) ∉ M := by
    intro a' h
    have hlastval : bb (Fin.last n0) = optMate OPT (f^[n0] a) := by
      show optMate OPT (aa (Fin.last n0)) = optMate OPT (f^[n0] a)
      congr 1
    rw [hlastval] at h
    have hbnot : optMate OPT (f^[n0] a) ∉ Bverts M := by
      intro hb
      exact hn0bad ⟨htA, hb⟩
    exact hbnot (mem_Bverts.mpr ⟨a', h⟩)
  let Q : AugPath OPT M n0 :=
    { a := aa
      b := bb
      a_inj := haa_inj
      b_inj := hbb_inj
      opt_edge := hopt_edge
      m_edge := hm_edge
      first_unmatched := hfirst
      last_unmatched := hlast }
  have haa0' : Q.a ⟨0, Nat.succ_pos n0⟩ = a := by
    show aa ⟨0, Nat.succ_pos n0⟩ = a
    show f^[0] a = a
    rw [Function.iterate_zero_apply]
  have haS' : a ∈ Starts OPT M := by
    rw [mem_starts]
    exact ⟨haA, n0, Q, haa0'⟩
  exact haS haS'

/-- **Injectivity of the terminal map.** Two vertices whose alternating orbits stop
at the same `A`-vertex are equal.  Walk the two orbits backwards from the common
terminal: `succ` is injective on the moving set, so the orbits agree all the way
down to the starts, and the shorter orbit cannot end first (its start would be an
image of `succ`, hence in `Averts M`). -/
theorem orbit_terminal_inj [Nonempty A] [Nonempty B] {E OPT M : Finset (A × B)}
    (hOPT : IsMatching E OPT) (hM : IsMatching E M) {a a' : A}
    (haM : a ∉ Averts M) (haM' : a' ∉ Averts M)
    {nx ny : ℕ}
    (hminx : ∀ m < nx, P OPT M ((succ OPT M)^[m] a))
    (hminy : ∀ m < ny, P OPT M ((succ OPT M)^[m] a'))
    (ht : (succ OPT M)^[nx] a = (succ OPT M)^[ny] a') : a = a' := by
  have key : ∀ i, i ≤ min nx ny →
      (succ OPT M)^[nx - i] a = (succ OPT M)^[ny - i] a' := by
    intro i
    induction i with
    | zero => intro _; simpa using ht
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hstepx : (succ OPT M)^[nx - i] a =
          succ OPT M ((succ OPT M)^[nx - i - 1] a) := by
        have := iterate_step OPT M (nx - i - 1) a
        rwa [show (nx - i - 1) + 1 = nx - i by omega] at this
      have hstepy : (succ OPT M)^[ny - i] a' =
          succ OPT M ((succ OPT M)^[ny - i - 1] a') := by
        have := iterate_step OPT M (ny - i - 1) a'
        rwa [show (ny - i - 1) + 1 = ny - i by omega] at this
      have hPx : P OPT M ((succ OPT M)^[nx - i - 1] a) := hminx (nx - i - 1) (by omega)
      have hPy : P OPT M ((succ OPT M)^[ny - i - 1] a') := hminy (ny - i - 1) (by omega)
      have heqmid : (succ OPT M)^[nx - i - 1] a = (succ OPT M)^[ny - i - 1] a' := by
        apply succ_inj_of_P hOPT hM hPx hPy
        rw [← hstepx, ← hstepy]
        exact hprev
      show (succ OPT M)^[nx - (i + 1)] a = (succ OPT M)^[ny - (i + 1)] a'
      rw [show nx - (i + 1) = nx - i - 1 by omega,
          show ny - (i + 1) = ny - i - 1 by omega]
      exact heqmid
  rcases le_total nx ny with hle | hle
  · have h1 := key nx (by omega)
    rw [Nat.sub_self, Function.iterate_zero_apply] at h1
    by_cases hny : ny = nx
    · rw [hny, Nat.sub_self, Function.iterate_zero_apply] at h1
      exact h1
    · have hstep : (succ OPT M)^[ny - nx] a' =
          succ OPT M ((succ OPT M)^[ny - nx - 1] a') := by
        have := iterate_step OPT M (ny - nx - 1) a'
        rwa [show (ny - nx - 1) + 1 = ny - nx by omega] at this
      have hP : P OPT M ((succ OPT M)^[ny - nx - 1] a') := hminy (ny - nx - 1) (by omega)
      have hmem : (succ OPT M)^[ny - nx] a' ∈ Averts M := by
        rw [hstep]; exact succ_mem_Averts hM hP
      rw [← h1] at hmem
      exact absurd hmem haM
  · have h1 := key ny (by omega)
    rw [Nat.sub_self, Function.iterate_zero_apply] at h1
    by_cases hnx : nx = ny
    · rw [hnx, Nat.sub_self, Function.iterate_zero_apply] at h1
      exact h1
    · have hstep : (succ OPT M)^[nx - ny] a =
          succ OPT M ((succ OPT M)^[nx - ny - 1] a) := by
        have := iterate_step OPT M (nx - ny - 1) a
        rwa [show (nx - ny - 1) + 1 = nx - ny by omega] at this
      have hP : P OPT M ((succ OPT M)^[nx - ny - 1] a) := hminx (nx - ny - 1) (by omega)
      have hmem : (succ OPT M)^[nx - ny] a ∈ Averts M := by
        rw [hstep]; exact succ_mem_Averts hM hP
      rw [h1] at hmem
      exact absurd hmem haM'

/-- **The terminal injection.**  `A(OPT) \ (A(M) ∪ S)` injects into
`A(M) \ A(OPT)`, the combinatorial content of `|OPT| ≤ |M| + |Starts OPT M|`. -/
theorem exists_injective_terminal_of_not_starts [Nonempty A] [Nonempty B]
    {E OPT M : Finset (A × B)} (hOPT : IsMatching E OPT) (hM : IsMatching E M) :
    ∃ g : {a : A // a ∈ Averts OPT ∧ a ∉ Averts M ∧ a ∉ Starts OPT M} →
          {a' : A // a' ∈ Averts M ∧ a' ∉ Averts OPT}, Function.Injective g := by
  classical
  let nx : {a : A // a ∈ Averts OPT ∧ a ∉ Averts M ∧ a ∉ Starts OPT M} → ℕ :=
    fun x => Nat.find (exists_stop hOPT hM x.2.2.1)
  have hspec : ∀ x, ¬ P OPT M ((succ OPT M)^[nx x] x.1) :=
    fun x => Nat.find_spec (exists_stop hOPT hM x.2.2.1)
  have hmin : ∀ x, ∀ m < nx x, P OPT M ((succ OPT M)^[m] x.1) := by
    intro x m hm
    exact of_not_not (Nat.find_min (exists_stop hOPT hM x.2.2.1) hm)
  have hpos : ∀ x, 0 < nx x := by
    intro x
    rcases Nat.eq_zero_or_pos (nx x) with h | h
    · have hPx : P OPT M x.1 :=
        mem_P_of_not_mem_Averts_not_starts x.2.1 x.2.2.1 x.2.2.2
      have hbad := hspec x
      rw [h, Function.iterate_zero_apply] at hbad
      exact absurd hPx hbad
    · exact h
  have hPterm : ∀ x, (succ OPT M)^[nx x] x.1 ∈ Averts M := by
    intro x
    have hxp := hpos x
    have hstep : (succ OPT M)^[nx x] x.1 =
        succ OPT M ((succ OPT M)^[nx x - 1] x.1) := by
      have := iterate_step OPT M (nx x - 1) x.1
      rwa [show (nx x - 1) + 1 = nx x by omega] at this
    rw [hstep]
    exact succ_mem_Averts hM (hmin x (nx x - 1) (by omega))
  have hNotA : ∀ x, (succ OPT M)^[nx x] x.1 ∉ Averts OPT := by
    intro x htA
    exact starts_of_bad_terminal hOPT hM x.2.1 x.2.2.1 x.2.2.2 (nx x) (hpos x)
      (hmin x) (hspec x) htA
  let g : {a : A // a ∈ Averts OPT ∧ a ∉ Averts M ∧ a ∉ Starts OPT M} →
          {a' : A // a' ∈ Averts M ∧ a' ∉ Averts OPT} :=
    fun x => ⟨(succ OPT M)^[nx x] x.1, hPterm x, hNotA x⟩
  refine ⟨g, ?_⟩
  intro x y hxy
  have ht : (succ OPT M)^[nx x] x.1 = (succ OPT M)^[nx y] y.1 :=
    congrArg Subtype.val hxy
  have haeq : x.1 = y.1 :=
    orbit_terminal_inj hOPT hM x.2.2.1 y.2.2.1 (hmin x) (hmin y) ht
  exact Subtype.ext haeq

end Formalization3KonradEsa26Matchin.Analysis
