import Formalization30AbateCav25Bisim.Model.Prelude

/-!
# From the class-indexed local condition `Psi` to stutter bisimulation

This file ports the path-splitting argument of Namjoshi's local-to-global
theorem to the class-indexed predicate `Psi` of `text/ndbl.tex:43-54`.
On a pair `s, t` with `Kernel f s t`, `Psi` measures rank with the parameter
`eta (f s)`; every disjunct preserves the class parameter along the reductions
needed by the block construction.  The resulting theorem
`psi_stutterBisim` is the substantive implication from the verifier's global
`Psi` condition to `StutterBisim` for the kernel of the classifier.
-/

set_option autoImplicit false

namespace Formalization30AbateCav25Bisim.Analysis

open Formalization30AbateCav25Bisim

/-- A path step is a class-preserving `s`-stutter with decreasing diagonal
rank, the second disjunct of `Psi`.
INTERNAL: proof-side unfolding of the second disjunct of `Psi`.
TEXLINE: text/ndbl.tex:43-54 -/
def PsiStutterStep {S C H : Type} (f : S -> C)
    (r : H -> S -> S -> Nat) (eta : C -> H) (s s' : S) : Prop :=
  f s = f s' ∧ r (eta (f s)) s' s' < r (eta (f s)) s s

/-- `Psi` on a related pair gives the adapted Namjoshi local condition, where
the first argument of the rank is kept fixed together with the class
parameter `eta (f s)`.
INTERNAL: translation from `Psi` to the local path-splitting condition.
TEXLINE: text/ndbl.tex:43-84 -/
theorem psi_to_local {S C H : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (f : S -> C) (r : H -> S -> S -> Nat)
    (eta : C -> H)
    (hpsi : ∀ s t : S, Kernel f s t -> Psi sigma f r eta s t) :
    ∀ s t : S, f s = f t -> ∀ s' : S, Trans sigma s s' ->
      (∃ t' : S, Trans sigma t t' ∧ f s' = f t') ∨
      PsiStutterStep f r eta s s' ∨
      (∃ t' : S, Trans sigma t t' ∧ f t = f t' ∧
        r (eta (f s)) s' t' < r (eta (f s)) s' t) := by
  intro s t hst s' hs'
  obtain ⟨i, rfl⟩ := hs'
  rcases hpsi s t hst i with ⟨j, hj⟩ | ⟨hss, hr⟩ | ⟨j, htj, hr⟩
  · exact Or.inl ⟨sigma j t, ⟨j, rfl⟩, hj⟩
  · exact Or.inr (Or.inl ⟨hss, hr⟩)
  · exact Or.inr (Or.inr ⟨sigma j t, ⟨j, rfl⟩, htj, hr⟩)

/-- If the current step `s -> s'` is not a `Psi`-stutter, then from any state
`t` in the same class there is a positive-length path ending in a state in the
class of `s'`, all of whose non-final states lie in the class of `s`.  The
proof is well-founded induction on `r (eta (f s)) s' ·`, using the third
disjunct of `Psi` as the recursive step.
INTERNAL: port of the local advance lemma to the class-indexed rank.
TEXLINE: text/ndbl.tex:43-84 -/
theorem psi_advance_of_not_stutter {S C H : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {r : H -> S -> S -> Nat}
    {eta : C -> H}
    (hpsi : ∀ s t : S, Kernel f s t -> Psi sigma f r eta s t)
    {s t s' : S} (hst : f s = f t) (hR : Trans sigma s s')
    (hnst : ¬ PsiStutterStep f r eta s s') :
    ∃ (n : Nat) (q : Nat -> S),
      1 ≤ n ∧ q 0 = t ∧
      (∀ m < n, Trans sigma (q m) (q (m + 1))) ∧
      (∀ m < n, f s = f (q m)) ∧
      f s' = f (q n) := by
  classical
  have hwf : WellFounded (fun t₁ t₂ : S => r (eta (f s)) s' t₁ < r (eta (f s)) s' t₂) :=
    InvImage.wf (fun t => r (eta (f s)) s' t) Nat.lt_wfRel.wf
  let C : S -> Prop := fun u =>
    f s = f u ->
      ∃ (n : Nat) (q : Nat -> S),
        1 ≤ n ∧ q 0 = u ∧
        (∀ m < n, Trans sigma (q m) (q (m + 1))) ∧
        (∀ m < n, f s = f (q m)) ∧
        f s' = f (q n)
  suffices h : C t from h hst
  refine hwf.induction t ?_
  intro u ih hu
  have hloc := psi_to_local sigma f r eta hpsi s u hu s' hR
  rcases hloc with ⟨t', hRut', hrel'⟩ | ⟨hss, hrank⟩ | ⟨t', hRut', hut', hrank⟩
  · refine ⟨1, (fun m => match m with | 0 => u | _ + 1 => t'), ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rfl
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simpa using hRut'
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simpa using hu
    · simpa using hrel'
  · exact absurd ⟨hss, hrank⟩ hnst
  · have hu' : f s = f t' := hu.trans hut'
    have hlt : r (eta (f s)) s' t' < r (eta (f s)) s' u := hrank
    obtain ⟨n, q, hn, hq0, hstep, hmid, hend⟩ := ih t' hlt hu'
    refine ⟨n + 1, (fun m => match m with | 0 => u | m + 1 => q m), ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rfl
    · intro m hm
      cases m with
      | zero => simpa [hq0] using hRut'
      | succ m' =>
          have hm' : m' < n := by omega
          simpa using hstep m' hm'
    · intro m hm
      cases m with
      | zero => simpa using hu
      | succ m' =>
          have hm' : m' < n := by omega
          simpa using hmid m' hm'
    · simpa using hend

/-- Along an infinite path there is a first index at which the step is not a
`Psi`-stutter.  Consecutive stutters keep the class parameter fixed and
strictly decrease the diagonal rank, so they cannot continue indefinitely.
INTERNAL: termination of a maximal run of `Psi`-stutters.
TEXLINE: text/ndbl.tex:43-84 -/
theorem psi_exists_stutter_break {S C H : Type}
    {f : S -> C} {r : H -> S -> S -> Nat} {eta : C -> H} {π : Nat -> S}
    (a : Nat) :
    ∃ j : Nat,
      (∀ m < j, PsiStutterStep f r eta (π (a + m)) (π (a + m + 1))) ∧
      ¬ PsiStutterStep f r eta (π (a + j)) (π (a + j + 1)) := by
  have aux : ∀ m : Nat, ∀ a : Nat,
      r (eta (f (π a))) (π a) (π a) = m ->
      ∃ j : Nat,
        (∀ k < j, PsiStutterStep f r eta (π (a + k)) (π (a + k + 1))) ∧
        ¬ PsiStutterStep f r eta (π (a + j)) (π (a + j + 1)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a ha
      by_cases hc : PsiStutterStep f r eta (π a) (π (a + 1))
      · have hpar : eta (f (π (a + 1))) = eta (f (π a)) := by rw [hc.1]
        have hlt : r (eta (f (π (a + 1)))) (π (a + 1)) (π (a + 1)) < m := by
          have h' : r (eta (f (π (a + 1)))) (π (a + 1)) (π (a + 1))
              < r (eta (f (π a))) (π a) (π a) := by
            rw [hpar]
            exact hc.2
          omega
        obtain ⟨j', hj'1, hj'2⟩ :=
          ih (r (eta (f (π (a + 1)))) (π (a + 1)) (π (a + 1))) hlt (a + 1) rfl
        refine ⟨j' + 1, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hc
          | succ m' =>
              have hm' : m' < j' := by omega
              have h := hj'1 m' hm'
              have heq : (a + 1) + m' = a + (m' + 1) := by omega
              rwa [heq] at h
        · have h := hj'2
          have heq : (a + 1) + j' = a + (j' + 1) := by omega
          rwa [heq] at h
      · exact ⟨0, by intro k hk; omega, hc⟩
  exact aux (r (eta (f (π a))) (π a) (π a)) a rfl

/-- One block of the matching construction for `Psi`.
INTERNAL: proof-side data package for one matched block.
TEXLINE: text/prelims.tex:69-100 -/
structure PsiBlockInfo {S C H : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (f : S -> C) (r : H -> S -> S -> Nat) (eta : C -> H)
    (π : Nat -> S) where
  a : Nat
  j : Nat
  start : S
  hstart_rel : f (π a) = f start
  seg : Nat -> S
  len : Nat
  hlen : 0 < len
  hseg0 : seg 0 = start
  hstep : ∀ m < len, Trans sigma (seg m) (seg (m + 1))
  hseg_rel : ∀ m < len, f (π (a + j)) = f (seg m)
  hstutter : ∀ m < j, PsiStutterStep f r eta (π (a + m)) (π (a + m + 1))
  hbreak : ¬ PsiStutterStep f r eta (π (a + j)) (π (a + j + 1))
  hnext_rel : f (π (a + j + 1)) = f (seg len)

/-- Build the block starting at source index `a` from a matching state in the
same class.
INTERNAL: noncomputable block constructor for the path-splitting proof.
TEXLINE: text/prelims.tex:69-100 -/
noncomputable def psiMkBlock {S C H : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {r : H -> S -> S -> Nat}
    {eta : C -> H} {π : Nat -> S}
    (hpsi : ∀ s t : S, Kernel f s t -> Psi sigma f r eta s t)
    (hpath : InfinitePath (Trans sigma) (π 0) π) (a : Nat) (start : S)
    (hstart_rel : f (π a) = f start) : PsiBlockInfo sigma f r eta π := by
  classical
  let j := Classical.choose (psi_exists_stutter_break (f := f) (r := r) (eta := eta)
    (π := π) a)
  have hb := Classical.choose_spec (psi_exists_stutter_break (f := f) (r := r)
    (eta := eta) (π := π) a)
  have hstutter : ∀ m < j, PsiStutterStep f r eta (π (a + m)) (π (a + m + 1)) := hb.1
  have hbreak : ¬ PsiStutterStep f r eta (π (a + j)) (π (a + j + 1)) := hb.2
  have hchain : ∀ m, m ≤ j -> f (π a) = f (π (a + m)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m' ih =>
        intro hmj
        have hm' : m' < j := by omega
        exact (ih (by omega)).trans (hstutter m' hm').1
  have hrel_current : f (π (a + j)) = f start :=
    (hchain j (Nat.le_refl j)).symm.trans hstart_rel
  have hR : Trans sigma (π (a + j)) (π (a + j + 1)) := hpath.2 (a + j)
  let adv := psi_advance_of_not_stutter hpsi hrel_current hR hbreak
  let n := Classical.choose adv
  have hadv := Classical.choose_spec adv
  let q := Classical.choose hadv
  have hq := Classical.choose_spec hadv
  exact
    { a := a
      j := j
      start := start
      hstart_rel := hstart_rel
      seg := q
      len := n
      hlen := hq.1
      hseg0 := hq.2.1
      hstep := hq.2.2.1
      hseg_rel := hq.2.2.2.1
      hstutter := hstutter
      hbreak := hbreak
      hnext_rel := hq.2.2.2.2 }

/-- The sequence of blocks covering the source path.
INTERNAL: recursive block sequence for the path-splitting proof.
TEXLINE: text/prelims.tex:69-100 -/
noncomputable def psiBlockInfo {S C H : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {r : H -> S -> S -> Nat}
    {eta : C -> H} {π : Nat -> S}
    (hpsi : ∀ s t : S, Kernel f s t -> Psi sigma f r eta s t)
    (hpath : InfinitePath (Trans sigma) (π 0) π) (start : S)
    (hinit : f (π 0) = f start) :
    Nat -> PsiBlockInfo sigma f r eta π
  | 0 => psiMkBlock hpsi hpath 0 start hinit
  | i + 1 =>
      let b := psiBlockInfo hpsi hpath start hinit i
      psiMkBlock hpsi hpath (b.a + b.j + 1) (b.seg b.len) b.hnext_rel

/-! ## Locating a natural number in a strictly increasing sequence -/

/-- Bounded linear search for the block containing `n`.
INTERNAL: arithmetic helper locating a block in a strictly increasing sequence.
TEXLINE: text/prelims.tex:69-100 -/
def psiFindBlockAux (pos : Nat -> Nat) (n : Nat) : Nat -> Nat -> Nat
  | 0, i => i
  | fuel + 1, i =>
      if n < pos (i + 1) then i else psiFindBlockAux pos n fuel (i + 1)

/-- Specification of the bounded block search.
INTERNAL: arithmetic helper for block lookup. -/
theorem psiFindBlockAux_spec {pos : Nat -> Nat} {n : Nat}
    (hge : ∀ i, i ≤ pos i) :
    ∀ fuel i, i + fuel = n + 1 -> pos i ≤ n ->
      pos (psiFindBlockAux pos n fuel i) ≤ n ∧
      n < pos (psiFindBlockAux pos n fuel i + 1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hfuel hle
      have hi : i = n + 1 := by omega
      have hle' : n + 1 ≤ n := by
        calc n + 1 = i := hi.symm
          _ ≤ pos i := hge i
          _ ≤ n := hle
      omega
  | succ fuel ih =>
      intro i hfuel hle
      by_cases h : n < pos (i + 1)
      · simpa [psiFindBlockAux, h] using hle
      · have hle' : pos (i + 1) ≤ n := Nat.le_of_not_lt h
        have hfuel' : (i + 1) + fuel = n + 1 := by omega
        simpa [psiFindBlockAux, h] using ih (i + 1) hfuel' hle'

/-- The block index of `n`, found by bounded search.
INTERNAL: arithmetic helper for block lookup.
TEXLINE: text/prelims.tex:69-100 -/
def psiBlockOf (pos : Nat -> Nat) (n : Nat) : Nat :=
  psiFindBlockAux pos n (n + 1) 0

/-- Every index is bounded by its position in a strictly increasing sequence.
INTERNAL: arithmetic helper for block lookup. -/
theorem psiPos_ge {pos : Nat -> Nat} (h0 : pos 0 = 0)
    (hstep : ∀ i, pos i < pos (i + 1)) : ∀ i, i ≤ pos i := by
  intro i
  induction i with
  | zero => simp [h0]
  | succ i ih =>
      have h := hstep i
      omega

/-- Monotonicity of a weakly increasing sequence.
INTERNAL: arithmetic helper for block lookup. -/
theorem psiPos_mono {pos : Nat -> Nat} (hstep : ∀ i, pos i ≤ pos (i + 1)) :
    ∀ {i j : Nat}, i ≤ j -> pos i ≤ pos j := by
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst hi
      exact Nat.le_refl (pos 0)
  | succ j ih =>
      by_cases h : i ≤ j
      · exact Nat.le_trans (ih h) (hstep j)
      · have hi : i = j + 1 := by omega
        subst hi
        exact Nat.le_refl (pos (j + 1))

/-- Strict monotonicity of a strictly increasing sequence.
INTERNAL: arithmetic helper for block lookup. -/
theorem psiPos_strict_mono {pos : Nat -> Nat} (hstep : ∀ i, pos i < pos (i + 1)) :
    ∀ {i j : Nat}, i < j -> pos i < pos j := by
  intro i j hij
  have hmono : ∀ {i j : Nat}, i ≤ j -> pos i ≤ pos j :=
    psiPos_mono (fun m => Nat.le_of_lt (hstep m))
  exact Nat.lt_of_lt_of_le (hstep i) (hmono (by omega))

/-- The located block contains its query index.
INTERNAL: arithmetic helper for block lookup. -/
theorem psiBlockOf_spec {pos : Nat -> Nat} (h0 : pos 0 = 0)
    (hstep : ∀ i, pos i < pos (i + 1)) (n : Nat) :
    pos (psiBlockOf pos n) ≤ n ∧ n < pos (psiBlockOf pos n + 1) := by
  have hge : ∀ i, i ≤ pos i := psiPos_ge h0 hstep
  have hle : pos 0 ≤ n := by simp [h0]
  exact psiFindBlockAux_spec hge (n + 1) 0 (by omega) hle

/-- Uniqueness of the block with given bounds.
INTERNAL: arithmetic helper for block lookup. -/
theorem psiBlockOf_eq_of_bounds {pos : Nat -> Nat} (h0 : pos 0 = 0)
    (hstep : ∀ i, pos i < pos (i + 1)) {n i : Nat}
    (h1 : pos i ≤ n) (h2 : n < pos (i + 1)) : psiBlockOf pos n = i := by
  let m := psiBlockOf pos n
  have hm : pos m ≤ n ∧ n < pos (m + 1) := by
    simpa [m] using psiBlockOf_spec h0 hstep n
  have hmono : ∀ {i j : Nat}, i ≤ j -> pos i ≤ pos j :=
    psiPos_mono (fun m => Nat.le_of_lt (hstep m))
  rcases Nat.lt_trichotomy m i with hlt | heq | hgt
  · have : pos (m + 1) ≤ pos i := hmono (by omega)
    omega
  · exact heq
  · have : pos (i + 1) ≤ pos m := hmono (by omega)
    omega

/-! ## The path-splitting theorem -/

/-- The class-indexed local condition `Psi` implies the stutter-bisimulation
path-splitting property for the kernel of `f`.
PAPER: text/ndbl.tex:69-84 -/
theorem psi_stutterBisim {S C H : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (f : S -> C) (r : H -> S -> S -> Nat)
    (eta : C -> H)
    (hpsi : ∀ s t : S, Kernel f s t -> Psi sigma f r eta s t) :
    StutterBisim (Trans sigma) (Kernel f) := by
  intro s s₀ hss₀ π hpath
  classical
  have hpath' : InfinitePath (Trans sigma) (π 0) π := ⟨rfl, hpath.2⟩
  have hinit : f (π 0) = f s₀ := by
    rw [hpath.1]
    exact hss₀
  let B : Nat -> PsiBlockInfo sigma f r eta π :=
    psiBlockInfo hpsi hpath' s₀ hinit
  let cut : Nat -> Nat := fun i => (B i).a
  let pos : Nat -> Nat := fun n => Nat.rec 0 (fun i acc => acc + (B i).len) n
  let π' : Nat -> S := fun n =>
    let i := psiBlockOf pos n
    (B i).seg (n - pos i)
  have hpos_zero : pos 0 = 0 := rfl
  have hpos_succ : ∀ i, pos (i + 1) = pos i + (B i).len := by
    intro i
    rfl
  have hpos_step : ∀ i, pos i < pos (i + 1) := by
    intro i
    have hlen := (B i).hlen
    have hs := hpos_succ i
    omega
  have hcut_zero : cut 0 = 0 := rfl
  have hcut_succ : ∀ i, cut (i + 1) = cut i + (B i).j + 1 := by
    intro i
    rfl
  have hcut_step : ∀ i, cut i < cut (i + 1) := by
    intro i
    have h := hcut_succ i
    omega
  have hpi'_seg : ∀ i m, m < (B i).len -> π' (pos i + m) = (B i).seg m := by
    intro i m hm
    have h1 : pos i ≤ pos i + m := by omega
    have h2 : pos i + m < pos (i + 1) := by
      have hs := hpos_succ i
      omega
    have hb : psiBlockOf pos (pos i + m) = i :=
      psiBlockOf_eq_of_bounds hpos_zero hpos_step h1 h2
    have hsub : (pos i + m) - pos i = m := by omega
    simp [π', hb, hsub]
  have hpi'_boundary : ∀ i, π' (pos (i + 1)) = (B i).seg (B i).len := by
    intro i
    have hb : psiBlockOf pos (pos (i + 1)) = i + 1 := by
      apply psiBlockOf_eq_of_bounds hpos_zero hpos_step
      · exact Nat.le_refl _
      · have hs := hpos_step (i + 1)
        omega
    have hsub : pos (i + 1) - pos (i + 1) = 0 := by omega
    calc
      π' (pos (i + 1)) = (B (i + 1)).seg 0 := by simp [π', hb, hsub]
      _ = (B (i + 1)).start := (B (i + 1)).hseg0
      _ = (B i).seg (B i).len := rfl
  have hpi'_path : InfinitePath (Trans sigma) s₀ π' := by
    constructor
    · have hb : psiBlockOf pos 0 = 0 := by
        apply psiBlockOf_eq_of_bounds hpos_zero hpos_step
        · exact Nat.le_refl _
        · have hs := hpos_step 0
          omega
      have hsub : 0 - pos 0 = 0 := by omega
      calc
        π' 0 = (B 0).seg 0 := by simp [π', hb, hsub]
        _ = (B 0).start := (B 0).hseg0
        _ = s₀ := rfl
    · intro n
      let i := psiBlockOf pos n
      let m := n - pos i
      have hi := psiBlockOf_spec hpos_zero hpos_step n
      have hposle : pos i ≤ n := hi.1
      have hn : n = pos i + m := by
        simp [m]
        omega
      have hm : m < (B i).len := by
        have hs := hpos_succ i
        have hlt : n < pos (i + 1) := by simpa [i] using hi.2
        omega
      have hpin : π' n = (B i).seg m := by
        rw [hn]
        exact hpi'_seg i m hm
      by_cases hnext : m + 1 < (B i).len
      · have hpin1 : π' (n + 1) = (B i).seg (m + 1) := by
          have hn1 : n + 1 = pos i + (m + 1) := by omega
          rw [hn1]
          exact hpi'_seg i (m + 1) hnext
        rw [hpin, hpin1]
        exact (B i).hstep m hm
      · have hmeq : m + 1 = (B i).len := by omega
        have hn1 : n + 1 = pos (i + 1) := by
          have hs := hpos_succ i
          omega
        have hpin1 : π' (n + 1) = (B i).seg (B i).len := by
          rw [hn1]
          exact hpi'_boundary i
        rw [hpin, hpin1]
        have hs := (B i).hstep m hm
        rwa [hmeq] at hs
  have hblocks : BlocksRelated (Kernel f) π π' cut pos := by
    intro i a b ha1 ha2 hb1 hb2
    let ai := (B i).a
    let j := (B i).j
    have ha_ge : ai ≤ a := by simpa [cut, ai] using ha1
    have ha_lt : a < ai + j + 1 := by simpa [cut, ai, j, hcut_succ i] using ha2
    let m := a - ai
    have ham : a = ai + m := by
      simp [m]
      omega
    have hmj : m ≤ j := by omega
    have hforward : ∀ l, l ≤ j -> f (π ai) = f (π (ai + l)) := by
      intro l
      induction l with
      | zero => intro _; rfl
      | succ l ih =>
          intro hlj
          have hl : l < j := by omega
          exact (ih (by omega)).trans ((B i).hstutter l hl).1
    have hfa : f (π ai) = f (π a) := by
      simpa [ham] using hforward m hmj
    have hfj : f (π ai) = f (π (ai + j)) := hforward j (by omega)
    have hπclass : f (π a) = f (π (ai + j)) :=
      hfa.symm.trans hfj
    have hb_ge : pos i ≤ b := hb1
    have hb_lt : b < pos (i + 1) := hb2
    let l := b - pos i
    have hbl : b = pos i + l := by
      simp [l]
      omega
    have hl : l < (B i).len := by
      have hs := hpos_succ i
      omega
    have hpib : π' b = (B i).seg l := by
      rw [hbl]
      exact hpi'_seg i l hl
    have hsegrel : f (π (ai + j)) = f ((B i).seg l) := by
      simpa [ai, j] using (B i).hseg_rel l hl
    exact hπclass.trans (by simpa [hpib] using hsegrel)
  exact ⟨π', hpi'_path, cut, pos,
    ⟨hcut_zero, hcut_step⟩, ⟨hpos_zero, hpos_step⟩, hblocks⟩

end Formalization30AbateCav25Bisim.Analysis
