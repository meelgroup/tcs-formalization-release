import Mathlib.Order.Bounds.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Formalization75SporkCav25Bisim.Model.Prelude
import Formalization75SporkCav25Bisim.Model.Prior
import Formalization75SporkCav25Bisim.Meta.ModelClosure

/-!
# Item 3 of `thm:fundamental-properties`: `s ∼ s'` iff `s ∼_{0,0} s'`

PAPER: arxiv_approximate_bisimulation_ctmc.tex:420 (statement), :1080-1088 (proof).

The proof goes through witnesses, not through the paper's claim that `∼` is an
equivalence:

* (⇒) A strong bisimulation `R` is itself a `(0,0)`-bisimulation. For `A ⊆ S`,
  `A ⊆ R(A)` and `R(A)` is `R`-closed; an `R`-closed set is a finite disjoint union of
  `R`-classes, so class-wise equality of `P` gives `P(s, R(A)) = P(s', R(A))`
  (`sum_indicator_eq_of_closed_strongBisim`, by strong induction on the cardinality,
  peeling off one class at a time). This replaces the paper's "countable union of
  classes" (line 1084).
* (⇐) For a `(0,0)`-bisimulation `R`, its equivalence closure `Relation.EqvGen R` is a
  strong bisimulation. Labels, rates (`|ln E s − ln E s'| ≤ 0` and injectivity of
  `Real.log` on positive reals) and class probabilities propagate along `EqvGen`.
  On one `R`-step, a class `C` of the closure satisfies `R(C) ⊆ C`, so the
  `ε = 0` condition in both directions (symmetry of `R`) gives `P(x, C) = P(y, C)`.
  This bypasses `lem:characterization-transitive` (lines 1031-1045) and item 2.

`hprior` is unused.
-/

namespace Formalization75SporkCav25Bisim.Analysis

open Formalization75SporkCav25Bisim

variable {S AP : Type*} [Fintype S]

/-- INTERNAL: monotonicity of `P(s, ·)` in the set, from `P_nonneg`.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1080-1088 -/
theorem probSet_mono_strongBisim (M : CTMC S AP) (s : S) {A B : Set S} (h : A ⊆ B) :
    M.probSet s A ≤ M.probSet s B := by
  unfold CTMC.probSet
  exact Finset.sum_le_sum fun t _ =>
    Set.indicator_le_indicator_of_subset h (fun u => M.P_nonneg s u) t

/-- INTERNAL: class decomposition. For an equivalence `R` on finite `S`, if two
functions have equal sums over every `R`-class, they have equal sums over every
`R`-closed set `B` (stated with a cardinality bound `n` to run the induction).
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1084 -/
theorem sum_indicator_eq_of_closed_strongBisim {R : S → S → Prop} (hR : Equivalence R)
    (f g : S → ℝ)
    (hfg : ∀ c, ∑ t, {t | R c t}.indicator f t = ∑ t, {t | R c t}.indicator g t) :
    ∀ n : ℕ, ∀ B : Set S, B.ncard ≤ n → (∀ a b, a ∈ B → R a b → b ∈ B) →
      ∑ t, B.indicator f t = ∑ t, B.indicator g t := by
  intro n
  induction n with
  | zero =>
    intro B hB _
    have : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp (Nat.le_zero.mp hB)
    subst this; simp
  | succ n ih =>
    intro B hB hcl
    rcases B.eq_empty_or_nonempty with hE | ⟨c, hc⟩
    · subst hE; simp
    have hCB : {t | R c t} ⊆ B := fun t ht => hcl c t hc ht
    have hdisj : Disjoint {t | R c t} (B \ {t | R c t}) := Set.disjoint_sdiff_right
    have hsplit : ∀ h : S → ℝ, ∑ t, B.indicator h t =
        ∑ t, {t | R c t}.indicator h t + ∑ t, (B \ {t | R c t}).indicator h t := by
      intro h
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [← Set.union_diff_cancel hCB]
      rw [Set.indicator_union_of_disjoint hdisj]
    have hlt : (B \ {t | R c t}).ncard < B.ncard := by
      refine Set.ncard_lt_ncard ⟨Set.diff_subset, fun h => ?_⟩ (Set.toFinite B)
      exact (h hc).2 (hR.refl c)
    have hcl' : ∀ a b, a ∈ B \ {t | R c t} → R a b → b ∈ B \ {t | R c t} := by
      intro a b ha hab
      exact ⟨hcl a b ha.1 hab, fun hb => ha.2 (hR.trans hb (hR.symm hab))⟩
    rw [hsplit f, hsplit g, hfg c, ih (B \ {t | R c t}) (by omega) hcl']

/-- INTERNAL: for a strong bisimulation `R` and `R x y`, `P(x, B) = P(y, B)` on every
`R`-closed `B`.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1084 -/
theorem probSet_eq_of_closed_strongBisim (M : CTMC S AP) {R : S → S → Prop}
    (hR : M.IsStrongBisim R) {x y : S} (hxy : R x y) (B : Set S)
    (hcl : ∀ a b, a ∈ B → R a b → b ∈ B) : M.probSet x B = M.probSet y B :=
  sum_indicator_eq_of_closed_strongBisim hR.1 (M.P x) (M.P y)
    (fun c => (hR.2 x y hxy).2.2 c) B.ncard B le_rfl hcl

/-- INTERNAL: (⇒) of item 3 at the level of witnesses: every strong bisimulation is a
`(0,0)`-bisimulation.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1080-1084 -/
theorem isEpsDeltaBisim_zero_of_isStrongBisim (M : CTMC S AP) {R : S → S → Prop}
    (hR : M.IsStrongBisim R) : M.IsEpsDeltaBisim 0 0 R := by
  refine ⟨⟨hR.1.refl⟩, ⟨fun a b h => hR.1.symm h⟩, fun x y hxy => ?_⟩
  obtain ⟨hL, hE, -⟩ := hR.2 x y hxy
  refine ⟨hL, by simp [hE], fun A => ?_⟩
  rw [add_zero]
  calc M.probSet x A ≤ M.probSet x (relImage R A) :=
        probSet_mono_strongBisim M x (fun a ha => ⟨a, ha, hR.1.refl a⟩)
    _ = M.probSet y (relImage R A) :=
        probSet_eq_of_closed_strongBisim M hR hxy _
          (fun a b ⟨c, hc, hca⟩ hab => ⟨c, hc, hR.1.trans hca hab⟩)

/-- INTERNAL: (⇐) of item 3 at the level of witnesses: the equivalence closure of a
`(0,0)`-bisimulation is a strong bisimulation.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1085-1088 -/
theorem isStrongBisim_eqvGen_of_isEpsDeltaBisim_zero (M : CTMC S AP) {R : S → S → Prop}
    (hR : M.IsEpsDeltaBisim 0 0 R) : M.IsStrongBisim (Relation.EqvGen R) := by
  refine ⟨Relation.EqvGen.is_equivalence R, fun x y hxy => ?_⟩
  induction hxy with
  | rel x y h =>
    obtain ⟨hL, hE, hP⟩ := hR.2.2 x y h
    obtain ⟨-, -, hP'⟩ := hR.2.2 y x (hR.2.1.symm x y h)
    refine ⟨hL, ?_, fun c => ?_⟩
    · have h0 : Real.log (M.E x) - Real.log (M.E y) = 0 := abs_nonpos_iff.mp hE
      exact Real.log_injOn_pos (M.E_pos x) (M.E_pos y) (sub_eq_zero.mp h0)
    · have hsub : relImage R {t | Relation.EqvGen R c t} ⊆ {t | Relation.EqvGen R c t} :=
        fun t ⟨a, ha, hat⟩ => Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.rel _ _ hat)
      apply le_antisymm
      · calc M.probSet x {t | Relation.EqvGen R c t}
            ≤ M.probSet y (relImage R {t | Relation.EqvGen R c t}) + 0 := hP _
          _ = M.probSet y (relImage R {t | Relation.EqvGen R c t}) := add_zero _
          _ ≤ M.probSet y {t | Relation.EqvGen R c t} := probSet_mono_strongBisim M y hsub
      · calc M.probSet y {t | Relation.EqvGen R c t}
            ≤ M.probSet x (relImage R {t | Relation.EqvGen R c t}) + 0 := hP' _
          _ = M.probSet x (relImage R {t | Relation.EqvGen R c t}) := add_zero _
          _ ≤ M.probSet x {t | Relation.EqvGen R c t} := probSet_mono_strongBisim M x hsub
  | refl x => exact ⟨rfl, rfl, fun _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, ih.2.1.symm, fun c => (ih.2.2 c).symm⟩
  | trans x y z _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1, fun c => (ih1.2.2 c).trans (ih2.2.2 c)⟩

end Formalization75SporkCav25Bisim.Analysis

/-- Proof-side owner for `Formalization75SporkCav25Bisim.strongBisimilar_iff_epsDeltaBisimilar_zero`; its statement is fixed by the proof charter.
PAPER: arxiv_approximate_bisimulation_ctmc.tex:420 (item 3 of thm:fundamental-properties). -/
theorem Formalization75SporkCav25Bisim.Analysis.strongBisimilar_iff_epsDeltaBisimilar_zero_proof {S AP : Type*} [Fintype S] (hprior : Prior) (M : CTMC S AP) (s s' : S) : M.StrongBisimilar s s' ↔ M.EpsDeltaBisimilar 0 0 s s' := by
  constructor
  · rintro ⟨R, hR, hss'⟩
    exact ⟨R, isEpsDeltaBisim_zero_of_isStrongBisim M hR, hss'⟩
  · rintro ⟨R, hR, hss'⟩
    exact ⟨Relation.EqvGen R, isStrongBisim_eqvGen_of_isEpsDeltaBisim_zero M hR,
      Relation.EqvGen.rel _ _ hss'⟩

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · witness route: strong bisim ⇒ (0,0)-bisim via class decomposition; (0,0)-bisim ⇒ `EqvGen` closure is strong bisim
-/
