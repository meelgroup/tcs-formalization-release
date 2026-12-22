import Formalization60HalldorssonEsa25D.Model.Prelude
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Analysis/CountBound — the geometric count of `lm:expon`

Once `lm:expon` gives that consecutive created radii grow by a factor `q = 1+ε²/8 > 1`,
and the deletion threshold of line 3 keeps only balls whose radius is at least `t`, the
number of surviving balls is at most `1 + log(R/t)/log q` where `R` is the last radius.
This is the counting conversion of `th:main` (arxiv.tex:254, 257).

The creation history is stored in creation order (smallest radius first), so we work with
the reversed list on which the radius is *non-increasing*: `GrowDown q` says each element's
radius times `q` is at most the previous element's radius.

The counting functional `countLE t l` counts the initial run of elements of `l` whose
radius is at least `t` — for a non-increasing list this is exactly the number of elements
of radius at least `t`, which is all the cardinality estimate needs.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| "`1 + log(80/ε²)/log(1+ε²/8)` balls" from `lm:expon` + line 3 (254, 257) | `count_bound` |
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D
namespace Analysis

open Formalization60HalldorssonEsa25D.Model

/-- Radius growth in the *reverse* creation order: `GrowDown q [B₀, B₁, …]` says
`q * B₁.radius ≤ B₀.radius`, `q * B₂.radius ≤ B₁.radius`, …  This is `lm:expon` read
on the reversed history, whose head is the most recently created (largest) ball. -/
def GrowDown {E : Type*} (q : ℝ) : List (Ball E) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => q * b.radius ≤ a.radius ∧ GrowDown q (b :: rest)

/-- The tail of a `GrowDown` list is again a `GrowDown` list. -/
theorem growDown_tail {E : Type*} {q : ℝ} {a : Ball E} {l : List (Ball E)}
    (h : GrowDown q (a :: l)) : GrowDown q l := by
  cases l with
  | nil => exact trivial
  | cons b rest => exact (show q * b.radius ≤ a.radius ∧ GrowDown q (b :: rest) from h).2

/-- In a `GrowDown q` list with `q ≥ 1` and non-negative radii, every radius is at most
the head's radius. -/
theorem growDown_head_ge {E : Type*} {q : ℝ} (hq : 1 ≤ q) {l : List (Ball E)}
    (hg : GrowDown q l) (hnn : ∀ B ∈ l, 0 ≤ B.radius) {L : Ball E}
    (hhead : l.head? = some L) : ∀ B ∈ l, B.radius ≤ L.radius := by
  induction l generalizing L with
  | nil => simp at hhead
  | cons a t ih =>
      cases t with
      | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          intro B hB
          simp only [List.mem_singleton] at hB
          subst hB
          exact le_refl _
      | cons b rest =>
          have hg' : GrowDown q (a :: b :: rest) := hg
          simp only [GrowDown] at hg'
          obtain ⟨hg1, hgr⟩ := hg'
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          have hnb : 0 ≤ b.radius := hnn b (by simp)
          have hba : b.radius ≤ a.radius := by nlinarith [hg1, hnb, hq]
          intro B hB
          rcases List.mem_cons.mp hB with hB | hB
          · subst hB; exact le_refl _
          · have hnr : ∀ C ∈ b :: rest, 0 ≤ C.radius := by
              intro C hC; exact hnn C (by simp [hC])
            have hbhead : (b :: rest).head? = some b := rfl
            exact le_trans (ih hgr hnr hbhead B hB) hba

/-- The number of elements of `l` in the initial run of radii at least `t`.  For a
non-increasing list this equals the number of elements of radius at least `t`. -/
noncomputable def countLE {E : Type*} (t : ℝ) : List (Ball E) → ℕ
  | [] => 0
  | B :: rest => if t ≤ B.radius then 1 + countLE t rest else 0

@[simp] theorem countLE_nil {E : Type*} (t : ℝ) : countLE t ([] : List (Ball E)) = 0 := rfl

theorem countLE_cons {E : Type*} (t : ℝ) (B : Ball E) (rest : List (Ball E)) :
    countLE t (B :: rest) = if t ≤ B.radius then 1 + countLE t rest else 0 := rfl

/-- The exponent form of the count: for a `GrowDown q` list whose head has radius `L` and
with `t ≤ L.radius`, `q ^ (countLE t l - 1) * t ≤ L.radius`. -/
theorem countLE_pow_bound {E : Type*} {q t : ℝ} (hq : 1 ≤ q) :
    ∀ (l : List (Ball E)), GrowDown q l → (∀ B ∈ l, 0 ≤ B.radius) →
      ∀ (L : Ball E), l.head? = some L → t ≤ L.radius →
        q ^ (countLE t l - 1) * t ≤ L.radius := by
  intro l
  induction l with
  | nil => intro _ _ L hhead; simp at hhead
  | cons a t' ih =>
      intro hg hnn L hhead hLt
      cases t' with
      | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rw [countLE_cons, if_pos hLt, Nat.add_sub_cancel_left, countLE_nil, pow_zero,
            one_mul]
          exact hLt
      | cons b rest =>
          have hg' : GrowDown q (a :: b :: rest) := hg
          simp only [GrowDown] at hg'
          obtain ⟨hg1, hgr⟩ := hg'
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          have hnr : ∀ C ∈ b :: rest, 0 ≤ C.radius := by
            intro C hC; exact hnn C (by simp [hC])
          have hbhead : (b :: rest).head? = some b := rfl
          rw [countLE_cons, if_pos hLt]
          by_cases hb : t ≤ b.radius
          · -- b is retained
            have hIH := ih hgr hnr b hbhead hb
            have hNge : 1 ≤ countLE t (b :: rest) := by
              rw [countLE_cons, if_pos hb]; omega
            have hpoweq : q ^ countLE t (b :: rest)
                = q * q ^ (countLE t (b :: rest) - 1) := by
              conv_lhs => rw [show countLE t (b :: rest)
                = (countLE t (b :: rest) - 1) + 1 from (Nat.sub_add_cancel hNge).symm]
              rw [pow_add, pow_one, mul_comm]
            have hexp : 1 + countLE t (b :: rest) - 1 = countLE t (b :: rest) := by omega
            rw [hexp]
            calc q ^ countLE t (b :: rest) * t
                = q * (q ^ (countLE t (b :: rest) - 1) * t) := by rw [hpoweq]; ring
              _ ≤ q * b.radius := mul_le_mul_of_nonneg_left hIH (by linarith)
              _ ≤ a.radius := hg1
          · -- b is dropped, and so is the whole tail
            have hzero : countLE t (b :: rest) = 0 := by
              rw [countLE_cons, if_neg hb]
            rw [hzero, Nat.add_zero, Nat.sub_self, pow_zero, one_mul]
            exact hLt

/-- A finset propositional helper: a finset with no members is empty. -/
theorem finset_eq_empty_of_forall_notMem {α : Type*} {S : Finset α}
    (h : ∀ x, x ∉ S) : S = ∅ := by
  ext x
  constructor
  · intro hx
    exact absurd hx (h x)
  · intro hx
    exact absurd hx (by simp)

/-- Cardinality comparison: any finset of balls that is a sub-finset of a `GrowDown q` list
and all of whose radii are at least `t` has at most `countLE t l` elements. -/
theorem card_le_countLE {E : Type*} [DecidableEq (Ball E)] {q t : ℝ} (hq : 1 ≤ q) :
    ∀ (l : List (Ball E)), GrowDown q l → (∀ B ∈ l, 0 ≤ B.radius) →
      ∀ (S : Finset (Ball E)), S ⊆ l.toFinset → (∀ B ∈ S, t ≤ B.radius) →
        S.card ≤ countLE t l := by
  intro l
  induction l with
  | nil =>
      intro _ _ S hS _
      have hS' : S ⊆ (∅ : Finset (Ball E)) := by simpa using hS
      rw [Finset.subset_empty.mp hS', countLE_nil]
      exact Nat.le_refl 0
  | cons a rest ih =>
      intro hg hnn S hS hrad
      have hgrest : GrowDown q rest := growDown_tail hg
      have hnr : ∀ B ∈ rest, 0 ≤ B.radius := by
        intro B hB; exact hnn B (by simp [hB])
      by_cases ha : t ≤ a.radius
      · rw [countLE_cons, if_pos ha]
        have hSsub : S.erase a ⊆ rest.toFinset := by
          intro B hB
          rw [Finset.mem_erase] at hB
          obtain ⟨hBne, hBS⟩ := hB
          have hmem := hS hBS
          rw [List.mem_toFinset] at hmem ⊢
          rcases List.mem_cons.mp hmem with hBa | hBre
          · exact absurd hBa hBne
          · exact hBre
        have hrad' : ∀ B ∈ S.erase a, t ≤ B.radius :=
          fun B hB => hrad B (Finset.mem_of_mem_erase hB)
        have hIH := ih hgrest hnr (S.erase a) hSsub hrad'
        have hScard : S.card ≤ (S.erase a).card + 1 := by
          have hsub2 : S ⊆ insert a (S.erase a) := by
            intro x hx
            by_cases hxa : x = a
            · rw [hxa]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hx⟩)
          calc S.card ≤ (insert a (S.erase a)).card := Finset.card_le_card hsub2
            _ ≤ (S.erase a).card + 1 := Finset.card_insert_le _ _
        omega
      · rw [countLE_cons, if_neg ha]
        have hSempty : S = ∅ := by
          apply finset_eq_empty_of_forall_notMem
          intro B hB
          have hmem := hS hB
          rw [List.mem_toFinset] at hmem
          have hhead : (a :: rest).head? = some a := rfl
          have hBle : B.radius ≤ a.radius := growDown_head_ge hq hg hnn hhead B hmem
          have := hrad B hB
          linarith
        rw [hSempty]
        exact Nat.zero_le _

/-- The counting conversion of `th:main`: any finset of balls of radius at least `t`
inside a `GrowDown q` list whose head has radius `L` has at most `1 + log(L/t)/log q`
elements, for `t > 0` and `q > 1`. -/
theorem count_bound {E : Type*} [DecidableEq (Ball E)] {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    ∀ (l : List (Ball E)), GrowDown q l → (∀ B ∈ l, 0 ≤ B.radius) →
      ∀ (L : Ball E), l.head? = some L → t ≤ L.radius →
        ∀ (S : Finset (Ball E)), S ⊆ l.toFinset → (∀ B ∈ S, t ≤ B.radius) →
          (S.card : ℝ) ≤ 1 + Real.log (L.radius / t) / Real.log q := by
  intro l hg hnn L hhead hLt S hS hrad
  have hq1 : 1 ≤ q := le_of_lt hq
  have hpow := countLE_pow_bound hq1 l hg hnn L hhead hLt
  have hcard : S.card ≤ countLE t l := card_le_countLE hq1 l hg hnn S hS hrad
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hRL : 0 ≤ Real.log (L.radius / t) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ ht]
    simpa using hLt
  rcases Nat.eq_zero_or_pos (countLE t l) with hm0 | hmpos
  · have hcard0 : S.card = 0 := by
      have h := hcard; rw [hm0] at h; exact Nat.eq_zero_of_le_zero h
    rw [hcard0]; push_cast
    have hnn' : 0 ≤ Real.log (L.radius / t) / Real.log q := div_nonneg hRL hlogq.le
    linarith
  · have hdiv : q ^ (countLE t l - 1) ≤ L.radius / t := by
      rw [le_div_iff₀ ht]
      simpa using hpow
    have hpowpos : 0 < q ^ (countLE t l - 1) := pow_pos (by linarith) _
    have hlog : Real.log (q ^ (countLE t l - 1)) ≤ Real.log (L.radius / t) :=
      Real.log_le_log hpowpos hdiv
    rw [Real.log_pow] at hlog
    have hcast : ((countLE t l - 1 : ℕ) : ℝ) ≤ Real.log (L.radius / t) / Real.log q := by
      rw [le_div_iff₀ hlogq]
      linarith
    have hm_eq : (countLE t l : ℝ) = ((countLE t l - 1 : ℕ) : ℝ) + 1 := by
      have h1 : countLE t l - 1 + 1 = countLE t l := Nat.sub_add_cancel hmpos
      rw [← h1]; push_cast; ring
    have hScard : (S.card : ℝ) ≤ ((countLE t l - 1 : ℕ) : ℝ) + 1 := by
      have h : (S.card : ℝ) ≤ (countLE t l : ℝ) := by exact_mod_cast hcard
      rw [hm_eq] at h
      exact h
    linarith

end Analysis
end Formalization60HalldorssonEsa25D
