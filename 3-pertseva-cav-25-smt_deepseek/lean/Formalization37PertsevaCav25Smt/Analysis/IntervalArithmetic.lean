import Formalization37PertsevaCav25Smt.Model.Prelude
import Mathlib.Tactic.Linarith

/-!
# Interval arithmetic soundness for the concrete `calcBds`

This file proves the soundness of the concrete interval operations used by
`Formalization37PertsevaCav25Smt.calcBds` and of `calcBds` itself, together with
the division hulls and the `foldr` list lemmas needed to read the definition of
`calcBds` over `MvPolynomial.support`.

INTERNAL: implementation-level interval soundness for the concrete `calcBds`
in `Model/Prelude.lean`.  TEXLINE: dp.tex:1061-1086.
-/

namespace Formalization37PertsevaCav25Smt.Analysis

open Formalization37PertsevaCav25Smt

/-! ## Extended-integer sign normal forms and comparison -/

/-- Finite integer embedded as an extended integer. -/
def extPoint (z : ℤ) : Interval.ExtInt := WithTop.some (WithBot.some z)

/-- Negative infinity in the extended integers. -/
def extNegInf : Interval.ExtInt := Interval.extOfBot (⊥ : WithBot ℤ)

/-- Positive infinity in the extended integers. -/
def extPosInf : Interval.ExtInt := Interval.extOfTop (⊤ : WithTop ℤ)

/-- The extended-integer order with the intended `WithTop (WithBot ℤ)` instances,
spelled out to avoid the `Option` instance diamond. -/
def extLE (a b : Interval.ExtInt) : Prop :=
  @LE.le (WithTop (WithBot ℤ))
    (@WithTop.instLE (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)) a b

lemma ext_cases (a : Interval.ExtInt) :
    a = extPosInf ∨ a = extNegInf ∨ ∃ z : ℤ, a = extPoint z := by
  rcases a with _ | ⟨_ | z⟩
  · left; rfl
  · right; left; rfl
  · right; right; exact ⟨z, rfl⟩

lemma extNegInf_eq : extNegInf = WithTop.some (⊥ : WithBot ℤ) := rfl

lemma extLE_point_iff (a b : ℤ) : extLE (extPoint a) (extPoint b) ↔ a ≤ b := by
  unfold extLE extPoint
  rw [@WithTop.coe_le_coe (WithBot ℤ) (WithBot.some b) (WithBot.some a) (@WithBot.instLE ℤ Int.instLEInt)]
  exact @WithBot.coe_le_coe ℤ a b Int.instLEInt

lemma extLE_negInf (a : Interval.ExtInt) : extLE extNegInf a := by
  unfold extLE
  rw [@WithTop.le_def (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)]
  rcases a with _ | ⟨_ | z⟩
  · left; rfl
  · right; refine ⟨⊥, ⊥, ?_, rfl, rfl⟩
    rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
  · right; refine ⟨⊥, WithBot.some z, ?_, rfl, rfl⟩
    rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl

lemma extLE_top (a : Interval.ExtInt) : extLE a extPosInf := by
  unfold extLE extPosInf Interval.extOfTop
  rw [@WithTop.le_def (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)]
  left; rfl

lemma extLE_posInf_point (z : ℤ) : ¬ extLE extPosInf (extPoint z) := by
  unfold extLE extPosInf extPoint Interval.extOfTop
  rw [@WithTop.le_def (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)]
  rintro (h | ⟨x, y, hxy, hx, hy⟩)
  · cases h
  · cases hx

lemma extLE_posInf_negInf : ¬ extLE extPosInf extNegInf := by
  unfold extLE extPosInf extNegInf Interval.extOfTop Interval.extOfBot
  rw [@WithTop.le_def (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)]
  rintro (h | ⟨x, y, hxy, hx, hy⟩)
  · cases h
  · cases hx

lemma extLE_point_negInf (z : ℤ) : ¬ extLE (extPoint z) extNegInf := by
  rw [extLE, extPoint, extNegInf_eq]
  rw [@WithTop.coe_le_coe (WithBot ℤ) (⊥ : WithBot ℤ) (WithBot.some z) (@WithBot.instLE ℤ Int.instLEInt)]
  exact @WithBot.not_coe_le_bot ℤ Int.instLEInt z

lemma extLE_refl (a : Interval.ExtInt) : extLE a a := by
  rcases ext_cases a with rfl | rfl | ⟨z, rfl⟩
  · exact extLE_top _
  · exact extLE_negInf _
  · rw [extLE_point_iff]

/-! ## Normal forms of integers -/

lemma int_normal (z : ℤ) :
    z = 0 ∨ (∃ n : ℕ, z = ((Nat.succ n : ℕ) : ℤ)) ∨
      (∃ n : ℕ, z = -((Nat.succ n : ℕ) : ℤ)) := by
  rcases lt_trichotomy z 0 with h | h | h
  · right; right
    obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero h
    refine ⟨n, ?_⟩
    rw [hn, Int.negSucc_eq]; push_cast; ring
  · left; exact h
  · right; left
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt h)
    cases n with
    | zero => rw [hn] at h; omega
    | succ m => exact ⟨m, hn⟩

/-! ## Multiplication table for extended integers -/

lemma extMul_pp (a b : ℤ) :
    Interval.extMul (extPoint a) (extPoint b) = extPoint (a * b) := by
  rcases int_normal a with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
  rcases int_normal b with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
  (try simp only [zero_mul, mul_zero]) <;>
  unfold Interval.extMul extPoint <;> rfl

lemma extMul_0N : Interval.extMul (extPoint 0) extNegInf = extPoint 0 := by
  unfold Interval.extMul extPoint extNegInf Interval.extOfBot; rfl
lemma extMul_N0 : Interval.extMul extNegInf (extPoint 0) = extPoint 0 := by
  unfold Interval.extMul extPoint extNegInf Interval.extOfBot; rfl
lemma extMul_0P : Interval.extMul (extPoint 0) extPosInf = extPoint 0 := by
  unfold Interval.extMul extPoint extPosInf Interval.extOfTop; rfl
lemma extMul_P0 : Interval.extMul extPosInf (extPoint 0) = extPoint 0 := by
  unfold Interval.extMul extPoint extPosInf Interval.extOfTop; rfl

lemma extMul_pN (n : ℕ) :
    Interval.extMul (extPoint ((Nat.succ n : ℕ) : ℤ)) extNegInf = extNegInf := by
  unfold Interval.extMul extPoint extNegInf Interval.extOfBot; rfl
lemma extMul_Np (n : ℕ) :
    Interval.extMul extNegInf (extPoint ((Nat.succ n : ℕ) : ℤ)) = extNegInf := by
  unfold Interval.extMul extPoint extNegInf Interval.extOfBot; rfl
lemma extMul_pP (n : ℕ) :
    Interval.extMul (extPoint ((Nat.succ n : ℕ) : ℤ)) extPosInf = extPosInf := by
  unfold Interval.extMul extPoint extPosInf Interval.extOfTop; rfl
lemma extMul_Pp (n : ℕ) :
    Interval.extMul extPosInf (extPoint ((Nat.succ n : ℕ) : ℤ)) = extPosInf := by
  unfold Interval.extMul extPoint extPosInf Interval.extOfTop; rfl

lemma extMul_nN (n : ℕ) :
    Interval.extMul (extPoint (-((Nat.succ n : ℕ) : ℤ))) extNegInf = extPosInf := by
  unfold Interval.extMul extPoint extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl
lemma extMul_Nn (n : ℕ) :
    Interval.extMul extNegInf (extPoint (-((Nat.succ n : ℕ) : ℤ))) = extPosInf := by
  unfold Interval.extMul extPoint extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl
lemma extMul_nP (n : ℕ) :
    Interval.extMul (extPoint (-((Nat.succ n : ℕ) : ℤ))) extPosInf = extNegInf := by
  unfold Interval.extMul extPoint extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl
lemma extMul_Pn (n : ℕ) :
    Interval.extMul extPosInf (extPoint (-((Nat.succ n : ℕ) : ℤ))) = extNegInf := by
  unfold Interval.extMul extPoint extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl

lemma extMul_NN : Interval.extMul extNegInf extNegInf = extPosInf := by
  unfold Interval.extMul extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl
lemma extMul_PP : Interval.extMul extPosInf extPosInf = extPosInf := by
  unfold Interval.extMul extPosInf Interval.extOfTop; rfl
lemma extMul_NP : Interval.extMul extNegInf extPosInf = extNegInf := by
  unfold Interval.extMul extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl
lemma extMul_PN : Interval.extMul extPosInf extNegInf = extNegInf := by
  unfold Interval.extMul extNegInf extPosInf Interval.extOfBot Interval.extOfTop; rfl

/-! ## Monotonicity with a positive or negative finite right factor -/

lemma extMul_le_fin_right_pos (n : ℕ) {a b : Interval.ExtInt} (hab : extLE a b) :
    extLE (Interval.extMul a (extPoint ((Nat.succ n : ℕ) : ℤ)))
      (Interval.extMul b (extPoint ((Nat.succ n : ℕ) : ℤ))) := by
  rcases ext_cases a with rfl | rfl | ⟨x, rfl⟩
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · simp only [extMul_Pp, extLE_top]
    · exact (extLE_posInf_negInf hab).elim
    · exact (extLE_posInf_point y hab).elim
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩ <;>
      simp only [extMul_Np, extMul_Pp, extMul_pp, extLE_negInf]
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · simp only [extMul_Pp, extMul_pp, extLE_top]
    · exact (extLE_point_negInf x hab).elim
    · rw [extMul_pp, extMul_pp]
      have h1 : x ≤ y := (extLE_point_iff x y).mp hab
      rw [extLE_point_iff]
      have hpos : (0:ℤ) < ((Nat.succ n : ℕ) : ℤ) := by positivity
      nlinarith

lemma extMul_le_fin_right_neg (n : ℕ) {a b : Interval.ExtInt} (hab : extLE a b) :
    extLE (Interval.extMul b (extPoint (-((Nat.succ n : ℕ) : ℤ))))
      (Interval.extMul a (extPoint (-((Nat.succ n : ℕ) : ℤ)))) := by
  rcases ext_cases a with rfl | rfl | ⟨x, rfl⟩
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · simp only [extMul_Pn, extLE_negInf]
    · exact (extLE_posInf_negInf hab).elim
    · exact (extLE_posInf_point y hab).elim
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩ <;>
      simp only [extMul_Pn, extMul_Nn, extMul_pp, extLE_top]
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · rw [extMul_Pn]
      exact extLE_negInf _
    · exact (extLE_point_negInf x hab).elim
    · rw [extMul_pp, extMul_pp]
      have h1 : x ≤ y := (extLE_point_iff x y).mp hab
      rw [extLE_point_iff]
      have hneg : ((Nat.succ n : ℕ) : ℤ) > 0 := by positivity
      nlinarith

/-! ## Commutativity and monotonicity in the right argument -/

lemma extMul_comm (a b : Interval.ExtInt) :
    Interval.extMul a b = Interval.extMul b a := by
  rcases ext_cases a with rfl | rfl | ⟨x, rfl⟩
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · simp only [extMul_PP]
    · simp only [extMul_PN, extMul_NP]
    · rcases int_normal y with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        simp only [extMul_P0, extMul_0P, extMul_Pp, extMul_pP, extMul_Pn, extMul_nP]
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · simp only [extMul_NP, extMul_PN]
    · simp only [extMul_NN]
    · rcases int_normal y with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        simp only [extMul_N0, extMul_0N, extMul_Np, extMul_pN, extMul_Nn, extMul_nN]
  · rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩
    · rcases int_normal x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        simp only [extMul_P0, extMul_0P, extMul_Pp, extMul_pP, extMul_Pn, extMul_nP]
    · rcases int_normal x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
        simp only [extMul_N0, extMul_0N, extMul_Np, extMul_pN, extMul_Nn, extMul_nN]
    · rw [extMul_pp, extMul_pp, mul_comm]

lemma extMul_zero_left (c : Interval.ExtInt) :
    Interval.extMul (extPoint 0) c = extPoint 0 := by
  rcases ext_cases c with rfl | rfl | ⟨z, rfl⟩
  · exact extMul_0P
  · exact extMul_0N
  · rw [extMul_pp]
    simp only [zero_mul]

lemma extMul_posInf_mono {c d : Interval.ExtInt} (h : extLE c d) :
    extLE (Interval.extMul extPosInf c) (Interval.extMul extPosInf d) := by
  rcases ext_cases c with rfl | rfl | ⟨x, rfl⟩
  · rcases ext_cases d with rfl | rfl | ⟨y, rfl⟩
    · rw [extMul_PP]; exact extLE_refl _
    · exact (extLE_posInf_negInf h).elim
    · exact (extLE_posInf_point y h).elim
  · rw [extMul_PN]
    exact extLE_negInf _
  · rcases ext_cases d with rfl | rfl | ⟨y, rfl⟩
    · rw [extMul_PP]
      exact extLE_top _
    · exact (extLE_point_negInf x h).elim
    · have hxy : x ≤ y := (extLE_point_iff x y).mp h
      rcases int_normal x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      rcases int_normal y with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      simp only [extMul_P0, extMul_Pp, extMul_Pn, extLE_point_iff,
        extLE_negInf, extLE_top] <;>
      try omega

lemma extMul_negInf_anti {c d : Interval.ExtInt} (h : extLE c d) :
    extLE (Interval.extMul extNegInf d) (Interval.extMul extNegInf c) := by
  rcases ext_cases c with rfl | rfl | ⟨x, rfl⟩
  · rcases ext_cases d with rfl | rfl | ⟨y, rfl⟩
    · exact extLE_refl _
    · exact (extLE_posInf_negInf h).elim
    · exact (extLE_posInf_point y h).elim
  · rw [extMul_NN]
    exact extLE_top _
  · rcases ext_cases d with rfl | rfl | ⟨y, rfl⟩
    · rw [extMul_NP]
      exact extLE_negInf _
    · exact (extLE_point_negInf x h).elim
    · have hxy : x ≤ y := (extLE_point_iff x y).mp h
      rcases int_normal x with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      rcases int_normal y with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      simp only [extMul_N0, extMul_Np, extMul_Nn, extLE_point_iff,
        extLE_negInf, extLE_top] <;>
      try omega

lemma extMul_between_corners {L M N : Interval.ExtInt} {w : ℤ}
    (hM : extLE M (extPoint w)) (hN : extLE (extPoint w) N) :
    (extLE (Interval.extMul L M) (Interval.extMul L (extPoint w)) ∧
      extLE (Interval.extMul L (extPoint w)) (Interval.extMul L N)) ∨
    (extLE (Interval.extMul L N) (Interval.extMul L (extPoint w)) ∧
      extLE (Interval.extMul L (extPoint w)) (Interval.extMul L M)) := by
  rcases ext_cases L with rfl | rfl | ⟨x, rfl⟩
  · left
    exact ⟨extMul_posInf_mono hM, extMul_posInf_mono hN⟩
  · right
    exact ⟨extMul_negInf_anti hN, extMul_negInf_anti hM⟩
  · rcases int_normal x with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · left
      rw [extMul_zero_left M, extMul_zero_left (extPoint w), extMul_zero_left N]
      exact ⟨extLE_refl _, extLE_refl _⟩
    · left
      constructor
      · rw [extMul_comm (extPoint _) M, extMul_comm (extPoint _) (extPoint w)]
        exact extMul_le_fin_right_pos n hM
      · rw [extMul_comm (extPoint _) (extPoint w), extMul_comm (extPoint _) N]
        exact extMul_le_fin_right_pos n hN
    · right
      constructor
      · rw [extMul_comm (extPoint _) N, extMul_comm (extPoint _) (extPoint w)]
        exact extMul_le_fin_right_neg n hN
      · rw [extMul_comm (extPoint _) (extPoint w), extMul_comm (extPoint _) M]
        exact extMul_le_fin_right_neg n hM

/-! ## Order helpers and corner bounds -/

lemma extLE_trans {a b c : Interval.ExtInt} (hab : extLE a b) (hbc : extLE b c) :
    extLE a c := by
  rcases ext_cases a with rfl | rfl | ⟨x, rfl⟩ <;>
  rcases ext_cases b with rfl | rfl | ⟨y, rfl⟩ <;>
  rcases ext_cases c with rfl | rfl | ⟨z, rfl⟩ <;>
  simp only [extLE_point_iff, extLE_negInf, extLE_top,
    extLE_posInf_point, extLE_posInf_negInf, extLE_point_negInf] at * <;>
  try omega

lemma extLE_min_left (a b : Interval.ExtInt) : extLE (min a b) a := by
  change @LE.le (WithTop (WithBot ℤ)) _ (a ⊓ b) a
  exact inf_le_left

lemma extLE_min_right (a b : Interval.ExtInt) : extLE (min a b) b := by
  change @LE.le (WithTop (WithBot ℤ)) _ (a ⊓ b) b
  exact inf_le_right

lemma extLE_le_max_left (a b : Interval.ExtInt) : extLE a (max a b) := by
  change @LE.le (WithTop (WithBot ℤ)) _ a (a ⊔ b)
  exact le_sup_left

lemma extLE_le_max_right (a b : Interval.ExtInt) : extLE b (max a b) := by
  change @LE.le (WithTop (WithBot ℤ)) _ b (a ⊔ b)
  exact le_sup_right

lemma extMul_right_zero (a : Interval.ExtInt) :
    Interval.extMul a (extPoint 0) = extPoint 0 := by
  rcases ext_cases a with rfl | rfl | ⟨x, rfl⟩
  · exact extMul_P0
  · exact extMul_N0
  · rw [extMul_pp]
    simp only [mul_zero]

lemma ext_product_bounds {L U M N : Interval.ExtInt} {v w : ℤ}
    (hL : extLE L (extPoint v)) (hU : extLE (extPoint v) U)
    (hM : extLE M (extPoint w)) (hN : extLE (extPoint w) N) :
    extLE (min (min (Interval.extMul L M) (Interval.extMul L N))
        (min (Interval.extMul U M) (Interval.extMul U N)))
      (extPoint (v * w)) ∧
    extLE (extPoint (v * w))
      (max (max (Interval.extMul L M) (Interval.extMul L N))
        (max (Interval.extMul U M) (Interval.extMul U N))) := by
  have hLbr := extMul_between_corners (L := L) hM hN
  have hUbr := extMul_between_corners (L := U) hM hN
  have hminL1 : extLE (min (Interval.extMul L M) (Interval.extMul L N))
      (Interval.extMul L (extPoint w)) := by
    rcases hLbr with ⟨a, b⟩ | ⟨a, b⟩
    · exact extLE_trans (extLE_min_left _ _) a
    · exact extLE_trans (extLE_min_right _ _) a
  have hminL : extLE
      (min (min (Interval.extMul L M) (Interval.extMul L N))
        (min (Interval.extMul U M) (Interval.extMul U N)))
      (Interval.extMul L (extPoint w)) :=
    extLE_trans (extLE_min_left _ _) hminL1
  have hminU1 : extLE (min (Interval.extMul U M) (Interval.extMul U N))
      (Interval.extMul U (extPoint w)) := by
    rcases hUbr with ⟨a, b⟩ | ⟨a, b⟩
    · exact extLE_trans (extLE_min_left _ _) a
    · exact extLE_trans (extLE_min_right _ _) a
  have hminU : extLE
      (min (min (Interval.extMul L M) (Interval.extMul L N))
        (min (Interval.extMul U M) (Interval.extMul U N)))
      (Interval.extMul U (extPoint w)) :=
    extLE_trans (extLE_min_right _ _) hminU1
  have hmaxL1 : extLE (Interval.extMul L (extPoint w))
      (max (Interval.extMul L M) (Interval.extMul L N)) := by
    rcases hLbr with ⟨a, b⟩ | ⟨a, b⟩
    · exact extLE_trans b (extLE_le_max_right _ _)
    · exact extLE_trans b (extLE_le_max_left _ _)
  have hmaxL : extLE (Interval.extMul L (extPoint w))
      (max (max (Interval.extMul L M) (Interval.extMul L N))
        (max (Interval.extMul U M) (Interval.extMul U N))) :=
    extLE_trans hmaxL1 (extLE_le_max_left _ _)
  have hmaxU1 : extLE (Interval.extMul U (extPoint w))
      (max (Interval.extMul U M) (Interval.extMul U N)) := by
    rcases hUbr with ⟨a, b⟩ | ⟨a, b⟩
    · exact extLE_trans b (extLE_le_max_right _ _)
    · exact extLE_trans b (extLE_le_max_left _ _)
  have hmaxU : extLE (Interval.extMul U (extPoint w))
      (max (max (Interval.extMul L M) (Interval.extMul L N))
        (max (Interval.extMul U M) (Interval.extMul U N))) :=
    extLE_trans hmaxU1 (extLE_le_max_right _ _)
  rcases int_normal w with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hLz : Interval.extMul L (extPoint 0) = extPoint 0 := extMul_right_zero L
    have hUz : Interval.extMul U (extPoint 0) = extPoint 0 := extMul_right_zero U
    constructor
    · rw [mul_zero]
      exact extLE_trans hminL (by rw [hLz]; exact extLE_refl _)
    · rw [mul_zero]
      exact extLE_trans (by rw [hUz]; exact extLE_refl _) hmaxU
  · have hLle : extLE (Interval.extMul L (extPoint ((Nat.succ n : ℕ) : ℤ)))
        (extPoint (v * ((Nat.succ n : ℕ) : ℤ))) := by
      have h := extMul_le_fin_right_pos n hL
      rw [extMul_pp] at h
      exact h
    have hUge : extLE (extPoint (v * ((Nat.succ n : ℕ) : ℤ)))
        (Interval.extMul U (extPoint ((Nat.succ n : ℕ) : ℤ))) := by
      have h := extMul_le_fin_right_pos n hU
      rw [extMul_pp] at h
      exact h
    constructor
    · exact extLE_trans hminL hLle
    · exact extLE_trans hUge hmaxU
  · have hUle : extLE (Interval.extMul U (extPoint (-((Nat.succ n : ℕ) : ℤ))))
        (extPoint (v * -((Nat.succ n : ℕ) : ℤ))) := by
      have h := extMul_le_fin_right_neg n hU
      rw [extMul_pp] at h
      exact h
    have hLge : extLE (extPoint (v * -((Nat.succ n : ℕ) : ℤ)))
        (Interval.extMul L (extPoint (-((Nat.succ n : ℕ) : ℤ)))) := by
      have h := extMul_le_fin_right_neg n hL
      rw [extMul_pp] at h
      exact h
    constructor
    · exact extLE_trans hminU hUle
    · exact extLE_trans hLge hmaxL

lemma extOfBot_le_point {I : Interval} {v : ℤ}
    (h : @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt) I.lo (WithBot.some v)) :
    extLE (Interval.extOfBot I.lo) (extPoint v) := by
  cases hI : I.lo with
  | bot =>
    change extLE extNegInf (extPoint v)
    exact extLE_negInf _
  | coe l =>
    rw [hI] at h
    rw [@WithBot.coe_le_coe ℤ l v Int.instLEInt] at h
    change extLE (extPoint l) (extPoint v)
    exact (extLE_point_iff l v).mpr h

lemma point_le_extOfTop {I : Interval} {v : ℤ}
    (h : @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt) (WithTop.some v) I.hi) :
    extLE (extPoint v) (Interval.extOfTop I.hi) := by
  cases hI : I.hi with
  | top =>
    exact extLE_top _
  | coe hval =>
    rw [hI] at h
    rw [@WithTop.coe_le_coe ℤ hval v Int.instLEInt] at h
    change extLE (extPoint v) (extPoint hval)
    exact (extLE_point_iff v hval).mpr h

/-! ## Soundness of the interval constructors -/

lemma botOfExt_le_coe {e : Interval.ExtInt} {z : ℤ} (h : extLE e (extPoint z)) :
    @LE.le (WithBot ℤ) (@Preorder.toLE (WithBot ℤ) (@WithBot.instPreorder ℤ Int.instPreorder))
      (Interval.botOfExt e) (WithBot.some z) := by
  rcases ext_cases e with rfl | rfl | ⟨a, rfl⟩
  · change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
      (⊥ : WithBot ℤ) (WithBot.some z)
    rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
  · change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
      (⊥ : WithBot ℤ) (WithBot.some z)
    rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
  · change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
      (WithBot.some a) (WithBot.some z)
    have h' : a ≤ z := (extLE_point_iff a z).mp h
    exact (@WithBot.coe_le_coe ℤ a z Int.instLEInt).mpr h'

lemma coe_le_topOfExt {e : Interval.ExtInt} {z : ℤ} (h : extLE (extPoint z) e) :
    @LE.le (WithTop ℤ) (@Preorder.toLE (WithTop ℤ) (@WithTop.instPreorder ℤ Int.instPreorder))
      (WithTop.some z) (Interval.topOfExt e) := by
  rcases ext_cases e with rfl | rfl | ⟨a, rfl⟩
  · change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
      (WithTop.some z) (⊤ : WithTop ℤ)
    rw [@WithTop.le_def ℤ Int.instLEInt]; left; rfl
  · exact ((extLE_point_negInf z) h).elim
  · change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
      (WithTop.some z) (WithTop.some a)
    have h' : z ≤ a := (extLE_point_iff z a).mp h
    exact (@WithTop.coe_le_coe ℤ a z Int.instLEInt).mpr h'

lemma mul_contains {I J : Interval} {v w : ℤ}
    (hv : I.contains v) (hw : J.contains w) :
    (Interval.mul I J).contains (v * w) := by
  have hL : extLE (Interval.extOfBot I.lo) (extPoint v) :=
    extOfBot_le_point hv.1
  have hU : extLE (extPoint v) (Interval.extOfTop I.hi) :=
    point_le_extOfTop hv.2
  have hM : extLE (Interval.extOfBot J.lo) (extPoint w) :=
    extOfBot_le_point hw.1
  have hN : extLE (extPoint w) (Interval.extOfTop J.hi) :=
    point_le_extOfTop hw.2
  have hb := ext_product_bounds hL hU hM hN
  constructor
  · exact botOfExt_le_coe hb.1
  · exact coe_le_topOfExt hb.2

lemma neg_contains {I : Interval} {v : ℤ} (hv : I.contains v) :
    (Interval.neg I).contains (-v) := by
  have hv1 := hv.1
  have hv2 := hv.2
  unfold Interval.neg
  constructor
  · cases hhi : I.hi with
    | top =>
      change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
        (⊥ : WithBot ℤ) (WithBot.some (-v))
      rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
    | coe h =>
      rw [hhi] at hv2
      have hvh : v ≤ h := (@WithTop.coe_le_coe ℤ h v Int.instLEInt).mp hv2
      change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
        (WithBot.some (-h)) (WithBot.some (-v))
      exact (@WithBot.coe_le_coe ℤ (-h) (-v) Int.instLEInt).mpr (by omega)
  · cases hlo : I.lo with
    | bot =>
      change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
        (WithTop.some (-v)) (⊤ : WithTop ℤ)
      rw [@WithTop.le_def ℤ Int.instLEInt]; left; rfl
    | coe l =>
      rw [hlo] at hv1
      have hlv : l ≤ v := (@WithBot.coe_le_coe ℤ l v Int.instLEInt).mp hv1
      change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
        (WithTop.some (-v)) (WithTop.some (-l))
      exact (@WithTop.coe_le_coe ℤ (-l) (-v) Int.instLEInt).mpr (by omega)

lemma addBot_le_some {a b : WithBot ℤ} {v w : ℤ}
    (ha : @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt) a (WithBot.some v))
    (hb : @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt) b (WithBot.some w)) :
    @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
      (Interval.addBot a b) (WithBot.some (v + w)) := by
  rcases a with _ | x
  · change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
      (⊥ : WithBot ℤ) (WithBot.some (v + w))
    rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
  · have ha' : x ≤ v := (@WithBot.coe_le_coe ℤ x v Int.instLEInt).mp ha
    rcases b with _ | y
    · change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
        (⊥ : WithBot ℤ) (WithBot.some (v + w))
      rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
    · have hb' : y ≤ w := (@WithBot.coe_le_coe ℤ y w Int.instLEInt).mp hb
      change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
        (WithBot.some (x + y)) (WithBot.some (v + w))
      exact (@WithBot.coe_le_coe ℤ (x + y) (v + w) Int.instLEInt).mpr (by omega)

lemma some_le_addTop {a b : WithTop ℤ} {v w : ℤ}
    (ha : @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt) (WithTop.some v) a)
    (hb : @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt) (WithTop.some w) b) :
    @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
      (WithTop.some (v + w)) (Interval.addTop a b) := by
  rcases a with _ | x
  · change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
      (WithTop.some (v + w)) (⊤ : WithTop ℤ)
    rw [@WithTop.le_def ℤ Int.instLEInt]; left; rfl
  · have ha' : v ≤ x := (@WithTop.coe_le_coe ℤ x v Int.instLEInt).mp ha
    rcases b with _ | y
    · change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
        (WithTop.some (v + w)) (⊤ : WithTop ℤ)
      rw [@WithTop.le_def ℤ Int.instLEInt]; left; rfl
    · have hb' : w ≤ y := (@WithTop.coe_le_coe ℤ y w Int.instLEInt).mp hb
      change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
        (WithTop.some (v + w)) (WithTop.some (x + y))
      exact (@WithTop.coe_le_coe ℤ (x + y) (v + w) Int.instLEInt).mpr (by omega)

lemma add_contains {I J : Interval} {v w : ℤ}
    (hv : I.contains v) (hw : J.contains w) :
    (Interval.add I J).contains (v + w) := by
  unfold Interval.add
  constructor
  · exact addBot_le_some hv.1 hw.1
  · exact some_le_addTop hv.2 hw.2

lemma pow_contains {I : Interval} {v : ℤ} (hv : I.contains v) (k : ℕ) :
    (I.pow k).contains (v ^ k) := by
  induction k with
  | zero =>
    rw [Interval.pow]
    simp [Interval.one, Interval.contains, Interval.closed]
  | succ k ih =>
    rw [Interval.pow, pow_succ]
    exact mul_contains ih hv

lemma divPos_sound {m : ℕ} (hm : 0 < m) {I : Interval} {v x : ℤ}
    (hv : I.contains v) (hx : v = (m : ℤ) * x) :
    (Interval.divPos m I).contains x := by
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hfdiv : ∀ k : ℤ, k.fdiv (m : ℤ) = k / (m : ℤ) :=
    fun k => Int.fdiv_eq_ediv_of_nonneg k (le_of_lt hmpos)
  rcases I with ⟨lo, hi⟩
  have hv1 := hv.1
  have hv2 := hv.2
  constructor
  · cases lo with
    | bot =>
      change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
        (⊥ : WithBot ℤ) (WithBot.some x)
      rw [@WithBot.le_def ℤ Int.instLEInt]; left; rfl
    | coe k =>
      have hkv : k ≤ v := (@WithBot.coe_le_coe ℤ k v Int.instLEInt).mp hv1
      change @LE.le (WithBot ℤ) (@WithBot.instLE ℤ Int.instLEInt)
        (WithBot.some (-((-k).fdiv (m : ℤ)))) (WithBot.some x)
      rw [@WithBot.coe_le_coe ℤ _ x Int.instLEInt]
      rw [hfdiv]
      have h1 : -x ≤ (-k) / (m : ℤ) := by
        rw [@Int.le_ediv_iff_mul_le (-x) (-k) (m : ℤ) hmpos]
        nlinarith [hkv, hx]
      linarith
  · cases hi with
    | top =>
      change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
        (WithTop.some x) (⊤ : WithTop ℤ)
      rw [@WithTop.le_def ℤ Int.instLEInt]; left; rfl
    | coe k =>
      have hvk : v ≤ k := (@WithTop.coe_le_coe ℤ k v Int.instLEInt).mp hv2
      change @LE.le (WithTop ℤ) (@WithTop.instLE ℤ Int.instLEInt)
        (WithTop.some x) (WithTop.some (k.fdiv (m : ℤ)))
      rw [@WithTop.coe_le_coe ℤ (k.fdiv (m : ℤ)) x Int.instLEInt]
      rw [hfdiv]
      rw [@Int.le_ediv_iff_mul_le x k (m : ℤ) hmpos]
      nlinarith [hvk, hx]

lemma divBy_sound {a : ℤ} (ha : a ≠ 0) {I : Interval} {v x : ℤ}
    (hv : I.contains v) (hax : a * x + v = 0) :
    (Interval.divBy a I).contains x := by
  unfold Interval.divBy
  rw [if_neg ha]
  dsimp only
  by_cases hpos : 0 < a
  · rw [if_pos hpos]
    have hnat : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt hpos)
    have hnatpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
    have hK : (Interval.neg I).contains (-v) := neg_contains hv
    have hEq : -v = (a.natAbs : ℤ) * x := by rw [hnat]; linarith
    exact divPos_sound hnatpos hK hEq
  · rw [if_neg hpos]
    have hneg : a < 0 := by omega
    have hnatpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
    have hnat : (a.natAbs : ℤ) = -a := by
      have h1 : ((-a).natAbs : ℤ) = -a := Int.natAbs_of_nonneg (by omega)
      rw [Int.natAbs_neg] at h1
      exact h1
    have hEq : v = (a.natAbs : ℤ) * x := by rw [hnat]; linarith
    exact divPos_sound hnatpos hv hEq

/-! ## List folds and `calcBds` soundness -/

lemma foldr_add_contains {α : Type} (l : List α) (I : α → Interval) (v : α → ℤ)
    (h : ∀ x ∈ l, (I x).contains (v x)) :
    (l.foldr (fun x acc => Interval.add (I x) acc) Interval.zero).contains (l.map v).sum := by
  induction l with
  | nil =>
    simp [Interval.zero, Interval.contains, Interval.closed]
  | cons x xs ih =>
    simp only [List.foldr, List.map_cons, List.sum_cons]
    exact add_contains (h x (by simp))
      (ih (fun y hy => h y (by simp [hy])))

lemma foldr_mul_contains {α : Type} (l : List α) (I : α → Interval) (v : α → ℤ)
    (h : ∀ x ∈ l, (I x).contains (v x)) :
    (l.foldr (fun x acc => Interval.mul (I x) acc) Interval.one).contains (l.map v).prod := by
  induction l with
  | nil =>
    simp [Interval.one, Interval.contains, Interval.closed]
  | cons x xs ih =>
    simp only [List.foldr, List.map_cons, List.prod_cons]
    exact mul_contains (h x (by simp))
      (ih (fun y hy => h y (by simp [hy])))

lemma support_list_prod_eq_finsupp_prod {X : Type} (m : X →₀ ℕ) (f : X → ℕ → ℤ) :
    (m.support.toList.map (fun x => f x (m x))).prod = m.prod f := by
  rw [Finset.prod_map_toList]
  rfl

lemma monomial_prod_contains {X : Type} (B : X → Interval) (σ : Valuation X)
    (hσ : InBounds B σ) (m : X →₀ ℕ) :
    (m.support.toList.foldr (fun x acc' => Interval.mul ((B x).pow (m x)) acc') Interval.one).contains
      (m.support.toList.map (fun x => σ x ^ m x)).prod := by
  apply foldr_mul_contains
  intro x hx
  exact pow_contains (hσ x) (m x)

lemma monomial_term_contains {X : Type} (B : X → Interval) (σ : Valuation X)
    (hσ : InBounds B σ) (p : MvPolynomial X ℤ) (m : X →₀ ℕ) :
    (Interval.mul (Interval.point (p.coeff m))
      (m.support.toList.foldr (fun x acc' => Interval.mul ((B x).pow (m x)) acc') Interval.one)).contains
      (MvPolynomial.eval σ (MvPolynomial.monomial m (p.coeff m))) := by
  rw [MvPolynomial.eval_monomial]
  apply mul_contains
  · simp [Interval.point, Interval.contains, Interval.closed]
  · have h := monomial_prod_contains B σ hσ m
    rwa [support_list_prod_eq_finsupp_prod] at h

lemma calcBds_sound {X : Type} (B : X → Interval) (σ : Valuation X)
    (p : MvPolynomial X ℤ) (hσ : InBounds B σ) :
    (calcBds B p).contains (MvPolynomial.eval σ p) := by
  unfold calcBds
  have hfold := foldr_add_contains p.support.toList
      (fun m => Interval.mul (Interval.point (p.coeff m))
        (m.support.toList.foldr (fun x acc' => Interval.mul ((B x).pow (m x)) acc') Interval.one))
      (fun m => MvPolynomial.eval σ (MvPolynomial.monomial m (p.coeff m)))
      (fun m _ => monomial_term_contains B σ hσ p m)
  suffices hval : MvPolynomial.eval σ p =
      (p.support.toList.map (fun m => MvPolynomial.eval σ (MvPolynomial.monomial m (p.coeff m)))).sum by
    rw [hval]
    exact hfold
  have h1 : (p.support.toList.map (fun m => MvPolynomial.eval σ (MvPolynomial.monomial m (p.coeff m)))).sum =
      ∑ m ∈ p.support, MvPolynomial.eval σ (MvPolynomial.monomial m (p.coeff m)) := by
    rw [Finset.sum_map_toList]
  have h2 : (∑ m ∈ p.support, MvPolynomial.eval σ (MvPolynomial.monomial m (p.coeff m))) =
      MvPolynomial.eval σ (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) := by
    rw [map_sum]
  have h3 : MvPolynomial.eval σ (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) =
      MvPolynomial.eval σ p :=
    congrArg (MvPolynomial.eval σ) (MvPolynomial.as_sum p).symm
  exact (h1.trans (h2.trans h3)).symm
