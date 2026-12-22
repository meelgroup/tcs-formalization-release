import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# `partSize` computes `⌈√2 · n^{1/3}⌉`

Shows that the executable bounded search `Program.partSize n` equals the paper's part size
`q = ⌈√2 · n^{1/3}⌉` (main.tex:355).

Proof: both `leastUpTo (2 * n) (fun t => decide (8 * n ^ 2 ≤ t ^ 6))` and
`⌈√2 · n^{1/3}⌉₊` satisfy `X ≤ t ↔ 8 * n ^ 2 ≤ t ^ 6` for every `t : ℕ`.
* search side: `leastUpTo` is `find?` over `List.range (2 * n + 1)`; the `none` case is
  impossible since `8 n² ≤ (2n)^6`; in the `some a` case `a` satisfies the predicate and is
  minimal (`List.find?_range_eq_some`).
* real side: `Nat.ceil_le`, then `x ≤ t ↔ x ^ 6 ≤ t ^ 6` for `x = √2 · n^{1/3} ≥ 0`
  (`pow_le_pow_iff_left₀`), and `x ^ 6 = 8 n²` by `mul_pow`, `Real.sq_sqrt`,
  `Real.rpow_natCast`/`Real.rpow_mul`.
Then antisymmetry. The case `n = 0` needs no separate treatment (both sides are `0`).
-/

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.partSize_eq_paper`; its statement is fixed by the proof charter.
INTERNAL: links the computable search to the paper's `q = ⌈√2 · n^{1/3}⌉`; the paper does not state this.
TEXLINE: main.tex:355 -/
theorem Formalization7KrapivinSat26Cnf.Analysis.partSize_eq_paper_proof (n : ℕ) : Formalization7KrapivinSat26Cnf.Program.partSize n = ⌈Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
  unfold Formalization7KrapivinSat26Cnf.Program.partSize
  have hL : ∀ t : ℕ, Formalization7KrapivinSat26Cnf.Program.leastUpTo (2 * n)
      (fun t => decide (8 * n ^ 2 ≤ t ^ 6)) ≤ t ↔ 8 * n ^ 2 ≤ t ^ 6 := by
    intro t
    unfold Formalization7KrapivinSat26Cnf.Program.leastUpTo
    cases hf : (List.range (2 * n + 1)).find? (fun t => decide (8 * n ^ 2 ≤ t ^ 6)) with
    | none =>
      rw [List.find?_range_eq_none] at hf
      have := hf (2 * n) (Nat.lt_succ_self _)
      have hw : 8 * n ^ 2 ≤ (2 * n) ^ 6 := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; simp
        · have h26 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hpos (by norm_num)
          rw [mul_pow]
          calc 8 * n ^ 2 ≤ 2 ^ 6 * n ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
            _ ≤ 2 ^ 6 * n ^ 6 := Nat.mul_le_mul_left _ h26
      simp [hw] at this
    | some a =>
      rw [List.find?_range_eq_some] at hf
      obtain ⟨ha, -, hmin⟩ := hf
      simp only [decide_eq_true_eq] at ha
      simp only [Option.getD_some]
      constructor
      · intro h
        exact ha.trans (Nat.pow_le_pow_left h 6)
      · intro h
        by_contra hlt
        have := hmin t (lt_of_not_ge hlt)
        simp [h] at this
  have hR : ∀ t : ℕ, ⌈Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ≤ t ↔ 8 * n ^ 2 ≤ t ^ 6 := by
    intro t
    have hx : (0 : ℝ) ≤ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hs : (Real.sqrt 2) ^ (6 : ℕ) = 8 := by
      calc (Real.sqrt 2) ^ (6 : ℕ) = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
        _ = 8 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hc : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      norm_num
    have h6 : (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = 8 * (n : ℝ) ^ 2 := by
      rw [mul_pow, hs, hc]
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ hx (Nat.cast_nonneg t) (by norm_num : (6 : ℕ) ≠ 0),
      h6]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((hL _).2 ((hR _).1 le_rfl)) ((hR _).2 ((hL _).1 le_rfl))

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `partSize_eq_paper_proof` closed via the shared characterisation `X ≤ t ↔ 8n² ≤ t^6`
-/
