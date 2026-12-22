import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# `parts` computes `⌈n^{1/6}⌉ + 1`

Shows that the executable bounded search `Program.parts n` equals the paper's number of
parts `p = ⌈n^{1/6}⌉ + 1` (main.tex:355).

Proof: after cancelling `+ 1`, both `leastUpTo n (fun k => decide (n ≤ k ^ 6))` and
`⌈n^{1/6}⌉₊` satisfy `X ≤ k ↔ n ≤ k ^ 6` for every `k : ℕ`.
* search side: `leastUpTo` is `find?` over `List.range (n + 1)`; the `none` case is
  impossible since `n ≤ n ^ 6`; in the `some a` case `a` satisfies the predicate and is
  minimal (`List.find?_range_eq_some`).
* real side: `Nat.ceil_le`, then `a ≤ k ↔ a ^ 6 ≤ k ^ 6` for `a = n^{1/6} ≥ 0`
  (`pow_le_pow_iff_left₀`), and `a ^ 6 = n` by `Real.rpow_natCast`/`Real.rpow_mul`.
Then antisymmetry.
-/

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.parts_eq_paper`; its statement is fixed by the proof charter.
INTERNAL: links the computable search to the paper's `p = ⌈n^{1/6}⌉ + 1`; the paper does not state this.
TEXLINE: main.tex:355 -/
theorem Formalization7KrapivinSat26Cnf.Analysis.parts_eq_paper_proof (n : ℕ) : Formalization7KrapivinSat26Cnf.Program.parts n = ⌈(n : ℝ) ^ ((1 : ℝ) / 6)⌉₊ + 1 := by
  unfold Formalization7KrapivinSat26Cnf.Program.parts
  congr 1
  have hL : ∀ k : ℕ, Formalization7KrapivinSat26Cnf.Program.leastUpTo n
      (fun k => decide (n ≤ k ^ 6)) ≤ k ↔ n ≤ k ^ 6 := by
    intro k
    unfold Formalization7KrapivinSat26Cnf.Program.leastUpTo
    cases hf : (List.range (n + 1)).find? (fun k => decide (n ≤ k ^ 6)) with
    | none =>
      rw [List.find?_range_eq_none] at hf
      have := hf n (Nat.lt_succ_self n)
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp at this
      · simp [Nat.le_self_pow (by norm_num : (6 : ℕ) ≠ 0) n] at this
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
        have := hmin k (lt_of_not_ge hlt)
        simp [h] at this
  have hR : ∀ k : ℕ, ⌈(n : ℝ) ^ ((1 : ℝ) / 6)⌉₊ ≤ k ↔ n ≤ k ^ 6 := by
    intro k
    have ha : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h6 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ ha (Nat.cast_nonneg k) (by norm_num : (6 : ℕ) ≠ 0),
      h6]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((hL _).2 ((hR _).1 le_rfl)) ((hR _).2 ((hL _).1 le_rfl))

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `parts_eq_paper_proof` closed via the shared characterisation `X ≤ k ↔ n ≤ k^6`
-/
