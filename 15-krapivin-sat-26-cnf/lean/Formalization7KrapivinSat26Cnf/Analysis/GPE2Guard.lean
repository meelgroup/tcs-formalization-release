import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.gpe2_guard`; its statement is fixed by the proof charter.

INTERNAL: size guard for the cube recursion of `Program.GPE2`: with `s = ⌈m^{1/3}⌉`,
`s² < m` (the recursion on `s²` rods shrinks) and `m ≤ s³` (the `s × s × s` cube holds
all inputs). The paper uses this silently.
TEXLINE: main.tex:494-501

Proof: `leastUpTo` searches `List.range (m + 1)`; `m` itself qualifies, so the search
returns some `c` with `m ≤ c³` and `j³ < m` for every `j < c` (`List.find?_range_eq_some`).
Writing `c = d + 1`: if `d ≤ 2` then `c² ≤ 9 < 10 ≤ m`; if `d ≥ 3` then
`(d+1)² ≤ d³ < m`. The case `c = 3` is exactly where `10 ≤ m` is needed. -/
theorem Formalization7KrapivinSat26Cnf.Analysis.gpe2_guard_proof (m : ℕ) (hm : 10 ≤ m) : Formalization7KrapivinSat26Cnf.Program.ceilCbrt m * Formalization7KrapivinSat26Cnf.Program.ceilCbrt m < m ∧ m ≤ Formalization7KrapivinSat26Cnf.Program.ceilCbrt m * Formalization7KrapivinSat26Cnf.Program.ceilCbrt m * Formalization7KrapivinSat26Cnf.Program.ceilCbrt m := by
  unfold Formalization7KrapivinSat26Cnf.Program.ceilCbrt Formalization7KrapivinSat26Cnf.Program.leastUpTo
  cases hf : (List.range (m + 1)).find? (fun s => decide (m ≤ s * s * s)) with
  | none =>
    exfalso
    rw [List.find?_range_eq_none] at hf
    have := hf m (by omega)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
    nlinarith
  | some c =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨hc, -, hmin⟩ := hf
    simp only [decide_eq_true_eq] at hc
    simp only [Option.getD_some]
    refine ⟨?_, hc⟩
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at hc; omega
      · omega⟩
    have hd : d * d * d < m := by
      have := hmin d (by omega)
      simpa using this
    rcases Nat.lt_or_ge d 3 with h3 | h3
    · obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      all_goals norm_num at hc ⊢; omega
    · have h9 : 9 ≤ d * d := Nat.mul_le_mul h3 h3
      have h1 : d * d * 3 ≤ d * d * d := Nat.mul_le_mul_left (d * d) h3
      nlinarith

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `gpe2_guard_proof` closed by case split on `List.find?` in `leastUpTo` and small-case arithmetic
-/
