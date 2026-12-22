import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.pe_guard`; its statement is fixed by the proof charter.

INTERNAL: size guard for the product-encoding recursion of `Program.PE`: with
`s = ⌈√m⌉`, `s < m` (the recursion on `s` rows/columns shrinks) and `m ≤ s²` (the
`s × s` grid holds all inputs). The paper uses this silently.
TEXLINE: main.tex:306-310

Proof: `leastUpTo` searches `List.range (m + 1)`; `m` itself qualifies, so the search
returns some `c ≤ m` with `m ≤ c²`. Since `m ≥ 5`, `m ≤ (m-1)²`, so `c = m` is impossible
(the search would have stopped at `m - 1` first). -/
theorem Formalization7KrapivinSat26Cnf.Analysis.pe_guard_proof (m : ℕ) (hm : 5 ≤ m) : Formalization7KrapivinSat26Cnf.Program.ceilSqrt m < m ∧ m ≤ Formalization7KrapivinSat26Cnf.Program.ceilSqrt m * Formalization7KrapivinSat26Cnf.Program.ceilSqrt m := by
  unfold Formalization7KrapivinSat26Cnf.Program.ceilSqrt Formalization7KrapivinSat26Cnf.Program.leastUpTo
  cases hf : (List.range (m + 1)).find? (fun s => decide (m ≤ s * s)) with
  | none =>
    exfalso
    rw [List.find?_range_eq_none] at hf
    have := hf m (by omega)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
    nlinarith
  | some c =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨hc, hcm, hmin⟩ := hf
    simp only [decide_eq_true_eq] at hc
    simp only [Option.getD_some]
    refine ⟨?_, hc⟩
    rw [List.mem_range] at hcm
    by_contra hge
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    have := hmin (k + 4) (by omega)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
    nlinarith

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `pe_guard_proof` closed by case split on `List.find?` in `leastUpTo`; minimality at `m - 1`
-/
