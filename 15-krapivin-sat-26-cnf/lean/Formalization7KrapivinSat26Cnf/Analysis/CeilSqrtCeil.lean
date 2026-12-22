import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# `ceilSqrt` computes `⌈√m⌉`

Shows that the executable bounded search `Program.ceilSqrt m` equals the real ceiling
`⌈√m⌉₊`. This is the grid side `p = ⌈√n⌉` used in lem-amo-indicator
(appendix/amo_proofs.tex:5) and in Chen's product encoding (main.tex:306-310).

Proof: both sides satisfy `X ≤ n ↔ m ≤ n * n` for every `n : ℕ`.
* `ceilSqrt`: `leastUpTo` is `find?` over `List.range (m + 1)`. The `none` case cannot
  happen because `m ≤ m * m`. In the `some a` case, `a` satisfies the predicate and is
  minimal (`List.find?_range_eq_some`).
* `⌈√m⌉₊`: use `Nat.ceil_le` and then `Real.sqrt_le_left`.
Then apply antisymmetry.
-/

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.ceilSqrt_eq_paper`; its statement is fixed by the proof charter.
INTERNAL: links the computable search to the paper's `⌈√m⌉`; the paper does not state this.
TEXLINE: appendix/amo_proofs.tex:5 -/
theorem Formalization7KrapivinSat26Cnf.Analysis.ceilSqrt_eq_paper_proof (m : ℕ) : Formalization7KrapivinSat26Cnf.Program.ceilSqrt m = ⌈Real.sqrt (m : ℝ)⌉₊ := by
  have hL : ∀ n : ℕ, Formalization7KrapivinSat26Cnf.Program.ceilSqrt m ≤ n ↔ m ≤ n * n := by
    intro n
    unfold Formalization7KrapivinSat26Cnf.Program.ceilSqrt Formalization7KrapivinSat26Cnf.Program.leastUpTo
    cases hf : (List.range (m + 1)).find? (fun s => decide (m ≤ s * s)) with
    | none =>
      rw [List.find?_range_eq_none] at hf
      have := hf m (Nat.lt_succ_self m)
      simp [Nat.le_mul_self m] at this
    | some a =>
      rw [List.find?_range_eq_some] at hf
      obtain ⟨ha, -, hmin⟩ := hf
      simp only [decide_eq_true_eq] at ha
      simp only [Option.getD_some]
      constructor
      · intro h
        exact ha.trans (Nat.mul_self_le_mul_self h)
      · intro h
        by_contra hlt
        have := hmin n (lt_of_not_ge hlt)
        simp [h] at this
  have hR : ∀ n : ℕ, ⌈Real.sqrt (m : ℝ)⌉₊ ≤ n ↔ m ≤ n * n := by
    intro n
    rw [Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg _), sq]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((hL _).2 ((hR _).1 le_rfl)) ((hR _).2 ((hL _).1 le_rfl))

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `ceilSqrt_eq_paper_proof` closed via the shared characterisation `X ≤ n ↔ m ≤ n*n`
-/
