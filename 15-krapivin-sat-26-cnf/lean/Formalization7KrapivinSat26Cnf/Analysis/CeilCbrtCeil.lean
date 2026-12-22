import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Formalization7KrapivinSat26Cnf.Analysis.MEAuxCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.ceilCbrt_eq_paper`.
The monitor supplied this source-correspondence proof after the Tex2Lean run. -/
theorem Formalization7KrapivinSat26Cnf.Analysis.ceilCbrt_eq_paper_proof (m : ℕ) : Formalization7KrapivinSat26Cnf.Program.ceilCbrt m = ⌈(m : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
  have hceil (k : ℕ) : ⌈(m : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ≤ k ↔ m ≤ k * k * k := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hroot : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hm _
    have hcube : ((m : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
      norm_num
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ hroot (Nat.cast_nonneg k) (by decide : (3 : ℕ) ≠ 0),
      hcube, pow_succ, pow_two]
    exact_mod_cast Iff.rfl
  have hsearch := Formalization7KrapivinSat26Cnf.Analysis.MEAuxCount.ceilCbrt_le_iff m
  exact le_antisymm ((hsearch _).mpr ((hceil _).mp le_rfl))
    ((hceil _).mpr ((hsearch _).mp le_rfl))

end
