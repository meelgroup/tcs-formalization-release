import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.amoInd_guard`; its statement is fixed by the proof charter.

INTERNAL: guard `m ≤ s * s` for `s = ⌈√m⌉` that lets `Program.AMOInd` take the
product-grid branch; the paper uses it silently when placing the inputs in a `p × p` grid.
TEXLINE: appendix/amo_proofs.tex:5

Proof: `leastUpTo` searches `List.range (m + 1)` for the predicate. If the search finds a
value, that value satisfies the predicate (`List.find?_some`). If it finds nothing, it
returns the bound `m`, and `m ≤ m * m` holds (`Nat.le_mul_self`). -/
theorem Formalization7KrapivinSat26Cnf.Analysis.amoInd_guard_proof (m : ℕ) : m ≤ Formalization7KrapivinSat26Cnf.Program.ceilSqrt m * Formalization7KrapivinSat26Cnf.Program.ceilSqrt m := by
  unfold Formalization7KrapivinSat26Cnf.Program.ceilSqrt Formalization7KrapivinSat26Cnf.Program.leastUpTo
  cases hf : (List.range (m + 1)).find? (fun s => decide (m ≤ s * s)) with
  | none => simpa using Nat.le_mul_self m
  | some a => simpa using List.find?_some hf

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `amoInd_guard_proof` closed by case split on `List.find?` in `leastUpTo`
-/
