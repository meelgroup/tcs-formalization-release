import Formalization26KanellopoulosSoda.Interface.Pseudocode
import Formalization26KanellopoulosSoda.Interface.ProgramModel
import Formalization26KanellopoulosSoda.Analysis.TheoremCorrectProof
import Formalization26KanellopoulosSoda.Analysis.TheoremTimeProof

/-!
# The proof-side root

This module is created when `Interface/` is finished.  A successful
correctness reduction writes the pseudocode-side capstone here; until then the
decomposition may build its direct proof underneath `Analysis/`.

It also holds the assembly of Theorem `thrm:distinct_linear` (main.tex:770-772)
from its two halves: `Analysis.distinct_linear_correct_proof` (correctness,
`TheoremCorrectProof.lean`) and `Analysis.distinct_linear_time_proof` (time,
`TheoremTimeProof.lean`).  The audit surface `Model/Theorem.lean` closes
`distinct_linear` with `Analysis.distinct_linear_of_parts` applied to its own two
halves; `Analysis.distinct_linear_proof` is the same assembly from the proof-side halves.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda

open Arlib.Computation (Charged)

/-- Assembly of Theorem `thrm:distinct_linear` (main.tex:770-772) from its two halves,
given as hypotheses: the time constant `C` from the time half, paired at every input
with both parts of the correctness half.  The audit surface applies this to its own
`distinct_linear_correct` and `distinct_linear_time`, so the capstone still passes
through both stated halves. -/
theorem Analysis.distinct_linear_of_parts
    (hcorrect : ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) →
      ((Program.distinctTwoVisits d).val.isSome ↔ TwoVisitsFeasible d) ∧
        ∀ s : Schedule n, (Program.distinctTwoVisits d).val = some s →
          IsFeasibleSchedule d s)
    (htime : ∃ C : ℕ, ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) →
      Charged.steps Model.Operations.rate (Program.distinctTwoVisits d) ≤ C * (n + 1)) :
    ∃ C : ℕ, ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) →
      ((Program.distinctTwoVisits d).val.isSome ↔ TwoVisitsFeasible d) ∧
      (∀ s : Schedule n, (Program.distinctTwoVisits d).val = some s →
        IsFeasibleSchedule d s) ∧
      Charged.steps Model.Operations.rate (Program.distinctTwoVisits d) ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := htime
  exact ⟨C, fun n d hmono hpos =>
    ⟨(hcorrect n d hmono hpos).1, (hcorrect n d hmono hpos).2, hC n d hmono hpos⟩⟩

/-- Theorem `thrm:distinct_linear` (main.tex:770-772) on the proof side:
`distinct_linear_of_parts` applied to `distinct_linear_correct_proof` and
`distinct_linear_time_proof`. -/
theorem Analysis.distinct_linear_proof (hprior : Prior) :
    ∃ C : ℕ, ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) →
      ((Program.distinctTwoVisits d).val.isSome ↔ TwoVisitsFeasible d) ∧
      (∀ s : Schedule n, (Program.distinctTwoVisits d).val = some s →
        IsFeasibleSchedule d s) ∧
      Charged.steps Model.Operations.rate (Program.distinctTwoVisits d) ≤ C * (n + 1) :=
  Analysis.distinct_linear_of_parts
    (fun _ d hmono hpos => Analysis.distinct_linear_correct_proof hprior d hmono hpos)
    (Analysis.distinct_linear_time_proof hprior)

end Formalization26KanellopoulosSoda
