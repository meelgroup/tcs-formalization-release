import Formalization26KanellopoulosSoda.Model.Prelude
import Formalization26KanellopoulosSoda.Model.Prior
import Formalization26KanellopoulosSoda.Model.Operations
import Formalization26KanellopoulosSoda.Model.Program
import Formalization26KanellopoulosSoda.Meta.ModelClosure
import Formalization26KanellopoulosSoda.Analysis.TheoremCorrectProof
import Formalization26KanellopoulosSoda.Analysis.TheoremTimeProof
import Formalization26KanellopoulosSoda.Analysis.TheoremProof

/-!
# Theorem `thrm:distinct_linear` (main.tex:770-772)

> A `2-Visits` instance with distinct deadlines can be solved in `O(n)` time.
> A respective schedule (if it exists) can be constructed in `O(n)` time as well.

Stated about **one run** of the concrete program
`Program.distinctTwoVisits d : Charged Op Cell (Option (Schedule n))`:
its value `(distinctTwoVisits d).val` is the output, `isSome` is the decision,
the payload is the constructed schedule, and `Charged.steps Operations.rate` of
the same run is its charged cost.

## Domain

Every `n` (including `n = 0`) and every `d : Fin n → ℕ` that is strictly
increasing (Def. `def:2V`'s non-decreasing order plus the theorem's
distinctness) and positive (Def. `def:2V`).  **No** bound `d i ≤ 2n`, **no**
positivity hypothesis on the discretized sequence, and **no** `0 < n`: the two
standing assumptions of main.tex:551 are discharged inside the run (iterated
stripping) and by proof (`A = D`), not assumed.

## Claims, and where each lives

* Decision correctness — `isSome ↔ TwoVisitsFeasible d` (both directions: a
  `none` answer certifies infeasibility) — and construction soundness — a
  returned schedule is feasible — are `distinct_linear_correct`.
* `O(n)` time for the decision and `O(n)` time for the construction are the
  *same* quantity: the charged cost of the one run, which includes all `2n`
  schedule writes.  `distinct_linear_time` states it once, with `C` chosen before
  `n` and `d`, and `n + 1` so that `n = 0` is covered.
* `distinct_linear` is the paper's theorem: the conjunction, assembled from the
  two parts.

## Disclosed conventions

Unit cost per comparison / addition / read on unbounded naturals
(`Model/Operations.lean`); the sorted input is the problem's convention, not
charged preprocessing; feasibility follows Def. `def:2V`, not Def. `def:kV`.

## Not covered

The standalone `O(n)` claim of the unlabelled Position Matching lemma
(main.tex:764-766) for *unsorted* targets; the Def. `def:2V` ↔ Def. `def:kV`
equivalence (main.tex:491); the general multiset reduction (Theorem
`theorem:reduction`) as a cost theorem.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda

open Arlib.Computation (Charged)

/-- **Correctness** (Theorem `thrm:distinct_linear`, main.tex:771, "can be
solved" and "a respective schedule (if it exists) can be constructed"): on every
strictly increasing positive deadline sequence, the run returns a schedule
exactly when a feasible Def. `def:2V` schedule exists, and every schedule it
returns is feasible. -/
theorem distinct_linear_correct (hprior : Prior) {n : ℕ} (d : Fin n → ℕ)
    (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) :
    ((Program.distinctTwoVisits d).val.isSome ↔ TwoVisitsFeasible d) ∧
      ∀ s : Schedule n, (Program.distinctTwoVisits d).val = some s →
        IsFeasibleSchedule d s := by
    exact Formalization26KanellopoulosSoda.Analysis.distinct_linear_correct_proof hprior (n := n) d hmono hpos

/-- **Time** (Theorem `thrm:distinct_linear`, main.tex:771, "in `O(n)` time",
both sentences): one constant `C`, fixed before the input, bounds the charged
cost of the run — decision and construction, including all `2n` schedule writes —
by `C * (n + 1)`, whatever the size of the deadlines. -/
theorem distinct_linear_time (hprior : Prior) :
    ∃ C : ℕ, ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) →
      Charged.steps Model.Operations.rate (Program.distinctTwoVisits d) ≤ C * (n + 1) := by
    exact Formalization26KanellopoulosSoda.Analysis.distinct_linear_time_proof hprior

/-- **Theorem `thrm:distinct_linear`** (main.tex:770-772).  There is a constant
`C` such that for every `n` and every strictly increasing sequence `d` of `n`
positive deadlines, the single run of the distinct-deadline algorithm

* answers yes (returns `some`) iff a feasible `2-Visits` schedule exists,
* returns only feasible schedules, and
* costs at most `C * (n + 1)` unit operations. -/
theorem distinct_linear (hprior : Prior) :
    ∃ C : ℕ, ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) →
      ((Program.distinctTwoVisits d).val.isSome ↔ TwoVisitsFeasible d) ∧
      (∀ s : Schedule n, (Program.distinctTwoVisits d).val = some s →
        IsFeasibleSchedule d s) ∧
      Charged.steps Model.Operations.rate (Program.distinctTwoVisits d) ≤ C * (n + 1) := by
  exact Analysis.distinct_linear_of_parts
    (fun _ d hmono hpos => distinct_linear_correct hprior d hmono hpos) (distinct_linear_time hprior)

end Formalization26KanellopoulosSoda

#modelClosureOfType Formalization26KanellopoulosSoda.distinct_linear
#print axioms Formalization26KanellopoulosSoda.distinct_linear

#surplusIn Formalization26KanellopoulosSoda.Model from Formalization26KanellopoulosSoda.distinct_linear
