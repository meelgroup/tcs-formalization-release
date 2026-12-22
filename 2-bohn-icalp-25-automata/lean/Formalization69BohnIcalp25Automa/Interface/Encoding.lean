import Formalization69BohnIcalp25Automa.Model.Program

/-!
# Observing the representative procedure

In appendix/saturation.tex 80–104 and 165–185, the shift search precedes the
power scan. `Program.Run` uses the joint eligibility guard even at the empty
suffix. Only shift exhaustion opens the scan of positive representatives.
Both mismatch branches use `Program.failure` to put the accepting pair first.
Exhaustion yields `Result.yes`, with no implication here about full saturation.

The run already returns `Result` with the original `Rep` payloads. Its Boolean
projection is `Result.answer`. The model uses concrete `Work` and `Unit`
parameters, so there are no operation class projections to normalize.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa.Interface

variable {α : Type}

/-- Observe the complete result before the Boolean projection in `Program.decision`. -/
noncomputable def runResult [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) : Result α :=
  (Program.Run F m).val

@[simp] theorem runResult_eq [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) :
    runResult F m = (Program.Run F m).val := rfl

@[simp] theorem answer_yes : (Result.yes : Result α).answer = true := rfl

@[simp] theorem answer_no (r t : Rep α) : (Result.no r t).answer = false := rfl

/-- The pair built by `Program.failure` when the period has a first letter.
The remaining suffix can be empty. -/
noncomputable def consRep (u : List α) (a : α) (w : List α) : Rep α :=
  (u, ⟨a :: w, List.cons_ne_nil a w⟩)

@[simp] theorem failure_true (u v : List α) (a b : α) (w z : List α) :
    (Program.failure true u (a :: w) v (b :: z)).val =
      some (.no (consRep u a w) (consRep v b z)) := rfl

@[simp] theorem failure_false (u v : List α) (a b : α) (w z : List α) :
    (Program.failure false u (a :: w) v (b :: z)).val =
      some (.no (consRep v b z) (consRep u a w)) := rfl

end Formalization69BohnIcalp25Automa.Interface
