import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel

open Arlib.Computation

/-- INTERNAL: The representative decision returns the run's answer and charges
one step to inspect the choice and one to test the answer.
TEXLINE: appendix/saturation.tex:165-186 -/
theorem Formalization69BohnIcalp25Automa.Analysis.representative_projection_proof : ∀ (hprior : Formalization69BohnIcalp25Automa.Prior) {α : Type} [inst : Fintype.{0} α] [Nonempty.{1} α]
  [inst_2 : LinearOrder.{0} α] (F : Formalization69BohnIcalp25Automa.FDFA α)
  (m : Formalization69BohnIcalp25Automa.Mode),
  And
    (@Eq.{1} Bool
      (@Arlib.Computation.Charged.val.{0} Formalization69BohnIcalp25Automa.Model.Operations.Work Unit Bool
        (@Formalization69BohnIcalp25Automa.Program.decision α inst inst_2 F m
          (@Option.none.{0}
            (@Subtype.{1} Formalization69BohnIcalp25Automa.Model.Operations.Transform
              fun (p : Formalization69BohnIcalp25Automa.Model.Operations.Transform) =>
              Formalization69BohnIcalp25Automa.Model.Operations.Uniform p))))
      (@Formalization69BohnIcalp25Automa.Result.answer α
        (@Arlib.Computation.Charged.val.{0} Formalization69BohnIcalp25Automa.Model.Operations.Work Unit
          (Formalization69BohnIcalp25Automa.Result α)
          (@Formalization69BohnIcalp25Automa.Program.Run α inst inst_2 F m))))
    (@Eq.{1} Nat
      (@Arlib.Computation.Charged.steps.{0} Formalization69BohnIcalp25Automa.Model.Operations.Work Unit Bool
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))
        Formalization69BohnIcalp25Automa.Model.Operations.rate
        (@Formalization69BohnIcalp25Automa.Program.decision α inst inst_2 F m
          (@Option.none.{0}
            (@Subtype.{1} Formalization69BohnIcalp25Automa.Model.Operations.Transform
              fun (p : Formalization69BohnIcalp25Automa.Model.Operations.Transform) =>
              Formalization69BohnIcalp25Automa.Model.Operations.Uniform p))))
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@Arlib.Computation.Charged.steps.{0} Formalization69BohnIcalp25Automa.Model.Operations.Work Unit
          (Formalization69BohnIcalp25Automa.Result α)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))
          Formalization69BohnIcalp25Automa.Model.Operations.rate
          (@Formalization69BohnIcalp25Automa.Program.Run α inst inst_2 F m))
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) := by
  intro _ α _ _ _ F m
  constructor
  · rfl
  · simp only [Program.decision, Model.Operations.inspect, Model.Operations.test,
      Charged.steps_bind, Charged.val_op, Charged.steps_op, Model.Operations.rate,
      Rate.unit_cost]
    exact add_left_comm (1 : ℕ) _ 1

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* Proved the answer projection and the exact two-step overhead for both modes.
-/
