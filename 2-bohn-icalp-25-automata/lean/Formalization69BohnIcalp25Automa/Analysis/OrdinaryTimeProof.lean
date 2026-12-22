import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel
import Formalization69BohnIcalp25Automa.Analysis.FullTimeProof

/-- PAPER: sections/saturation.tex:14-18
The ordinary decision uses the representative procedure. Its uniform time
bound includes both searches, failure output and the Boolean projection.
See appendix/saturation.tex:165-186. -/
theorem Formalization69BohnIcalp25Automa.Analysis.ordinary_time_proof : ∀ (hprior : Formalization69BohnIcalp25Automa.Prior),
  @Exists.{1} Nat fun (C : Nat) =>
    @Exists.{1} Nat fun (d : Nat) =>
      ∀ {α : Type} [inst : Fintype.{0} α] [Nonempty.{1} α] [inst_2 : LinearOrder.{0} α]
        (F : Formalization69BohnIcalp25Automa.FDFA α),
        @LE.le.{0} Nat instLENat
          (@Arlib.Computation.Charged.steps.{0} Formalization69BohnIcalp25Automa.Model.Operations.Work Unit Bool
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))
            Formalization69BohnIcalp25Automa.Model.Operations.rate
            (@Formalization69BohnIcalp25Automa.Program.decision α inst inst_2 F
              Formalization69BohnIcalp25Automa.Mode.ordinary
              (@Option.none.{0}
                (@Subtype.{1} Formalization69BohnIcalp25Automa.Model.Operations.Transform
                  fun (p : Formalization69BohnIcalp25Automa.Model.Operations.Transform) =>
                  Formalization69BohnIcalp25Automa.Model.Operations.Uniform p))))
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) C
            (@HPow.hPow.{0, 0, 0} Nat Nat Nat
              (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))
              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                    (@Formalization69BohnIcalp25Automa.FDFA.n α F) (@Formalization69BohnIcalp25Automa.FDFA.k α F))
                  (@Fintype.card.{0} α inst))
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              d)) := by
  intro _
  exact Formalization69BohnIcalp25Automa.Analysis.TimeCost.decision_none_steps .ordinary

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* The shared decision_none_steps bound is now available. The ordinary specialization applies it directly.
* Blocked on the stale FullTimeProof object. The ordinary specialization checked against the source signature in isolation.
-/
