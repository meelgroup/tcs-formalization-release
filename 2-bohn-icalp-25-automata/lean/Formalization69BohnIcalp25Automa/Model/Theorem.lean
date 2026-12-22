import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Analysis.RepresentativeProjectionProof
import Formalization69BohnIcalp25Automa.Analysis.RepresentativePayloadProof
import Formalization69BohnIcalp25Automa.Analysis.OrdinaryCorrectProof
import Formalization69BohnIcalp25Automa.Analysis.OrdinaryTimeProof
import Formalization69BohnIcalp25Automa.Analysis.OrdinaryWitnessProof
import Formalization69BohnIcalp25Automa.Analysis.FullWitnessProof
import Formalization69BohnIcalp25Automa.Analysis.OrdinarySaturationProof

/-!
# Ordinary saturation and the witness bound for full saturation

The theorem at sections/saturation.tex 14–18 asserts two cases.
The ordinary procedure, its time bound and its witnesses are verified.
The full case has a family of counterexamples to the witness bound.
The time complexity of deciding full saturation is a separate question.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa

open Arlib.Computation
open Model.Operations

/-- Selecting the transcription adds one dispatch and one answer observation. -/
theorem representative_projection (hprior : Prior)
    {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α) (m : Mode) :
    (Program.decision F m none).val = (Program.Run F m).val.answer ∧
    Charged.steps rate (Program.decision F m none) =
      Charged.steps rate (Program.Run F m) + 2 := by
    exact Formalization69BohnIcalp25Automa.Analysis.representative_projection_proof hprior (α := α) F m

/-- Conditional certificate for the payload on either kind of failure. -/
theorem representative_payload (hprior : Prior) :
    ∃ B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α]
      (F : FDFA α) (m : Mode) (r t : Rep α), (Program.Run F m).val = .no r t →
        Conflict F m r t ∧ pairLen r ≤ B * (F.n + F.k + 1)^e ∧
          pairLen t ≤ B * (F.n + F.k + 1)^e := by
    exact Formalization69BohnIcalp25Automa.Analysis.representative_payload_proof hprior

theorem ordinary_correct (hprior : Prior)
    {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α) :
    (Program.decision F .ordinary none).val = true ↔ Sat F .ordinary := by
    exact Formalization69BohnIcalp25Automa.Analysis.ordinary_correct_proof hprior (α := α) F

theorem ordinary_time (hprior : Prior) :
    ∃ C d : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      Charged.steps rate (Program.decision F .ordinary none) ≤
        C * (F.n + F.k + Fintype.card α + 1)^d := by
    exact Formalization69BohnIcalp25Automa.Analysis.ordinary_time_proof hprior

theorem ordinary_witness (hprior : Prior) :
    ∃ B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      ¬ Sat F .ordinary → ∃ r t : Rep α, Conflict F .ordinary r t ∧
        pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e := by
    exact Formalization69BohnIcalp25Automa.Analysis.ordinary_witness_proof hprior

theorem audited_ordinary_saturation :
    ∃ C d B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      let run := Program.decision F .ordinary none
      (run.val = true ↔ Sat F .ordinary) ∧
      Charged.steps rate run ≤ C * (F.n + F.k + Fintype.card α + 1)^d ∧
      (¬ Sat F .ordinary → ∃ r t : Rep α, Conflict F .ordinary r t ∧
        pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e) :=
  Formalization69BohnIcalp25Automa.Analysis.ordinary_saturation_proof

/-- The original joint target, with the same procedure for all three
conclusions in each mode. The witness conjunct fails in full mode. -/
def saturationPublicType : Prop :=
  ∀ _ : Prior,
    ∃ select : Mode → Option {p : Transform // Uniform p}, ∃ C d B e : ℕ,
      ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α) (m : Mode),
        let run := Program.decision F m (select m)
        (run.val = true ↔ Sat F m) ∧
        Charged.steps rate run ≤ C * (F.n + F.k + Fintype.card α + 1)^d ∧
        (¬ Sat F m → ∃ r t : Rep α, Conflict F m r t ∧
          pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e)

end Formalization69BohnIcalp25Automa

#modelClosureOfType Formalization69BohnIcalp25Automa.audited_ordinary_saturation
#print axioms Formalization69BohnIcalp25Automa.audited_ordinary_saturation
