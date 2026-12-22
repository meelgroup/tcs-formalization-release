import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel
import Formalization69BohnIcalp25Automa.Analysis.OrdinaryCorrectProof
import Formalization69BohnIcalp25Automa.Analysis.RepresentativeProjectionProof
import Formalization69BohnIcalp25Automa.Analysis.RepresentativePayloadProof

/-- PAPER: sections/saturation.tex:14-18
Ordinary nonsaturation forces the run to return a normalized conflict.
Both representations inherit the uniform length bound for the returned pair. -/
theorem Formalization69BohnIcalp25Automa.Analysis.ordinary_witness_proof (hprior : Prior) : ∃ B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α), ¬ Sat F .ordinary → ∃ r t : Rep α, Conflict F .ordinary r t ∧ pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e := by
  obtain ⟨B, e, hpayload⟩ := representative_payload_proof hprior
  refine ⟨B, e, ?_⟩
  intro α _ _ _ F hbad
  have hneg : (Program.decision F .ordinary none).val ≠ true :=
    fun h => hbad ((ordinary_correct_proof hprior F).mp h)
  cases hrun : (Program.Run F .ordinary).val with
  | yes =>
    apply False.elim (hneg ?_)
    rw [(representative_projection_proof hprior F .ordinary).1, hrun]
    exact Interface.answer_yes
  | no r t => exact ⟨r, t, hpayload F .ordinary r t hrun⟩

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* Closed the ordinary witness implication using decision correctness, projection and the payload bound.
-/
