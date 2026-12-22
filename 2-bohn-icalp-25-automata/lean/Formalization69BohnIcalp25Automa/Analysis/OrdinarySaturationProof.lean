import Formalization69BohnIcalp25Automa.Analysis.OrdinaryCorrectProof
import Formalization69BohnIcalp25Automa.Analysis.OrdinaryTimeProof
import Formalization69BohnIcalp25Automa.Analysis.OrdinaryWitnessProof

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa.Analysis

open Arlib.Computation
open Model.Operations

theorem ordinary_saturation_proof :
    ∃ C d B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      let run := Program.decision F .ordinary none
      (run.val = true ↔ Sat F .ordinary) ∧
      Charged.steps rate run ≤ C * (F.n + F.k + Fintype.card α + 1)^d ∧
      (¬ Sat F .ordinary → ∃ r t : Rep α, Conflict F .ordinary r t ∧
        pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e) := by
  obtain ⟨C, d, time⟩ := ordinary_time_proof ⟨⟩
  obtain ⟨B, e, witness⟩ := ordinary_witness_proof ⟨⟩
  refine ⟨C, d, B, e, ?_⟩
  intro α _ _ _ F
  exact ⟨ordinary_correct_proof ⟨⟩ F, time F, witness F⟩

end Formalization69BohnIcalp25Automa.Analysis
