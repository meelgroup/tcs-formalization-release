import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel
import Formalization70KaplanEsa26Cataly.Analysis.OutputOwner
import Formalization70KaplanEsa26Cataly.Analysis.RestoresOwner
import Formalization70KaplanEsa26Cataly.Analysis.PassesOwner
import Formalization70KaplanEsa26Cataly.Analysis.CatalyticSpaceOwner
import Formalization70KaplanEsa26Cataly.Analysis.RegularSpaceOwner
import Formalization70KaplanEsa26Cataly.Analysis.IntegerOwner

/-!
# The proof-side root

This module assembles the capstone `Formalization70KaplanEsa26Cataly.thm_calculating_Fk`
(`Model/Theorem.lean`) from the six proof-side owner lemmas under `Analysis/`.  The
audit surface closes its capstone with a single `exact` naming
`Analysis.thm_calculating_Fk_assembly`.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly

open Formalization70KaplanEsa26Cataly.Model.Operations

/-- Assembly of Theorem `thm:calculating F_k` (Catalytic-Streaming-Final-Version.tex:204-211)
from the six owner lemmas. Its statement is that of the capstone
`Formalization70KaplanEsa26Cataly.thm_calculating_Fk`, verbatim. -/
theorem Analysis.thm_calculating_Fk_assembly (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) :
    (Program.run n k q σ τ).val.out = (Fk k σ : ZMod q) ∧
    (Program.run n k q σ τ).val.cat = τ ∧
    ((Program.run n k q σ τ).val.passes = 4 ∧
      (Program.run n k q σ τ).cost Op.pass = 4) ∧
    Fintype.card (CatReg n k) = n * (k + 1) ∧
    Fintype.card RegReg ≤ 3 ∧
    (0 < k → σ.length ^ k < q → (Program.run n k q σ τ).val.out.val = Fk k σ) :=
  ⟨Analysis.thm_calculating_Fk_output_owner hprior n k q σ τ,
    Analysis.thm_calculating_Fk_restores_owner hprior n k q σ τ,
    Analysis.thm_calculating_Fk_passes_owner hprior n k q σ τ,
    Analysis.thm_calculating_Fk_catalytic_space_owner hprior n k,
    Analysis.thm_calculating_Fk_regular_space_owner hprior,
    Analysis.thm_calculating_Fk_integer_owner hprior n k q σ τ⟩

end Formalization70KaplanEsa26Cataly
