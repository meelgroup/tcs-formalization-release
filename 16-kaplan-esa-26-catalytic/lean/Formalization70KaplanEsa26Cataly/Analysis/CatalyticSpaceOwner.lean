import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel

/-!
# Catalytic-space owner

Proves the catalytic-register count of Theorem 3
(`Catalytic-Streaming-Final-Version.tex:210`, register list at `:233`):
the catalytic memory has exactly `n * (k + 1)` registers.

Justification of the encoding: the catalytic memory that `Program.run` takes and
returns is `CatMem n k q = CatReg n k → ZMod q`, one `ZMod q` value per index of
`CatReg n k = Fin n × Fin (k + 1)`. Slot `(i, 0)` is `r_i` and slot `(i, j)`,
`j ∈ [1..k]`, is `r_{i,j}`. Counting that index type is therefore the count of
catalytic registers of the memory the execution actually uses. No register bit
widths are claimed. Restoration of the contents is a separate correctness
conjunct (`thm_calculating_Fk_restores_owner`), not part of this count.
-/

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_catalytic_space`; its statement is fixed by the proof charter.

PAPER: Catalytic-Streaming-Final-Version.tex:210 ("n·(k+1) catalytic registers"), :233.
The count is the cardinality of the index type `CatReg n k = Fin n × Fin (k+1)` of
the catalytic memory `CatMem n k q` threaded by `Program.run`. -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_catalytic_space_owner (hprior : Prior) (n k : ℕ) : Fintype.card (CatReg n k) = n * (k + 1) := by
  simp only [CatReg, Fintype.card_prod, Fintype.card_fin]

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `simp only [CatReg, Fintype.card_prod, Fintype.card_fin]`
-/
