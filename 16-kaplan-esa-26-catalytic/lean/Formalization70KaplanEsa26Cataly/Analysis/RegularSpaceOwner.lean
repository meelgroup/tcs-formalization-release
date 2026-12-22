import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel

/-!
# Regular-space owner

Proves the regular-register count of Theorem 3
(`Catalytic-Streaming-Final-Version.tex:210`, "O(1) regular registers"; register list
at `:233`): the regular workspace has at most `3` registers, a literal constant
independent of `n`, `m`, `k` and `q`.

Justification of the encoding: every `State n k q` threaded by `Program.run` carries
its regular memory as `reg : Workspace q = (r : RegReg) → RegVal q r`, one value per
index of `RegReg`. `RegReg.out` is `r_o` (a `ZMod q` value); `RegReg.item` and
`RegReg.inner` are the loop counters of the offline phases, written by
`Program.setCounters`, and held as `ℕ` control state. The coefficients
`c_j = (-1)^j·C(k,j)` are hard-wired program constants, not stored registers, and
temporaries for evaluating a single ring expression such as `c_j · r_{i,j} · r_i^j`
fall inside the constant and are not modelled separately, as the resource contract
allows. The count is of registers, not bits; no bit width is claimed.
-/

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_regular_space`; its statement is fixed by the proof charter.

PAPER: Catalytic-Streaming-Final-Version.tex:210 ("O(1) regular registers"), :233.
The count is the cardinality of the index type `RegReg` of the regular workspace
`State.reg` threaded by `Program.run`; its three constructors are enumerated by the
computable `Fintype RegReg` instance in `Model/Prelude.lean`, so `decide` closes it. -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_regular_space_owner (hprior : Prior) : Fintype.card RegReg ≤ 3 := by
  decide

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `decide` on the `Fintype.ofList` instance of `RegReg`
-/
