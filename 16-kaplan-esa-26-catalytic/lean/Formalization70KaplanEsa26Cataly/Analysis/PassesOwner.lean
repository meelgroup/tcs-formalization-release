import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel

/-!
# Algorithm 1 makes exactly four forward passes

Paper: Theorem `thm:calculating F_k` claims "in 4 passes"
(`Catalytic-Streaming-Final-Version.tex:210`). Algorithm 1 labels lines 3, 5 and 7 as
the 1st pass, the 2nd pass and "two more passes" (:249, :251, :253). Definition :136
says a pass is one forward sequential scan of the stream.

This file proves both readings of "4 passes" about the same run `Program.run n k q σ τ`:

* `passes` is `passCount (algorithm1 n k q)`, the structural number of `.pass` phases
  in the executed phase list, and it equals 4.
* The execution's charged tally at `Op.pass` equals 4. Each `.pass` phase charges
  exactly one `Op.pass` through `beginPass`. Its forward scan charges only `Op.read`
  and `Op.ring`. The offline phases (`forEachItem I1/I2/I3/U`) charge only `Op.ring`.

The proof follows the control flow and never looks at register values. `hprior` is
not used.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Analysis.PassesOwner

open Arlib.Computation (Charged CostVec)
open Formalization70KaplanEsa26Cataly.Program
open Formalization70KaplanEsa26Cataly.Model.Operations

/-- INTERNAL: if no step of a charged fold charges operation `o`, the fold charges no `o`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:136 -/
theorem foldl_cost_eq_zero {β ι : Type} (f : β → ι → Prog β) (o : Model.Operations.Op)
    (h : ∀ b a, (f b a).cost o = 0) :
    ∀ (l : List ι) (b : β), (Charged.foldl f l b).cost o = 0 := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons a l ih => intro b; simp [Charged.cost_foldl_cons, h, ih]

/-- INTERNAL: the offline phase `∀ i, I_1^i` (Algorithm 1 line 2) charges no pass.
TEXLINE: Catalytic-Streaming-Final-Version.tex:248 -/
theorem forEachItem_I1_cost_pass {n k q : ℕ} (s : State n k q) :
    (forEachItem I1 s).cost Op.pass = 0 := by
  apply foldl_cost_eq_zero; intro b i
  apply foldl_cost_eq_zero; intro b j
  simp [addMulPow]

/-- INTERNAL: the offline phase `∀ i, I_2^i` (Algorithm 1 line 4) charges no pass.
TEXLINE: Catalytic-Streaming-Final-Version.tex:250 -/
theorem forEachItem_I2_cost_pass {n k q : ℕ} (s : State n k q) :
    (forEachItem I2 s).cost Op.pass = 0 := by
  apply foldl_cost_eq_zero; intro b i
  simp only [I2, Charged.cost_bind, CostVec.add_apply]
  rw [forEachAux, foldl_cost_eq_zero]
  · simp [addPow]
  · intro b j; simp [subPow]

/-- INTERNAL: the offline phase `∀ i, I_3^i` (Algorithm 1 line 6) charges no pass.
TEXLINE: Catalytic-Streaming-Final-Version.tex:252 -/
theorem forEachItem_I3_cost_pass {n k q : ℕ} (s : State n k q) :
    (forEachItem I3 s).cost Op.pass = 0 := by
  apply foldl_cost_eq_zero; intro b i
  apply foldl_cost_eq_zero; intro b j
  simp [subMulPow]

/-- INTERNAL: the offline uncompute phase `∀ i, U^i` (Algorithm 1 line 7) charges no pass.
TEXLINE: Catalytic-Streaming-Final-Version.tex:253 -/
theorem forEachItem_U_cost_pass {n k q : ℕ} (s : State n k q) :
    (forEachItem U s).cost Op.pass = 0 := by
  apply foldl_cost_eq_zero; intro b i
  apply foldl_cost_eq_zero; intro b j
  simp [addPow]

/-- INTERNAL: one pass phase with increment `δ` charges exactly one `Op.pass`: the
`beginPass` at its start. The forward scan over `σ` charges none.
TEXLINE: Catalytic-Streaming-Final-Version.tex:136, :249, :251 -/
theorem runPhase_pass_cost_pass {n k q : ℕ} (σ : List (Fin n)) (δ : ZMod q)
    (s : State n k q) :
    (runPhase σ (.pass (passStep δ)) s).cost Op.pass = 1 := by
  simp only [runPhase, Charged.cost_bind, CostVec.add_apply, beginPass, Charged.cost_op,
    CostVec.one_apply_self]
  rw [foldl_cost_eq_zero]
  intro b x
  simp [readItem, passStep, addConst]

/-- INTERNAL: an offline phase runs its body (definitional unfolding of `runPhase`). -/
theorem runPhase_offline_eq {n k q : ℕ} (σ : List (Fin n))
    (body : State n k q → Prog (State n k q)) (s : State n k q) :
    runPhase σ (.offline body) s = body s := rfl

/-- INTERNAL: the phase list of Algorithm 1 contains exactly four pass phases.
TEXLINE: Catalytic-Streaming-Final-Version.tex:249, :251, :253 -/
theorem passCount_algorithm1 (n k q : ℕ) : passCount (algorithm1 n k q) = 4 := rfl

/-- INTERNAL: the run's tally charges `Op.pass` exactly `passCount (algorithm1 n k q)`
times, so the executed pass count equals the structural count of the phase list.
TEXLINE: Catalytic-Streaming-Final-Version.tex:210, :136 -/
theorem run_cost_pass {n k q : ℕ} (σ : List (Fin n)) (τ : CatMem n k q) :
    (run n k q σ τ).cost Op.pass = passCount (algorithm1 n k q) := by
  rw [passCount_algorithm1]
  simp only [run, runPhases, algorithm1, Charged.cost_bind, Charged.cost_pure,
    Charged.cost_foldl_cons, Charged.cost_foldl_nil, CostVec.add_apply, CostVec.zero_apply]
  simp only [runPhase_pass_cost_pass, runPhase_offline_eq, forEachItem_I1_cost_pass,
    forEachItem_I2_cost_pass, forEachItem_I3_cost_pass, forEachItem_U_cost_pass]

end Formalization70KaplanEsa26Cataly.Analysis.PassesOwner

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_passes`; its statement is fixed by the proof charter.
PAPER: Catalytic-Streaming-Final-Version.tex:210 ("in 4 passes"); Algorithm 1 :249, :251, :253. -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_passes_owner (hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) : (Program.run n k q σ τ).val.passes = 4 ∧ (Program.run n k q σ τ).cost Formalization70KaplanEsa26Cataly.Model.Operations.Op.pass = 4 := by
  refine ⟨?_, ?_⟩
  · rw [Interface.run_val_passes]
    exact PassesOwner.passCount_algorithm1 n k q
  · rw [PassesOwner.run_cost_pass, PassesOwner.passCount_algorithm1]

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `thm_calculating_Fk_passes_owner` via `run_cost_pass` (tally = passCount) and `passCount_algorithm1` (rfl)
-/
