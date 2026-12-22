import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Analysis.OutputOwner
import Formalization70KaplanEsa26Cataly.Analysis.RestoresOwner
import Formalization70KaplanEsa26Cataly.Analysis.PassesOwner
import Formalization70KaplanEsa26Cataly.Analysis.CatalyticSpaceOwner
import Formalization70KaplanEsa26Cataly.Analysis.RegularSpaceOwner
import Formalization70KaplanEsa26Cataly.Analysis.IntegerOwner
import Formalization70KaplanEsa26Cataly.Analysis.TheoremProof
import Formalization70KaplanEsa26Cataly.Model.Run
import Formalization70KaplanEsa26Cataly.Analysis.MachineOwner

/-!
# Theorem `thm:calculating F_k` (Catalytic-Streaming-Final-Version.tex:204-211)

> Let `σ = x_1,…,x_m` be a stream over `[n]` with frequencies `f_1,…,f_n`. Then there
> exists a catalytic streaming algorithm that evaluates `F_k(σ) = ∑ f_i^k` in 4 passes,
> using `O(1)` regular registers and `n·(k+1)` catalytic registers. This algorithm
> works over any ring `Z_q`. To compute `F_k` over the integers it is enough to take
> `q = O(m^k)`.

## How it is stated here

* **About the concrete Algorithm 1, not "there exists".** Every part is stated about
  `Program.run n k q σ τ`, the transcription of Algorithm 1 in `Model/Program.lean`.
  This is stronger than the paper's existential form, and it is the algorithm the
  paper's proof gives.
* All parts are about the same run `R := (Program.run n k q σ τ).val`. The binders
  are `n k q : ℕ`, `σ : List (Fin n)` (every stream over `[n]`, every length `m`) and
  `τ : CatMem n k q` (every initial catalytic content). There are no other hypotheses
  on the modular, restoration, pass-count and register-count claims. There is no
  primality, `NeZero` or unit hypothesis on `q`, so composite `q` and `q = 0` are
  covered. There is no `n ≤ m` (footnote :132 concerns bit addressing only), no
  `k ≥ 2` (intro :161), and no `r_o = 0` hypothesis (the program sets it).
* **Output** (:210 "evaluates `F_k`", Definition :141): `R.out = (Fk k σ : ZMod q)`.
* **Catalytic restoration** (Definition :142, proof :241, line 7): `R.cat = τ`, that
  is, every one of the `n·(k+1)` registers, for every `τ`.
* **Passes** (:210 "in 4 passes", Definition :136): the executed phase list makes 4
  passes (`R.passes = passCount (algorithm1 …) = 4`), and the run's tally charges
  exactly 4 `Op.pass` events. Offline phases cannot read the stream because
  `algorithm1` takes no stream argument.
* **Catalytic registers** (:210): the catalytic memory `run` uses is
  `CatReg n k → ZMod q`, and `Fintype.card (CatReg n k) = n * (k + 1)`.
* **Regular registers** (:210 "`O(1)`"): the regular workspace `run` threads is
  `Workspace q = (r : RegReg) → RegVal q r`, and `Fintype.card RegReg ≤ 3`. The
  constant 3 is a literal independent of `n`, `m`, `k`, `q`. Disclosed gaps: the
  `c_j` are hard-wired program constants, not registers, and the paper does not
  address computing them mod composite `q` uniformly in `k` with `O(1)` registers.
  The loop counters are control state (`ℕ`, `O(log n + log k)` bits). Temporaries
  for evaluating one ring expression are not modelled. No bit widths are claimed.
  The catalytic memory is register-level; bit strings that encode no residue (when
  `q` is not a power of 2) are not covered.
* **Integer recovery** (:210 "`q = O(m^k)`"): `0 < k → σ.length ^ k < q →
  R.out.val = Fk k σ`. The explicit bound `m^k < q` replaces the paper's asymptotic
  `q = O(m^k)`, which by itself does not fix a modulus. It suffices because
  `F_k ≤ m^k` for `k ≥ 1`. The case `k = 0` is excluded from *this clause only*:
  there `F_0 = n` (Lean's `0^0 = 1`) while `m^0 = 1`. The paper's intro assumes
  `k ≥ 2`. The guards sit inside the implication and do not restrict the other
  claims.

## Proof obligations (for `Analysis/`)

The Powering Lemma (:215-228) is a same-paper result. It is to be proved for an
arbitrary ring element `f` with an additive effect on `r_o`, and is not assumed in
`Prior`. The proof also needs: the pass invariant (a pass with increment `δ` adds
`δ · σ.count i` to slot `(i, 0)`); the offline-loop decomposition (the sequential
item loop equals the per-item effects); the binomial identity
`(τ+f)^k + ∑_{j=1}^k (-1)^j C(k,j) τ^j (τ+f)^{k-j} = f^k` over any commutative ring;
and `F_k ≤ m^k` for `k ≥ 1`.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly

open Formalization70KaplanEsa26Cataly.Model.Operations

/-- **Output.** For every stream and every initial catalytic content, Algorithm 1
returns `r_o = F_k(σ)` in `ZMod q`, for every modulus `q`. -/
theorem thm_calculating_Fk_output (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) :
    (Program.run n k q σ τ).val.out = (Fk k σ : ZMod q) := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_output_owner hprior n k q σ τ

/-- **Catalytic restoration.** When Algorithm 1 ends, every one of its `n·(k+1)`
catalytic registers holds its initial value, for every initial content `τ`. -/
theorem thm_calculating_Fk_restores (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) :
    (Program.run n k q σ τ).val.cat = τ := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_restores_owner hprior n k q σ τ

/-- **Four passes.** The phase list Algorithm 1 executes contains exactly 4 forward
passes over the stream, and the run is charged exactly 4 pass events. -/
theorem thm_calculating_Fk_passes (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) :
    (Program.run n k q σ τ).val.passes = 4 ∧
      (Program.run n k q σ τ).cost Op.pass = 4 := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_passes_owner hprior n k q σ τ

/-- **Catalytic space.** The catalytic memory of Algorithm 1, `CatReg n k → ZMod q`,
consists of exactly `n·(k+1)` registers. -/
theorem thm_calculating_Fk_catalytic_space (hprior : Prior) (n k : ℕ) :
    Fintype.card (CatReg n k) = n * (k + 1) := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_catalytic_space_owner hprior n k

/-- **Regular workspace.** `Workspace q` has at most three named registers.
The bound is independent of `n`, `m`, `k`, and `q`. The model treats ring
assignments as atomic and coefficients as read-only constants for each fixed `k`. -/
theorem thm_calculating_Fk_regular_space (hprior : Prior) :
    Fintype.card RegReg ≤ 3 := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_regular_space_owner hprior

/-- **Integer recovery.** If `k ≥ 1` and the modulus exceeds `m^k`, where
`m = σ.length`, the canonical representative of the returned `r_o` is `F_k(σ)` as a
natural number. This is the exact replacement for the paper's `q = O(m^k)`. -/
theorem thm_calculating_Fk_integer (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) :
    0 < k → σ.length ^ k < q → (Program.run n k q σ τ).val.out.val = Fk k σ := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_integer_owner hprior n k q σ τ

/-- **Theorem `thm:calculating F_k`** (Catalytic-Streaming-Final-Version.tex:204-211).
For every stream `σ` and initial catalytic state `τ`, Algorithm 1 computes
`F_k(σ)` in `ZMod q` and restores `τ`. Its phase count and charged pass tally are
both four. Its catalytic memory has `n * (k + 1)` slots and its abstract workspace
has at most three named registers, with atomic ring assignments and read-only
coefficients for each fixed `k`. If `0 < k` and `m^k < q`, the output represents `F_k(σ)`. -/
theorem thm_calculating_Fk (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) :
    (Program.run n k q σ τ).val.out = (Fk k σ : ZMod q) ∧
    (Program.run n k q σ τ).val.cat = τ ∧
    ((Program.run n k q σ τ).val.passes = 4 ∧
      (Program.run n k q σ τ).cost Op.pass = 4) ∧
    Fintype.card (CatReg n k) = n * (k + 1) ∧
    Fintype.card RegReg ≤ 3 ∧
    (0 < k → σ.length ^ k < q → (Program.run n k q σ τ).val.out.val = Fk k σ) := by
    exact Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_assembly hprior n k q σ τ

end Formalization70KaplanEsa26Cataly

#modelClosureOfType Formalization70KaplanEsa26Cataly.thm_calculating_Fk
#print axioms Formalization70KaplanEsa26Cataly.thm_calculating_Fk

#surplusIn Formalization70KaplanEsa26Cataly.Model from Formalization70KaplanEsa26Cataly.thm_calculating_Fk

/-!
# Theorem `thm:calculating F_k` on the register machine

These statements are about `Machine.run`, the execution-level version of Algorithm 1
in `Model/Run.lean`: explicit counter registers for every loop, coefficients
addressed on the input tape through an index register, and powers and products
evaluated one ring operation at a time through a scratch register. They add to
`Model/Theorem.lean` and leave its statements unchanged.

All three quantify over every initial content `d`, `ι` of the regular register files,
so the answer does not depend on what regular memory held before the run.

* `thm_calculating_Fk_machine_refines` — the machine computes exactly the `r_o`, the
  final catalytic memory and the pass count of `Program.run`, and never uses an
  out-of-range catalytic or tape address.
* `thm_calculating_Fk_machine_space` — **peak regular space.** The set of regular
  registers read or written during the run lies inside `Machine.footprint`, which has
  5 registers: 2 data registers holding `Z_q` values (`r_o` and the scratch `T`) and
  3 index registers (item, inner index, exponent counter). `touched` only grows, so the
  bound holds at every point of the execution (Definition :144-146). Every other regular
  register keeps its initial value. Every value written to an index register is at most
  `max n (k + 1)`. The bound is 5 registers, independent of `n`, `m`, `k`, `q`.
  A bit count is not stated in Lean. Informally, for `q ≥ 2` the two data registers
  take `⌈log₂ q⌉` bits each, and the three index registers take
  `⌈log₂(max n (k+1) + 1)⌉` bits each.
* `thm_calculating_Fk_machine` — the paper's claims for this run: `r_o = F_k(σ)` in `Z_q`
  for every `q` (composite and `q = 0` included), every catalytic register restored,
  4 passes, no fault, at most 5 regular registers, index values at most
  `max n (k + 1)`, and integer recovery when `0 < k` and `m^k < q`.

Disclosed: the coefficients `c_0, …, c_k` sit on the read-only input tape
(`Machine.coefTape`), as Algorithm 1 line 1 lists them in the initial state. The
machine reads them by address and never computes them. The input tape is not regular
memory, and its `k + 1` cells are not counted.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly

/-- **Refinement.** For every stream, catalytic content and initial regular contents, the
register-machine run returns the same `r_o`, final catalytic memory and pass count as
`Program.run`, and uses no out-of-range address. -/
theorem thm_calculating_Fk_machine_refines (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) (d : ℕ → ZMod q) (ι : ℕ → ℕ) :
    (Machine.run n k q σ τ d ι).dreg Machine.rO = (Program.run n k q σ τ).val.out ∧
      (Machine.run n k q σ τ d ι).cat = (Program.run n k q σ τ).val.cat ∧
      (Machine.run n k q σ τ d ι).passes = (Program.run n k q σ τ).val.passes ∧
      (Machine.run n k q σ τ d ι).fault = false := by
  exact Analysis.thm_calculating_Fk_machine_refines_owner hprior n k q σ τ d ι

/-- **Peak regular space.** The regular registers used during the run lie in the
five-register `Machine.footprint`, all other regular registers keep their initial
values, and every index value written is at most `max n (k + 1)`. -/
theorem thm_calculating_Fk_machine_space (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) (d : ℕ → ZMod q) (ι : ℕ → ℕ) :
    (Machine.run n k q σ τ d ι).touched ⊆ Machine.footprint ∧
      Machine.footprint.card = 5 ∧
      (Machine.run n k q σ τ d ι).maxIdx ≤ max n (k + 1) ∧
      (∀ a, Machine.Reg.data a ∉ Machine.footprint → (Machine.run n k q σ τ d ι).dreg a = d a) ∧
      (∀ a, Machine.Reg.idx a ∉ Machine.footprint → (Machine.run n k q σ τ d ι).ireg a = ι a) := by
  exact Analysis.thm_calculating_Fk_machine_space_owner hprior n k q σ τ d ι

/-- **Theorem `thm:calculating F_k` on the register machine.** The run returns
`F_k(σ)` in `Z_q`, restores the catalytic memory, makes 4 passes, uses no out-of-range
address, touches at most 5 regular registers, and writes index values of at most
`max n (k + 1)`. If `0 < k` and `m^k < q`, the output represents `F_k(σ)`. -/
theorem thm_calculating_Fk_machine (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) (d : ℕ → ZMod q) (ι : ℕ → ℕ) :
    (Machine.run n k q σ τ d ι).dreg Machine.rO = (Fk k σ : ZMod q) ∧
      (Machine.run n k q σ τ d ι).cat = τ ∧
      (Machine.run n k q σ τ d ι).passes = 4 ∧
      (Machine.run n k q σ τ d ι).fault = false ∧
      (Machine.run n k q σ τ d ι).touched.card ≤ 5 ∧
      (Machine.run n k q σ τ d ι).maxIdx ≤ max n (k + 1) ∧
      (0 < k → σ.length ^ k < q → ((Machine.run n k q σ τ d ι).dreg Machine.rO).val = Fk k σ) := by
  exact Analysis.thm_calculating_Fk_machine_owner hprior n k q σ τ d ι

end Formalization70KaplanEsa26Cataly

#modelClosureOfType Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine_refines
#modelClosureOfType Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine_space
#modelClosureOfType Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine
#print axioms Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine_refines
#print axioms Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine_space
#print axioms Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine
