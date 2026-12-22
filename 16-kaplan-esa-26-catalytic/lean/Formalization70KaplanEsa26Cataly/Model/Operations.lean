import Arlib.Computation.Charged
import Mathlib.Data.ZMod.Defs

/-!
# The operations a catalytic streaming algorithm is charged for

The resources Theorem `thm:calculating F_k` (:210) claims are:

* **passes** — "in 4 passes". Definition `def:cat streaming` (:136) says an algorithm
  makes `p` passes if it scans its stream sequentially from `x_1` to `x_m`, `p` times.
  The unit is one forward sequential scan of `σ`.
* **registers** — "`O(1)` regular registers and `n·(k+1)` catalytic registers". These
  are counts of the memory the algorithm's state consists of. They are structural
  (`Fintype.card` of the register index types in `Model/Prelude.lean`), not a tally
  of operations.

The paper claims no running time, so this currency has no rate function and the
theorem states no time bound. The operations below exist so that a pass is a
*charged event of the execution*: the theorem reads the number of passes off the
tally of the run, besides the structural count of the phase list.

Arlib's `StdOp` is a word-RAM vocabulary. The paper works at the level of `Z_q`
registers and stream symbols (Remark :150), so this currency is project-local.

## Primitives

* `Op.pass` — the stream head is placed at `x_1` and a sequential forward scan
  begins (Definition :136). Charged once per pass by `beginPass`.
* `Op.read` — during a pass, the next symbol `x_ℓ` appears on the stream tape
  (Definition :136). Charged once per stream item by `readItem`.
* `Op.ring` — one register assignment whose right-hand side is one paper-level
  `Z_q` expression, as written in Algorithm 1 / Algorithm 2: `r_o ← r_o + c_j·r_{i,j}·r_i^j`,
  `r_{i,j} ← r_{i,j} − r_i^{k−j}`, `r_o ← r_o + r_i^k`, `r_{x_ℓ} ← r_{x_ℓ} ± 1`. The
  temporaries needed to evaluate such an expression are not modelled. This
  idealisation is disclosed in `Model/Prelude.lean`.

Every wrapper states its exact semantics in its body, so the value it returns is
the expression the paper writes. No `Prior` field is needed: the semantics are
definitional and no cost certificate is claimed.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Model

namespace Operations

open Arlib.Computation

/-- The charged primitives of the catalytic streaming model at register level. -/
inductive Op where
  /-- Begin one forward sequential scan of the stream from `x_1` (Definition :136). -/
  | pass
  /-- The next stream symbol appears on the stream tape during a pass. -/
  | read
  /-- One register assignment evaluating one paper-level `Z_q` expression. -/
  | ring
  deriving DecidableEq

/-- Storage currency. It is never charged: register counts are structural (see the
module docstring), and every operation here is space-neutral. -/
inductive Cell where
  /-- A register. -/
  | register
  deriving DecidableEq

/-- A computation charged in this currency. -/
abbrev Prog (α : Type) := Charged Op Cell α

/-- Start one forward pass over the stream (one `Op.pass`). -/
def beginPass : Prog Unit := Charged.op Op.pass ()

/-- The stream symbol `x` appears on the stream tape (one `Op.read`). The program
receives exactly the current item and nothing else of the stream. -/
def readItem {n : ℕ} (x : Fin n) : Prog (Fin n) := Charged.op Op.read x

/-- `acc + c · x · y ^ e`, one `Op.ring`. This is `I_1`'s line
`r_o ← r_o + c_j · r_{i,j} · r_i^j` (Algorithm 2 line 1). -/
def addMulPow {q : ℕ} (acc c x y : ZMod q) (e : ℕ) : Prog (ZMod q) :=
  Charged.op Op.ring (acc + c * x * y ^ e)

/-- `acc − c · x · y ^ e`, one `Op.ring`. This is `I_3`'s line
`r_o ← r_o − c_j · r_{i,j} · r_i^j` (Algorithm 2 line 6). -/
def subMulPow {q : ℕ} (acc c x y : ZMod q) (e : ℕ) : Prog (ZMod q) :=
  Charged.op Op.ring (acc - c * x * y ^ e)

/-- `acc + y ^ e`, one `Op.ring`. Used for `I_2`'s line `r_o ← r_o + r_i^k`
(Algorithm 2 line 4) and the uncompute line `r_{i,j} ← r_{i,j} + r_i^{k−j}`
(Algorithm 1 line 7). -/
def addPow {q : ℕ} (acc y : ZMod q) (e : ℕ) : Prog (ZMod q) :=
  Charged.op Op.ring (acc + y ^ e)

/-- `acc − y ^ e`, one `Op.ring`. This is `I_2`'s line `r_{i,j} ← r_{i,j} − r_i^{k−j}`
(Algorithm 2 line 3). -/
def subPow {q : ℕ} (acc y : ZMod q) (e : ℕ) : Prog (ZMod q) :=
  Charged.op Op.ring (acc - y ^ e)

/-- `acc + δ`, one `Op.ring`. This is a pass step `r_{x_ℓ} ← r_{x_ℓ} + δ` with
`δ = ±1` (Algorithm 1 lines 3, 5, 7). -/
def addConst {q : ℕ} (acc δ : ZMod q) : Prog (ZMod q) :=
  Charged.op Op.ring (acc + δ)

end Operations

end Formalization70KaplanEsa26Cataly.Model
