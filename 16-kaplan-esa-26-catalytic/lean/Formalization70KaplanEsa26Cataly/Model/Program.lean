import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Operations
import Formalization70KaplanEsa26Cataly.Meta.CostSeal
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure

/-!
# Algorithm 1, "4-Pass `F_k` Computation", as a charged program

Source: `Catalytic-Streaming-Final-Version.tex` Algorithm 1 (:244-256), built from the
per-item powering programs `I_1, I_2, I_3` of Algorithm 2 (Appendix A, :931-955) and
the proof of Theorem `thm:calculating F_k` (:232-242).

## Shape of the program

The algorithm is an explicit list of **phases**, `algorithm1 n k q`. Each phase is
one of two kinds:

* `Phase.offline body` — a computation `State → Prog State` that does not read the
  stream. `algorithm1` takes no stream argument, so no offline phase can mention
  `σ`: "offline phases never read the stream" holds by construction.
* `Phase.pass step` — one forward sequential scan of the stream. The interpreter
  `runPhase` charges one `Op.pass` and then runs `Charged.foldl` over `σ` from `x_1`
  to `x_m`. For each item it charges one `Op.read` and calls `step x`, which sees
  only the current item `x`.

`run n k q σ τ` builds the initial state from `τ` with `r_o := 0`, executes
`algorithm1 n k q` with `runPhases σ`, and returns `r_o`, the complete final
catalytic memory, and `passCount (algorithm1 n k q)`, the number of pass phases in
the same list it executed. The phase list is executed exactly once, front to back,
with no branching, so every listed pass is executed. The run's tally also carries
one `Op.pass` per executed pass, and the theorem states both counts.

## Correspondence ledger

Paper line → Lean:

* Alg 1 line 1 "Initial State: `r_o = 0`, `r_i = τ_i`, `r_j^i = τ_j^i`, `c_i = (-1)^i C(k,i)`"
  → `initState τ`. The program sets `r_o := 0` and the loop counters to 0. The
  catalytic memory is the arbitrary input `τ`. The `c_j` are the hard-wired constants
  `coeff q k j`, not stored registers. The paper indexes `c` by `i ∈ [n]`, an index
  clash; `c_j` is defined for `j ∈ [k]` (:928).
* Alg 1 line 2 "`∀ i ∈ [n]`, run `I_1^i`" → `Phase.offline (forEachItem I1)`.
  `I1 i` is Alg 2 line 1: for `j = 1..k`, `r_o ← r_o + c_j·r_{i,j}·r_i^j`.
* Alg 1 line 3, 1st pass, `r_{x_ℓ} ← r_{x_ℓ} + 1` → `Phase.pass (passStep 1)`.
* Alg 1 line 4 "`∀ i`, run `I_2^i`" → `Phase.offline (forEachItem I2)`. `I2 i` is
  Alg 2 lines 3-4: for `j = 1..k`, `r_{i,j} ← r_{i,j} − r_i^{k−j}`; then
  `r_o ← r_o + r_i^k`.
* Alg 1 line 5, 2nd pass, `r_{x_ℓ} ← r_{x_ℓ} − 1` → `Phase.pass (passStep (-1))`.
* Alg 1 line 6 "`∀ i`, run `I_3^i`" → `Phase.offline (forEachItem I3)`. `I3 i` is
  Alg 2 line 6: for `j = 1..k`, `r_o ← r_o − c_j·r_{i,j}·r_i^j`.
* Alg 1 line 7, "Execute the inverse of every operation in reverse order without
  changing `r_o` using two more passes" → three phases, in this order:
  `Phase.pass (passStep 1)` (3rd pass, the inverse of pass 2), then
  `Phase.offline (forEachItem U)` (inverse of the register part of `I_2`:
  `r_{i,j} ← r_{i,j} + r_i^{k−j}`), then `Phase.pass (passStep (-1))` (4th pass, the
  inverse of pass 1). The inverses of `I_3`, of `I_2`'s `r_o` line and of `I_1`
  write only `r_o`, so "without changing `r_o`" omits them.
* Alg 1 line 8 "Return `r_o`" → the final `pure` of `run`. It also returns the
  catalytic memory and the pass count.

Paper quantity → Lean: `n`, `k`, `q` are explicit `ℕ` arguments. The stream `σ` is
`List (Fin n)`. The initial catalytic contents `τ_i`, `τ_{i,j}` are
`τ : CatMem n k q`, with `τ (i, 0) = τ_i` and `τ (i, j) = τ_{i,j}`. The register
`r_i` is slot `(i, 0)`, `r_{i,j} = r_j^i` is slot `(i, j)` (`j ≥ 1`), and `r_o` is
`RegReg.out`.

Represented differently (each one is a **statement decision** and is disclosed):

* **Line 7 realised by forward scans.** Read literally, line 7 scans the stream
  backward, which the streaming model (:136) does not allow. Pass steps are
  pointwise additions to the base registers and commute, so a forward scan has the
  same effect. The order pass 3 → `U` → pass 4 is *forced*: `U` must read
  `r_i = τ_i + f_i`, the value `I_2` read. Running `U` before pass 3 would not
  restore the `r_{i,j}`. `U` is not reordered relative to the passes; only the scan
  direction differs from the literal text.
* **Sequential item loops.** "`∀ i ∈ [n]`, run `I_t^i`" reads as parallel execution.
  It is run sequentially over `List.finRange n`. The per-item programs write
  disjoint catalytic slots and change `r_o` only additively. That this order is
  immaterial is a proof fact for `Analysis/`, not a modelling assumption.
* **Inner loops.** `j` ranges over `List.finRange k`. The paper's index is
  `j.val + 1 ∈ [1..k]`, and the slot written is `(i, j.succ)`, which is never slot 0.
  So no iteration overwrites `r_i`, and the exponent `k − (j.val+1)` never truncates.
* **Ring expressions as single operations.** Each assignment of Algorithm 2 is one
  charged `Op.ring` (see `Model/Operations.lean`). Its evaluation temporaries are not
  modelled.

Omitted lines: none. Every line of Algorithm 1 and every line of Algorithm 2 that
Algorithm 1 invokes is transcribed above.

## Subroutines

* `I1`, `I2`, `I3` — the same-paper powering programs (Powering Lemma :215-228,
  Appendix A :931-955), instantiated on item `i`'s registers. Input: the state and an
  item `i`. Output: the state. No validity condition. Implemented concretely here.
  Correctness obligation (proof side, `Analysis/`): from any state, `I1 i` adds
  `∑_{j=1}^k c_j·r_{i,j}·r_i^j` to `r_o`; `I2 i` subtracts `r_i^{k−j}` from each `r_{i,j}`
  and adds `r_i^k` to `r_o`; `I3 i` subtracts `∑_j c_j·r_{i,j}·r_i^j` from `r_o`. The
  Powering Lemma itself, stated for an arbitrary ring element `f` with an additive
  effect on `r_o`, is a same-paper proof obligation and is not assumed in `Prior`.
  No cost obligation is claimed.
* `U` — the uncompute loop of line 7. Implemented here. Obligation: from any state,
  it adds `r_i^{k−j}` to each `r_{i,j}` and leaves `r_o` and `r_i` unchanged.
* `passStep δ` — the per-item step of a pass. Implemented here. Obligation
  (`pass_spec`): a pass with increment `δ` adds `δ · σ.count i` to slot `(i, 0)` and
  changes nothing else.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Program

open Arlib.Computation
open Formalization70KaplanEsa26Cataly.Model.Operations

/-! ## Constants and register access -/

/-- The hard-wired program constant `c_j = (-1)^j · C(k, j)`, cast into `ZMod q`
(Appendix A :928). It is part of the program text, not a stored register. -/
def coeff (q k j : ℕ) : ZMod q := (-1) ^ j * (k.choose j : ZMod q)

/-- Read the output register `r_o`. -/
def readOut {n k q : ℕ} (s : State n k q) : ZMod q := s.reg RegReg.out

/-- Write the output register `r_o`. -/
def writeOut {n k q : ℕ} (s : State n k q) (v : ZMod q) : State n k q :=
  { s with reg := Function.update s.reg RegReg.out v }

/-- Write one catalytic register. -/
def writeCat {n k q : ℕ} (s : State n k q) (p : CatReg n k) (v : ZMod q) : State n k q :=
  { s with cat := Function.update s.cat p v }

/-- Set the loop counters of the regular workspace to item `i` and inner index `j`.
This is the control state of the offline loops. -/
def setCounters {n k q : ℕ} (i : Fin n) (j : ℕ) (s : State n k q) : State n k q :=
  { s with reg := Function.update (Function.update s.reg RegReg.item i.val) RegReg.inner j }

/-- The regular workspace at program start: `r_o = 0` (Algorithm 1 line 1, :309) and
both loop counters 0. -/
def initWorkspace (q : ℕ) : Workspace q
  | .out => (0 : ZMod q)
  | .item => (0 : ℕ)
  | .inner => (0 : ℕ)

/-- Algorithm 1 line 1, Initial State. The catalytic memory holds the arbitrary
initial contents `τ`, and the program sets `r_o := 0`. -/
def initState {n k q : ℕ} (τ : CatMem n k q) : State n k q :=
  ⟨τ, initWorkspace q⟩

/-! ## Loops -/

/-- `∀ i ∈ [n], run body i`, as a sequential loop over `i = 0, …, n-1`. -/
def forEachItem {n k q : ℕ} (body : Fin n → State n k q → Prog (State n k q))
    (s : State n k q) : Prog (State n k q) :=
  Charged.foldl (fun s i => body i s) (List.finRange n) s

/-- `for j = 1 to k do body`. The loop variable `j : Fin k` stands for the paper's
index `j.val + 1`, whose auxiliary slot is `j.succ : Fin (k+1)`. -/
def forEachAux {n k q : ℕ} (body : Fin k → State n k q → Prog (State n k q))
    (s : State n k q) : Prog (State n k q) :=
  Charged.foldl (fun s j => body j s) (List.finRange k) s

/-! ## The per-item powering programs (Algorithm 2) -/

/-- `I_1^i` (Algorithm 2 line 1): for `j = 1..k`, `r_o ← r_o + c_j · r_{i,j} · r_i^j`. -/
def I1 {n k q : ℕ} (i : Fin n) (s : State n k q) : Prog (State n k q) :=
  forEachAux (fun j s => do
      let s := setCounters i (j.val + 1) s
      let o ← addMulPow (readOut s) (coeff q k (j.val + 1)) (s.cat (i, j.succ))
        (s.cat (i, 0)) (j.val + 1)
      pure (writeOut s o)) s

/-- `I_2^i` (Algorithm 2 lines 3-4): for `j = 1..k`, `r_{i,j} ← r_{i,j} − r_i^{k−j}`;
then `r_o ← r_o + r_i^k`. -/
def I2 {n k q : ℕ} (i : Fin n) (s : State n k q) : Prog (State n k q) := do
  let s ← forEachAux (fun j s => do
      let s := setCounters i (j.val + 1) s
      let v ← subPow (s.cat (i, j.succ)) (s.cat (i, 0)) (k - (j.val + 1))
      pure (writeCat s (i, j.succ) v)) s
  let o ← addPow (readOut s) (s.cat (i, 0)) k
  pure (writeOut s o)

/-- `I_3^i` (Algorithm 2 line 6): for `j = 1..k`, `r_o ← r_o − c_j · r_{i,j} · r_i^j`. -/
def I3 {n k q : ℕ} (i : Fin n) (s : State n k q) : Prog (State n k q) :=
  forEachAux (fun j s => do
      let s := setCounters i (j.val + 1) s
      let o ← subMulPow (readOut s) (coeff q k (j.val + 1)) (s.cat (i, j.succ))
        (s.cat (i, 0)) (j.val + 1)
      pure (writeOut s o)) s

/-- `U^i`, the catalytic part of the inverse of `I_2^i` (Algorithm 1 line 7): for
`j = 1..k`, `r_{i,j} ← r_{i,j} + r_i^{k−j}`. It never writes `r_o` or `r_i`. -/
def U {n k q : ℕ} (i : Fin n) (s : State n k q) : Prog (State n k q) :=
  forEachAux (fun j s => do
      let s := setCounters i (j.val + 1) s
      let v ← addPow (s.cat (i, j.succ)) (s.cat (i, 0)) (k - (j.val + 1))
      pure (writeCat s (i, j.succ) v)) s

/-! ## Passes -/

/-- One step of a pass on the current stream item `x`: `r_x ← r_x + δ`. It writes
only slot `(x, 0)`. -/
def passStep {n k q : ℕ} (δ : ZMod q) (x : Fin n) (s : State n k q) :
    Prog (State n k q) := do
  let v ← addConst (s.cat (x, 0)) δ
  pure (writeCat s (x, 0) v)

/-! ## Phases and their interpreter -/

/-- A phase of a multi-pass streaming program over state `S` and items `Fin n`.
An offline phase gets no access to the stream. A pass phase supplies a per-item step
that sees only the current item. -/
inductive Phase (S : Type) (n : ℕ) where
  /-- A computation between passes that does not read the stream. -/
  | offline (body : S → Prog S)
  /-- One forward sequential scan of the stream with the given per-item step. -/
  | pass (step : Fin n → S → Prog S)

/-- Is this phase a pass over the stream? -/
def Phase.isPass {S : Type} {n : ℕ} : Phase S n → Bool
  | .offline _ => false
  | .pass _ => true

/-- The number of passes over the stream a phase list makes. -/
def passCount {S : Type} {n : ℕ} (ps : List (Phase S n)) : ℕ :=
  (ps.filter Phase.isPass).length

/-- Execute one phase. An offline phase runs its body. A pass charges one `Op.pass`
and then scans `σ` forward, from `x_1` to `x_m`, charging one `Op.read` per item and
applying the step to that item. -/
def runPhase {S : Type} {n : ℕ} (σ : List (Fin n)) : Phase S n → S → Prog S
  | .offline body, s => body s
  | .pass step, s => do
      beginPass
      Charged.foldl (fun s x => do
          let x ← readItem x
          step x s) σ s

/-- Execute a phase list front to back. -/
def runPhases {S : Type} {n : ℕ} (σ : List (Fin n)) (ps : List (Phase S n)) (s : S) :
    Prog S :=
  Charged.foldl (fun s ph => runPhase σ ph s) ps s

/-! ## Algorithm 1 -/

/-- Algorithm 1 lines 2-7 as a phase list. It takes no stream argument, so no
offline phase can read the stream. -/
def algorithm1 (n k q : ℕ) : List (Phase (State n k q) n) :=
  [ .offline (forEachItem I1)      -- line 2: ∀ i, I_1^i
  , .pass (passStep 1)             -- line 3: 1st pass, r_{x_ℓ} += 1
  , .offline (forEachItem I2)      -- line 4: ∀ i, I_2^i
  , .pass (passStep (-1))          -- line 5: 2nd pass, r_{x_ℓ} -= 1
  , .offline (forEachItem I3)      -- line 6: ∀ i, I_3^i
  , .pass (passStep 1)             -- line 7a: 3rd pass, inverse of the 2nd
  , .offline (forEachItem U)       -- line 7b: inverse of I_2's register part
  , .pass (passStep (-1)) ]        -- line 7c: 4th pass, inverse of the 1st

/-- **Algorithm 1, one run.** It starts from the catalytic contents `τ` with
`r_o := 0` (line 1), executes the phases of `algorithm1` against the stream `σ`
(lines 2-7), and returns `r_o` (line 8), the complete final catalytic memory, and
the number of passes in the executed phase list. -/
def run (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) : Prog (RunResult n k q) := do
  let s ← runPhases σ (algorithm1 n k q) (initState τ)
  pure ⟨readOut s, s.cat, passCount (algorithm1 n k q)⟩

end Formalization70KaplanEsa26Cataly.Program

#programSeal Formalization70KaplanEsa26Cataly.Program
#executableModule Formalization70KaplanEsa26Cataly.Model.Program
#surplusIn Formalization70KaplanEsa26Cataly.Model.Program from
  Formalization70KaplanEsa26Cataly.Program.run
