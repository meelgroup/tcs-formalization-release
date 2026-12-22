import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Mathlib.Data.Finset.Insert

/-!
# Algorithm 1 on a register machine (execution-level refinement)

Source: `Catalytic-Streaming-Final-Version.tex`, Definition `def:cat streaming`
(:121-146), Remark (:148-152), Algorithm 1 (:244-256), Algorithm 2 (:927-955).

`Model/Program.lean` executes Algorithm 1 with three idealisations: the loops
`∀ i ∈ [n]` and `for j = 1 to k` are folds over `List.finRange` (control flow of the
metalanguage), each paper assignment such as `r_o ← r_o + c_j · r_{i,j} · r_i^j` is one
atomic step, and `c_j` is a hard-wired constant. This file removes all three. It
defines a small register machine and writes Algorithm 1 as a *program text* for it.

## The machine

* **Regular memory.** Two register files addressed by `ℕ`: data registers
  `dreg : ℕ → ZMod q` (registers storing elements of `Z_q`, Remark :150) and index
  registers `ireg : ℕ → ℕ` (loop counters and addresses). The address space is
  unbounded, so the number of regular registers a program uses is a property of its
  execution, not of a type.
* **Catalytic memory.** `cat : CatMem n k q`, addressed by a pair of natural numbers
  read from index registers. An address outside `[n] × [0..k]` reads `0`, writes
  nothing, and raises the ghost flag `fault`.
* **Read-only tapes.** The stream tape holds the current item during a pass
  (Definition :136). The input tape holds `c_0, …, c_k` with `c_j = (-1)^j C(k,j)`
  (`coefTape`; Algorithm 1 line 1 lists the `c_j` in the initial state, and
  Definition :130 allows additional inputs on the input tape). The parameters `n`
  and `k` are also read from the input tape. Tapes are not regular memory.
* **Instructions** (`Instr`). Each performs at most one ring operation on at most two
  operands: `d ← 0`, `d ← 1`, `d ← d · cat[i, col]`, `d ← d · tape[j]` (coefficient
  addressing through index register `j`), `d ← d ± d'`, `cat[i, col] ← cat[i, col] ± d`
  and the pass step `cat[x, 0] ← cat[x, 0] + δ` for the item `x` on the stream tape.
* **Statements** (`Stmt`). Sequencing, passes, and counted loops
  `loop c lo hi body`: `c ← lo`; then, with `B` the value of `hi` at loop entry,
  `while ireg c < B do (body; c ← c + 1)`. The counter is an index register that
  the machine compares and increments. The loop runs with fuel `B`, which is at least
  the number of iterations of any loop whose body does not write its counter.
* **Ghost state** (not readable by programs): `passes` counts the passes started,
  `touched` is the set of regular registers read or written so far, `fault` records
  an out-of-range address, and `maxIdx` is the largest value written to an index
  register. `touched` only grows, so its final size is the peak number of regular
  registers used at any point of the execution.

## The program

`alg1` uses the data registers `rO = 0` (`r_o`) and `rT = 1` (a scratch accumulator),
and the index registers `rI = 0` (item `i`), `rJ = 1` (inner index `j`) and `rE = 2`
(exponent counter). A power `r_i^e` is evaluated by `powT`: `T ← 1`, then `e`
multiplications by `cat[i, 0]`. The paper's lines become:

* `I_1^i`: for `j = 1..k`: `T ← r_i^j; T ← T · r_{i,j}; T ← T · c_j; r_o ← r_o + T`.
* `I_2^i`: for `j = 1..k`: `T ← r_i^{k-j}; r_{i,j} ← r_{i,j} − T`; then
  `T ← r_i^k; r_o ← r_o + T`.
* `I_3^i`: as `I_1^i` with `r_o ← r_o − T`.
* `U^i`: for `j = 1..k`: `T ← r_i^{k-j}; r_{i,j} ← r_{i,j} + T`.
* `∀ i ∈ [n]`: a loop over `rI` from `0` to `n` (items are 0-indexed, as `Fin n`).
* Passes: one forward scan applying `cat[x, 0] ← cat[x, 0] ± 1`.

The phase order is that of `Program.algorithm1`, including the forward realisation of
line 7 disclosed there. `run` starts from arbitrary regular-memory contents `d`, `ι`
(the program itself sets `r_o ← 0`, line 1).
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Machine

/-! ## Machine state -/

/-- A regular register: a data register (holds a `Z_q` value) or an index register
(holds a natural number). -/
inductive Reg where
  | data (a : ℕ)
  | idx (a : ℕ)
  deriving DecidableEq

/-- The machine state: catalytic memory, the two regular register files, and ghost
fields that programs cannot read. -/
structure MState (n k q : ℕ) where
  /-- Catalytic memory. -/
  cat : CatMem n k q
  /-- Regular data registers. -/
  dreg : ℕ → ZMod q
  /-- Regular index registers. -/
  ireg : ℕ → ℕ
  /-- Ghost: number of passes started. -/
  passes : ℕ
  /-- Ghost: regular registers read or written so far. -/
  touched : Finset Reg
  /-- Ghost: an out-of-range catalytic or tape address has been used. -/
  fault : Bool
  /-- Ghost: largest value written to an index register so far. -/
  maxIdx : ℕ

/-! ## Expressions, addresses, instructions, statements -/

/-- Index expressions: a literal of the program text, the parameters `n`, `k` from the
input tape, an index register, or a successor. -/
inductive IExp where
  | lit (v : ℕ)
  | parN
  | parK
  | reg (a : ℕ)
  | succ (e : IExp)

/-- Value of an index expression. -/
def IExp.eval (n k : ℕ) (ι : ℕ → ℕ) : IExp → ℕ
  | .lit v => v
  | .parN => n
  | .parK => k
  | .reg a => ι a
  | .succ e => e.eval n k ι + 1

/-- Regular registers an index expression reads. -/
def IExp.regs : IExp → Finset Reg
  | .reg a => {.idx a}
  | .succ e => e.regs
  | _ => ∅

/-- Column of a catalytic address: column `0` (the base register `r_i`) or the value
of an index register. -/
inductive Col where
  | base
  | reg (a : ℕ)

/-- Value of a column. -/
def Col.eval (ι : ℕ → ℕ) : Col → ℕ
  | .base => 0
  | .reg a => ι a

/-- Regular registers a column reads. -/
def Col.regs : Col → Finset Reg
  | .base => ∅
  | .reg a => {.idx a}

/-- Machine instructions. Each performs at most one ring operation. -/
inductive Instr where
  /-- `dreg d ← 0`. -/
  | setZero (d : ℕ)
  /-- `dreg d ← 1`. -/
  | setOne (d : ℕ)
  /-- `dreg d ← dreg d · cat[ireg i, col]`. -/
  | mulCat (d i : ℕ) (c : Col)
  /-- `dreg d ← dreg d · tape[ireg j]` (coefficient addressing). -/
  | mulCoef (d j : ℕ)
  /-- `dreg d ← dreg d + dreg r`. -/
  | addReg (d r : ℕ)
  /-- `dreg d ← dreg d − dreg r`. -/
  | subReg (d r : ℕ)
  /-- `cat[ireg i, col] ← cat[ireg i, col] + dreg r`. -/
  | catAdd (i : ℕ) (c : Col) (r : ℕ)
  /-- `cat[ireg i, col] ← cat[ireg i, col] − dreg r`. -/
  | catSub (i : ℕ) (c : Col) (r : ℕ)
  /-- `cat[x, 0] ← cat[x, 0] + δ`, where `x` is the item on the stream tape. -/
  | streamAdd (δ : ℤ)

/-- Regular registers an instruction reads or writes. -/
def Instr.regs : Instr → Finset Reg
  | .setZero d => {.data d}
  | .setOne d => {.data d}
  | .mulCat d i c => {.data d, .idx i} ∪ c.regs
  | .mulCoef d j => {.data d, .idx j}
  | .addReg d r => {.data d, .data r}
  | .subReg d r => {.data d, .data r}
  | .catAdd i c r => {.idx i, .data r} ∪ c.regs
  | .catSub i c r => {.idx i, .data r} ∪ c.regs
  | .streamAdd _ => ∅

/-- Program text. -/
inductive Stmt where
  | skip
  | instr (i : Instr)
  | seq (a b : Stmt)
  /-- `c ← lo; B := hi; while ireg c < B do (body; c ← c + 1)`. -/
  | loop (c : ℕ) (lo hi : IExp) (body : Stmt)
  /-- One forward sequential scan of the stream, running `body` with each item on the
  stream tape. -/
  | pass (body : Stmt)

/-- Regular registers named anywhere in a program text (its static footprint). -/
def Stmt.regs : Stmt → Finset Reg
  | .skip => ∅
  | .instr i => i.regs
  | .seq a b => a.regs ∪ b.regs
  | .loop c lo hi body => {.idx c} ∪ lo.regs ∪ hi.regs ∪ body.regs
  | .pass body => body.regs

/-! ## Semantics -/

/-- Decode a catalytic address. -/
def catAddr (n k : ℕ) (i j : ℕ) : Option (CatReg n k) :=
  if h : i < n ∧ j < k + 1 then some (⟨i, h.1⟩, ⟨j, h.2⟩) else none

/-- Read a catalytic register; an invalid address reads `0`. -/
def catRead {n k q : ℕ} (c : CatMem n k q) (i j : ℕ) : ZMod q :=
  match catAddr n k i j with
  | some p => c p
  | none => 0

/-- Write a catalytic register; an invalid address writes nothing. -/
def catWrite {n k q : ℕ} (c : CatMem n k q) (i j : ℕ) (v : ZMod q) : CatMem n k q :=
  match catAddr n k i j with
  | some p => Function.update c p v
  | none => c

/-- Is `(i, j)` a valid catalytic address? -/
def catOk (n k : ℕ) (i j : ℕ) : Bool := (catAddr n k i j).isSome

/-- Execute one instruction, with input tape `tape` and stream-tape item `cur`.
`touched` gains the registers the instruction names. -/
def step {n k q : ℕ} (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q) :
    MState n k q :=
  let s' : MState n k q :=
    match ins with
    | .setZero d => { s with dreg := Function.update s.dreg d 0 }
    | .setOne d => { s with dreg := Function.update s.dreg d 1 }
    | .mulCat d i c =>
        { s with dreg := Function.update s.dreg d
                   (s.dreg d * catRead s.cat (s.ireg i) (c.eval s.ireg)),
                 fault := s.fault || !catOk n k (s.ireg i) (c.eval s.ireg) }
    | .mulCoef d j =>
        { s with dreg := Function.update s.dreg d (s.dreg d * tape.getD (s.ireg j) 0),
                 fault := s.fault || !decide (s.ireg j < tape.length) }
    | .addReg d r => { s with dreg := Function.update s.dreg d (s.dreg d + s.dreg r) }
    | .subReg d r => { s with dreg := Function.update s.dreg d (s.dreg d - s.dreg r) }
    | .catAdd i c r =>
        { s with cat := catWrite s.cat (s.ireg i) (c.eval s.ireg)
                   (catRead s.cat (s.ireg i) (c.eval s.ireg) + s.dreg r),
                 fault := s.fault || !catOk n k (s.ireg i) (c.eval s.ireg) }
    | .catSub i c r =>
        { s with cat := catWrite s.cat (s.ireg i) (c.eval s.ireg)
                   (catRead s.cat (s.ireg i) (c.eval s.ireg) - s.dreg r),
                 fault := s.fault || !catOk n k (s.ireg i) (c.eval s.ireg) }
    | .streamAdd δ =>
        { s with cat := catWrite s.cat cur 0 (catRead s.cat cur 0 + (δ : ZMod q)),
                 fault := s.fault || !catOk n k cur 0 }
  { s' with touched := s.touched ∪ ins.regs }

/-- Write index register `c`. -/
def setIdx {n k q : ℕ} (c v : ℕ) (s : MState n k q) : MState n k q :=
  { s with ireg := Function.update s.ireg c v, maxIdx := max s.maxIdx v,
           touched := insert (.idx c) s.touched }

/-- The loop `while ireg c < B do (body; c ← c + 1)`, with fuel. -/
def loopRun {n k q : ℕ} (c B : ℕ) (body : MState n k q → MState n k q) :
    ℕ → MState n k q → MState n k q
  | 0, s => s
  | f + 1, s =>
      if s.ireg c < B then
        let s := body s
        loopRun c B body f (setIdx c (s.ireg c + 1) s)
      else s

/-- Execute a statement against the stream `σ` and the input tape `tape`, with `cur`
the item on the stream tape. -/
def exec {n k q : ℕ} (σ : List (Fin n)) (tape : List (ZMod q)) :
    ℕ → Stmt → MState n k q → MState n k q
  | _, .skip, s => s
  | cur, .instr i, s => step tape cur i s
  | cur, .seq a b, s => exec σ tape cur b (exec σ tape cur a s)
  | cur, .loop c lo hi body, s =>
      let B := hi.eval n k s.ireg
      let s := setIdx c (lo.eval n k s.ireg) { s with touched := s.touched ∪ lo.regs ∪ hi.regs }
      loopRun c B (exec σ tape cur body) B s
  | _, .pass body, s =>
      σ.foldl (fun s x => exec σ tape x.val body s) { s with passes := s.passes + 1 }

/-! ## Algorithm 1 as program text -/

/-- Data register `r_o`. -/
def rO : ℕ := 0
/-- Data register `T`, the scratch accumulator. -/
def rT : ℕ := 1
/-- Index register holding the item `i`. -/
def rI : ℕ := 0
/-- Index register holding the inner index `j`. -/
def rJ : ℕ := 1
/-- Index register holding the exponent counter. -/
def rE : ℕ := 2

/-- `T ← r_i^(hi − lo)`: `T ← 1`, then one multiplication by `cat[i, 0]` per value of the
exponent counter in `[lo, hi)`. -/
def powT (lo hi : IExp) : Stmt :=
  .seq (.instr (.setOne rT)) (.loop rE lo hi (.instr (.mulCat rT rI .base)))

/-- `I_1^i` (Algorithm 2 line 1): for `j = 1..k`, `r_o ← r_o + c_j · r_{i,j} · r_i^j`. -/
def progI1 : Stmt :=
  .loop rJ (.lit 1) (.succ .parK)
    (.seq (powT (.lit 0) (.reg rJ))
      (.seq (.instr (.mulCat rT rI (.reg rJ)))
        (.seq (.instr (.mulCoef rT rJ)) (.instr (.addReg rO rT)))))

/-- `I_2^i` (Algorithm 2 lines 3-4): for `j = 1..k`, `r_{i,j} ← r_{i,j} − r_i^{k−j}`;
then `r_o ← r_o + r_i^k`. -/
def progI2 : Stmt :=
  .seq
    (.loop rJ (.lit 1) (.succ .parK)
      (.seq (powT (.reg rJ) .parK) (.instr (.catSub rI (.reg rJ) rT))))
    (.seq (powT (.lit 0) .parK) (.instr (.addReg rO rT)))

/-- `I_3^i` (Algorithm 2 line 6): for `j = 1..k`, `r_o ← r_o − c_j · r_{i,j} · r_i^j`. -/
def progI3 : Stmt :=
  .loop rJ (.lit 1) (.succ .parK)
    (.seq (powT (.lit 0) (.reg rJ))
      (.seq (.instr (.mulCat rT rI (.reg rJ)))
        (.seq (.instr (.mulCoef rT rJ)) (.instr (.subReg rO rT)))))

/-- `U^i` (Algorithm 1 line 7): for `j = 1..k`, `r_{i,j} ← r_{i,j} + r_i^{k−j}`. -/
def progU : Stmt :=
  .loop rJ (.lit 1) (.succ .parK)
    (.seq (powT (.reg rJ) .parK) (.instr (.catAdd rI (.reg rJ) rT)))

/-- `∀ i ∈ [n], run body`: the item counter runs over `0, …, n−1`. -/
def items (body : Stmt) : Stmt :=
  .loop rI (.lit 0) .parN body

/-- One pass: for every item `x` of the stream, `r_x ← r_x + δ`. -/
def passBy (δ : ℤ) : Stmt :=
  .pass (.instr (.streamAdd δ))

/-- Algorithm 1 (lines 1-7) as machine program text, in the phase order of
`Program.algorithm1`. -/
def alg1 : Stmt :=
  .seq (.instr (.setZero rO))      -- line 1: r_o ← 0
  (.seq (items progI1)             -- line 2
  (.seq (passBy 1)                 -- line 3: 1st pass
  (.seq (items progI2)             -- line 4
  (.seq (passBy (-1))              -- line 5: 2nd pass
  (.seq (items progI3)             -- line 6
  (.seq (passBy 1)                 -- line 7a: 3rd pass
  (.seq (items progU)              -- line 7b
        (passBy (-1)))))))))       -- line 7c: 4th pass

/-- The input tape: `c_0, …, c_k`, with `c_j = (-1)^j C(k, j)` in `Z_q`. -/
def coefTape (k q : ℕ) : List (ZMod q) :=
  (List.range (k + 1)).map (Program.coeff q k)

/-- The machine at the start: catalytic contents `τ`, arbitrary regular contents
`d`, `ι`, no passes, nothing touched, no fault. -/
def initM {n k q : ℕ} (τ : CatMem n k q) (d : ℕ → ZMod q) (ι : ℕ → ℕ) : MState n k q :=
  ⟨τ, d, ι, 0, ∅, false, 0⟩

/-- **Algorithm 1 on the register machine.** The final machine state; `dreg rO` is the
returned `r_o` (line 8). -/
def run (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) (d : ℕ → ZMod q) (ι : ℕ → ℕ) :
    MState n k q :=
  exec σ (coefTape k q) 0 alg1 (initM τ d ι)

/-- The regular registers `alg1` uses: `r_o`, `T`, and the counters for `i`, `j`, and
the exponent. -/
def footprint : Finset Reg :=
  {.data rO, .data rT, .idx rI, .idx rJ, .idx rE}

end Formalization70KaplanEsa26Cataly.Machine
