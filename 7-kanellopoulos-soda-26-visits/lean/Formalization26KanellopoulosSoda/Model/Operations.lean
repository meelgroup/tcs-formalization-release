import Arlib.Computation.Charged
import Formalization26KanellopoulosSoda.Model.Prelude

/-!
# The currency: what one charged step of the distinct-deadline algorithm is

Theorem `thrm:distinct_linear` (main.tex:771) claims `O(n)` time with no machine
model named.  The binding resource contract fixes the unit: **one charge per
paper-level operation**, accumulated along the actual run —

* reading one input deadline `d_j` (or one stored gap `g_j`),
* one comparison of two naturals (`≤`, `<`, `=`), whatever their size,
* one addition / subtraction / doubling of naturals, whatever their size,
* writing one entry to a list the algorithm builds (a gap, a cluster record, or
  one of the `2n` schedule entries).

The strip tests, gap-scan steps, cluster-boundary tests and per-cluster Position
Matching comparisons of the contract are *made of* these: every round of every loop
in `Model/Program.lean` performs at least one of them, so no round is free.

## Why a project-local currency and not `Arlib.Computation.StdOp`

`StdOp`'s arithmetic lives on the sealed `Num` register, whose values cannot index
the input or name a node without further primitives; and `StdOp` has no operation
for "write one schedule entry", which the construction claim counts explicitly.
The four operations above are exactly the paper's unit-cost operations, so they
are declared here and priced by `rate = Rate.unit Op` (every operation costs one).

## Disclosed modelling conventions

* **Unit-cost arithmetic on unbounded naturals.**  Deadlines are explicit
  integers of any size (main.tex:361); a comparison or addition of them is charged
  one unit regardless of bit length.  This is the paper's implicit convention for
  `O(n)`, not a theorem.
* **Sorted input is not preprocessing.**  Def. `def:2V` gives the deadlines as a
  non-decreasing sequence; no sorting operation exists in this currency.
* **No storage model.**  No space claim is selected; `Cell` has one inert
  constructor because `Charged` needs a storage-kind type.  No word size,
  address, overflow or allocation is modelled.

## Junk values

`readDeadline`, `readAt` and `emit` take a 0-based index `j : ℕ` and are total:
an out-of-range read returns `0` and an out-of-range `emit` leaves the schedule
unchanged.  The program only performs in-range accesses; that is a proof
obligation about `Model/Program.lean`, not a hypothesis.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda.Model.Operations

open Arlib.Computation

/-- The paper-level unit-cost operations of the distinct-deadline algorithm. -/
inductive Op
  /-- Read one input deadline, or one entry of a list the algorithm stored. -/
  | read
  /-- Compare two naturals (`≤`, `<`, `=`). -/
  | cmp
  /-- Add, subtract or double naturals. -/
  | arith
  /-- Append one entry to a list the algorithm is building (a gap, a cluster
  record, or a schedule entry). -/
  | write
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Op where
  elems := {.read, .cmp, .arith, .write}
  complete := fun x => by cases x <;> decide

/-- Storage kinds.  No space claim is made, so there is a single inert kind. -/
inductive Cell
  /-- The only storage kind; never charged. -/
  | cell
  deriving DecidableEq, Repr

/-- **The rate the time theorem is stated in**: every operation costs one step
(unit-cost model, main.tex:771). -/
abbrev rate : Rate Op := Rate.unit Op

/-! ## Charged primitives

Each is one `Charged.op` of the currency, returning exactly the value its name
says; none performs more than one paper-level operation's worth of work. -/

/-- Read the input deadline at 0-based index `j` (paper node `j + 1`), one `read`.
Out of range returns `0` (never reached by the program; proof obligation). -/
def readDeadline {n : ℕ} (d : Fin n → ℕ) (j : ℕ) : Charged Op Cell ℕ :=
  Charged.op .read (if h : j < n then d ⟨j, h⟩ else 0)

/-- Read entry `j` (0-based) of a stored list of naturals, one `read`.
Out of range returns `0` (never reached by the program; proof obligation). -/
def readAt (a : Array ℕ) (j : ℕ) : Charged Op Cell ℕ :=
  Charged.op .read (a.getD j 0)

/-- Compare `a ≤ b`, one `cmp`. -/
def le (a b : ℕ) : Charged Op Cell Bool := Charged.op .cmp (decide (a ≤ b))

/-- Compare `a < b`, one `cmp`. -/
def lt (a b : ℕ) : Charged Op Cell Bool := Charged.op .cmp (decide (a < b))

/-- Compare `a = b`, one `cmp`. -/
def eq (a b : ℕ) : Charged Op Cell Bool := Charged.op .cmp (decide (a = b))

/-- `a + b`, one `arith`. -/
def add (a b : ℕ) : Charged Op Cell ℕ := Charged.op .arith (a + b)

/-- `a - b` (truncated), one `arith`. -/
def sub (a b : ℕ) : Charged Op Cell ℕ := Charged.op .arith (a - b)

/-- `2 * a`, one `arith`. -/
def double (a : ℕ) : Charged Op Cell ℕ := Charged.op .arith (2 * a)

/-- Append `x` to a list being built, one `write`. -/
def push {α : Type} (a : Array α) (x : α) : Charged Op Cell (Array α) :=
  Charged.op .write (a.push x)

/-- Write the schedule entry `(node j, k)` (0-based node index `j`, i.e. paper node
`j + 1`) at the next position of the schedule being built, one `write`.  Out of
range (`n ≤ j`) leaves the schedule unchanged (never reached by the program;
proof obligation). -/
def emit {n : ℕ} (s : Array (Fin n × VisitKind)) (j : ℕ) (k : VisitKind) :
    Charged Op Cell (Array (Fin n × VisitKind)) :=
  Charged.op .write (if h : j < n then s.push (⟨j, h⟩, k) else s)

end Formalization26KanellopoulosSoda.Model.Operations
