import Arlib.Computation.Charged
import Mathlib.Data.Finset.Sort

/-!
# Abstract deterministic work

Appendix/saturation.tex 87–103, 155–162, 177–185 counts finite tables, graph
vertices, letters and copies of representatives. We count elementary operations
on those objects with positive unit rates. Arlib's StdOp has no FDFA table or
word operations. The six indices of `Work` mean table lookup (0), comparison or
control test (1), enumeration (2), list maintenance (3), symbol copy (4), and
index arithmetic (5). The cell parameter is unused.

The alphabet is supplied as a finite ordered set. `alphabet` budgets a quadratic
scan/comparison allowance for its sorted enumeration. A queue stores references
to immutable labels. Appending scans the left spine and allocates one entry.
`join` charges the copied left word, and output materialization separately scans
both complete pairs. Fixed tuples of state identifiers compare as one key.
These are representation choices. Proving their bounds, including enumeration
and all reachable list lengths, is internal work.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa.Model.Operations

open Arlib.Computation

abbrev Work := Fin 6
abbrev Task := Charged Work Unit
def rate : Rate Work := Rate.unit Work

variable {α β : Type} {n : ℕ}

def start (q : Fin n) : Task (Fin n) := Charged.op 0 q

def transition (δ : Fin n → α → Fin n) (q : Fin n) (a : α) : Task (Fin n) :=
  Charged.op 0 (δ q a)

def finalBit (f : Fin n → Bool) (q : Fin n) : Task Bool := Charged.op 0 (f q)

def dimension (k : ℕ) : Task ℕ := Charged.op 0 k

def test (b : Bool) : Task Bool := Charged.op 1 b

def same [DecidableEq α] (x y : α) : Task Bool := test (decide (x = y))

def inspect (x : Option α) : Task (Option α) := Charged.op 1 x

def alphabet (α : Type) [Fintype α] [LinearOrder α] : Task (List α) :=
  let s := Fintype.card α
  Charged.opMany 2 ((s + 1) * (s + 1)) (Finset.univ.sort (α := α))

def indices (k : ℕ) : Task (List (Fin k)) := Charged.opMany 2 (k + 1) (List.finRange k)

def visit : Task Unit := Charged.op 2 ()

def push (x : α) (xs : List α) : Task (List α) := Charged.op 3 (x :: xs)

def enqueue (xs : List α) (x : α) : Task (List α) :=
  Charged.opMany 3 (xs.length + 1) (xs ++ [x])

def pop (xs : List α) : Task (Option (α × List α)) :=
  Charged.op 3 (match xs with | [] => none | x :: rest => some (x, rest))

def positive (xs : List α) : Task (Option {x : List α // x ≠ []}) :=
  Charged.op 1 (match xs with
    | [] => none
    | a :: w => some ⟨a :: w, List.cons_ne_nil a w⟩)

def join (xs ys : List α) : Task (List α) :=
  Charged.opMany 4 (xs.length + 1) (xs ++ ys)

def copyOut (xs : List α) : Task Unit := Charged.opMany 4 (xs.length + 1) ()

def product (i j : ℕ) : Task ℕ := Charged.op 5 (i * j)

def successor (i : ℕ) : Task ℕ := Charged.op 5 (i + 1)

def count (xs : List α) : Task ℕ := Charged.opMany 2 (xs.length + 1) xs.length

/-!
### Uniformity of the existential decision claim

Sections/saturation.tex 14–18 quantifies over algorithms. To leave that claim
open independently of the particular representative search, `Uniform` describes
finite compositions of charged list operations on the table entries. An arbitrary
Lean function into `Charged` would allow a free semantic test. Here every branch
inspects a charged list observation and each loop runs once per original table
entry. Fixed nesting permits any fixed polynomial number of iterations. The
lists can hold counters and words, with a front test and rotation for traversal.
This is a syntax restriction on the existential witness, with no correctness
or cost certificate. No alternative saturation procedure is supplied.
-/

abbrev Transform := ℕ → List ℕ → Task (List ℕ)

def front (xs : List ℕ) : Task ℕ := Charged.op 3 (xs.headD 0)

def rest (xs : List ℕ) : Task (List ℕ) := Charged.op 3 xs.tail

def predecessor (i : ℕ) : Task ℕ := Charged.op 5 (i - 1)

/-- The first argument is the original table length throughout a composition. -/
inductive Uniform : Transform → Prop where
  | identity : Uniform (fun _ xs => pure xs)
  | zero : Uniform (fun _ xs => push 0 xs)
  | drop : Uniform (fun _ xs => rest xs)
  | dup : Uniform (fun _ xs => do push (← front xs) xs)
  | inc : Uniform (fun _ xs => do push (← successor (← front xs)) (← rest xs))
  | dec : Uniform (fun _ xs => do push (← predecessor (← front xs)) (← rest xs))
  | rotate : Uniform (fun _ xs => do enqueue (← rest xs) (← front xs))
  | seq {f g : Transform} : Uniform f → Uniform g →
      Uniform (fun k xs => f k xs >>= g k)
  | branch {f g : Transform} : Uniform f → Uniform g →
      Uniform (fun k xs => do
        if ← same (← front xs) 0 then f k xs else g k xs)
  | loop {f : Transform} : Uniform f →
      Uniform (fun k xs => Charged.repeatFor (fun _ ys => do
        visit
        f k ys) k xs)

end Formalization69BohnIcalp25Automa.Model.Operations
