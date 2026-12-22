import Arlib.Computation.Charged
import Mathlib.Data.Nat.Log

/-!
# Pass and working-bit observations

intro.tex 3–5,26–28 and prelim.tex 20 → `beginScan`, `passes`, `peakBits`.
A scan costs one even with many simultaneous counters. Only that coordinate
is priced. Arlib Rate requires positive prices for every coordinate, so
`passRate` projects the tally, ignoring purely local changes of residency.
There is no running-time claim.

alg.tex 38–41,65–90,141–159 → `Encoding`, `retain` and `release`. The live
data are mathematical values. Encode a natural by a unary length with a
delimiter followed by that many binary digits, a signed integer with one
extra sign bit, and each list by cons/nil tags and its encoded elements.
Concatenate product fields. These are proposed finite representations.
The coding, coverage of transient values and balanced release obligations
remain to be proved. The initial vertex count remains resident. The input
stream is external, whereas the current edge and the output table are live.
Arlib's displaced peak under multiplication accounts for nested scopes.
-/

set_option autoImplicit false

namespace Formalization8ChechikIcalp26Stre.Model.Operations

open Arlib.Computation (Charged Residency CostVec)

inductive Op where
  | pass
  | storage
  deriving DecidableEq

inductive Cell where
  | bit

abbrev Work (α : Type) := Charged Op Cell α

def passRate (tally : CostVec Op) : ℕ := tally .pass

def passes {α : Type} (p : Work α) : ℕ := passRate p.cost

def beginScan : Work Unit := Charged.op .pass ()

class Encoding (α : Type) where
  bits : α → ℕ

export Encoding (bits)

instance : Encoding ℕ := ⟨fun x => 2 * (Nat.log 2 x + 1) + 1⟩
instance : Encoding ℤ := ⟨fun x => bits x.natAbs + 1⟩
instance : Encoding Bool := ⟨fun _ => 1⟩
instance {α : Type} [Encoding α] : Encoding (Option α) :=
  ⟨fun x => 1 + x.elim 0 bits⟩
instance {α β : Type} [Encoding α] [Encoding β] : Encoding (α × β) :=
  ⟨fun x => bits x.1 + bits x.2⟩
instance {α : Type} [Encoding α] : Encoding (List α) :=
  ⟨fun xs => xs.foldl (fun k x => k + 1 + bits x) 1⟩

def occupancy {α : Type} [Encoding α] (slot : Option α) : Residency Cell :=
  Residency.ofFun fun _ => slot.elim 0 bits

/-- A live encoded value enters a previously vacant part of the state. -/
def retain {α : Type} [Encoding α] (x : α) : Work Unit := do
  let _ ← Charged.opUpdate .storage occupancy (fun _ => some x) none
  pure ()

/-- Relinquish exactly this value's representation. -/
def release {α : Type} [Encoding α] (x : α) : Work Unit := do
  let _ ← Charged.opUpdate .storage occupancy (fun _ => none) (some x)
  pure ()

noncomputable def peakBits {α : Type} (n : ℕ) (p : Work α) : ℕ :=
  bits n + (p.space.peak .bit).toNat

/-- Local work has no stream access. Its caller holds the input and takes
over the result. The transient profile includes intermediate calculations
and the result before transfer. This is a predicate, with no supplied bound. -/
def LocalCost {α β : Type} [Encoding α] [Encoding β] (f : α → Work β) : Prop :=
  ∃ C b : ℕ, 0 < C ∧ ∀ x, passes (f x) = 0 ∧ (f x).space.net .bit = 0 ∧
    bits (f x).val ≤ ((f x).space.peak .bit).toNat ∧
    ((f x).space.peak .bit).toNat ≤ C * (bits x + 1) ^ b

end Formalization8ChechikIcalp26Stre.Model.Operations
