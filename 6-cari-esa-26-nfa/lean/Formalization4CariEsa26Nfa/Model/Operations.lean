import Arlib.Computation.Std
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum

/-!
# The cost currency of `theo:UFA-disambiguation`, part (3)

Part (3) of `theo:UFA-disambiguation` (sections/disambiguationConditions-new.tex:45)
claims that the relation `CF_𝒜` can be computed in time `O(|𝒜|²)`, with
`|𝒜| = |Q| + |Δ|` (sections/preliminaries-new.tex:14). The paper's proof
(sections/app-disambiguationConditions.tex:186-187, with the `Δ × Δ` product-edge
cost at :11-13) counts **abstract paper-level operations**: inspecting a pair of
transitions, comparing two letters, inserting a product edge, and the usual
finite-set/worklist operations of a graph search, each at unit cost. This file names
that currency. It declares no machine model: no registers, words, addresses or
overflow (none is claimed by the paper). No space bound is claimed, so storage is
not bounded; the storage kinds below are only what arlib's carriers require.

The earlier theorem of this development (`prop:frameworkEquivalence`) is a
correctness statement and uses no currency, so nothing here re-prices a proved bound.

## The currency

`CFOp` is arlib's standard currency `StdOp` (every operation of the sealed carriers
`Roster`, `Dict`, `Queue`, …) extended by the three operations the paper charges for
which arlib has no analogue:

* `CFOp.transPair` — take one pair `((p₁,a₁,q₁),(p₂,a₂,q₂))` of transitions from
  `Δ × Δ` in the phase-S2 scan (app-disambiguationConditions.tex:11-13);
* `CFOp.letterEq` — compare two letters `a₁ = a₂` by `DecidableEq α`
  (app-disambiguationConditions.tex:11-13);
* `CFOp.finalPair` — take one pair `(f, g)` of `F × F` when seeding the search
  (app-disambiguationConditions.tex:186).

Everything else the paper's procedure does is an arlib carrier operation, charged
under its arlib name through `CFOp.std` (no new constructor):

| paper operation (binding contract)                      | charged as                                   |
|---------------------------------------------------------|----------------------------------------------|
| reversed product-edge insertion into adjacency keyed by product state (S2) | `Dict.find`/`Dict.insert` on the adjacency map, `Queue.enqueue` on the adjacency list |
| seeding `Visited`, `Work` with `F × F` (S3)             | `Roster.insert`, `Queue.enqueue` (after one `finalPair`) |
| worklist pop, adjacency lookup, scanning out-edges (S4) | `Queue.dequeue` on `Work`, `Dict.find`, `Queue.dequeue` on the adjacency list |
| `Visited` membership / insertion, worklist push (S4)    | `Roster.mem`, `Roster.insert`, `Queue.enqueue` |
| return `Visited` (S5)                                   | `pure` (free; the contract allows constant cost) |

The rate is `unitRate = Rate.unit CFOp`: every operation costs one step, which is the
paper-level unit-cost convention (no data-structure, hashing or word model implied).

## Why some arlib operations are re-exported here

`Meta/CostSeal.lean` (`#programSeal`) treats `Roster` operations as sanctioned arlib
vocabulary, but **not** `Queue` and `Dict` operations: a program that calls
`Queue.enqueue` or `Dict.find` directly is rejected, because the transitive scan walks
into their `Charged.opUpdate`. The seal's frontier is this namespace
(`sanctionedPrefixes`). So the `Queue`/`Dict` operations the algorithm uses are
re-exported below as *aliases* — each is literally the arlib operation, at the arlib
price, under `CFOp.std` — and the three project-local primitives are the only uses of
`Charged.op` in the development. The naming instances `RosterOps`/`QueueOps`/`DictOps`
for `CFOp` also live here, beside the currency, for the same reason.

## Input access convention (a modelling note for `Model/Program.lean`)

The input is a `FinNFA` (Prelude) whose `trans` and `final` are `Finset`s. A program
reads input data only through `inspectTransPair` and `inspectFinalPair`, which charge
one operation per element pair touched and return the pair. Lean cannot enforce that a
program does not also inspect an unsealed input field for free (arlib's
`docs/dev/Program-Language.md` §10.1 records the same deviation); that discipline is
checked by reading `Model/Program.lean`.

**Open point for the program writer.** `Finset.toList` (and `Multiset.toList`) are
`noncomputable` in the pinned Mathlib (`Mathlib/Data/Finset/Dedup.lean:170`), and
`#programSeal`/`#executableModule` reject noncomputable program declarations. A
computable program therefore cannot enumerate `A.trans : Finset _` directly; it needs
an explicit enumeration of the input (the paper's "explicitly given" NFA). That choice
belongs to `Model/Program.lean` and `Model/Theorem.lean`, not to this currency.

## Correspondence ledger

* app-disambiguationConditions.tex:11-13 "looking at each tuple … ∈ Δ×Δ" →
  `CFOp.transPair`, `inspectTransPair`.
* app-disambiguationConditions.tex:11-13 "iff a₁ = a₂" → `CFOp.letterEq`, `letterEq`.
* app-disambiguationConditions.tex:13 "adding … to Δ'" (reversed, keyed by product
  state) → `adjFind`, `adjInsert`, `enqueue` (arlib `Dict`/`Queue` operations).
* app-disambiguationConditions.tex:186 "F×F as its initial set of states" →
  `CFOp.finalPair`, `inspectFinalPair`, then `Roster.insert`, `enqueue`.
* app-disambiguationConditions.tex:187 "reachable from some state in F×F" →
  `dequeue`, `adjFind`, `Roster.mem`, `Roster.insert`, `enqueue`.
* preliminaries-new.tex:14 `|𝒜| = |Q| + |Δ|` → `FinNFA.size` (Prelude); not a
  currency item.
* Idealized: unit cost for set membership/insertion on `Q × Q` and for adjacency
  lookup (statement decision, the paper's own convention). Universe: arlib's charged
  carrier operations are stated for `Type`, so the charged program (and the part (3)
  statement) live at universe `0`.
-/

namespace Formalization4CariEsa26Nfa.Model.Operations

open Arlib.Computation

/-- **The currency of the `CF_𝒜` computation** (part (3) of `theo:UFA-disambiguation`).

Each constructor is one unit-cost paper-level operation:

* `std o` — an operation of an arlib sealed carrier (`Roster`, `Dict`, `Queue`, …),
  charged under arlib's own name. These are the finite-set, map and worklist
  operations of the graph search (app-disambiguationConditions.tex:187) and of the
  adjacency construction (:13).
* `transPair` — taking one pair of transitions from `Δ × Δ` in the product-edge scan
  (app-disambiguationConditions.tex:11-13). Unit cost per pair; the scan runs once.
* `letterEq` — one letter comparison `a₁ = a₂` by `DecidableEq α` (:11-13). No
  `Fintype α` is needed.
* `finalPair` — taking one pair `(f, g)` of `F × F` when seeding the search (:186). -/
inductive CFOp
  /-- An arlib standard carrier operation, under its arlib name. -/
  | std (o : StdOp)
  /-- Inspect one ordered pair of transitions of `Δ × Δ` (app-disambiguationConditions.tex:11-13). -/
  | transPair
  /-- Compare two letters for equality (app-disambiguationConditions.tex:11-13). -/
  | letterEq
  /-- Inspect one ordered pair of final states of `F × F` (app-disambiguationConditions.tex:186). -/
  | finalPair
  deriving DecidableEq, Fintype

/-- The paper-level rate: **every operation costs one step**
(app-disambiguationConditions.tex:11-13, 187 reason with unit-cost operations). The time
of a run `p` is `Charged.steps unitRate p`. -/
abbrev unitRate : Rate CFOp := Rate.unit CFOp

/-- A charged computation in the currency `CFOp`. The storage kinds are arlib's
standard `Cell`; no space bound is claimed, so storage is never bounded. -/
abbrev CFComp (β : Type) : Type := Charged CFOp Cell β

/-! ## Naming instances: arlib carrier operations under their arlib names -/

/-- Roster (finite-set) operations are charged as `CFOp.std (StdOp.roster o)`. -/
instance cfRosterOps : RosterOps CFOp where
  charge o := .std (.roster o)
  charge_injective := by intro a b h; simpa using h

/-- Queue (FIFO worklist) operations are charged as `CFOp.std (StdOp.queue o)`. -/
instance cfQueueOps : QueueOps CFOp where
  charge o := .std (.queue o)
  charge_injective := by intro a b h; simpa using h

/-- Dict (map) operations are charged as `CFOp.std (StdOp.dict o)`. -/
instance cfDictOps : DictOps CFOp where
  charge o := .std (.dict o)
  charge_injective := by intro a b h; simpa using h

/-! ## Project-local primitives (the only uses of `Charged.op`) -/

/-- **Inspect one pair of transitions** `(t₁, t₂) ∈ Δ × Δ` in the product-edge scan
(app-disambiguationConditions.tex:11-13), at the price of one `CFOp.transPair`.
Returns the pair unchanged: this is the charged read of the input. -/
def inspectTransPair {α σ : Type} (t₁ t₂ : σ × α × σ) : CFComp ((σ × α × σ) × (σ × α × σ)) :=
  Charged.op CFOp.transPair (t₁, t₂)

/-- **Compare two letters** `a₁ = a₂` (app-disambiguationConditions.tex:11-13), at the
price of one `CFOp.letterEq`. Returns `true` iff the letters are equal. -/
def letterEq {α : Type} [DecidableEq α] (a₁ a₂ : α) : CFComp Bool :=
  Charged.op CFOp.letterEq (decide (a₁ = a₂))

/-- **Inspect one pair of final states** `(f, g) ∈ F × F` when seeding the search
(app-disambiguationConditions.tex:186), at the price of one `CFOp.finalPair`.
Returns the pair unchanged: this is the charged read of the input. -/
def inspectFinalPair {σ : Type} (f g : σ) : CFComp (σ × σ) :=
  Charged.op CFOp.finalPair (f, g)

/-! ## Aliases of arlib carrier operations (no new price)

Each is definitionally the arlib operation at the currency `CFOp`, charging the same
single `CFOp.std …` opcode. They exist only so that `#programSeal` can stop at this
namespace (see the module docstring). -/

/-- Push onto a worklist / adjacency list: arlib `Queue.enqueue`, one
`StdOp.queue .enqueue`. -/
def enqueue {ι : Type} (a : ι) (q : Queue ι) : CFComp (Queue ι) :=
  Queue.enqueue a q

/-- Pop from a worklist / adjacency list (`none` when empty): arlib `Queue.dequeue`,
one `StdOp.queue .dequeue`. -/
def dequeue {ι : Type} (q : Queue ι) : CFComp (Option ι × Queue ι) :=
  Queue.dequeue q

/-- Look up the adjacency entry of a product state: arlib `Dict.find`, one
`StdOp.dict .find`. -/
def adjFind {ι β : Type} [DecidableEq ι] (k : ι) (d : Dict ι β) : CFComp (Option β) :=
  Dict.find k d

/-- Store the adjacency entry of a product state: arlib `Dict.insert`, one
`StdOp.dict .insert`. -/
def adjInsert {ι β : Type} [DecidableEq ι] (k : ι) (v : β) (d : Dict ι β) :
    CFComp (Dict ι β) :=
  Dict.insert k v d

end Formalization4CariEsa26Nfa.Model.Operations
