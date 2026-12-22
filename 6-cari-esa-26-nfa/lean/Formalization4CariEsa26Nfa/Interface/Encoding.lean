import Formalization4CariEsa26Nfa.Model.Program

/-!
# Interface encoding for part (3) of `theo:UFA-disambiguation`

Paper: sections/disambiguationConditions-new.tex:45 (part (3): `CF_𝒜` is computable in time
`O(|𝒜|²)`), proof at sections/app-disambiguationConditions.tex:186-187, product construction
at :3-17, reverse automaton at :19.

This file is the definitional boundary between the charged program
`Formalization4CariEsa26Nfa.Program.cfProgram` (`Model/Program.lean`) and the correctness
proofs. Everything below is `noncomputable` and every lemma is `rfl` (or `Iff.rfl`). It creates
no charge and states no claim. In particular it contains no cost, time or space quantity:
those are operators applied to `cfProgram` and stay on the program side.

## 1. Collapsing the class indirection

The program is written against arlib's naming classes `RosterOps` / `QueueOps` / `DictOps`
(instantiated at the currency `CFOp` in `Model/Operations.lean`) and its storage classes
`RosterCells` / `QueueCells` / `DictCells` (arlib's low-priority standard instances at
`Cell`). A cost statement mentions `CFOp.std (StdOp.queue .dequeue)` and `Cell.queue`, which are
definitionally but not syntactically equal to the class projections that arlib's
`cost_*` / `space_*` lemmas produce. One `@[simp]` lemma per class closes that gap.

## 2. The specification's views of a run

The program keeps its state in sealed arlib carriers. The views below read them through
arlib's specification-only accessors (`Roster.toFinset`, `Queue.toList`, `Dict.lookup`) and are
meant for invariants, never for program text (`#programSeal` governs `Model/Program.lean`).

| transcript step | program object | view here |
|-----------------|----------------|-----------|
| S1+S2 reversed product edges of `(𝒜^R)×(𝒜^R)` | `buildAdjacency L.trans : CFComp (Adjacency σ)` | `builtAdj L`, `adjTargets adj x`; intended meaning `revProdEdge A x y` |
| S3 seed `F × F` | `seed L.final : CFComp (SearchState σ)` | `seededState L`; `visitedOf`, `workOf` |
| S4 worklist search | `drain adj edgeFuel popFuel st` | `visitedOf`, `workOf` of intermediate states |
| S5 return `Visited` | the `Roster` returned by `cfProgram A L` | `cfAnswer A L : Finset (σ × σ)` |
| the relation `CF_𝒜` | `commonFuture A.toNFA` (Prelude) | `cfRel A.toNFA : Set (σ × σ)` |

`cfAnswer A L` is the answer object transported into the correctness statement of part (3):
the claim is `∀ p q, (p, q) ∈ cfAnswer A L ↔ (p, q) ∈ cfRel A.toNFA`, i.e. the Program
docstring's `(cfProgram A L).val.toFinset` against `commonFuture A.toNFA`.

The transcript's S1 ("use `Δ` backwards") has no separate program pass: it is the orientation
of the edge written by `scanTransPair`, `(q₁,q₂) → (p₁,p₂)` for `(p₁,a,q₁), (p₂,a,q₂) ∈ Δ`, which
is exactly `revProdEdge A (q₁,q₂) (p₁,p₂)`. This agrees with the transcript; no model gap.

## 3. Handles on `Model/` subterms

* `edgeFuel L`, `popFuel L` name the two `let`-bound fuels of `cfProgram`, and `cfProgram_eq`
  unfolds `cfProgram` into its three phases with those names (`rfl`, by `zeta`).
* `cfProgram_val` exposes the returned roster as the result of `drain` started from the two
  phase results `builtAdj L` and `seededState L`.
* The alias primitives `enqueue`, `dequeue`, `adjFind`, `adjInsert` of `Model/Operations.lean`
  exist only as a `#programSeal` frontier; each is definitionally the arlib operation at
  `CFOp`/`Cell`. The `*_eq_arlib` lemmas rewrite them to the arlib operations, so arlib's
  `val_*` / `cost_*` simp lemmas fire. They are not a currency of their own: they charge
  `CFOp.std …` through the class instances collapsed in §1.
* `FinNFA.toNFA` membership lemmas (`mem_toNFA_step`, `toNFA_start`, `toNFA_accept`) name the
  Prelude definition's components.
-/

namespace Formalization4CariEsa26Nfa.Interface

open Arlib.Computation
open Formalization4CariEsa26Nfa.Model.Operations
open Formalization4CariEsa26Nfa.Program

noncomputable section

/-! ## 1. Collapsing the class indirection -/

/-- The roster operations of the currency `CFOp` are `CFOp.std (StdOp.roster o)`. -/
@[simp] theorem cfOp_rosterCharge (o : RosterOp) :
    (RosterOps.charge o : CFOp) = CFOp.std (StdOp.roster o) := rfl

/-- The queue operations of the currency `CFOp` are `CFOp.std (StdOp.queue o)`. -/
@[simp] theorem cfOp_queueCharge (o : QueueOp) :
    (QueueOps.charge o : CFOp) = CFOp.std (StdOp.queue o) := rfl

/-- The dictionary operations of the currency `CFOp` are `CFOp.std (StdOp.dict o)`. -/
@[simp] theorem cfOp_dictCharge (o : DictOp) :
    (DictOps.charge o : CFOp) = CFOp.std (StdOp.dict o) := rfl

/-- A roster element occupies a `Cell.roster` (arlib's standard storage instance). -/
@[simp] theorem cell_rosterCells (ι : Type) : (RosterCells.cell ι : Cell) = Cell.roster := rfl

/-- A queue element occupies a `Cell.queue` (arlib's standard storage instance). -/
@[simp] theorem cell_queueCells (ι : Type) : (QueueCells.cell ι : Cell) = Cell.queue := rfl

/-- A dictionary entry occupies a `Cell.dict` (arlib's standard storage instance). -/
@[simp] theorem cell_dictCells (ι β : Type) : (DictCells.cell ι β : Cell) = Cell.dict := rfl

/-! ## 2. Views of a run -/

section Views

variable {α σ : Type}

/-- The `Visited` set of a search state (transcript S3-S5). Specification-only. -/
def visitedOf [DecidableEq σ] (st : SearchState σ) : Finset (σ × σ) := st.1.toFinset

/-- The `Work` list of a search state, front first (transcript S3-S4). Specification-only. -/
def workOf (st : SearchState σ) : List (σ × σ) := st.2.toList

@[simp] theorem visitedOf_def [DecidableEq σ] (st : SearchState σ) : visitedOf st = st.1.toFinset := rfl

@[simp] theorem workOf_def (st : SearchState σ) : workOf st = st.2.toList := rfl

/-- The out-neighbours of the product state `x` stored in an adjacency (transcript S2),
in insertion order, `[]` if `x` has no entry. Specification-only. -/
def adjTargets [DecidableEq σ] (adj : Adjacency σ) (x : σ × σ) : List (σ × σ) :=
  ((adj.lookup x).map Queue.toList).getD []

@[simp] theorem adjTargets_def [DecidableEq σ] (adj : Adjacency σ) (x : σ × σ) :
    adjTargets adj x = ((adj.lookup x).map Queue.toList).getD [] := rfl

/-- An edge `x → y` of the reversed product `(𝒜^R) × (𝒜^R)` with letters dropped
(app-disambiguationConditions.tex:3-19): some letter `a` has `(y.1, a, x.1) ∈ Δ` and
`(y.2, a, x.2) ∈ Δ`. This is what the adjacency built in S2 is meant to hold. -/
def revProdEdge (A : FinNFA α σ) (x y : σ × σ) : Prop :=
  ∃ a, (y.1, a, x.1) ∈ A.trans ∧ (y.2, a, x.2) ∈ A.trans

/-- `revProdEdge` read through the Mathlib NFA `A.toNFA`: `x` is reached from `y` by one
common letter in both coordinates. -/
theorem revProdEdge_iff_step (A : FinNFA α σ) (x y : σ × σ) :
    revProdEdge A x y ↔ ∃ a, x.1 ∈ A.toNFA.step y.1 a ∧ x.2 ∈ A.toNFA.step y.2 a := Iff.rfl

/-- The relation `CF_𝒜` as a set of pairs (disambiguationConditions-new.tex:31). -/
def cfRel (M : NFA α σ) : Set (σ × σ) := {x | commonFuture M x.1 x.2}

@[simp] theorem mem_cfRel (M : NFA α σ) (x : σ × σ) :
    x ∈ cfRel M ↔ commonFuture M x.1 x.2 := Iff.rfl

/-- **The answer object of part (3)**: the set view of the `Visited` roster returned by the run
`cfProgram A L` (transcript S5). The correctness claim compares it with `cfRel A.toNFA`. -/
def cfAnswer [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ) (L : Listing A) :
    Finset (σ × σ) :=
  (cfProgram A L).val.toFinset

/-- `cfAnswer` is the set view of the returned roster. Not `@[simp]`: a statement written with
`(cfProgram A L).val.toFinset` is folded into `cfAnswer` by `rw [← cfAnswer_def]`. -/
theorem cfAnswer_def [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ) (L : Listing A) :
    cfAnswer A L = (cfProgram A L).val.toFinset := rfl

end Views

/-! ## 3. Handles on `Model/` subterms -/

section Handles

variable {α σ : Type}

/-- The fuel `cfProgram` gives `scanOutEdges`: `|Δ|·|Δ| + 1`. -/
def edgeFuel {A : FinNFA α σ} (L : Listing A) : ℕ := L.trans.length * L.trans.length + 1

/-- The fuel `cfProgram` gives `drain`: `|F|·|F| + |Δ|·|Δ| + 1`. -/
def popFuel {A : FinNFA α σ} (L : Listing A) : ℕ :=
  L.final.length * L.final.length + L.trans.length * L.trans.length + 1

/-- The adjacency built in phase S2 (the value of `buildAdjacency L.trans`). -/
def builtAdj [DecidableEq α] [DecidableEq σ] {A : FinNFA α σ} (L : Listing A) : Adjacency σ :=
  (buildAdjacency L.trans).val

/-- The search state after seeding, phase S3 (the value of `seed L.final`). -/
def seededState [DecidableEq σ] {A : FinNFA α σ} (L : Listing A) : SearchState σ :=
  (seed L.final).val

/-- `cfProgram` as its three phases, with the fuels named. -/
theorem cfProgram_eq [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ) (L : Listing A) :
    cfProgram A L =
      (buildAdjacency L.trans >>= fun adj =>
        seed L.final >>= fun st => drain adj (edgeFuel L) (popFuel L) st) := rfl

/-- The roster returned by `cfProgram` is the one `drain` returns from the two phase results. -/
theorem cfProgram_val [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ) (L : Listing A) :
    (cfProgram A L).val = (drain (builtAdj L) (edgeFuel L) (popFuel L) (seededState L)).val :=
  rfl

/-- The alias `enqueue` is arlib's `Queue.enqueue` at `CFOp`/`Cell`. -/
@[simp] theorem enqueue_eq_arlib {ι : Type} (a : ι) (q : Queue ι) :
    enqueue a q = (Queue.enqueue a q : Charged CFOp Cell (Queue ι)) := rfl

/-- The alias `dequeue` is arlib's `Queue.dequeue` at `CFOp`/`Cell`. -/
@[simp] theorem dequeue_eq_arlib {ι : Type} (q : Queue ι) :
    dequeue q = (Queue.dequeue q : Charged CFOp Cell (Option ι × Queue ι)) := rfl

/-- The alias `adjFind` is arlib's `Dict.find` at `CFOp`/`Cell`. -/
@[simp] theorem adjFind_eq_arlib {ι β : Type} [DecidableEq ι] (k : ι) (d : Dict ι β) :
    adjFind k d = (Dict.find k d : Charged CFOp Cell (Option β)) := rfl

/-- The alias `adjInsert` is arlib's `Dict.insert` at `CFOp`/`Cell`. -/
@[simp] theorem adjInsert_eq_arlib {ι β : Type} [DecidableEq ι] (k : ι) (v : β)
    (d : Dict ι β) :
    adjInsert k v d = (Dict.insert k v d : Charged CFOp Cell (Dict ι β)) := rfl

/-- The transitions of `A.toNFA` are the triples of `A.trans`. -/
@[simp] theorem mem_toNFA_step (A : FinNFA α σ) (p q : σ) (a : α) :
    q ∈ A.toNFA.step p a ↔ (p, a, q) ∈ A.trans := Iff.rfl

/-- The initial states of `A.toNFA` are `A.init`. -/
@[simp] theorem toNFA_start (A : FinNFA α σ) : A.toNFA.start = ↑A.init := rfl

/-- The final states of `A.toNFA` are `A.final`. -/
@[simp] theorem toNFA_accept (A : FinNFA α σ) : A.toNFA.accept = ↑A.final := rfl

end Handles

end

end Formalization4CariEsa26Nfa.Interface
