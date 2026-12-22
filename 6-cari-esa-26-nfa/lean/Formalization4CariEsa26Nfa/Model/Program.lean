import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Operations
import Formalization4CariEsa26Nfa.Meta.CostSeal
import Formalization4CariEsa26Nfa.Meta.ModelClosure

/-!
# The program of `theo:UFA-disambiguation`, part (3): computing `CF_𝒜`

Paper: sections/disambiguationConditions-new.tex:45 (part (3): "the relation `CF_𝒜` can be
computed in time `O(|𝒜|²)`"), proof at sections/app-disambiguationConditions.tex:186-187,
with the product construction and its `O(|Δ|²)` cost at :3-17 and the reverse automaton
at :19. The paper gives **no listing**; the procedure below is the prose of :186-187
together with :11-13, made explicit as five phases (the restatement's `algorithmTranscript`).

> Consider the automaton `(𝒜^R) × (𝒜^R)` which has `F × F` as its initial set of states.
> For any state `(p, q)` that is reachable from some state in `F × F` it must hold that
> `p` and `q` share a common future. This gives us an `O(|𝒜|²)` construction to compute
> `CF_𝒜`.

Only part (3) is algorithmic. The automaton `𝒜_{𝒪_CF}` itself is **not** computed: it stays
the pure definition `framework M (cfOracle M)` of `Model/Prelude.lean`, and parts (1)-(2)
are correctness statements about that definition. Computing `𝒪_CF(S)` (the components of
`CF_𝒜 ∩ S × S`, needed for the "efficient UFA-disambiguation scheme" sentence) is **not**
programmed here, by author resolution `efficient-scheme-coverage → record-partial`.

## The procedure

```
S1  use Δ backwards (𝒜^R has initial states F)
S2  adj := ∅
    for t₁ = (p₁,a₁,q₁) in Δ:  for t₂ = (p₂,a₂,q₂) in Δ:          -- |Δ|² pairs, once
        if a₁ = a₂ then adj[(q₁,q₂)].push (p₁,p₂)                  -- reversed product edge
S3  Visited := ∅; Work := ∅
    for f in F: for g in F: Visited.insert (f,g); Work.push (f,g)  -- F × F
S4  while Work ≠ ∅:
        x := Work.pop
        for y in adj[x]:
            if y ∉ Visited then Visited.insert y; Work.push y
S5  return Visited
```

S1 is not a separate pass: the reversal is the orientation of the edges written in S2,
`(q₁,q₂) → (p₁,p₂)` for `(p₁,a,q₁), (p₂,a,q₂) ∈ Δ`, i.e. the edges of `(𝒜^R) × (𝒜^R)`
with letters dropped (only reachability is used, app-disambiguationConditions.tex:15).

## Lean declarations (namespace `Formalization4CariEsa26Nfa.Program`)

| phase | paper | declaration |
|-------|-------|-------------|
| input | preliminaries-new.tex:3,14 "explicitly given" `𝒜` | `Listing A` (enumeration of `Δ` and `F` of `A : FinNFA α σ`) |
| S1+S2 | app-disambiguationConditions.tex:11-13, 19 | `addEdge`, `scanTransPair`, `buildAdjacency` |
| S3    | app-disambiguationConditions.tex:186 | `seedPair`, `seed` |
| S4    | app-disambiguationConditions.tex:187 | `visitSucc`, `scanOutEdges`, `drain` |
| S5    | app-disambiguationConditions.tex:187 | the `pure visited` of `drain`; entry point `cfProgram` |

**Entry point.** `cfProgram A L : CFComp (Roster (σ × σ))` — one deterministic charged run.
Its output observation is the set view `(cfProgram A L).val.toFinset` of the returned
`Visited` roster, and its time is `Charged.steps unitRate (cfProgram A L)`; both are
about the same run. No other public entry point is advertised as the paper's program.

## Input representation (statement decision, must be visible in `Model/Theorem.lean`)

`FinNFA` (Prelude) stores `Δ` and `F` as `Finset`s. A `Finset` cannot be enumerated by a
computable function (`Finset.toList` is `noncomputable` in the pinned Mathlib,
`Mathlib/Data/Finset/Dedup.lean`), any computable `Multiset`/`Finset` fold needs the step to
commute, and a charged step that writes into a queue or a dictionary does not. The
`#programSeal`/`#executableModule` checks reject noncomputable programs. So the program
reads the paper's "explicitly given" NFA through a `Listing A`: a list of the transitions
and a list of the final states, **each equal as a multiset to the `Finset` of `A`** (so each
lists every element exactly once, in some order). The initial states are not listed because
the procedure never reads them (`CF_𝒜` does not depend on `I`).

* The part (3) statement should quantify over **every** listing (`∀ A (L : Listing A)`):
  that is the stronger reading (correct and fast whatever order the input is given in).
  Every `A` has a listing (classically, `⟨A.trans.toList, A.final.toList, …⟩`), so the
  quantifier is not vacuous; `Nonempty (Listing A)` is an obligation for the proof side.
* `L.trans.length = A.trans.card` follows from `trans_eq`, so the cost measured in list
  lengths is the cost in `|Δ|`.

## Charging discipline (see `Model/Operations.lean`)

* Input data is read only through `inspectTransPair` (one `CFOp.transPair` per ordered pair
  of transitions, S2) and `inspectFinalPair` (one `CFOp.finalPair` per ordered pair of final
  states, S3); the program uses the returned copies.
* Letters are compared by `letterEq` (one `CFOp.letterEq` per inspected pair).
* An edge insertion is `adjFind` + `enqueue` + `adjInsert` (three unit operations).
* `Visited` is an arlib `Roster (σ × σ)` (`Roster.insert`, `Roster.mem`, unit cost);
  `Work` and each adjacency list are arlib `Queue`s (`enqueue`/`dequeue`, unit cost;
  an empty `dequeue` is how a loop learns that a queue is exhausted, and it is charged).
* `Roster.empty`, `Queue.empty`, `Dict.empty` and `pure` are free.

**Fuel (termination device, no work).** The two S4 loops recurse on a natural-number fuel
the program chooses itself from the listing lengths (never a caller hypothesis):
`edgeFuel = |Δ|·|Δ| + 1` for scanning one adjacency list (it holds at most `|Δ|²` entries),
and `popFuel = |F|·|F| + |Δ|·|Δ| + 1` for the worklist (every pair is pushed at most once,
and a pushed pair is in `F × F` or is the target of one of the at most `|Δ|²` inserted
edges; the `+1` pays for the final empty `dequeue`). Computing these two numbers reads the
lengths of the input lists without a charge; this is `O(|𝒜|)` bookkeeping that bounds the
loops and does not affect the output. **Fuel sufficiency is a proof obligation**: if the
fuel ran out early the output could be a strict subset of `CF_𝒜`, and the correctness
statement would then fail — it is not assumed.

Adjacency lists may contain repeated targets (two transition pairs with different letters
can yield the same product edge). That is harmless: the set of targets is right, and each
inserted edge is scanned at most once, so edge scans are still at most `|Δ|²`.

## Subroutines

All subroutines are implemented here, concretely, from charged primitives; none is a
parameter, oracle or borrowed result. Nothing is assumed in `Prior`.

* `addEdge x y adj` — app-disambiguationConditions.tex:13 ("adding … to `Δ'`").
  In: product states `x y : σ × σ`, adjacency `adj`. Out: `adj` with `y` appended to the
  list of `x`. Correctness obligation: the target set of `x` becomes the old one `∪ {y}`,
  other keys unchanged. Cost obligation: exactly 3 unit operations.
* `scanTransPair adj t₁ t₂` — :11-13. Correctness: adds the edge
  `(q₁,q₂) → (p₁,p₂)` iff `a₁ = a₂`. Cost: `≤ 5` (one `transPair`, one `letterEq`, `≤ 3`).
* `buildAdjacency ts` — S2, :11-13. Correctness obligation (for a listing of `Δ`): for all
  `x y`, `y` is a target of `x` in the result iff
  `∃ a, (y.1, a, x.1) ∈ A.trans ∧ (y.2, a, x.2) ∈ A.trans`; at most `|Δ|²` entries in all.
  Cost obligation: `≤ 5·|Δ|²`, and it runs once.
* `seedPair`, `seed fs` — S3, :186. Correctness obligation: `Visited = Work = F × F` as
  sets, `Work` without repetition. Cost obligation: `3·|F|²`.
* `visitSucc st y` — S4 inner step, :187. Correctness: inserts and pushes `y` iff it was
  not in `Visited`. Cost: `≤ 3`.
* `scanOutEdges fuel ys st` — S4, scan of one adjacency list. Correctness obligation: with
  fuel `>` the length of `ys`, the result is the fold of `visitSucc` over `ys`. Cost: per
  entry one `dequeue` + `≤ 3`, plus one final empty `dequeue`.
* `drain adj edgeFuel fuel st` — S4 worklist loop. Correctness obligation (invariants):
  `Work ⊆ Visited`; `Visited ⊆ CF_𝒜`; every `x ∈ Visited \ Work` has all its targets in
  `Visited`; a pair is pushed only when first inserted, so at most `|σ|²` pops; with
  `popFuel`, the loop stops by an empty `dequeue`, not by fuel exhaustion.
  Cost obligation: `O(|σ|² + |Δ|²)` in total over the run.
* `cfProgram A L` — S1-S5. Correctness obligation: for all `p q`,
  `(p, q) ∈ (cfProgram A L).val.toFinset ↔ commonFuture A.toNFA p q` — soundness
  (`Visited ⊆ CF_𝒜`, the paper's direction) **and completeness** (the converse the paper
  omits, by induction on the common-future word `v`, using that `v = ε` is allowed so
  `F × F` is seeded). Cost obligation: `∃ C, steps unitRate (cfProgram A L) ≤
  C · A.size² + C` uniformly in `A` and `L` (`A.size = |σ| + |Δ|`; the `|σ|²` term
  bounds pops and `Visited` insertions, the `|Δ|²` term bounds S2 and edge scans).

All of these are open proof obligations for `Analysis/`; none is proved or assumed here.

## Correspondence ledger

* app-disambiguationConditions.tex:19 `𝒜^R` → edge orientation in `scanTransPair`
  (`(q₁,q₂) → (p₁,p₂)`); not a separate data structure (representation choice).
* :11-13 "looking at each tuple `((p₁,a₁,q₁),(p₂,a₂,q₂)) ∈ Δ×Δ`" → `buildAdjacency`
  (nested `Charged.foldl` over `L.trans`), `inspectTransPair`.
* :11-13 "iff `a₁ = a₂`" → `letterEq` in `scanTransPair`.
* :13 "adding `((p₁,p₂),a₁,(q₁,q₂))` to `Δ'`" → `addEdge`, with the letter dropped and the
  edge reversed (only reachability in `(𝒜^R)×(𝒜^R)` is used).
* :186 "`F × F` as its initial set of states" → `seed`, `seedPair`, `inspectFinalPair`.
* :187 "reachable from some state in `F × F`" → `drain`, `scanOutEdges`, `visitSucc`
  (worklist search; the search order — FIFO — is a choice, the paper names none).
* :187 "construction to compute `CF_𝒜`" → `cfProgram` returns `Visited`.
* preliminaries-new.tex:14 `|𝒜| = |Q| + |Δ|` → `FinNFA.size` (Prelude); the program's
  loop bounds use `L.trans.length = |Δ|` and `L.final.length = |F| ≤ |Q|`.
* preliminaries-new.tex:3,14 "explicitly given" `𝒜` → `Listing A` (statement decision:
  input order is arbitrary and quantified over; see above).
* Idealized (statement decision, the paper's own convention): unit cost for `Visited`
  membership/insertion on `Q × Q`, adjacency lookup/insertion and letter comparison.
* Model gap: none in the procedure. Proof obligations: all correctness, fuel sufficiency
  and cost facts listed under *Subroutines*.
* Omitted by author resolution: a program for `𝒪_CF(S)`.
-/

namespace Formalization4CariEsa26Nfa.Program

open Arlib.Computation
open Formalization4CariEsa26Nfa.Model.Operations

/-- An **explicit listing** of the data of a finite NFA `A` that the `CF_𝒜` procedure reads
(the paper's "explicitly given" `𝒜`, preliminaries-new.tex:3,14): the transitions `Δ` and the
final states `F` as lists, each equal **as a multiset** to the corresponding `Finset` of `A`,
so each element is listed exactly once, in an arbitrary order. The initial states are not
read by the procedure and are not listed. See the module docstring for why a `Finset` input
must be presented this way to a computable program. -/
structure Listing {α σ : Type} (A : FinNFA α σ) where
  /-- The transitions of `A`, each exactly once. -/
  trans : List (σ × α × σ)
  /-- The final states of `A`, each exactly once. -/
  final : List σ
  /-- `trans` lists exactly `A.trans`, without repetition. -/
  trans_eq : (trans : Multiset (σ × α × σ)) = A.trans.val
  /-- `final` lists exactly `A.final`, without repetition. -/
  final_eq : (final : Multiset σ) = A.final.val

/-- The reversed same-letter product adjacency built in phase S2: for each product state
`x = (q₁, q₂)`, the queue of its out-neighbours `(p₁, p₂)` in `(𝒜^R) × (𝒜^R)`. -/
abbrev Adjacency (σ : Type) : Type := Dict (σ × σ) (Queue (σ × σ))

/-- The search state of phases S3-S4: the `Visited` set and the `Work` list. -/
abbrev SearchState (σ : Type) : Type := Roster (σ × σ) × Queue (σ × σ)

/-- **Insert one product edge** `x → y` into the adjacency (app-disambiguationConditions.tex:13):
look up the list of `x` (empty if absent), append `y`, store it back. Three unit operations. -/
def addEdge {σ : Type} [DecidableEq σ] (x y : σ × σ) (adj : Adjacency σ) :
    CFComp (Adjacency σ) := do
  let old ← adjFind x adj
  let ys ← enqueue y (old.getD Queue.empty)
  adjInsert x ys adj

/-- **Phase S2, one pair** `(t₁, t₂) ∈ Δ × Δ` (app-disambiguationConditions.tex:11-13):
inspect the pair, compare the letters, and if `a₁ = a₂` add the reversed product edge
`(q₁, q₂) → (p₁, p₂)` (the edge `((p₁,p₂), a₁, (q₁,q₂))` of `𝒜 × 𝒜`, read backwards as an
edge of `(𝒜^R) × (𝒜^R)`, :19). -/
def scanTransPair {α σ : Type} [DecidableEq α] [DecidableEq σ] (adj : Adjacency σ)
    (t₁ t₂ : σ × α × σ) : CFComp (Adjacency σ) := do
  let (u₁, u₂) ← inspectTransPair t₁ t₂
  let same ← letterEq u₁.2.1 u₂.2.1
  if same then addEdge (u₁.2.2, u₂.2.2) (u₁.1, u₂.1) adj else pure adj

/-- **Phase S2** (app-disambiguationConditions.tex:11-13): scan every ordered pair of
transitions once, building the reversed same-letter product adjacency. -/
def buildAdjacency {α σ : Type} [DecidableEq α] [DecidableEq σ] (ts : List (σ × α × σ)) :
    CFComp (Adjacency σ) :=
  Charged.foldl (fun adj t₁ => Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts adj)
    ts Dict.empty

/-- **Phase S3, one pair** `(f, g) ∈ F × F` (app-disambiguationConditions.tex:186): inspect
it, insert it into `Visited`, push it onto `Work`. -/
def seedPair {σ : Type} [DecidableEq σ] (st : SearchState σ) (f g : σ) :
    CFComp (SearchState σ) := do
  let x ← inspectFinalPair f g
  let visited ← Roster.insert x st.1
  let work ← enqueue x st.2
  pure (visited, work)

/-- **Phase S3** (app-disambiguationConditions.tex:186): seed `Visited` and `Work` with
`F × F`, the initial states of `(𝒜^R) × (𝒜^R)`. -/
def seed {σ : Type} [DecidableEq σ] (fs : List σ) : CFComp (SearchState σ) :=
  Charged.foldl (fun st f => Charged.foldl (fun st g => seedPair st f g) fs st) fs
    (Roster.empty, Queue.empty)

/-- **Phase S4, one out-edge** `x → y` (app-disambiguationConditions.tex:187): if `y` is not
yet visited, insert it into `Visited` and push it onto `Work`. -/
def visitSucc {σ : Type} [DecidableEq σ] (st : SearchState σ) (y : σ × σ) :
    CFComp (SearchState σ) := do
  let seen ← Roster.mem y st.1
  if seen then
    pure st
  else
    let visited ← Roster.insert y st.1
    let work ← enqueue y st.2
    pure (visited, work)

/-- **Phase S4, scanning one adjacency list**: pop its entries one by one and visit each,
until the list is exhausted (an empty `dequeue`). The first argument is fuel chosen by
`cfProgram` (`edgeFuel`), larger than any adjacency list; it is a termination device. -/
def scanOutEdges {σ : Type} [DecidableEq σ] :
    ℕ → Queue (σ × σ) → SearchState σ → CFComp (SearchState σ)
  | 0, _, st => pure st
  | n + 1, ys, st => do
    let (o, ys') ← dequeue ys
    match o with
    | none => pure st
    | some y => do
      let st' ← visitSucc st y
      scanOutEdges n ys' st'

/-- **Phase S4, the worklist loop** (app-disambiguationConditions.tex:187): pop a product
state `x`, look up its adjacency list, scan its out-edges; stop when `Work` is empty and
return `Visited` (phase S5). `edgeFuel` is passed to `scanOutEdges`; the last explicit
argument is the loop's own fuel (`popFuel`, chosen by `cfProgram`), a termination device. -/
def drain {σ : Type} [DecidableEq σ] (adj : Adjacency σ) (edgeFuel : ℕ) :
    ℕ → SearchState σ → CFComp (Roster (σ × σ))
  | 0, st => pure st.1
  | n + 1, st => do
    let (o, work) ← dequeue st.2
    match o with
    | none => pure st.1
    | some x => do
      let out ← adjFind x adj
      match out with
      | none => drain adj edgeFuel n (st.1, work)
      | some ys => do
        let st' ← scanOutEdges edgeFuel ys (st.1, work)
        drain adj edgeFuel n st'

/-- **The `CF_𝒜` procedure** (part (3) of `theo:UFA-disambiguation`,
app-disambiguationConditions.tex:186-187 with :11-13, 19): build the reversed same-letter
product adjacency by scanning `Δ × Δ` (S1-S2), seed the search with `F × F` (S3), run the
worklist search (S4), and return `Visited` (S5).

Input: a finite NFA `A` given explicitly by a `Listing A` of its transitions and final
states. Output: the roster `Visited ⊆ σ × σ`, whose set view is claimed to be exactly
`{(p, q) | commonFuture A.toNFA p q}`. Time: `Charged.steps unitRate (cfProgram A L)`.
The two fuels are chosen here from the listing lengths (see the module docstring); that
they suffice is a proof obligation. -/
def cfProgram {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ) (L : Listing A) :
    CFComp (Roster (σ × σ)) := do
  let edgeFuel := L.trans.length * L.trans.length + 1
  let popFuel := L.final.length * L.final.length + L.trans.length * L.trans.length + 1
  let adj ← buildAdjacency L.trans
  let st ← seed L.final
  drain adj edgeFuel popFuel st

end Formalization4CariEsa26Nfa.Program

#programSeal Formalization4CariEsa26Nfa.Program
#executableModule Formalization4CariEsa26Nfa.Model.Program

#surplusIn Formalization4CariEsa26Nfa.Model.Program from Formalization4CariEsa26Nfa.Program.cfProgram
