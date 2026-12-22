import Formalization4CariEsa26Nfa.Model.Program

/-!
# The program computing the common-future oracle `𝒪_CF(S)`

Paper: sections/framework.tex:50-52 (a disambiguation scheme `𝒟` is *efficient* if an
algorithm receives `𝒜` and `S ⊆ Q` and outputs `[𝒟(𝒜)](S)` in time polynomial in `|𝒜|` and
`|S|`), sections/disambiguationConditions-new.tex:9-17, 23 (`𝒪_R(S) = κ(R ∩ S × S)`, the
connected components; a relation computable in polynomial time gives an efficient scheme)
and :42, 46 ("`𝒪_CF` … can be computed efficiently", "`𝒟_CF` … is an efficient
UFA-disambiguation scheme"). The paper gives no listing for the component step; the
procedure below is the standard one.

```
O1  CF := cfProgram A L                                   -- O(|𝒜|²), part (3)
O2  Assigned := ∅; Blocks := []
    for q in S:
      if q ∉ Assigned:
        Assigned.insert q; Block := {q}; Work := [q]
        while Work ≠ ∅:                                     -- search inside S
          x := Work.pop
          for y in S:
            if y ∉ Assigned and (x, y) ∈ CF:
              Assigned.insert y; Block.insert y; Work.push y
        Blocks.push Block
O3  return Blocks
```

Each element of `S` is assigned (and pushed) once, every pop scans `S` once, so O2 costs
`O(|S|²)` and the whole run `O(|𝒜|² + |S|²) ⊆ O(|𝒜|²)`. The answer is the list of blocks;
its set view is compared with `cfOracle A.toNFA ↑S`. Input `S` is read through a
`StateListing S` (each element exactly once), for the same reason `Listing` exists.
The inner loop recurses on a fuel `|S| + 1` chosen by the program; its sufficiency is a
proof obligation.
-/

namespace Formalization4CariEsa26Nfa.Program

open Arlib.Computation
open Formalization4CariEsa26Nfa.Model.Operations

/-- An **explicit listing** of a finite set of states `S`: a list equal to `S` as a multiset,
so each element of `S` appears exactly once, in an arbitrary order. -/
structure StateListing {σ : Type} (S : Finset σ) where
  /-- The elements of `S`, each exactly once. -/
  elems : List σ
  /-- `elems` lists exactly `S`, without repetition. -/
  elems_eq : (elems : Multiset σ) = S.val

/-- The state of the component search: `Assigned`, the current `Block`, and `Work`. -/
abbrev CompState (σ : Type) : Type := Roster σ × Roster σ × Queue σ

/-- **O2, one candidate** `y` for the popped `x`: if `y` is unassigned and `(x, y) ∈ CF`,
assign `y`, add it to the block and push it. At most five unit operations. -/
def compVisit {σ : Type} [DecidableEq σ] (cf : Roster (σ × σ)) (x : σ) (st : CompState σ)
    (y : σ) : CFComp (CompState σ) := do
  let seen ← Roster.mem y st.1
  if seen then
    pure st
  else
    let rel ← Roster.mem (x, y) cf
    if rel then
      let assigned ← Roster.insert y st.1
      let block ← Roster.insert y st.2.1
      let work ← enqueue y st.2.2
      pure (assigned, block, work)
    else
      pure st

/-- **O2, the search loop of one component**: pop `x`, scan all of `S` for unassigned
`CF`-neighbours of `x`, stop on an empty `dequeue`. The `ℕ` argument is fuel. -/
def compExplore {σ : Type} [DecidableEq σ] (cf : Roster (σ × σ)) (ys : List σ) :
    ℕ → CompState σ → CFComp (CompState σ)
  | 0, st => pure st
  | n + 1, st => do
    let (o, work) ← dequeue st.2.2
    match o with
    | none => pure st
    | some x => do
      let st' ← Charged.foldl (compVisit cf x) ys (st.1, st.2.1, work)
      compExplore cf ys n st'

/-- **O2, one root** `q`: if `q` is unassigned, grow its component and push it onto
`Blocks`. The search fuel is `|S| + 1`. -/
def compStart {σ : Type} [DecidableEq σ] (cf : Roster (σ × σ)) (ys : List σ)
    (acc : Roster σ × Queue (Roster σ)) (q : σ) : CFComp (Roster σ × Queue (Roster σ)) := do
  let seen ← Roster.mem q acc.1
  if seen then
    pure acc
  else
    let assigned ← Roster.insert q acc.1
    let block ← Roster.insert q Roster.empty
    let work ← enqueue q Queue.empty
    let st ← compExplore cf ys (ys.length + 1) (assigned, block, work)
    let blocks ← enqueue st.2.1 acc.2
    pure (st.1, blocks)

/-- **O2**: the connected components of the graph on the listed states `ys` whose edges are
the pairs of the roster `cf`. -/
def cfComponents {σ : Type} [DecidableEq σ] (cf : Roster (σ × σ)) (ys : List σ) :
    CFComp (Queue (Roster σ)) := do
  let acc ← Charged.foldl (compStart cf ys) ys (Roster.empty, Queue.empty)
  pure acc.2

/-- **The common-future oracle `𝒪_CF(S)`** on a finite explicit NFA (framework.tex:50-52,
disambiguationConditions-new.tex:14, 35): compute `CF_𝒜` with `cfProgram` (O1), then the
connected components of `CF_𝒜 ∩ S × S` (O2), and return them (O3). -/
def cfOracleProgram {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ)
    (L : Listing A) (S : Finset σ) (LS : StateListing S) : CFComp (Queue (Roster σ)) := do
  let cf ← cfProgram A L
  cfComponents cf LS.elems

end Formalization4CariEsa26Nfa.Program

#programSeal Formalization4CariEsa26Nfa.Program
#executableModule Formalization4CariEsa26Nfa.Model.Subroutines

#surplusIn Formalization4CariEsa26Nfa.Model.Subroutines from Formalization4CariEsa26Nfa.Program.cfOracleProgram
