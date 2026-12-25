import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Function.Basic
import Formalization13ReinstadtlerEsa25.Model.Prelude
import Formalization13ReinstadtlerEsa25.Meta.CostSeal

/-!
# Program: SwapSet, the greedy swapping streaming algorithm

A transcription of Algorithm `alg:simple:stackless`, "Swapping streaming algorithm"
(target.tex:467-494), together with its prose description (target.tex:495-513).
The claim is about correctness only, so there is no cost currency and nothing
is wrapped in `Arlib.Computation.Charged` (see "Resources" below).

## State

`State V := V → Option (Finset V)` is the array `B`. `B v = none` is `B_v = ⊥`,
and `B v = some g` says that `v` is currently matched by hyperedge `g`. A
hyperedge is its own vertex set, so a pointer stores that set.

## Correspondence ledger (paper line → Lean)

* L1 `PROCEDURE SwapSet(H = (V,E,W), α)` → `swapSet enum α w σ`. `H` is carried
  by `V` (a `Fintype`), the stream `σ` (which lists `E`) and `w`. The arrival
  order is the list `σ`.
* L2 `∀ v ∈ V : B_v = ⊥` → `initState`.
* L3 `W(⊥) := 0` → `conflicts` drops `⊥` (`Option.toFinset none = ∅`), so `⊥`
  contributes nothing to `phi`.
* L4 `for e ∈ E in arbitrary order` → `List.foldl (swapStep enum α w) initState σ`
  in `finalState`. The theorem quantifies over every `σ` that lists `E` exactly
  once.
* L5 `C ← ⋃_{v∈e} B_v` → `conflicts B e`, the *set* of distinct hyperedges
  referenced by vertices of `e`.
* L6 `Φ_e ← W(C)` → `phi w B e = setWeight w (conflicts B e)`. Each distinct
  hyperedge is counted once.
* L7 `if W(e) ≥ (1+α)·Φ_e` → the non-strict test `(1 + α) * phi w B e ≤ w e` in
  `swapStep`. Otherwise the state is unchanged.
* L8 `for v ∈ e` → `List.foldl` over `enum e` in `insertEdge`, threading the
  state.
* L9 `if B_v ≠ ⊥` → `match B v with` on the *threaded* state. Earlier iterations
  of the same inner loop may already have reset `B_v`.
* L10-L11 `for w ∈ B_v : B_w ← ⊥` → `unmatchAll enum B g`, a `List.foldl` over
  `enum g` that sets each entry to `none`.
* L14 `B_v ← e` → `Function.update B' v (some e)`. This runs after the possible
  unmatch of L9-L13.
* L18 `M ← ⋃_{v∈V} B_v` → `output B = Finset.univ.biUnion (fun v => (B v).toFinset)`.
  Duplicates collapse and `⊥` is dropped.
* L19 `return M` → the value of `swapSet`.

Every listed step is transcribed and none is omitted.

## Representation choices

* **Inner iteration order (paper: unspecified).** The loops `for v ∈ e` and
  `for w ∈ B_v` run over the paper's unordered sets. The program takes the
  enumeration as an explicit implementation parameter
  `enum : Finset V → List V`. The intended instances list each set exactly once,
  and `Model/Theorem.lean` instantiates `enum := Finset.toList`. Making it a
  parameter keeps this file executable (`Finset.toList` is noncomputable). It also
  lets the proof side state the order-independence (closed-form step) lemma for
  every duplicate-free enumeration.
* **Weights.** The program is generic in a weight type `R` with
  `[Semiring R] [LinearOrder R]`. The test in L7 must be decidable for the program
  to run, and on `ℝ` that decidability is classical. The theorem instantiates
  `R := ℝ`. Nothing else in the algorithm depends on `R`.
* **Stream.** The stream is a `List (Finset V)`. The program reads it once, left
  to right, in a single `foldl` (target.tex:186-187).

## Subroutines

The algorithm calls no named subroutine from elsewhere in the paper and no
borrowed result. Its helpers are its own lines:

| helper | paper | inputs → output | validity / role |
|---|---|---|---|
| `conflicts` | L5 | `B, e` → set `C` of distinct hyperedges | any state |
| `phi` | L6 | `w, B, e` → `W(C)` | any state |
| `unmatchAll` | L10-L11 | `enum, B, g` → `B` with every `w ∈ enum g` set to `⊥` | any state |
| `insertEdge` | L8-L14 | `enum, B, e` → state after the inner loop | any state; closed form only from consistent states |
| `swapStep` | L5-L16 | one outer iteration | any state |
| `finalState` | L2-L17 | the state after the pass | — |
| `output` | L18 | `B` → returned set `M` | any state |

Each helper is a concrete definition (not a parameter) and is executable.
No helper has a correctness certificate. The proof-side obligations are
addressed in Analysis/MatchingValidity.lean and Analysis/WeightBound.lean.

* **Consistency invariant.** On every reachable state, `B v = some g` implies
  `v ∈ g`, `g` has arrived, and `B u = some g` for all `u ∈ g`.
* **Closed-form step.** From a consistent state, for any duplicate-free
  enumeration, an accepted `e` gives
  `u ↦ if u ∈ e then some e else if ∃ g ∈ conflicts B e, u ∈ g then none else B u`.
  This is false from arbitrary states, so it must carry the consistency
  hypothesis.
* **Bridge.** Any instrumented or traced run used by the analysis must be shown
  to agree with `finalState` / `swapSet`.

No cost obligation exists: the selected lemma makes no resource claim. The
paper's O(n) memory and O(d|E|) work (target.tex:510-513) are statements of
Section 5, not of this lemma, and are not modelled.

## Resources

None. There is no cost currency, no `Charged` wrapper and no `Operations.lean`.

## Index conventions

`finalState enum α w σ` is the post-state after processing all of `σ`. The
post-state after a prefix is `(σ.take k).foldl (swapStep enum α w) initState`.
The empty stream returns `initState`, and `output initState = ∅`.
-/

set_option autoImplicit false

namespace Formalization13ReinstadtlerEsa25.Program

open Formalization13ReinstadtlerEsa25

universe u v

variable {V : Type u} {R : Type v}

/-- The algorithm's state: the array `B`, with `B v = none` meaning `B_v = ⊥`
and `B v = some g` meaning `v` is matched by hyperedge `g` (target.tex:474, 504). -/
abbrev State (V : Type u) : Type u :=
  V → Option (Finset V)

/-- L2: `∀ v ∈ V : B_v = ⊥`. -/
def initState : State V :=
  fun _ => none

section Step

variable [DecidableEq V]

/-- L5: `C ← ⋃_{v ∈ e} B_v`, the set of distinct hyperedges currently referenced
by a vertex of `e`. `⊥` contributes nothing (L3, `W(⊥) := 0`). -/
def conflicts (B : State V) (e : Finset V) : Finset (Finset V) :=
  e.biUnion fun v => (B v).toFinset

/-- L6: `Φ_e ← W(C)`, the total weight of the distinct conflicting hyperedges. -/
def phi [AddCommMonoid R] (w : Finset V → R) (B : State V) (e : Finset V) : R :=
  setWeight w (conflicts B e)

/-- L10-L11: `for w ∈ g : B_w ← ⊥`. This unmatches every vertex of `g`,
enumerated by `enum g`. -/
def unmatchAll (enum : Finset V → List V) (B : State V) (g : Finset V) : State V :=
  (enum g).foldl (fun B' u => Function.update B' u none) B

/-- L8-L14, the inner loop of an accepted hyperedge `e`. For each `v` in
`enum e`, in order, it reads the *current* `B_v` (L9). If `B_v = g ≠ ⊥`, it
first unmatches all of `g` (L10-L11). It then sets `B_v ← e` (L14). -/
def insertEdge (enum : Finset V → List V) (B : State V) (e : Finset V) : State V :=
  (enum e).foldl
    (fun B' v =>
      let B'' : State V :=
        match B' v with
        | none => B'
        | some g => unmatchAll enum B' g
      Function.update B'' v (some e))
    B

/-- One iteration of the outer loop (L5-L16) for the arriving hyperedge `e`.
It accepts iff `W(e) ≥ (1 + α)·Φ_e` (non-strict, L7), and otherwise leaves `B`
unchanged. -/
def swapStep [Semiring R] [LinearOrder R] (enum : Finset V → List V) (α : R)
    (w : Finset V → R) (B : State V) (e : Finset V) : State V :=
  if (1 + α) * phi w B e ≤ w e then insertEdge enum B e else B

/-- L2-L17: the state after the single pass over the stream `σ`. -/
def finalState [Semiring R] [LinearOrder R] (enum : Finset V → List V) (α : R)
    (w : Finset V → R) (σ : List (Finset V)) : State V :=
  σ.foldl (swapStep enum α w) initState

end Step

section Output

variable [Fintype V] [DecidableEq V]

/-- L18: `M ← ⋃_{v ∈ V} B_v`, the distinct non-`⊥` entries of `B`. -/
def output (B : State V) : Finset (Finset V) :=
  Finset.univ.biUnion fun v => (B v).toFinset

/-- **SwapSet** (Algorithm `alg:simple:stackless`, target.tex:467-494). It runs
one pass over the stream `σ` with swap parameter `α`, weights `w` and inner-loop
enumeration `enum`, and returns the set `M` (L18-L19). -/
def swapSet [Semiring R] [LinearOrder R] (enum : Finset V → List V) (α : R)
    (w : Finset V → R) (σ : List (Finset V)) : Finset (Finset V) :=
  output (finalState enum α w σ)

end Output

end Formalization13ReinstadtlerEsa25.Program

#programSeal Formalization13ReinstadtlerEsa25.Program
#executableModule Formalization13ReinstadtlerEsa25.Model.Program
