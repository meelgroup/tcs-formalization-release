import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Prelude: vocabulary of the ALT algorithm without freezing

Shared mathematical vocabulary for Theorem `experiment:alt` (target.tex:242–244)
and Algorithm 1 (`alg:1-eps`, target.tex:126–143).

## Encoding chosen, and why

A bipartite graph `G = (A, B, E)` with its bipartition given (target.tex:128) is
encoded as two vertex types `A`, `B` with decidable equality and a finite edge set
`E : Finset (A × B)`; an edge `ab` of the paper is the pair `(a, b)`. Matchings,
the demand graph `H_r` and the maximal matchings `N_r` are all `Finset (A × B)`.

Mathlib's matching notion is `SimpleGraph.Subgraph.IsMatching`
(`Mathlib/Combinatorics/SimpleGraph/Matching.lean`), stated for subgraphs of a
`SimpleGraph` over one vertex type. It is `Set`-based and so not executable, and
it has no maximal-matching or matching-number companion. The algorithm has to be
an executable program (`Model/Program.lean`) whose state updates are edge-set
filters and unions, so the edge-set encoding is used here instead. Nothing
narrows the input domain: `E` is an arbitrary finite edge set, with no perfect
matching, connectivity, minimum degree or nonemptiness assumption, and no
`Fintype A` / `Fintype B` is required (every set the run touches lies inside the
endpoints of `E`).

In this encoding the paper's argument is available: augmenting paths of
`M_r ⊕ OPT` are walks alternating between the partial injections
`a ↦ OPT(a)` and `b ↦ M_r⁻¹(b)`, which are read off the `Finset`s directly;
counters and minimum neighbourhood costs are natural numbers, so the
potential-counting arguments of the proof are finite sums over `Finset`s.

## Correspondence ledger (vocabulary)

* "matching" (target.tex:74) → `IsMatching`.
* "maximal matching" (target.tex:74, 137) → `IsMaximalMatching`; maximality is
  stated against the edge set `H` the subroutine is given, and `N ⊆ H` is part of it.
* `A(M)`, `B(M)` (target.tex:135–139) → `coveredA`, `coveredB`.
* `Γ(a)` (target.tex:135) → `nbr`.
* `cmin(a) = min { c(b) : b ∈ Γ(a) }` (target.tex:135, 159) → `cmin`.
  *Representation choice (modeling note):* the paper leaves the minimum over an
  empty neighbourhood undefined; `cmin` returns `0` there. An isolated vertex has no
  edge in any `H_r`, so the run is unaffected; analysis statements about `cmin`
  (notably Property P3) must assume a nonempty neighbourhood.
  The listing computes `cmin` only for unmatched `a`; the analysis (target.tex:159,
  P2, Lemma `lem:aug-path-length`) uses it for every `a`, so it is defined for all.
* the algorithm state `(M, c)` with `c : B → ℕ` (target.tex:132, 139) → `ALTState`.
* the loop bound `49/ε²` of line 2 (target.tex:134) → `roundBudget`.
  *Statement decision (model reading, not an author decision):* the paper's upper
  loop index `49/ε²` is usually not an integer; the rounds `r = 1, 2, …, 49/ε²` are
  read as the positive integers `r ≤ 49/ε²`, i.e. exactly `⌊49/ε²⌋₊` rounds, with the
  literal constant `49`. Because `ε : ℝ`, this count is not computable, which is why
  it lives here (the parameter block) rather than in the executable `Model/Program.lean`;
  the program takes the number of rounds as its loop bound and the theorem supplies
  `roundBudget ε`.
-/

namespace Formalization20KonradEsa26Matchi

set_option autoImplicit false

/-! ## Vocabulary -/

section Vocabulary

variable {A B : Type*}

/-- `M` is a matching of the bipartite graph with edge set `E` (target.tex:74):
`M ⊆ E`, and no two distinct edges of `M` share an `A`-endpoint or a `B`-endpoint. -/
def IsMatching (E M : Finset (A × B)) : Prop :=
  M ⊆ E ∧ (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧ (∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f)

/-- `N` is a maximal matching of the edge set `H` (target.tex:74, line 5 at
target.tex:137): `N` is a matching of `H` (in particular `N ⊆ H`) and every edge of
`H` shares an endpoint with some edge of `N`, so no edge of `H` can be added. -/
def IsMaximalMatching (H N : Finset (A × B)) : Prop :=
  IsMatching H N ∧ ∀ e ∈ H, ∃ f ∈ N, f.1 = e.1 ∨ f.2 = e.2

/-- `A(M)`: the `A`-vertices covered by the edge set `M`. -/
def coveredA [DecidableEq A] (M : Finset (A × B)) : Finset A :=
  M.image Prod.fst

/-- `B(M)`: the `B`-vertices covered by the edge set `M`. -/
def coveredB [DecidableEq B] (M : Finset (A × B)) : Finset B :=
  M.image Prod.snd

/-- `Γ(a)`: the `B`-neighbours of `a` in the graph with edge set `E`. -/
def nbr [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) (a : A) : Finset B :=
  (E.filter (fun e => e.1 = a)).image Prod.snd

/-- The minimum neighbourhood cost `cmin(a) = min { c(b) : b ∈ Γ(a) }`
(target.tex:135, 159), for the counters `c`.

Defined for every `a ∈ A` (the analysis uses it for matched vertices too).
**Default:** `0` when `Γ(a) = ∅`, where the paper's minimum is undefined; such a
vertex has no demand edge, so the default never affects the run. -/
def cmin [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) (c : B → ℕ) (a : A) : ℕ :=
  if h : (nbr E a).Nonempty then (nbr E a).inf' h c else 0

/-- The state of Algorithm 1 between rounds: the current matching `M` and the
counters `c : B → ℕ` (target.tex:132). Only these two components; no invariant
fields. -/
structure ALTState (A B : Type*) where
  /-- the current matching `M` -/
  M : Finset (A × B)
  /-- the counter (price) `c(b)` of each `b ∈ B` -/
  c : B → ℕ

end Vocabulary

/-- The number of rounds of Algorithm 1, line 2 (target.tex:134):
"for each round `r = 1, 2, …, 49/ε²`".

Model reading of a possibly non-integer upper index: the rounds are the positive
integers `r ≤ 49/ε²`, so there are exactly `⌊49/ε²⌋₊` of them. The constant `49` is
the paper's, literally. This is the fewest-rounds reading; it is not an author
decision between floor and ceiling. The paper's input constraint `ε > 0`
(target.tex:128) is a hypothesis of the theorem; the function itself is total. -/
noncomputable def roundBudget (ε : ℝ) : ℕ :=
  ⌊(49 : ℝ) / ε ^ 2⌋₊

/-! ## The quantity

The theorem is about the size `|M_out|` of the returned edge set compared with the
size of every matching of `G`: `M_out` is a matching (`IsMatching E M_out`) and
`(1 - ε) · |M'| ≤ |M_out|` for every matching `M'` of `G` (target.tex:74, 243).
Comparing with every matching is equivalent to comparing with a maximum matching
`OPT`, i.e. with the matching number `ν(G)`, without needing a matching-number
definition.

Both parts are written with `IsMatching` (above) and `Finset.card`, so no further
declaration is introduced. Mathlib has no matching number (checked: no
`matchingNumber` / maximum-matching definition in the pinned
`Mathlib/Combinatorics/SimpleGraph/Matching.lean`), so there is no library
quantity to cross-check against. An optional bridge from `IsMatching E M` to
`SimpleGraph.Subgraph.IsMatching` on the graph on `A ⊕ B` was not stated, because
the headline does not need it.
-/

end Formalization20KonradEsa26Matchi
