import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-!
# Shared vocabulary and the counted quantity

This module holds the mathematical vocabulary of the paper's recursive
`RGMIS` procedure (main.tex:48-65) and the direct-invocation multiplicity that
main.tex:80-85 bounds in expectation.

## Correspondence ledger

* `main.tex:51-54` ("function RGMIS(v, π)" and its earlier-neighbor list):
  paper vertex `v`, permutation `π : V ≃ Fin (Fintype.card V)`, and paper
  rank `π(v)` are carried by `permRank` together with the
  `G : SimpleGraph V` and `π` binders of `orderedEarlierNeighbors`.
  `orderedEarlierNeighbors G π v` is the finite list of neighbors `w` of `v`
  with `permRank π w < permRank π v`, listed increasingly by `permRank`.
  The enumeration of `V` is obtained through `π.symm` on `Fin (card V)`.
* `main.tex:51-65` and `main.tex:82` (unfolded call forest across all top
  level calls `RGMIS(u, π)`, `u ∈ V`, with no memoization): `CallTree V`
  represents one invocation occurrence and its list of directly invoked child
  occurrences. Repeated calls to the same vertex are distinct `CallTree` nodes.
* `main.tex:80-85, 96-97, 134` (direct-call multiplicity counted with
  multiplicity, excluding top-level root launches): `CallTree.directCalls`
  counts parent-to-child occurrence edges from caller `b` to callee `a` inside
  one tree, and `forestDirectCalls` sums that count over a list of root trees.

## Representation notes

* `permRank π v = (π v).val + 1` is the paper's rank in `{1, ..., n}`; it is
  used consistently for both neighbor filtering and sorting.
* The neighbor list is built from the bijective enumeration
  `(List.finRange n).map π.symm` and then filtered and sorted. Exactness,
  duplicate-freeness, and strict rank-sortedness of this list are internal
  proof obligations for Analysis, not hypotheses.
* No bit-space, RAM, charged-operation currency, or time model is introduced:
  the paper's selected claim bounds only the expectation of
  `forestDirectCalls`.
-/

namespace Formalization1DalirrooyfardSosa2

/-! ## Vocabulary -/

/-- The paper's rank `π(v) ∈ {1, ..., n}`, represented by shifting the
zero-based `Fin n` value of `π v` by one. -/
def permRank {V : Type*} [Fintype V]
    (π : V ≃ Fin (Fintype.card V)) (v : V) : ℕ :=
  (π v).val + 1

/-- The ordered earlier-neighbor list of `v` for the recursive procedure
`RGMIS(v, π)` at main.tex:54: all neighbors `w` of `v` with strictly smaller
rank than `v`, listed increasingly by rank. -/
def orderedEarlierNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v : V) : List V :=
  let allVertices : List V :=
    (List.finRange (Fintype.card V)).map (fun i : Fin (Fintype.card V) => π.symm i)
  let earlier : List V :=
    allVertices.filter
      (fun w : V => decide (G.Adj v w) && decide (permRank π w < permRank π v))
  List.insertionSort (fun w₁ w₂ : V => permRank π w₁ < permRank π w₂) earlier

/-- One occurrence in the unfolded recursive call forest of `RGMIS`: its
vertex, its Boolean return value, and the ordered list of direct child
invocations that actually occurred. Top-level roots are separate trees. -/
inductive CallTree (V : Type*) where
  | node (vertex : V) (result : Bool) (children : List (CallTree V))

namespace CallTree

/-- The vertex at the root occurrence of a call tree. -/
def rootVertex {V : Type*} : CallTree V → V
  | .node v _ _ => v

/-- The Boolean returned by the root occurrence of a call tree. -/
def rootResult {V : Type*} : CallTree V → Bool
  | .node _ r _ => r

/-- Multiplicity of direct parent-to-child invocations from `b` to `a` inside
one unfolded call tree. Root launches are not parent-to-child edges. -/
def directCalls {V : Type*} [DecidableEq V] (a b : V) : CallTree V → ℕ
  | .node v _ children =>
      (children.map fun child =>
        (if v = b ∧ child.rootVertex = a then 1 else 0)
          + directCalls a b child).sum

end CallTree

/-! ## The quantity -/

/-- Total direct-call multiplicity from caller `b` to callee `a` across a
forest of unfolded call trees rooted at all top-level invocations. -/
def forestDirectCalls {V : Type*} [DecidableEq V] (a b : V)
    (forest : List (CallTree V)) : ℕ :=
  (forest.map (CallTree.directCalls a b)).sum

end Formalization1DalirrooyfardSosa2
