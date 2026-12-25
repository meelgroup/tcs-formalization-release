import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange

/-!
# Vocabulary of Theorem `thm:main-edge-query` (main.tex:80-85)

The objects Algorithm `alg:RGMIS` (main.tex:51-65) operates on:

* the input graph `G = (V, E)` is a Mathlib `SimpleGraph V` on a finite vertex type `V`
  with decidable adjacency (no definition here — the library's is used as is);
* a *ranking* `π : V → {1, …, n}` (main.tex:81), a bijection, encoded order-isomorphically
  as `π : V ≃ Fin (Fintype.card V)` (0-based ranks; the algorithm only compares ranks);
* line 1 of `alg:RGMIS`: the neighbours `w` of `v` with `π(w) < π(v)`, in increasing order of
  `π(w)` — `lowerNbrs G π v`.

Correspondence ledger:

* main.tex:81 "π : V → {1,…,n} … permutation" → `Ranking V`. Representation choice
  (statement decision): ranks `{1,…,n}` become `Fin n = {0,…,n-1}`; only `<` on ranks is used
  by the algorithm, so the shift is order-isomorphic. Proof-side time indices must be shifted
  consistently (paper time `t` ↔ the first `t` ranks `0,…,t-1` revealed).
* main.tex:53 (alg:RGMIS line 1) "w_1,…,w_r … neighbors w of v such that π(w) < π(v), ordered
  increasingly by π(w)" → `lowerNbrs`. It walks the ranks `0,1,…,n-1` in increasing order,
  keeps those below `π v` whose vertex is adjacent to `v`, and returns those vertices. Each
  vertex appears once and the list is strictly increasing in `π`; membership, `Nodup` and
  sortedness are proof obligations for `Analysis/`, not stated here.
* Uncharged by design: computing and sorting the neighbour list carries no cost, because the
  paper's claim counts only recursive invocations (main.tex:82-83).
-/

namespace Formalization8DalirrooyfardSosa2

/-! ## Vocabulary -/

/-- A ranking of the vertices (main.tex:81): a bijection `V → {1,…,n}`, `n = |V|`, encoded
with 0-based ranks `Fin n`. `π v < π w` means `v` is processed before `w` by the greedy
order. `Fintype (Ranking V)` is Mathlib's `Equiv.instFintype`, and the uniform law on
rankings is the normalized sum over `Finset.univ : Finset (Ranking V)` (`n!` elements). -/
abbrev Ranking (V : Type*) [Fintype V] : Type _ := V ≃ Fin (Fintype.card V)

/-- Line 1 of Algorithm `alg:RGMIS` (main.tex:53): the neighbours `w` of `v` with
`π w < π v`, listed in increasing order of `π w`.

Read it as: go through the ranks `i = 0, 1, …, n-1` in increasing order, keep the ranks
`i < π v` whose vertex `π⁻¹ i` is adjacent to `v`, and output those vertices `π⁻¹ i`. -/
def lowerNbrs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Ranking V) (v : V) : List V :=
  ((List.finRange (Fintype.card V)).filter
      (fun i => decide (i < π v) && decide (G.Adj v (π.symm i)))).map π.symm

/-! ## The quantity

The quantity Theorem `thm:main-edge-query` is about — the total number of direct invocations
`RGMIS(b,π) → RGMIS(a,π)` over the top-level runs `RGMIS(u,π)`, `u ∈ V` — is read off the
*execution* of the program, so it cannot be defined upstream of the program. It is
`Formalization8DalirrooyfardSosa2.totalDirectCalls` in `Model/Run.lean`, defined from the
charged run `Formalization8DalirrooyfardSosa2.Program.rgmisRun` of `Model/Program.lean`. No
Mathlib declaration counts recursive calls, so there is no library cross-check to state. -/

end Formalization8DalirrooyfardSosa2
