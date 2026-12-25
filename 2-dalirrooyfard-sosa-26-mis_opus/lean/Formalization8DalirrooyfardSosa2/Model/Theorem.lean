import Formalization8DalirrooyfardSosa2.Meta.ModelClosure
import Formalization8DalirrooyfardSosa2.Model.Run
import Formalization8DalirrooyfardSosa2.Model.Prior
import Mathlib.Basic.Real.Basic
import Formalization8DalirrooyfardSosa2.Analysis.TheoremProof

/-!
# Theorem `thm:main-edge-query` (main.tex:80-85)

> Let `G = (V, E)` be a graph and let `π : V → {1, …, n}` be a uniformly random permutation of
> its vertices. Then, across all invocations `RGMIS(u, π)` for `u ∈ V`, the following holds:
> for every *ordered* pair `(a, b)` with `(a, b) ∈ E`, the expected number of times
> `RGMIS(b, π)` directly invokes `RGMIS(a, π)` is at most `1/2`.

Correspondence:

* `G = (V, E)` → `(G : SimpleGraph V)` on a finite type `V` (`[Fintype V]`); decidable
  equality and adjacency are Lean technicalities with no mathematical content.
* "ordered pair `(a, b)` with `(a, b) ∈ E`" → `(a b : V) (hab : G.Adj a b)`; both orientations
  of an edge are separate instances. No other hypothesis (no degree bound, connectivity,
  triangle-freeness or size condition; `a ≠ b` follows from `hab`).
* "uniformly random permutation `π`", one `π` for all invocations → the average over all
  `π : Ranking V`, normalized by `Fintype.card (Ranking V) = n!` (see Model/Run).
* "the number of times `RGMIS(b, π)` directly invokes `RGMIS(a, π)` across all invocations
  `RGMIS(u, π)`, `u ∈ V`" → `totalDirectCalls G π b a` (Model/Run), read off the charged
  execution `Program.rgmisRun` (Model/Program), with multiplicity, caller `b`, callee `a`.
* "expected … at most `1/2`" → an **expectation** bound `≤ 1 / 2`. It is not pathwise (a single
  edge with `π a < π b` has `C_π(a, b) = 1`) and not a probability bound.

Single claim, so a single headline theorem; its proof is open. Sanity values (computed by
evaluating the program, not proved): a single edge gives exactly `1/2`; the path `a – b – c`
gives `1/2` for each ordered adjacent pair; a triangle gives `1/3`.
-/

set_option autoImplicit false

namespace Formalization8DalirrooyfardSosa2

/-- **Theorem `thm:main-edge-query`** (main.tex:80-85). For every finite simple graph `G` and
every ordered pair `(a, b)` with `G.Adj a b`, the expected total number of direct invocations
`RGMIS(b, π) → RGMIS(a, π)`, over the top-level runs `RGMIS(u, π)` for all `u ∈ V` with one
uniformly random ranking `π` shared by all runs, is at most `1/2`. -/
theorem main_edge_query (hprior : Prior) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) :
    (Fintype.card (Ranking V) : ℝ)⁻¹ * ∑ π : Ranking V, (totalDirectCalls G π b a : ℝ)
      ≤ 1 / 2 := by
    exact Formalization8DalirrooyfardSosa2.Analysis.main_edge_query_proof hprior (V := V) G a b hab

end Formalization8DalirrooyfardSosa2

#modelClosureOfType Formalization8DalirrooyfardSosa2.main_edge_query
#print axioms Formalization8DalirrooyfardSosa2.main_edge_query

#surplusIn Formalization8DalirrooyfardSosa2.Model from Formalization8DalirrooyfardSosa2.main_edge_query
