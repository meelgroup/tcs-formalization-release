import Formalization1DalirrooyfardSosa2.Model.Prelude
import Formalization1DalirrooyfardSosa2.Model.Operations
import Formalization1DalirrooyfardSosa2.Meta.CostSeal
import Formalization1DalirrooyfardSosa2.Meta.ModelClosure

set_option autoImplicit false

/-!
# Algorithm 2 (`RGMIS`) and the direct-call observable

This module transcribes the recursive procedure of main.tex:51-65 (Algorithm 2,
label `alg:RGMIS`) together with the top-level family scope of
main.tex:80-85. It is executable Lean; all mathematical proof obligations are
recorded below for Analysis.

## Correspondence ledger

* `main.tex:51` ("function RGMIS(v, π)"): `rgmisTree` produces `CallTree V`
  whose root carries the returned `Bool`; `rgmis` projects that Boolean.
* `main.tex:54` ("neighbors w of v such that π(w) < π(v), ordered increasingly
  by π(w)"): `orderedEarlierNeighbors G π v` from `Model/Prelude.lean`.
* `main.tex:55-57` ("For i = 1 ... r; if RGMIS(w_i, π) = true then return
  false"): the `List.foldl` scan in `rgmisTree` calls the recursive subtree for
  each earlier neighbor in sorted order and sets the `stopped` flag at the first
  child returning `true`, after which no further child is invoked.
* `main.tex:59` ("Return true" after the scan): the root result is `!stopped`.
* `main.tex:82` ("across all invocations RGMIS(u, π) for u ∈ V"): `unfoldedForest`
  creates one independent top-level call tree for each vertex `u ∈ V`, all with
  the same permutation `π` and no memoization.
* `main.tex:96-97, 134, 321-324` (direct recursive calls counted with
  multiplicity; top-level calls excluded): `directCallCount G π a b` equals
  `forestDirectCalls a b (unfoldedForest G π)`, summing parent-to-child
  invocation occurrences from caller `b` to callee `a` over all root trees.

## Representation decisions and proof obligations

* **Fuel.** The paper's recursion is well-founded because every child has
  strictly smaller rank `π(w) < π(v)`. Here it is represented by structural
  recursion on an explicit fuel `ℕ`; the observable run uses fuel
  `Fintype.card V`. **Proof obligation:** every call chain starting at rank
  `< Fintype.card V` decreases rank at each step, so fuel
  `Fintype.card V` never reaches the base case `0` and `rgmisTree` agrees with
  the paper's recursive `RGMIS`. (No hypothesis on the graph is added.)
* **Neighbor enumeration.** `orderedEarlierNeighbors` enumerates `V` through
  `π.symm` applied to `List.finRange (Fintype.card V)`, then filters and sorts.
  **Proof obligation:** its members are exactly
  `{w | G.Adj v w ∧ π(w) < π(v)}`, without duplicates, in strictly increasing
  rank order.
* **Early-break scan.** The `stopped` flag encodes the paper's immediate return
  `false` at the first `true` recursive result. **Proof obligation:** before each
  direct invocation in scan order all previously scanned neighbors returned
  `false`, and no later neighbor is invoked after the first `true` result.
* **Return semantics.** **Proof obligation:** `rgmis G π v = true` iff every
  earlier-ranked neighbor `w` of `v` has `rgmis G π w = false`; this matches
  greedy maximal-independent-set membership.
* **No cost currency.** The selected claim gives no time or space bound; no
  `Charged` program or cost seal is used. The only observable is
  `directCallCount`.
* **Analysis-only objects omitted.** Algorithm 3, query edges/query paths,
  dangerous paths, the filtration `F_t`, and the potential `Φ_t` do not appear
  in this algorithm module. **Proof obligation:** the deterministic bridge
  equating `directCallCount G π a b` (for fixed `G`, `π`, and `G.Adj a b`) with
  the terminal number of query paths beginning with `(a, b)` must be proved
  before the supermartingale argument is applied.
-/

namespace Formalization1DalirrooyfardSosa2.Program

/-- One recursive invocation occurrence of `RGMIS(v, π)` with an explicit
decreasing fuel bound. Returns the unfolded call tree rooted at this occurrence.
The scan invokes earlier-ranked neighbors in sorted order and stops at the first
child returning `true`, in which case this invocation returns `false`; otherwise
it returns `true`. -/
def rgmisTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) : ℕ → V → CallTree V
  | 0, v => CallTree.node v true []
  | fuel + 1, v =>
      let ws : List V := orderedEarlierNeighbors G π v
      let step : List (CallTree V) × Bool → V → List (CallTree V) × Bool :=
        fun acc w =>
          let (childrenRev, stopped) := acc
          if stopped then acc
          else
            let t := rgmisTree G π fuel w
            if t.rootResult then (t :: childrenRev, true)
            else (t :: childrenRev, false)
      let (childrenRev, stopped) := ws.foldl step ([], false)
      CallTree.node v (!stopped) childrenRev.reverse

/-- Boolean return value of `RGMIS(v, π)` from the paper's Algorithm 2, with
fuel `Fintype.card V` sufficient because ranks strictly decrease. -/
def rgmis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v : V) : Bool :=
  (rgmisTree G π (Fintype.card V) v).rootResult

/-- The unfolded forest of all top-level invocations `RGMIS(u, π)`, `u ∈ V`,
using the same permutation `π` for every root and every recursive call. -/
def unfoldedForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) : List (CallTree V) :=
  (List.finRange (Fintype.card V)).map
    (fun i : Fin (Fintype.card V) =>
      rgmisTree G π (Fintype.card V) (π.symm i))

/-- Total multiplicity of direct recursive invocations `RGMIS(a, π)` made by
occurrences of `RGMIS(b, π)` across all top-level invocations rooted at
`u ∈ V`, with the single permutation `π` and no memoization. Top-level root
launches are excluded. -/
def directCallCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) : ℕ :=
  forestDirectCalls a b (unfoldedForest G π)

end Formalization1DalirrooyfardSosa2.Program

#programSeal Formalization1DalirrooyfardSosa2.Program
#executableModule Formalization1DalirrooyfardSosa2.Model.Program
#surplusIn Formalization1DalirrooyfardSosa2.Model.Program from
  Formalization1DalirrooyfardSosa2.Program.rgmis
  Formalization1DalirrooyfardSosa2.Program.directCallCount
