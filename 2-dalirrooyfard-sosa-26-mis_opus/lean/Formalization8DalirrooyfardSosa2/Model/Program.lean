import Formalization8DalirrooyfardSosa2.Model.Operations
import Formalization8DalirrooyfardSosa2.Meta.CostSeal
import Formalization8DalirrooyfardSosa2.Meta.ModelClosure

/-!
# The program: Algorithm `alg:RGMIS` (main.tex:51-65), charged per direct invocation

```
function RGMIS(v, π)
1  Let w_1, …, w_r denote the neighbors w of v such that π(w) < π(v), ordered increasingly by π(w).
2  for i = 1 … r
3      if RGMIS(w_i, π) = true
4          return false
5  return true
```

`rgmisRun G π v : Charged (Op n) Cell Bool` is this function. Its value is the Boolean
`RGMIS(v, π)`; its tally (`Charged.cost`, read only outside the program, in `Model/Run.lean`)
counts every direct invocation made anywhere in the recursion tree below the invocation
`RGMIS(v, π)`, one `Op.call (π caller) (π callee)` per invocation, with multiplicity.

## Correspondence ledger

* line 1 → `Formalization8DalirrooyfardSosa2.lowerNbrs G π v` (Model/Prelude): lower-ranked
  neighbours in increasing rank order. Iterated as `(lowerNbrs G π v).attach` so that every
  callee carries its membership certificate, which is what the well-founded recursion uses.
* line 2 (the `for` loop, in order) and lines 4–5 (early `return false`, final
  `return true`) → `earlyBreakScan`: children are run in list order; the first child returning
  `true` makes the scan return `false` and **no later child is run**; if every child returns
  `false` (in particular if `r = 0`) the scan returns `true`. The stopping point is the
  `if r then pure false else …` branch, visible in the code.
* line 3 (`RGMIS(w_i, π)`, the counted event) → the child passed by `rgmisRun`:
  `invoke π v w` (one charged `Op.call (π v) (π w)`, caller first) followed by the recursive
  run `rgmisRun G π w`, whose own Boolean is the one line 3 tests. Recording never changes
  control flow: `invoke` returns `()` and the branch reads the callee's own value.
* no memoization: every child run re-executes its whole subtree, and `bind` adds tallies, so
  repeated subtrees are recounted.
* the top-level root invocation is **not** charged (main.tex:88-91 footnote): `rgmisRun G π u`
  charges only the invocations it makes, never itself.
* randomness: `π` is an ordinary argument (drawn once, outside, and shared — see Model/Run);
  given `π` the program is deterministic.
* the top-level driver "all invocations `RGMIS(u, π)` for `u ∈ V`" (main.tex:82) is the sum over
  `u` of the per-run tallies, in Model/Run (`totalDirectCalls`), because reading a tally is
  forbidden inside the program.

## Subroutines

| subroutine | paper | implementation | correctness obligation | cost obligation |
|---|---|---|---|---|
| neighbour list (line 1) | main.tex:53 | `lowerNbrs` (Prelude), concrete | `w ∈ lowerNbrs G π v ↔ G.Adj v w ∧ π w < π v`; `Nodup`; strictly increasing in `π` — Analysis | none: uncharged by the paper's resource model |
| early-break scan (lines 2–5) | main.tex:54-58 | `earlyBreakScan`, concrete | child `i` is run iff children `1…i-1` all returned `false`; value `true` iff all children returned `false` — Analysis | the scan adds no charge of its own; its tally is the sum of the tallies of the children it runs — Analysis |
| recursive call (line 3) | main.tex:55 | `rgmisRun` itself | `RGMIS(v,π) = true ↔ v ∈ greedy MIS for π` (main.tex:100), and call tree ↔ query paths (main.tex:96-97, 134, 324) — same-paper, Analysis | one `Op.call` per invocation — by construction (`invoke`) |

No subroutine is borrowed and none is left as a parameter; all of them are concrete code.

## Departure from the generic program grammar

The generic grammar admits only bounded `Charged.foldl`/`foldlWhile` iteration. Algorithm
`alg:RGMIS` is genuinely recursive, and the restatement requires well-founded recursion on
`π v` without fuel, so `rgmisRun` is defined by well-founded recursion on the rank `π v`
(each callee has strictly smaller rank, line 1). The scan is a structural recursion over the
finite child list (`earlyBreakScan`) rather than `Charged.foldlWhile`, because `foldlWhile`
keeps the *pre-step* state on a break and so cannot return `false` at the breaking child
without an extra dummy iteration; both recursions terminate by construction.
-/

set_option autoImplicit false

namespace Formalization8DalirrooyfardSosa2.Program

open Arlib.Computation (Charged)
open Formalization8DalirrooyfardSosa2.Model.Operations

/-- Lines 2–5 of `alg:RGMIS`: for each child in order, run it; if it returns `true`,
immediately return `false` (later children are not run); if none returned `true`, return
`true`. -/
def earlyBreakScan {n : ℕ} {ι : Type*} (child : ι → Charged (Op n) Cell Bool) :
    List ι → Charged (Op n) Cell Bool
  | [] => pure true                                  -- line 5: return true
  | w :: ws => do
      let r ← child w                                -- line 3: RGMIS(w_i, π)
      if r then pure false                           -- line 4: return false
      else earlyBreakScan child ws                   -- line 2: next i

/-- **`RGMIS(v, π)`** (Algorithm `alg:RGMIS`, main.tex:51-65), charged one
`Op.call (π v) (π w)` for each direct invocation `RGMIS(v,π) → RGMIS(w,π)` it makes, and
accumulating the charges of the whole recursion tree below it. The invocation itself is not
charged. -/
def rgmisRun {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Ranking V) (v : V) : Charged (Op (Fintype.card V)) Cell Bool :=
  earlyBreakScan
    (fun w : {w // w ∈ lowerNbrs G π v} => do
      invoke π v w.1                                 -- the counted event (v, w)
      rgmisRun G π w.1)                              -- RGMIS(w, π)
    (lowerNbrs G π v).attach                         -- line 1: w_1, …, w_r
termination_by (π v : ℕ)
decreasing_by
  obtain ⟨w, hw⟩ := w
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  simpa using hi.2.1

end Formalization8DalirrooyfardSosa2.Program

#programSeal Formalization8DalirrooyfardSosa2.Program
#executableModule Formalization8DalirrooyfardSosa2.Model.Program
#surplusIn Formalization8DalirrooyfardSosa2.Model.Program from
  Formalization8DalirrooyfardSosa2.Program.rgmisRun
