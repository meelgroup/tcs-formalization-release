import Formalization77LiuSoda26Gray.Model.Prelude
import Formalization77LiuSoda26Gray.Model.Prior
import Formalization77LiuSoda26Gray.Model.Program
import Formalization77LiuSoda26Gray.Meta.ModelClosure
import Formalization77LiuSoda26Gray.Analysis.GensIsTree
import Formalization77LiuSoda26Gray.Analysis.GensComplete
import Formalization77LiuSoda26Gray.Analysis.GensNodup
import Formalization77LiuSoda26Gray.Analysis.GensPivot

/-!
# Theorem `thm:GrayKN` (main.tex:499-501)

> The algorithm GenS generates a pivot Gray code for the spanning trees of `K_n`.

Let `L := (Program.gensListing n sel).map ParentMap.toGraph` be the undirected graphs
printed by the concrete run. The run is Algorithm 1 from the path `1-2-⋯-n` with the
initial call `GenS({1..n}, 10^{n-1})`, NextK = GenK as in `k_ary`, and Lift as in
`lift_node`.

The paper's claim splits into the four conjuncts of `IsPivotGrayCode`. Each is a part
theorem below, all of them correctness claims that hold on the single deterministic
run:

* `gens_isTree`: every printed graph is a spanning tree of `K_n`;
* `gens_complete`: every spanning tree of `K_n` is printed;
* `gens_nodup`: no spanning tree is printed twice;
* `gens_pivot`: consecutive printed trees differ by a single pivot.

The capstone `gens_pivotGrayCode` puts them together.

**Hypotheses.**
* `1 ≤ n`: the paper's theorem gives no range for `n`, but its initial call and
  root vertex `1` need `n ≥ 1`. `K_0` has no spanning tree, because Mathlib's
  `Connected` requires `Nonempty`. The cases `n = 1` and `n = 2` (one-tree
  listings) are covered.
* `sel` / `hsel`: Algorithm 1 line 19 picks *some* `c_j` with `b_j > 0`. The
  theorem holds for every such choice (`SiblingSelectorSpec`), which is exactly
  what the pseudocode allows. This is a hypothesis on the algorithm's free
  choice, not on the input.
* `hprior : Prior`: currently empty. GenK's correctness (`lem:genk_gc` and
  start-anywhere exhaustiveness), `lem:diff`, `lem:exhaust`, Lift and the run
  invariants are all the paper's own claims, so they are proof obligations under
  `Analysis/` and not assumptions.

**Not covered:** `thm:gens_complexity` (CAT, `O(n²)` space), Cayley's formula, and
cyclicity of the listing (the paper does not claim it).
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray

open Program

/-- Conjunct (i): every printed graph is a spanning tree of `K_n` (main.tex:478, 500). -/
theorem gens_isTree (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ∀ T ∈ (gensListing n sel).map ParentMap.toGraph, T.IsTree := by
    exact Formalization77LiuSoda26Gray.Analysis.gens_isTree_owner hprior n hn sel hsel

/-- Conjunct (ii): every spanning tree of `K_n` occurs in the listing (main.tex:504-506). -/
theorem gens_complete (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ∀ T : SimpleGraph (Fin n), T.IsTree → T ∈ (gensListing n sel).map ParentMap.toGraph := by
    exact Formalization77LiuSoda26Gray.Analysis.gens_complete_owner hprior n hn sel hsel

/-- Conjunct (iii): no spanning tree occurs twice (main.tex:504, "appears exactly once"). -/
theorem gens_nodup (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ((gensListing n sel).map ParentMap.toGraph).Nodup := by
    exact Formalization77LiuSoda26Gray.Analysis.gens_nodup_owner hprior n hn sel hsel

/-- Conjunct (iv): consecutive printed trees differ by a single pivot (main.tex:504,
241-242; `lem:diff`). -/
theorem gens_pivot (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ((gensListing n sel).map ParentMap.toGraph).IsChain IsPivot := by
    exact Formalization77LiuSoda26Gray.Analysis.gens_pivot_owner hprior n hn sel hsel

/-- **`thm:GrayKN`.** For every `n ≥ 1` and every admissible case-(b) sibling choice,
GenS generates a pivot Gray code for the spanning trees of `K_n`. -/
theorem gens_pivotGrayCode (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    IsPivotGrayCode ((gensListing n sel).map ParentMap.toGraph) :=
  ⟨gens_isTree hprior n hn sel hsel, gens_complete hprior n hn sel hsel,
    gens_nodup hprior n hn sel hsel, gens_pivot hprior n hn sel hsel⟩

end Formalization77LiuSoda26Gray

#modelClosureOfType Formalization77LiuSoda26Gray.gens_pivotGrayCode
#print axioms Formalization77LiuSoda26Gray.gens_pivotGrayCode

#surplusIn Formalization77LiuSoda26Gray.Model from Formalization77LiuSoda26Gray.gens_pivotGrayCode
