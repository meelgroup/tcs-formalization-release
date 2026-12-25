import Formalization20KonradEsa26Matchi.Model.Prior
import Formalization20KonradEsa26Matchi.Model.Prelude
import Formalization20KonradEsa26Matchi.Model.Program
import Formalization20KonradEsa26Matchi.Meta.ModelClosure
import Formalization20KonradEsa26Matchi.Analysis.RunInvariants
import Formalization20KonradEsa26Matchi.Analysis.ApproximationBound

/-!
# Theorem `experiment:alt` (target.tex:242–244)

"Our version of the ALT-algorithm listed in Algorithm 1 is a `(1 - ε)`-approximation
algorithm for MM on bipartite graphs."

By target.tex:74, an `α`-approximation algorithm for MM outputs a matching whose
size is at least `α` times the size of a maximum matching. The result therefore makes
two claims about the output `M_out = Program.altRun E sel (roundBudget ε)` of
Algorithm 1 run for exactly `⌊49/ε²⌋₊` rounds:

1. `alt_output_isMatching`: `M_out` is a matching of `G`;
2. `alt_output_approx`: `(1 - ε) · |M'| ≤ |M_out|` for every matching `M'` of `G`.

`alt_is_one_sub_eps_approximation` is their conjunction, the paper's result.

## Binders and hypotheses

* `hprior : Prior`: what is borrowed from prior work (currently nothing).
* `{A B} [DecidableEq A] [DecidableEq B] (E : Finset (A × B))`: an arbitrary finite
  bipartite graph with given sides (target.tex:128). No perfect matching, no
  connectivity, no nonempty `E`, no `Fintype A`/`Fintype B` (target.tex:679).
* `(ε : ℝ) (hε : 0 < ε)`: the paper's only constraint on `ε` (target.tex:128). There
  is no `ε < 1` and no integrality of `1/ε`. The matching part holds for every `ε`
  and so does not take `hε`.
* `sel` and `hsel`: line 5 (target.tex:137), "compute a maximal matching `N_r` in
  `H_r`". It is any choice function, which may depend on the round and on the current
  state, and which returns a maximal matching of whatever edge set it is given.

## Recorded decisions (for the handoff)

* *Round budget (statement decision, model reading):* `roundBudget ε = ⌊49/ε²⌋₊`, with
  the literal constant `49`. The paper's loop bound `49/ε²` is usually not an integer.
  The floor is the fewest-rounds reading. The author did not choose it.
* *Comparison matching (statement decision):* the bound is stated against every
  matching `M'` instead of a fixed maximum matching `OPT` (target.tex:177). The two
  are equivalent because a maximum matching exists in a finite graph. The proof
  needs only `#augmenting paths ≥ |M'| - |M_r|`, not the identity at target.tex:238.
* *Paper defect, proof-side only:* the counting bounds `(6/ε)|B_out|` and
  `(2/ε)|A_OPT|` (target.tex:260, 268) ignore ceilings and are false when `6/ε` or
  `2/ε` is not an integer. The checked proof in
  Analysis/ApproximationBound.lean uses the integer threshold `⌈2/ε⌉₊`
  for both counts. It retains the stated constant 49.
* Analysis.exists_maximal_selector establishes that a selector satisfying
  the hypothesis exists for every pair of vertex types.
-/

set_option autoImplicit false

namespace Formalization20KonradEsa26Matchi

/-- **Claim 1 of `experiment:alt`.** The output of Algorithm 1 after
`roundBudget ε = ⌊49/ε²⌋₊` rounds is a matching of `G`, for every graph, every `ε`
and every admissible choice of the maximal matchings `N_r`. -/
theorem alt_output_isMatching (hprior : Prior)
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (ε : ℝ)
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))
    (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) :
    IsMatching E (Program.altRun E sel (roundBudget ε)) := by
    exact Formalization20KonradEsa26Matchi.Analysis.alt_output_isMatching_owner hprior (A := A) (B := B) E ε sel hsel

/-- **Claim 2 of `experiment:alt`.** For `ε > 0`, the output of Algorithm 1 after
`roundBudget ε = ⌊49/ε²⌋₊` rounds has size at least `(1 - ε)` times the size of every
matching `M'` of `G`, for every admissible choice of the maximal matchings `N_r`. -/
theorem alt_output_approx (hprior : Prior)
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (ε : ℝ) (hε : 0 < ε)
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))
    (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) :
    ∀ M' : Finset (A × B), IsMatching E M' →
      (1 - ε) * (M'.card : ℝ) ≤ ((Program.altRun E sel (roundBudget ε)).card : ℝ) := by
    exact Formalization20KonradEsa26Matchi.Analysis.alt_output_approx_owner hprior (A := A) (B := B) E ε hε sel hsel

/-- **Theorem `experiment:alt`** (target.tex:242–244). Algorithm 1, run for exactly
`⌊49/ε²⌋₊` rounds with any maximal matchings `N_r`, is a `(1 - ε)`-approximation
algorithm for maximum matching on bipartite graphs: its output is a matching of `G`
whose size is at least `(1 - ε)` times that of every matching of `G`. -/
theorem alt_is_one_sub_eps_approximation (hprior : Prior)
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (ε : ℝ) (hε : 0 < ε)
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))
    (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) :
    IsMatching E (Program.altRun E sel (roundBudget ε)) ∧
      ∀ M' : Finset (A × B), IsMatching E M' →
        (1 - ε) * (M'.card : ℝ) ≤ ((Program.altRun E sel (roundBudget ε)).card : ℝ) :=
  ⟨alt_output_isMatching hprior E ε sel hsel, alt_output_approx hprior E ε hε sel hsel⟩

end Formalization20KonradEsa26Matchi

#modelClosure Formalization20KonradEsa26Matchi.Program.altRun
#modelClosureOfType Formalization20KonradEsa26Matchi.alt_is_one_sub_eps_approximation
#print axioms Formalization20KonradEsa26Matchi.alt_is_one_sub_eps_approximation

#surplusIn Formalization20KonradEsa26Matchi.Model from Formalization20KonradEsa26Matchi.alt_is_one_sub_eps_approximation
