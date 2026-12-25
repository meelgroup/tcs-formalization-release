import Formalization1DalirrooyfardSosa2.Model.Prior
import Formalization1DalirrooyfardSosa2.Model.Run
import Formalization1DalirrooyfardSosa2.Meta.ModelClosure
import Formalization1DalirrooyfardSosa2.Analysis.MainEdgeQuery

set_option autoImplicit false

/-!
# Main theorem: expected direct calls across ordered edges

This module states the paper's Theorem `thm:main-edge-query` (main.tex:80-85).

## Correspondence ledger

* `main.tex:81-82` (finite graph `G = (V, E)`, uniformly random permutation
  `π : V → {1, ..., n}`, same `π` across all invocations `RGMIS(u, π)` for
  `u ∈ V`): the binders `[Fintype V] [DecidableEq V]`, `G : SimpleGraph V`,
  `[DecidableRel G.Adj]`, and the uniform law
  `uniformPermutationPMF V` on `V ≃ Fin (Fintype.card V)`.
* `main.tex:83-84` (ordered pair `(a, b)` with `(a, b) ∈ E`): the binders
  `(a b : V) (hab : G.Adj a b)`.
* `main.tex:80-85, 96-97, 134, 321-324` (direct invocations `RGMIS(b, π) →
  RGMIS(a, π)` counted over the unfolded top-level call forest, top-level
  launches excluded, expectation at most `1/2`): the conclusion
  `expectedDirectCallCount G a b ≤ (1 / 2 : ℝ)`, where
  `expectedDirectCallCount` is the expectation over `uniformPermutationPMF V`
  of `Program.directCallCount G π a b`.

## Scope notes

* The conclusion is an expectation inequality only, not a pointwise or
  probability-one bound, and it does not average over a random root `u`.
* No nonemptiness, connectedness, degree, or triangle-freeness hypothesis is
  added; the empty vertex set makes the edge-quantified statement vacuous.
* Algorithm 3, query paths, dangerous paths, the filtration `F_t`, and the
  potential `Φ_t` are proof-side objects and are not part of this statement.
  The deterministic bridge from `directCallCount` to terminal query-path counts
  and the supermartingale inequality are open proof obligations, not assumptions.
-/

namespace Formalization1DalirrooyfardSosa2

/-- Theorem `thm:main-edge-query` (main.tex:80-85): for every finite simple
graph `G` and every ordered edge `(a, b)`, under one uniformly random
permutation `π` shared by all top-level invocations `RGMIS(u, π)` for `u ∈ V`,
the expected total number of direct recursive invocations `RGMIS(a, π)` made by
occurrences of `RGMIS(b, π)` is at most `1/2`. -/
theorem formalization1dalirrooyfardsosa2_main
    (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : G.Adj a b) :
    expectedDirectCallCount G a b ≤ (1 / 2 : ℝ) := by
    exact Formalization1DalirrooyfardSosa2.Analysis.MainEdgeQuery.proof hprior (V := V) G a b hab

end Formalization1DalirrooyfardSosa2

#modelClosureOfType Formalization1DalirrooyfardSosa2.formalization1dalirrooyfardsosa2_main
#print axioms Formalization1DalirrooyfardSosa2.formalization1dalirrooyfardsosa2_main

#surplusIn Formalization1DalirrooyfardSosa2.Model from Formalization1DalirrooyfardSosa2.formalization1dalirrooyfardsosa2_main
