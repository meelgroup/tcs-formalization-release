set_option autoImplicit false

/-!
# Operations and resource currency

The selected claim (main.tex:80-85, `thm:main-edge-query`) bounds only the
expected multiplicity of direct recursive invocations `RGMIS(b, π) → RGMIS(a, π)`
across the top-level invocations `RGMIS(u, π)` for `u ∈ V`. The paper states no
running-time, comparison-count, bit-space, storage, or machine-operation bound.

Accordingly this development introduces **no** charged-operation currency and
no Arlib `Charged` cost seal: there is no cost sum to state. The single
quantitative observable is the count `directCallCount` of direct invocation
occurrences, defined executable-wise in `Model/Program.lean` from the unfolded
call forest of Algorithm 2; its expectation over the single uniform permutation
`π` is bounded by `1/2` in `Model/Theorem.lean`.

This module therefore declares no operations, cells, or rates. Operation-level
proof obligations of Algorithm 2 (termination by decreasing rank, exactness and
sortedness of the earlier-neighbor list, early-break scan semantics, equivalence
of recursive returns with greedy membership, and the bridge from direct calls
to terminal query-path counts) are recorded in the module docstrings of
`Model/Program.lean` and are proof-side work, not cost-model vocabulary.
-/

namespace Formalization1DalirrooyfardSosa2.Model.Operations

end Formalization1DalirrooyfardSosa2.Model.Operations
