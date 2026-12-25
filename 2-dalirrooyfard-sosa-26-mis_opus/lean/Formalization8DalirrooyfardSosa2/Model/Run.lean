import Formalization8DalirrooyfardSosa2.Model.Program

/-!
# The random experiment of Theorem `thm:main-edge-query` (main.tex:80-85)

**Randomness (R0, main.tex:81).** One ranking `π : Ranking V = V ≃ Fin n` is drawn uniformly
from all `n!` rankings, *once*, and the same `π` is passed to every top-level run and (by the
program) to every recursive call. Given `π`, `rgmisRun` is deterministic. The law is the
uniform distribution on the finite type `Ranking V`; the expectation of a random variable
`X : Ranking V → ℝ` is therefore the normalized finite sum
`(Fintype.card (Ranking V) : ℝ)⁻¹ * ∑ π, X π`, which the headline in `Model/Theorem.lean`
writes out explicitly. No tape, sampler or PMF is needed: the algorithm makes no random draws
of its own, and the only random object is `π`.

**Driver (D, main.tex:82).** "Across all invocations `RGMIS(u, π)` for `u ∈ V`": every vertex
`u` is run at top level with the shared `π`, and the counts are summed. The top-level root
invocations are not call events (main.tex:88-91 footnote); the program never charges them.

**Observation.** The random variable of the theorem, `C_π(a, b)`, is `totalDirectCalls G π b a`:
the number of `Op.call (π b) (π a)` charges in the tallies of the `n` top-level runs, i.e. the
number of times an execution of `RGMIS(b, π)` directly invoked `RGMIS(a, π)`, counted with
multiplicity across the recursion trees of all top-level runs (this is the reading supported by
main.tex:97 and 324: it equals the number of query paths beginning with `(a, b)`). The count is
read off the execution's tally; it is **not** defined through query paths. Since `π` is a
bijection, the tag `(π b, π a)` is the ordered vertex pair `(b, a)`, caller `b`, callee `a`.

Interpretation obligations kept for `Analysis/` (not stated as theorems here, since the
headline does not depend on them): the value of `rgmisRun G π v` is the greedy-MIS membership
of `v` (main.tex:100), and `totalDirectCalls G π b a` equals the number of query paths at time
`n` beginning with `(a, b)` for every `π` (main.tex:96-97, 134, 324).
-/

set_option autoImplicit false

namespace Formalization8DalirrooyfardSosa2

open Formalization8DalirrooyfardSosa2.Model.Operations

/-- Within the single top-level run `RGMIS(u, π)`: how many times an execution of
`RGMIS(b, π)` directly invoked `RGMIS(a, π)` — the `Op.call (π b) (π a)` coordinate of the
run's tally. -/
def directCalls {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Ranking V) (u b a : V) : ℕ :=
  (Program.rgmisRun G π u).cost (Op.call (π b) (π a))

/-- **The theorem's random variable `C_π(a, b)`**: the total number of direct invocations
`RGMIS(b, π) → RGMIS(a, π)` over the top-level runs `RGMIS(u, π)` for all `u ∈ V`, all with the
same ranking `π`. -/
def totalDirectCalls {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Ranking V) (b a : V) : ℕ :=
  ∑ u : V, directCalls G π u b a

end Formalization8DalirrooyfardSosa2

#modelClosure Formalization8DalirrooyfardSosa2.totalDirectCalls
