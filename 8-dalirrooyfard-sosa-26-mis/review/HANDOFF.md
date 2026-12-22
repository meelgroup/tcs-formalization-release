# Handoff check — thm:main-edge-query

> 2026-12-17T05:14:37.507Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization1DalirrooyfardSosa2.formalization1dalirrooyfardsosa2_main`. Its
> proof status does not certify every declaration in the project. Unrelated
> unfinished work is reported separately; semantic connections required by the
> requested theorem still need proof.

## Paper coverage assessment

**reviewed-no-known-gap** — Model-assisted correspondence review; this is not a
proof or semantic certificate.

## Evidence supplied to reviewers

- **Correspondence** received complete active TeX in 1 reading.
- **Assumptions** received complete active TeX in 1 reading.
- **Probability** received complete active TeX in 1 reading.

# Audit of `thm:main-edge-query`

The selected Lean theorem matches the expectation bound in `main.tex:80–85`. For
every ordered adjacent pair `(a, b)`, the expected total number of direct calls
from `b` to `a` across all roots is at most `1/2`. Every invocation shares one
uniformly random permutation. The audit found no extra mathematical assumption
and no missing connection between the recursive program and the quantity bounded
by the proof.

The main difference from the paper concerns the auxiliary definition of a
dangerous path. Lean proves the bound using a combinatorial predicate without
establishing its equivalence to the paper's conditional-probability definition.
The selected theorem does not depend on that equivalence.

## Kernel proof and assumptions

The selected declaration is
`Formalization1DalirrooyfardSosa2.formalization1dalirrooyfardsosa2_main` in
`lean/Formalization1DalirrooyfardSosa2/Model/Theorem.lean:48–54`. The supplied
compiler evidence confirms a successful build and reports exactly `[propext,
Classical.choice, Quot.sound]` as the axioms of this theorem. The review relied
on supplied compiler observations without independently running Lean. The axiom
result applies to this declaration alone. It does not certify every declaration
in the checked files or their imports.

The apparent extra hypothesis `(hprior : Prior)` supplies no mathematical
result. `Prior` has no fields, is inhabited by `⟨⟩`, and is unused by the proof
in `Analysis/MainEdgeQuery.lean:7`. The decidability instances support finite
enumeration and executable tests and are available classically. `SimpleGraph`
makes the paper's undirected, loop-free graph convention explicit. There are no
degree, connectivity, triangle-freeness or nonemptiness restrictions. For an
empty vertex type, the permutation law remains defined and there is no adjacent
pair to which the theorem applies.

## What the expectation counts

`Model/Run.lean` assigns equal normalized mass to every bijection from `V` to
`Fin (Fintype.card V)`. `unfoldedForest` starts one call tree per vertex and
passes the same permutation through every recursive call. `CallTree.directCalls`
counts each parent-child occurrence with parent `b` and child `a`, including
repeated occurrences deeper in the trees. Top-level launches contribute no edge.

For example, on the path `a–b–c` in rank order `a, b, c`, the call `b → a`
occurs twice, once in the tree rooted at `b` and once in the tree rooted at `c`.
Both count. The bound applies in expectation over permutations. It gives no
pointwise bound or running-time guarantee.

`Analysis/ProgramBridge.lean` establishes that `rgmisTree` queries earlier
neighbors in rank order, returns the greedy membership result and makes no
further child calls after the first true result. The fold may still traverse the
remaining list. Strict rank descent ensures that fuel `|V|` suffices even for a
root of rank `|V|`. The separate sequential `step` uses an empty-filter test, so
it does not execute Algorithm 3's ordered early-break loop separately. The
recursive program implements the stopping behavior used in the count.

## How the proof reaches the program count

For each permutation, `directCallCount_eq_terminalQueryPathCount` in
`Analysis/TerminalCount.lean:71` and `terminal_queryPathCountAt_eq` in
`Analysis/TerminalQueryCount.lean:135` identify the program's direct-call count
with the terminal query-path count. This connects the potential argument to the
actual recursive calls.

The paper defines danger by a conditional probability strictly between zero and
one. Lean's `DangerousAt` instead requires a query prefix, two unrevealed
adjacent endpoints and no revealed selected neighbor of the last endpoint. The
rank and neighbor conditions therefore follow directly from the definition. The
evolution lemmas and the potential argument use this version of danger.

For an ordered edge, the initial potential is `1/2`. After all ranks are
revealed, no dangerous paths remain and the potential equals the query-path
count. `fiber_sum_step_le` proves the one-step sum inequality over permutations
sharing each revealed prefix. Under the uniform law, dividing by the size of a
nonempty such set gives the conditional expectation inequality. Summing these
inequalities over the steps yields the bound on `expectedDirectCallCount` in
`Analysis/ExpectationTelescope.lean`.

## Scope and follow-up

The separate `m/n` corollary at `main.tex:88` samples an additional uniform root
and requires `n > 0`. No corresponding theorem appears in the supplied
inventory. The selected edge theorem makes no random-root claim.

Update the stale scope notes in `Model/Theorem.lean` that describe the count
identities and expectation argument as open obligations. Point them to
`Analysis/TerminalCount.lean`, `Analysis/TerminalQueryCount.lean` and
`Analysis/ExpectationTelescope.lean`. A separate equivalence proof for
`DangerousAt` would be relevant if the paper's probability-based definition
itself became a target.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
