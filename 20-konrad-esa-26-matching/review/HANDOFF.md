# Handoff check — experiment:alt

> 2026-12-17T05:15:04.174Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization3KonradEsa26Matchin.runMatching_card_approx_real_exact`. Its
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

# Audit of the ALT approximation guarantee

The selected Lean theorem gives the approximation guarantee in `experiment:alt`
at `target.tex:242–244` throughout the paper’s defined approximation-factor
range. For every finite bipartite graph and every real `0 < ε < 1`, it gives
both conclusions for the same output. The returned edge set is a matching in the
graph, and its size is at least `1−ε` times that of a maximum matching.

The main qualification concerns execution. Lean proves this guarantee for
**every legal sequence of maximal demand matchings** lasting at least `⌊49/ε²⌋`
rounds. The executable program consumes those choices. It does not generate or
validate them, and the selected theorem does not construct a standalone solver
from the graph and ε.

## Kernel proof evidence

The selected declaration is
`Formalization3KonradEsa26Matchin.runMatching_card_approx_real_exact` at
`lean/Formalization3KonradEsa26Matchin/Model/Theorem.lean:290`.

The supplied compiler evidence reports a successful Lake build, zero direct
`sorry` warnings across 24 checked files, and a successful check of the selected
statement’s closure at `Model/Theorem.lean:321`. For this exact theorem, `#print
axioms` reports only `[propext, Classical.choice, Quot.sound]`. No custom axiom
or unfinished proof was identified in its mathematical dependencies. The flagged
partial definitions belong to audit and recovery utilities outside those
dependencies.

The readers reviewed the supplied compiler results without independently
rerunning them. The proof evidence for this theorem does not certify every
declaration in its files or imports.

The `hprior : Prior` argument supplies no mathematical result. `Prior` has no
fields and is inhabited by `⟨⟩`. The `Fintype` instances express finiteness, and
`DecidableEq` supports finite-set operations. The theorem requires no perfect
matching, positive optimum, nonempty vertex class or minimum degree.

## How the Lean execution corresponds to ALT

`Program.initialState` starts with an empty matching and zero counters. `Demand`
keeps the edges from currently unmatched A-vertices to their minimum-cost
neighbours. For each round `r`, `hmax` requires `Ns[r]` to be a matching in that
demand graph covering at least one endpoint of every demand edge. This is the
paper’s inclusion-maximality condition.

Crucially, the demand graph comes from running the preceding `Ns.take r`
choices. `Analysis.run_take_succ` and `run_reachable_prefix` establish the
connection between the prefix and the state used for the next round. Thus the
guarantee covers adaptive choices as well as fixed tie-breaking. `Program.step`
performs the paper’s deletions, union and unit counter increments, including
first assignments, without freezing. `Program.runMatching` returns the matching
from that same final state.

Finite demand graphs admit maximal matchings by greedy extension. The selected
statement includes no separate existence theorem for legal lists. Neither the
paper nor Lean specifies a sampling law, so the guarantee has no probabilistic
qualification.

## Scope of the mathematical comparison

- **Comparison matching.** Lean permits any matching `OPT`. Choosing a
maximum matching recovers the paper’s comparison. The algorithm receives no
`OPT` input.
- **Parameter range.** The pseudocode accepts every `ε > 0`. The paper
defines approximation factors by `0 < α ≤ 1`, so `α = 1−ε` requires `ε < 1`. The
selected theorem omits `ε ≥ 1`, where the numerical lower bound is zero or
negative.
- **Round count.** The paper leaves rounding unspecified. Lean’s floor
threshold covers integer indices through `49/ε²`, ceiling-length runs and all
longer legal runs. At `ε = 4/5`, it covers both 76 and 77 rounds. The separate
`runMatching_card_approx_real` requires 196 rounds in that example. The selected
proof does not depend on that weaker result.

The augmenting-path argument counts starting vertices. With two matchings, each
successive alternating edge is forced, so each augmenting start determines one
path. Lean proves the needed start count directly, without separately stating a
bijection with a collection of paths. It also uses `|OPT| ≤ |M| + |Starts OPT
M|`. The paper’s equality holds for maximum `OPT` but can fail for an arbitrary
comparison matching. The inequality suffices for the approximation corollary.

## Where the proof repairs the printed argument

The selected proof uses `Analysis.runMatching_card_approx_floor_proof` in
`Analysis/RealBudget.lean:815`. Three boundary cases matter when reading the
paper alongside the proof.

- **Fractional thresholds.** A counter below 2.5 can increment from 0, 1
and 2. Lean therefore uses `⌈6/ε⌉` and `⌈2/ε⌉` for the two increment caps.
Assuming the approximation bound is violated, the combined round count is
strictly below `49/ε² − 1`. This leaves enough room for the floor convention
while retaining the constant 49.
- **Zero optimum.** On an edgeless graph at `ε = 1/2`, all 196 rounds meet
the paper’s large-round test, contradicting its unconditional bound of
  144. Lean derives `OPT.card > 0` from the assumed violation before
cancelling that quantity.
- **Isolated vertices.** The paper’s minimum neighbourhood cost is undefined
for an isolated vertex. Lean’s `cmin` returns zero there and stays zero, so the
unrestricted increase claimed in P3 would be false. The Lean increase lemma
requires a neighbour. `Analysis.rbD_le_rbQ_step` obtains one from each counted
vertex’s incident `OPT` edge.

## Scope and reproducibility

The selected theorem concerns correctness after the specified rounds. It makes
no separate time, space or streaming implementation claim. The hard instance
lower bounds at `target.tex:647` and `target.tex:660` are separate results
outside this audit’s selected claim.

To reproduce the selected theorem’s axiom check, run the following from `lean/`
and inspect the output for `runMatching_card_approx_real_exact`.

```sh
lake env lean Formalization3KonradEsa26Matchin/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
