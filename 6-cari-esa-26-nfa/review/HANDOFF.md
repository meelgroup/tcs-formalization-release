# Handoff check — theo:UFA-disambiguation

> 2026-12-17T05:19:22.348Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization4CariEsa26Nfa.ufa_disambiguation_cf_full`. Its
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

# Audit of the common-future UFA disambiguation theorem

The selected Lean statement covers all three numbered claims and the efficient
scheme conclusion under the paper’s conventions for trimmed finite NFAs. The
main correction concerns the paper’s proof of isomorphism. Its singleton
partition claim is too broad. Lean establishes the narrower property needed for
reachable executions and constructs the isomorphism directly.

The quadratic bounds cover both the common-future relation and evaluation of the
partition oracle. They measure abstract graph operations. They do not establish
machine-level runtime or a quadratic bound for constructing the entire output
automaton.

## Kernel proof evidence

The selected declaration is
`Formalization4CariEsa26Nfa.ufa_disambiguation_cf_full` at
`lean/Formalization4CariEsa26Nfa/Model/Theorem.lean:298–322`.

For this declaration, the supplied compiler output reports only `propext`,
`Classical.choice` and `Quot.sound` as axiom dependencies. The statement closure
check succeeded with 95 project constants. The `Prior` proposition has no fields
and is inhabited by `⟨⟩`. It supplies no mathematical result. The readers
identified no additional substantive hypothesis or unresolved proof obligation
for the selected theorem.

The readers reviewed supplied source and compiler observations without
independently rerunning the build. The host reported a successful build and zero
direct `sorry` warnings across 26 checked files. The proof assessment here
applies only to the selected declaration. An older audit seed list in
`Meta/Audit.lean:31` omits that declaration, which explains why its warnings
about oracle coverage do not describe the selected statement.

## Correspondence with the paper

The target is `theo:UFA-disambiguation` in
`sections/disambiguationConditions-new.tex:44–47`. Lean asserts unambiguity and
language preservation for both the full powerset construction and its reachable
restriction. It also establishes that the common-future oracle partitions every
subset. Unambiguity compares entire accepting state sequences, including the
initial state and the run on the empty word.

Only the isomorphism clause requires every input state to be reachable. This
follows from the paper’s trimming convention in
`sections/preliminaries-new.tex:17`. The output restriction follows
`sections/framework.tex:39`. Lean needs no co-reachability assumption here. The
bijection `q ↦ {q}` preserves and reflects initial states, final states and
every labelled transition.

Outside the trimmed domain, Lean’s component definition retains isolated
vertices as singleton blocks even when a state has no common future with itself.
On trimmed inputs, co-reachability makes the common-future relation reflexive,
so the two definitions agree.

### Why the singleton claim needs qualification

The proof in `sections/app-disambiguationConditions.tex:180–183` says the oracle
partitions the state set into singletons. Consider a trimmed UFA with initial
state `p`, final states `p` and `q`, and sole transition `p —a→ q`. The empty
word and `a` each have one accepting run. Yet both states accept the empty
continuation, so the oracle puts them together on `{p, q}`.

`Analysis.cfOracle_eq_singletons_of_subset_eval` establishes the singleton
property for `T ⊆ M.eval w`. These are the subsets needed along reachable
executions. `Analysis.cfFramework_iso_of_isUnambiguous_proof` uses that property
directly, without assuming the unrestricted claim or invoking the paper’s
generic singleton-isomorphism proposition.

## What the algorithms compute and what the bounds count

`FinNFA.toNFA` connects the explicit finite input to the automaton used in the
mathematical clauses. The programs accept arbitrary duplicate-free listings of
transitions, final states and the queried subset, with decidable equality on
states and letters. Every finite set admits such a listing.

`Program.cfProgram` scans transition pairs, builds reversed product edges for
matching letters and searches from `F × F`. The crucial connection is
`cfProgram_val_toFinset_eq_cfPseudo`, which identifies the returned pairs with
reversed-product reachability. The worklist invariants and fuel bounds are
proved internally. `Analysis.mem_cfPseudo_iff_commonFuture` establishes both
directions of the equivalence with a common accepting continuation, including
zero steps from a pair of final states. The historical comment mentioning a
`sorry` in this connection is obsolete.

`Program.cfOracleProgram` computes the relation and then finds components inside
`S`. Its returned blocks, viewed as a set, equal `cfOracle A.toNFA ↑S`. For each
program, the output and cost refer to the same deterministic run. The appendix’s
arbitrary product final set plays no role in reachability. No probability
assumptions arise.

With `n = |Q| + |Δ|`, the proof supplies uniform bounds over all permitted
inputs and listing orders.

- Computing the common-future relation costs at most `24n² + 24`.
- Evaluating the entire oracle costs at most `36n² + 36`, including the
relation computation and at most `5|S|² + 7|S|` for component search.

The second bound uses `|S| ≤ |Q|` and strengthens the paper’s polynomial
requirement. The additive constants cover zero-sized inputs. Pair inspection,
letter comparison, membership, insertion, dictionary and queue operations carry
unit cost. Pure bookkeeping and specification-only views of the output carry no
separate charge. The bounds exclude encoding conversion and the cost of concrete
container implementations.

## Follow-up

Qualify the singleton claim in `sections/app-disambiguationConditions.tex` to
refer to subsets of states reached after a common word. This aligns the paper’s
argument with the property used to construct the bijection and leaves the
theorem statement unchanged.

To reproduce the selected declaration’s axiom and statement closure output, run
the following from `lean/`.

```sh
lake env lean Formalization4CariEsa26Nfa/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
