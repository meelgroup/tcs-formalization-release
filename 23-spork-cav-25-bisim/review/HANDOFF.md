# Handoff check — thm:fundamental-properties

> 2026-12-17T05:15:07.790Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization75SporkCav25Bisim.fundamental_properties`. Its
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

# Audit of `thm:fundamental-properties`

The selected Lean theorem preserves all three claims and both additive bounds in
the paper. The main finding concerns the paper’s proof of item 2. Its proposed
composite need not be symmetric. Lean repairs that argument without changing the
conclusion or introducing a mathematical assumption.

## Kernel proof evidence

The supplied compiler evidence supports the proof of
`Formalization75SporkCav25Bisim.fundamental_properties` at
`lean/Formalization75SporkCav25Bisim/Model/Theorem.lean:63`. For this exact
declaration, `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`. No custom axiom, `sorry` or unsafe proof dependency was
identified.

The supplied Lake build succeeded, and diagnostics reported zero direct `sorry`
warnings across 14 checked files. The readers did not independently rerun the
build. The axiom result applies only to the selected theorem and does not
certify every declaration in those files or their imports.

A surplus warning lists the three individual item theorems because the checker
starts from the selected theorem’s type. The assembly proof and the compiler’s
dependency list confirm that its proof uses all three.

## Correspondence with the paper

The three conjuncts match `arxiv_approximate_bisimulation_ctmc.tex:415–422` for
states of the same finite CTMC.

1. Approximate bisimilarity is itself an `(ε, δ)`-bisimulation and contains
every such relation. Lean supplies the identity relation to show that the family
used in the paper’s union argument is nonempty.
2. Two successive judgments imply the endpoint judgment with probability
tolerance `ε₁ + ε₂` and logarithmic rate tolerance `δ₁ + δ₂`.
3. Strong bisimilarity is equivalent in both directions to `(0,
   0)`-bisimi­larity.
This makes no claim that zero is the only tolerance pair at which the relations
can coincide on a particular CTMC.

Lean retains the paper’s finite, nonempty state space, positive exit rates and
standing convention of nonnegative tolerances. It allows an arbitrary
atomic-proposition type `AP`, generalizing the paper’s countable set. Only label
equality is used. The extra binder `(hprior : Prior)` adds no premise of
mathematical substance. `Prior` has no fields and is inhabited by `⟨⟩`.

Strong bisimulation is defined independently through an equivalence relation
with equal labels, exit rates and probabilities on every equivalence class. For
item 3, `Analysis/StrongBisim.lean` uses finite class decomposition and
equivalence closure directly. It does not assume the paper’s more general
characterization lemma at line 1031.

## Probability semantics and scope

`Model/Prelude.lean` represents each transition row by nonnegative real masses
summing to one. `CTMC.probSet` sums those masses over a subset.
`CTMC.IsEpsDeltaBisim` requires reflexivity, symmetry, equal labels, the
absolute logarithmic rate bound and the probability inequality for every subset,
using the forward relational image. State bisimilarity means that some such
relation contains the pair.

These finite transition laws supply the probability semantics the theorem uses.
There is no sampled algorithm or output distribution requiring a further
semantic bridge. Timed reachability and the `O(|S|⁷)` computation claim at line
428 are separate results. The paper’s definition comparing two CTMCs by disjoint
union also lies outside this single-chain theorem and has no supplied Lean
counterpart.

## Follow-up for the paper’s proof of item 2

At `arxiv_approximate_bisimulation_ctmc.tex:1062–1079`, the proof assumes that
composing the two relations in one order gives a symmetric relation. Consider
three equally labelled states `x, y, z` with certain self-loops and logarithmic
exit rates `0, 1, 3`. Set both probability tolerances to zero and the successive
rate tolerances to `1` and `2`. The composite relates `x` to `z` through `y`. In
reverse, `z` can reach only itself at tolerance `1`, and its logarithmic
distance from `x` is `3`, exceeding `2`.

Revise the paper’s proof to take the union of both orders of composition, as in
`Analysis/TransAdd.lean:44–62`. Lean checks the probability and rate bounds for
each order, retaining the stated sums. No change to the Lean proof or theorem
statement is needed.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
