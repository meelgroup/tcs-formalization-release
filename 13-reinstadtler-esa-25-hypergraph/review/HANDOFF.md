# Handoff check — comparison:blog-swap

> 2026-12-17T05:18:09.458Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main`. Its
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

# Audit of `comparison:blog-swap`

The selected Lean theorem proves the requested weight bound for every positive
integer rank bound $d$ and every real $\alpha > 0$. It also proves that the same
run returns a feasible matching drawn from the stream. The main evidence
limitation concerns the algorithm representation. The correspondence between
Lean's matching and the paper's vertex references follows from the transition
rules, but the supplied Lean declarations contain no separate proof of that
correspondence.

The selected declaration is
`Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main` at
`lean/Formalization5ReinstadtlerEsa25H/Model/Theorem.lean:120–134`. The
comparison target is `comparison.tex:5–10`.

## Mathematical scope

For every feasible stream matching $M^*$, the theorem gives

$$ W(M^*) \leq (1+\alpha)\bigl(d+(d-1)/\alpha\bigr)W(M). $$

Lean reverses the order of the two summands in the coefficient. Both conjuncts
use `(run edge wt alpha stream).M`. The comparison matching need only consist of
pairwise disjoint stream edges. It need not be optimal.

The proof uses invariants over stream prefixes in
`Analysis/QualityProof.lean:757–906`. It bounds the weight of removed edges $D$
by $\alpha W(D) \leq W(M)$ and accounts for comparison edges seen so far. At the
end, stream membership ensures that all of $M^*$ has been counted. This argument
uses only the upper bound on edge size. No edge must attain $d$, and the proof
does not rely on the manuscript's per-survivor trail argument.

Lean distinguishes edge identities from vertex sets. `stream.Nodup` prevents an
identity from appearing twice, while distinct identities may have identical
vertex sets. The positive-weight and size conditions apply to every index,
including unused ones. Taking the stream's edges as the index type recovers the
ordinary simple-hypergraph setting.

The explicit premise `1 ≤ d` follows from the size conditions whenever an edge
exists. Lean covers the empty stream for every $d \geq 1$. If the blog is read
as allowing $d = 0$ for an empty edge family, that instance lies outside the
declaration. Its inequality is $0 \leq 0$.

## Correspondence with SwapSet

In the pseudocode at `target.tex:467–494`, each occupied vertex refers to its
unique current matching edge. Pairwise disjointness makes the distinct
references on an arriving edge exactly the conflicts that Lean filters from
`State.M`. Both representations count each conflicting edge's weight once.

On acceptance, the pseudocode clears each conflicting edge's references at its
first encounter. No other old matching edge can clear a vertex already assigned
to the incoming edge. This gives the same update as removing the conflicts from
$M$ and inserting the incoming edge. Rejection leaves $M$ unchanged. Every
selected edge is nonempty, so the final union of references recovers the entire
matching. This last step would break for empty edges, which the blog excludes.

`Program.step` follows the displayed pseudocode's non-strict comparison, despite
the surrounding prose saying “larger than”. At $\alpha = 1$, an edge of weight 2
conflicting with one edge of weight 1 is accepted. `State.D` records removals
for the proof and affects neither acceptance nor the update of `State.M`.

Stream order is an input to a deterministic fold. There is no probabilistic
claim. The selected theorem establishes no running-time or space bound,
parameter optimization, or machine execution guarantee for exact real
comparisons.

## Kernel proof evidence

For the selected declaration, the supplied compiler output reports exactly
`[propext, Classical.choice, Quot.sound]`. This supersedes the stale source
comment predicting `sorryAx`. The supplied snapshot also records a successful
Lake build, zero direct `sorry` warnings across 14 checked files, and successful
program and statement closure checks. The readers reviewed these outputs without
independently rerunning Lean. The axiom result applies only to the selected
theorem and does not certify every declaration in its files or imports.

`Prior` has no fields and is inhabited by `⟨⟩`. The equality and real-order
decisions are available classically. The proof establishes its prefix invariants
internally. None of these introduces an additional mathematical premise for the
caller.

The surplus warning concerns two public component wrappers and
`Program.SwapSet`. The selected theorem uses the underlying proofs and the run's
`M` projection directly. The partial and opaque declarations identified
elsewhere belong to metaprogramming and recovery utilities, with no identified
role in this proof.

## Follow-up

No change is needed under the conventional positive-integer reading of $d$. If
coverage of the vacuous $d = 0$ instance is intended, split on $d = 0$, prove
the empty-stream inequality directly, and apply the existing theorem in the
positive case.

To reproduce the axiom check, run this command from `lean/`.

```sh
lake env lean Formalization5ReinstadtlerEsa25H/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
