# Handoff check — thm:53ub

> 2026-12-15T17:24:03.265Z · OpenCode · opencode-go/deepseek-v4.1-flash · Lean
> project `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization44ErgenEsa25Makespa.formalization44ergenesa25makespa_upper`. Its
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

# Audit report: `thm:53ub` (two machines, two scenarios)

The practical conclusion is that the selected headline has a kernel-checked
proof and a statement closely matching the paper's upper bound. The proof uses
only Lean's standard axioms, with no `sorryAx` or custom axiom. The main caveat
is not a gap in the bound but a difference in proof route: the Lean development
constructs a policy from a direct invariant instead of reproducing the paper's
printed dispatch algorithm and worst-case reduction. There is also one vacuous
`Prior` binder to clean up. All claims below are limited to the selected
declaration.

## Selected claim and its relation to the paper

The selected declaration is
`Formalization44ErgenEsa25Makespa.formalization44ergenesa25makespa_upper` (file
`lean/Formalization44ErgenEsa25Makespa/Model/Theorem.lean`). Its exact statement
is:

```lean
theorem formalization44ergenesa25makespa_upper (_hprior : Prior) : ∃ f : Policy, ∀ js t, Offline js t → 3 * span (run f js) ≤ 5 * span t
```

Read on its own, this asserts one causal policy `f : State → Job → Bool` working
for every finite list `js` of jobs with nonnegative real processing times and
two Boolean scenario memberships. For every state `t` reachable by an offline
assignment of `js`, it bounds the online span by `3 * span (run f js) ≤ 5 * span
t`. `span` is the maximum of four machine-scenario loads, matching `max_k max_i
p(J_i ∩ S_k)` for two machines and two scenarios. Because `Offline` enumerates
the assignments and `span` is nonnegative, requiring the inequality for every
offline state is equivalent to requiring it for the minimum offline makespan.
The quantifier order gives one policy before the input list, so the policy is
online and instance-independent.

The correspondence review records the statement as exact for `thm:53ub`. It
notes two assumptions. `_hprior : Prior` is vacuous: `Prior` is a fieldless
`Prop` structure, trivially inhabited by `⟨⟩`, so it imposes no restriction.
`Job.hp : 0 ≤ p` records the paper's explicit nonnegativity assumption for
processing times. Neither is a substantive discrepancy. A mechanical
`#surplusIn` warning about generated `Offline` helpers concerns closure
accounting, not an extra hypothesis; the `Offline` relation on `List Job` and
`State` is the one used by the theorem.

## Kernel status

The axiom profile was verified as `[propext, Classical.choice, Quot.sound]`, the
ambient defaults, with no `sorryAx` and no custom axiom. The audit also reports
that no `sorry`, `admit`, `native_decide`, `@[implemented_by]`, `opaque`,
`unsafe`, or `partial def` occurs in the transitive closure of the selected
declaration. Its direct dependencies are `Job`, `Offline`, `Policy`, `Prior`,
`State`, `run`, `span`, and the headline itself; the `grind` and `linarith`
tactics produce kernel-checked terms. Compiler inspection and module receipts
record zero declarations without a current receipt.

That evidence supports the kernel proof of this declaration, not a blanket claim
about every declaration in the imported files. The private `partial def`s in
`Meta/ModelClosure.lean` are elaborator tooling for `#modelClosure` and
`#surplusIn`; they are not reachable from the selected proof and do not enter
its trusted code base.

## Proof route and faithfulness

The paper-side analysis uses a double-scenario dispatch rule, a proxy
competitive ratio, job deletion and cutting reductions, bottleneck instances,
anticipation bounds, and a printed dispatch algorithm. The correspondence
materials mark those route-specific items as superseded for this formalization:
the Lean proof constructs the policy `choose` directly and maintains the
invariant `Safe`/`Ok`/`Side` in `Analysis/Upper.lean`. This is a different proof
of the existential bound, not evidence that a required conjunct is missing. The
theorem states that some 5/3-competitive algorithm exists; it does not single
out the paper's printed rule. If the intended deliverable were that specific
algorithm rather than the existential theorem, it would be a separate
specification.

Other paper results are out of scope: the general `m` bound, lower bounds,
hypergraph-coloring constructions, and the `K = 3` unit-time result were marked
unrelated to `thm:53ub`. The selected theorem's proof does not certify them. No
probability claim is involved: the policy and `run` are deterministic, so the
probability audit records `not-applicable`. The audit lists no unresolved
correspondence items and no approved changes.

## Follow-up

The only cleanup directly indicated is to remove the vacuous `_hprior : Prior`
binder, or to delete the empty `Prior` structure, from the selected statement;
this loses no mathematical content. The generated-helper `#surplusIn` warning is
surface hygiene, not a missing hypothesis. No further mathematical follow-up is
supported by this audit.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
