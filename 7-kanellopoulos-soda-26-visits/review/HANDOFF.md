# Handoff check — thrm:distinct_linear

> 2026-12-17T05:16:08.844Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization26KanellopoulosSoda.distinct_linear`. Its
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

# Audit of `thrm:distinct_linear`

The selected theorem gives both linear-time decision and schedule construction
for the paper's distinct-deadline inputs. The same deterministic program returns
a schedule exactly when one exists, returns only feasible schedules, and incurs
at most `100 * (n + 1)` charged operations, including construction. The
important qualification is the cost model. It counts source-level operations at
unit cost, independently of integer bit length.

The selected declaration is `Formalization26KanellopoulosSoda.distinct_linear`
at `lean/Formalization26KanellopoulosSoda/Model/Theorem.lean:91`. It corresponds
to `main.tex:770–772`.

## Kernel proof evidence

The supplied compiler evidence reports exactly three axioms for the selected
declaration, `[propext, Classical.choice, Quot.sound]`. The `hprior : Prior`
argument adds no mathematical assumption. `Prior` has no fields, so `⟨⟩`
supplies it unconditionally.

Lake reported a successful build. Direct diagnostics found no `sorry` warnings
across 18 checked files. The supplied statement-closure, program-seal and
executability checks also succeeded. The readers reviewed these compiler
observations and the sources without independently rerunning the build. The
proof assessment applies to the selected declaration alone.

The surplus warning lists `distinct_linear_correct` and `distinct_linear_time`
because the checker starts from the selected theorem's type. Its proof uses both
directly, and the compiler lists both as dependencies. The `partial` definitions
found elsewhere implement inspection and recovery tooling. They add no trusted
dependency to the selected theorem.

## Correspondence with the paper

Definition `def:2V` at `main.tex:487–489` requires non-decreasing positive
integer deadlines. Distinctness makes this precisely `StrictMono d` together
with `∀ i, 0 < d i`. The theorem includes empty inputs and imposes no upper
bound on deadlines. The program derives the bounds it needs by stripping large
deadlines against a shrinking scheduling horizon.

A well-formed schedule contains each primary and secondary visit exactly once.
Positions are one-based. Both deadline conditions are preserved, including the
option for a secondary visit to precede its primary. The equivalence between
`isSome` and `TwoVisitsFeasible d`, together with feasibility of every returned
schedule, guarantees a constructed witness whenever one exists.

### Connecting the program to the mathematical answer

`distinctTwoVisits_val_eq_answer` at `Interface/ProgramModel.lean:881` connects
`Program.distinctTwoVisits` to the mathematical answer under exactly the
selected theorem's input conditions. The supporting identities cover deadline
stripping, gap scanning, cluster splitting, ordered checks and schedule
construction. The cost bound applies to that same execution.

The proof derives the necessary gap inequalities by counting occupied slots and
establishes feasibility by showing that the constructed positions form a
bijection. This replaces the paper's general exchange and permutation arguments
for the distinct-deadline case.

The distinction matters for the standalone Position Matching lemma at
`main.tex:764`. The scheduling program generates increasing targets, and the
retained prefix has increasing induced deadlines `2d_j`. The ordered test in
`pmDistinct` does not establish a solver for arbitrary target order or a general
equivalence with `Pseudocode.PMSolvable`. For example, with `D = A = [1,2]`,
targets presented as `[4,2]` admit a matching but fail the in-order test. The
scheduling proof establishes correctness directly for the targets the program
generates.

## What the time bound measures

`Analysis.distinct_linear_time_proof` chooses `C = 100` before either input
binder. For `n ≥ 1`, the bound is at most `200n`. The additive allowance covers
`n = 0`. The bound holds on every admissible input. The algorithm uses no random
sampling, so probability semantics do not apply.

Reads, comparisons, arithmetic and writes each cost one unit. Loop traversal,
Boolean control and conversions between arrays and lists carry no separate
charge. Their total traversal lengths remain linear here, including skipped
iterations after a failed check. The result makes no claim about bit complexity,
space usage or machine-level runtime.

## Documentation follow-up

Two comments overstate or understate the charges. Neither discrepancy changes
the proved bound.

- In `Operations.lean`, qualify the claim that every loop round incurs a
charge. After a failed check, `pmDistinct` and `clusterCheck` can take uncharged
`pure false` or `pure st` branches.
- In `Program.lean`, correct the stated maximum of five charged operations per
build merge round. A round with a pending deadline can use six. The proved
`build_steps` bound allows ten.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
