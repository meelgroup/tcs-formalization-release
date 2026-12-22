# Handoff check — No stochastic scheduler for uncoordinated B\"uchi policies

> 2026-12-17T05:09:01.372Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization51AvniCav26Planning.no_universal_buchi_scheduler`. Its proof
> status does not certify every declaration in the project. Unrelated unfinished
> work is reported separately; semantic connections required by the requested
> theorem still need proof.

## Paper coverage assessment

**reviewed-no-known-gap** — Model-assisted correspondence review; this is not a
proof or semantic certificate.

## Evidence supplied to reviewers

- **Correspondence** received complete active TeX in 1 reading.
- **Assumptions** received complete active TeX in 1 reading.
- **Probability** received complete active TeX in 1 reading.

# No stochastic scheduler for uncoordinated Büchi policies

The selected Lean statement agrees with the paper’s impossibility claim at
`Schedulers_non_existence.tex:7–10`. The supplied compiler evidence supports its
proof without additional mathematical assumptions. The main differences concern
two indexing errors in the paper’s probability formulas and a gap in the
appendix’s argument about random start times. Lean follows the operational
scheduling rules and uses a different argument to bound joint success.

## Statement and scope

The selected declaration is
`Formalization51AvniCav26Planning.no_universal_buchi_scheduler` in
`lean/Formalization51AvniCav26Planning/Model/Theorem.lean:30–37`.

One finite initialized graph works for every history-dependent stochastic
scheduler of two agents. For each scheduler, the two Büchi objectives admit a
common valid infinite path. The path may visit the two targets at different
times. Each deterministic policy satisfies its own objective when run alone, yet
the same policies under scheduled composition satisfy both objectives with
probability less than one. This preserves the paper’s quantifier order and all
four requirements.

The supporting `connectedWitness` argument in
`Analysis/NoUniversalBuchiProof.lean:383–428` gives a stronger witness. The
graph is strongly connected, the singleton targets are fixed independently of
the scheduler, and joint success has probability at most 1/2. The selected
statement requires only failure of almost-sure satisfaction. The graph follows
the symmetric appendix figure. The edge list at `appendix1.tex:74` omits the
exits from the second arm, leaving its target unreachable if read literally.

## Kernel evidence and assumptions

The supplied Lake verification and 3,129-job build succeeded. The reported
axioms for the selected declaration are exactly `propext`, `Classical.choice`
and `Quot.sound`. Compiler diagnostics reported zero direct `sorry` warnings
across 12 checked files. The readers relied on supplied compiler observations
and did not independently rerun the build. The axiom result applies only to the
selected declaration and does not certify every declaration in its files or
imports.

The explicit binder `(hprior : Prior)` adds no mathematical hypothesis. `Prior`
has no fields, so `⟨⟩` inhabits it. The proof eliminates it by cases. The
finite-measure requirement for choosing delays follows from normalization of the
scheduler’s probability law. No fairness, independence, positive lower bound on
selection probabilities or exclusion of permanent locks is assumed.

## How the probability law represents execution

`Scheduler` has type `List (Fin 2) → PMF (Fin 2)`. The first draw uses `σ []`.
Each subsequent draw uses the entire chronological history of selections.
`scheduleMeasure` constructs the normalized law of this infinite sequence with
`Kernel.trajMeasure`. At each step, both policies propose legal moves from the
old state. The selected proposal determines the next vertex, and both agents’
own choices are recorded. Exactly the first *t* draws determine the state at
time *t*.

`composedMeasure` maps the schedule law through `run`. The proofs
`measurableRun` and `measurableBuchi` establish measurability of the execution
and the objectives. In `connectedWitness`, `Measure.map_apply` identifies the
probability of their intersection with the measure of the schedules whose actual
executions satisfy both. This supplies the connection needed for these
deterministic policies. No separate theorem restating the paper’s finite
cylinder sum was shown.

Two printed formulas differ from this operational interpretation.

- At `Schedulers.tex:65`, the product neither varies the prefix with the draw
nor evaluates the distribution at the selected index. For `k = 0` it gives each
of two disjoint one-letter cylinders mass one. Lean draws the first index from
`σ []` and updates the prefix after each draw.
- At `Schedulers.tex:147`, the composition sum uses `k − 1` selections for
`k` edges, leaving the first edge without a selection when `k = 1`. Lean
consumes one selection per edge.

## Why the alternative delay argument matters

The fixed-time decay argument at `appendix1.tex:161–178` does not establish
control at random attempt starts. For example, a deterministic schedule with
alternating runs of lengths 1, 1, 2, 2, 3, 3, … never locks onto one agent, yet
arbitrarily long runs are certain at suitable absolute times.

`existsFiniteStartDelays` uses earlier delays to bound the finite range of
possible starts for each attempt. `hitRequiresBlock` shows that hitting a target
requires `L n + 2` consecutive selections of its agent. Joint Büchi success also
requires a later change of agent. For bounded starts, the events of increasingly
long runs followed by a change decrease to the empty set. Continuity of finite
measure lets the proof choose delays recursively so that the union of these
events has probability at most 1/2. `jointSubset` places joint success inside
that union, including when permanent locks have positive probability.

This bound suffices for the selected theorem. It does not establish the
appendix’s separate zero-probability conclusion in the null-lock case or the
reachability corollary about visiting both targets even once. The result gives
no finite-memory or computability bound on the policies and no efficient
procedure for deriving delays from an arbitrary scheduler.

## Follow-up

Record the two cylinder-indexing corrections in the mathematical correspondence.
The supplied ledger contains no approval history for them, which is a
bookkeeping gap. Comments in `Model/Theorem.lean` still describe the witness and
probability arguments as outstanding, although the supplied checked proofs cover
both.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
