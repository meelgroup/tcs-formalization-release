# Handoff check — correctn

> 2026-12-17T05:09:04.887Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization10LaumenCav26Dfa.correctn`. Its proof status
> does not certify every declaration in the project. Unrelated unfinished work
> is reported separately; semantic connections required by the requested theorem
> still need proof.

## Paper coverage assessment

**reviewed-no-known-gap** — Model-assisted correspondence review; this is not a
proof or semantic certificate.

## Evidence supplied to reviewers

- **Correspondence** received complete active TeX in 1 reading.
- **Assumptions** received complete active TeX in 1 reading.
- **Probability** received complete active TeX in 1 reading.

# Audit of `correctn`

The supplied Lean evidence supports the following conclusion for
`Formalization10LaumenCav26Dfa.correctn` at
`lean/Formalization10LaumenCav26Dfa/Model/Theorem.lean:96`. Whenever the learner
returns a DFA, that DFA accepts every word in L₁, rejects every word in L₂, and
has the fewest states among all **complete** DFAs that separate the languages.

This agrees with the explicit complete-DFA comparison in
`sections/correctness.tex:43–46` and the acceptance semantics used in the
paper's correctness proof. Both qualifications matter because other passages in
the paper admit different readings. The theorem is conditional on return. It
gives no termination guarantee or query bound.

## Kernel proof evidence

The supplied compiler results report a successful build and zero direct `sorry`
warnings across 13 checked files. The axiom report for the selected theorem
lists only `propext`, `Classical.choice`, and `Quot.sound`. The audit identified
no additional trusted mathematical assumption in its proof. No independent build
was run for this review.

The statement-closure check flagged `correctn_separates` and `correctn_minimal`
because it follows the theorem's type. The proof uses both directly, with the
same run, return equation, state, and DFA. The reported partial and opaque
declarations belong to checking and recovery tools. The axiom result applies
only to `Formalization10LaumenCav26Dfa.correctn` and does not certify every
declaration in its files or imports.

## How the proof connects the learner to the claim

The theorem ranges over arbitrary finite alphabets and disjoint languages. It
assumes neither regularity nor the existence of a separator. `Prior` has no
fields, and `DecidableEq` supplies computational equality. The substantive
oracle assumptions are the paper's ideal teacher and a solver that returns
satisfying assignments for SAT and truthfully reports UNSAT. Both contracts
cover all inputs, including calls outside reachable learner states.

`Program.run` executes the four rules through `Program.step`. A scheduler can
replay any finite sequence of choices, including adaptive choices along that
execution. Fuel selects a finite prefix. Disabled rules leave the state
unchanged, and the outcome freezes after return. The equation `hret` ties the
claimed DFA to that run. The proof traces the returning branch to the teacher's
affirmative validity answer. Under `Teacher.Correct`, that answer is equivalent
to separation.

For minimality, `Analysis.MinInv` maintains consistency of observed outputs and
two facts about every complete separator. It has at least `s.n` states, and
distinct basis words reach distinct states in it. Promotion preserves this
distinction because apart words have conflicting observed outputs after a common
suffix.

When the solver reports UNSAT, the existing lower bound leaves only the exactly
`n`-state case to exclude before raising the bound to `n + 1`.
`Analysis.minimal_smt_model` relabels such a separator to construct a satisfying
assignment, contradicting the solver contract. Thus the proof derives the needed
connection between the encoding and separator size. It does not assume the
paper's `smtcorrect` proposition or establish its full independent
characterization for arbitrary morphic DFAs of at most `n` states.

## Where the paper's wording matters

**Complete versus partial DFAs.** The preliminaries allow incomplete DFAs, while
`correctn` explicitly compares complete competitors. The broader claim is false.
For Σ = {a}, L₁ = {ε}, and L₂ = Σ⁺, a one-state accepting partial DFA with no
transitions separates the languages. Every complete separator needs at least two
states, and the learner can return a two-state separator.

**Acceptance versus reachability.** The displayed language definition in
`sections/preliminaries.tex:64` requires only that a word reach a state. Read
literally, every complete DFA would accept every word, making separation
impossible for nonempty L₂. Lean's `DFA.accepts` requires an accepting final
state, consistent with the introduction, examples, and `extensionlemma` proof.

**Hypothesis size and numbering.** The validity rule allows at most `n` states.
Lean constructs exactly `n` states using `Fin s.n`, following the paper's
fixed-size encoding. The invariant excludes a smaller separator at that point.
Lean uses zero-based indices and access words for tree states. The audit
identified no loss of a relevant returning execution, but there is no separate
Lean equivalence theorem for the indexing schemes or for all transcripts of an
arbitrary at-most-`n` solver and the fixed-size solver.

## Scope and follow-up

The scheduler models nondeterminism without sampling. An unrestricted scheduler
can keep choosing a disabled rule forever. Termination and query complexity
belong to the separate theorem at `sections/correctness.tex:62`. The
experimental randomized teacher, optional state-merging procedure, and external
SMT solver implementation are also outside this result.

Keep the complete-DFA qualification explicit when citing `correctn`, and specify
that language membership requires an accepting final state. To reproduce the
supplied axiom and closure checks, run the following from `lean/`.

```sh
lake env lean Formalization10LaumenCav26Dfa/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
