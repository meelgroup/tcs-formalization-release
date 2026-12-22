# Handoff check — Partial Correctness of \Cref{alg:learn

> 2026-12-17T05:18:40.986Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization20FerreiraCav26Auto.thm_flearn_correct`. Its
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

# Audit of `thm:flearn_correct`

The selected theorem establishes both conclusions requested in
`main.tex:351–359`. Given an exact teacher and a sound `getAutomaton`, every
terminating run from the prescribed initial state returns a weighted finite
automaton `H` that recognizes `L` and has the fewest states among all equivalent
automata. Both conclusions concern the same returned `H`.

The result is conditional on termination. It gives no guarantee that the learner
or candidate generator will terminate. Applying it to the experimental learner
also requires an exact equivalence oracle. The paper's bounded equivalence
checks have not been shown to meet that contract.

## Kernel proof evidence

The supplied compiler output for
`Formalization20FerreiraCav26Auto.thm_flearn_correct` at
`lean/Formalization20FerreiraCav26Auto/Model/Theorem.lean:114` reports exactly
`[propext, Classical.choice, Quot.sound]`. The readers found no dependency on
`sorry`, a custom mathematical axiom or an additional trusted execution
mechanism in this proof. The flagged `partial` and `opaque` declarations belong
to inspection or recovery tooling.

The supplied Lake build succeeded, and direct diagnostics reported zero `sorry`
warnings across 14 checked files. The statement dependency check covered 18
constants. These observations do not certify every declaration in the checked
files or their imports. The readers reviewed the supplied source and compiler
output without independently rerunning Lean.

## Correspondence with the paper

Lean uses the paper's finite alphabet, semiring and finite nonempty state space.
Evaluation preserves multiplication order even when multiplication is
noncommutative. `Minimal H` compares state counts with every automaton having
the same semantics as `H`. Neither the paper nor Lean claims uniqueness.

The Lean statement covers a wider class of inputs in three respects.

- `Teacher` retains the correctness conditions for membership answers,
equivalence answers and counterexamples. It omits the paper's computability
requirement. `Analysis.EncodedTeacher` supplies computability witnesses
separately.
- Lean accepts arbitrary `L`. Once the teacher confirms `H.sem = L`, the
returned `H` itself witnesses recognizability.
- `Getaut` relates inputs to possible results. It permits divergence and
multiple valid outputs, covering ordinary partial functions as well.
`GetautSound` requires both directions of the false-answer criterion and
correctness of every returned candidate on the specified domain.

The extra binder `(hprior : Prior)` supplies no mathematical assumption. `Prior`
has no fields and is discharged by `⟨⟩`.

## How the proof connects to the algorithm

`Learns` starts here with the empty word as the sole observation and a state
budget of one. A false answer increases the budget by one. A counterexample
expands the observation set without changing the budget. A run returns a
candidate only when the teacher confirms equivalence.

That confirmation establishes recognition. For minimality, the proof shows that
the observations remain finite and nonempty and that the budget cannot increase
past the least state count of a recognizing automaton. At that budget, a
recognizing automaton already agrees with every observation, so soundness rules
out a false answer.

The paper's loop-top annotation is inaccurate if the previous hypothesis is
retained after adding a counterexample. That hypothesis disagrees with `L` on
the newly added word. `Learns` omits the slot, and `Program.step` resets it to
`none`. The next iteration overwrites it before use, so this difference
preserves subsequent calls and returned outputs.

For the separate fuel-indexed `Program.learn`, `Analysis.learn_refines_learns`
connects successful executions with functional `getAutomaton` to `Learns`.
`Analysis.thm_flearn_program_correct` carries both conclusions to those
successful outputs. The supplied development does not establish the converse
claim that every relational run has sufficient fuel for a functional return. The
forward direction suffices for partial correctness.

## Separate termination question

The paper's finite-semiring corollary at `main.tex:385` overlooks repetitions in
the sequence condition of `thm:flearn_terminate`. Over a nonempty alphabet, the
same recognizing automaton can recur along a strictly increasing sequence of
finite observation sets. A termination argument for actual executions would need
to use the fact that a rejected candidate cannot recur once its counterexample
has been added. This issue does not affect the selected partial-correctness
result.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
