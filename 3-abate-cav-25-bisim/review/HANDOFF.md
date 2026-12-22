# Handoff check — experiment:quotient

> 2026-12-17T04:49:38.947Z · Claude subscription · claude-opus-5-5 · Lean
> project `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization30AbateCav25Bisim.formalization30abatecav25bisim_main`. Its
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

# Audit report: `experiment:quotient` (target.tex:324)

## Bottom line

All three readers found that the selected theorem
`Formalization30AbateCav25Bisim.formalization30abatecav25bisim_main` closely
matches the target claim. Every difference they recorded is a note. Each one is
either a generalization, where Lean proves more than the paper states, or a
modelling convention that cannot change satisfaction at initial states. None of
the readers left open questions or evidence requests.

The supplied build evidence shows that this theorem is proved using only Lean's
three standard axioms. The two external results that the paper cites are proved
inside the development, not assumed.

The theorem does not cover three things you should keep in view:

- the step from an arbitrary bounded-branching relation to the
indexed-successor form it takes as input;
- the step from the paper's SMT extraction procedure to the semantic
quotient predicates it reasons about;
- a stale module docstring that still says the proofs are open.

## Proof status of the selected theorem

The evidence for the headline declaration is as follows:

- Lake build completed successfully (1075 jobs).
- `#print axioms` for the headline reports
`[propext, Classical.choice, Quot.sound]`. Both the host and a direct
re-elaboration captured this. You can reproduce it with `lake env lean
Formalization30AbateCav25Bisim/Model/Theorem.lean`, since that file ends with
`#print axioms`.
- The compiler diagnostics report 0 direct `sorry` warnings across the 15
checked files.

This result applies to the selected theorem and its dependency closure. It does
not certify every declaration in its files or imports. The assumption reader
looked for things that would widen what you have to trust. `partial def` appears
only in meta/tooling code (`Meta.ModelClosure.closureAux`, `underBinders`,
`Meta.CostSeal.reaches`, `Tex2Lean.RecoveryRequestsV1.canonicalExpr`). `opaque`
appears only in `Tex2Lean.RecoveryRequestsV1.requests`. None of these is in the
headline's dependency closure, whose 22 direct dependencies are all Model-level
constants. There is no `native_decide` or `@[implemented_by]`, so the trusted
code base is empty.

The `hprior : Prior` binder is an empty `Prop` structure, discharged by `⟨⟩`, so
it grants no prior result. The paper cites two results without proving them, and
the development proves both:

- Namjoshi's rule (thm:namjoshi, adapted as thm:boundednamjoshi) is
`Analysis.psi_stutterBisim`. Its proof goes through `psi_advance_of_not_stutter`
and `psi_exists_stutter_break`.
- The Browne–Clarke–Grumberg preservation theorem (thm:divsens,
text/prelims.tex:331) is
`Formalization30AbateCav25Bisim.Analysis.ctlstarAux_quotientPreserves_of_bisim`.
Its proof uses forward compression, backward block lifting and a mutual
SForm/PForm induction.

In this respect the development checks more than the paper itself proves.

## What the theorem states and how it lines up with the paper

The theorem takes the following inputs:

- a labelled transition system `M` in indexed-successor form, with successor
maps `sigma : Fin k -> S -> S` and the guard `hk : Nonempty S -> 0 < k`;
- an initial CEGIS template that is label-preserving for every parameter
(`hLP0`);
- a finite CEGIS run from `c0` to `cfin`;
- final parameters `theta_hat` and `eta_hat` for which the verifier query is
UNSAT over all of `S` (`hrun`).

It concludes `QuotientTheoremProperty` for the final classifier `cfin.template.f
theta_hat`, which has two parts:

1. The classifier's kernel is an equivalence relation, preserves labels and
is a stutter bisimulation.
2. For every CTL*-without-next state formula, `M` satisfies it at all
initial states if and only if the quotient does.

The quotient here is built from `QState`, `QTrans`, `QInit` and `QObs`.

The correspondence reader matched each part to the paper:

- `LabelledTS` corresponds to def:ts, in the σ_i presentation of
ndbl.tex:26-30.
- `Psi` and `VerifierUnsat` match eq:cfirst–eq:cthird and eqn:cert/eqn:cert2
literally.
- `QTrans`, `QInit` and `QObs` match def:quotient and the extraction queries
eq:transition and eq:selfloop, plus the initial-state query.
- `SatState` and `SatPath` follow the grammar and semantics in prelims.tex,
with no next operator and with infinite paths.
- `StutterBisim` matches def:stuttBisim.

Both parts concern the same run and the same final classifier, with the paper's
quantifier order. The companion declarations
`formalization30abatecav25bisim_bisimulation` and
`formalization30abatecav25bisim_ctlstar` in
lean/Formalization30AbateCav25Bisim/Model/Theorem.lean each state one part, and
both were judged to agree with the paper. Lean derives the global `Psi` from
`VerifierUnsat` through `runEndsUnsat_psi`, so it is not assumed separately.

## Differences from the paper

### Generalizations, where Lean proves more

- The state type `S` can be any type. The paper says countable.
- `theta_hat` and `eta_hat` can be any parameters with an UNSAT verifier
answer. They do not have to be the learner's last proposal. The run is used only
to carry label preservation from `c0` to `cfin`.
- `CEGISStep.refine` accepts any label-preserving replacement template. The
paper's BDT and affine templates are instances of it, and the BDT structure
itself is out of scope.
- The ranking always uses `eta (f s)` with `eta : C -> H`. This covers both
the piecewise variant (eqn:cert2) and the single-η variant (eqn:cert), which is
the constant family.
- `psi_stutterBisim` holds for an arbitrary classifier `f : S → C`.

### Conventions and specializations

- `QState f` contains only the represented classes, `{c // ∃ s, f s = c}`.
This matches Def. def:quotient, which uses equivalence classes. It differs from
the extraction prose, which says the abstract state space is all of `C`. Under
the literal extraction, an unused class would get a vacuous self-loop. It could
not be initial or reachable, so it cannot change satisfaction at initial states.
- The preservation theorem is stated for partitions given as the kernel of a
classifier over indexed bounded-branching systems. It needs totality, which
`LabelledTS.hk` supplies. The paper cites the general version.
- `hk` allows `k = 0` when `S` is empty. The reader judged this harmless.

### Not stated in the conclusion

The paper speaks of "the finite quotient", but `QuotientTheoremProperty` does
not include finiteness as a conjunct. Finiteness holds by construction, because
`QState f` is a subtype of the `Fintype` class type (`Template.instC`). So it is
implicit in the types rather than asserted. No proof step uses `Template.instC`.
It is harmless, but it is one more thing a reader has to check.

## Semantic bridges to keep in view

**Input format.** The theorem takes the system as `sigma : Fin k -> S -> S`,
with `Trans sigma s t := ∃ i, sigma i s = t`. This is the paper's own
presentation, and allowing duplicate successors matches the paper's convention.
However, the paper's without-loss-of-generality step is not formalized. That
step goes from any relation with between 1 and k successors per state to such a
`sigma` family, and it needs choice. The theorem covers systems presented
through `sigma`.

**Extraction.** The quotient in the conclusion is defined by the semantic
predicates `QTrans`, `QInit` and `QObs`, which the correspondence reader found
to be literally the extraction queries. The records
`Program.QuotientExtraction`, `InterClassWitness`, `SelfLoopWitness` and
`InitialClassWitness` in lean/Formalization30AbateCav25Bisim/Model/Program.lean
are a different matter. They do not define the extracted relation, the headline
does not use them (the `#surplusIn` check flags them), and they should not be
read as a verified extraction procedure.

**Templates.** Label preservation of templates is a hypothesis (`hLP0`, and the
`hLP` field of `refine`). In the paper, the BDT construction guarantees it by
fixing observation nodes at the top. That guarantee is not derived here, because
the target statement is about general label-preserving templates.

## Probability

The probability audit does not apply. The target makes no probabilistic claim.
The Lean model treats CEGIS non-determinism as a choice among permitted runs,
not as a distribution. The headline holds for every run that ends in UNSAT,
whatever counterexamples the verifier returned along the way. No probability
constructs appear in the theorem's dependencies.

## A misleading docstring

The module docstring of lean/Formalization30AbateCav25Bisim/Model/Theorem.lean
says the proof obligations "intentionally remain open here (`sorry`)". It also
cites the label `batch:quotient` at `batch-root.tex:323-326` instead of
`experiment:quotient` at target.tex:324. The build evidence contradicts the
first statement, so the docstring is out of date. The problem is cosmetic, but
it could mislead a reader.

## Suggested follow-up

- Update the Theorem.lean module docstring so that it reports the proofs as
complete and names the correct target label and file.
- Optionally, prove a bridge lemma: every relation `R` with
`∀ s, 0 < #{t | R s t} ≤ k` equals `Trans sigma` for some `sigma : Fin k -> S ->
S`. That would discharge the paper's without-loss-of-generality step and let the
theorem be restated over a bare relation.
- Optionally, drop the empty `hprior : Prior` binder from the headline to
make it easier to read.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
