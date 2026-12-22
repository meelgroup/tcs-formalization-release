# Handoff check — thm:soundness

> 2026-12-15T17:08:12.170Z · OpenCode · opencode-go/deepseek-v4.1-flash · Lean
> project `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization37PertsevaCav25Smt.formalization37pertsevacav25smt_soundness`.
> Its proof status does not certify every declaration in the project. Unrelated
> unfinished work is reported separately; semantic connections required by the
> requested theorem still need proof.

## Paper coverage assessment

**reviewed-no-known-gap** — Model-assisted correspondence review; this is not a
proof or semantic certificate.

## Evidence supplied to reviewers

- **Correspondence** received complete active TeX in 1 reading.
- **Assumptions** received complete active TeX in 1 reading.
- **Probability** received complete active TeX in 1 reading.

# Audit report: `thm:soundness`

The practical conclusion is that the selected Lean declaration has a
kernel-checked proof, and its mathematical scope lies in the paper's
tuple-implemented soundness theorem, with some harmless generalizations and
representation notes. The proof claim applies only to the named declaration, not
to every declaration in its files or imports.

The audited declaration is

`Formalization37PertsevaCav25Smt.formalization37pertsevacav25smt_soundness`

## What the theorem says

The supplied Lean signature takes an empty prior bundle, an arbitrary type `X`,
a configuration `C`, evidence `hC : ValidConfig C`, and a closed derivation tree
rooted at `C`. It concludes `¬ Satisfiable C`. In concrete terms, no integer
valuation can satisfy the configuration's bounds, integer equalities and
disequalities, and active modular equalities and disequalities. `ClosedTree`
represents finite closed derivation trees, and `RuleStep` contains the displayed
calculus rules. `Node.config C` is the root configuration used in the tree
hypothesis.

The correspondence review labels the Lean statement generalized and stronger.
The Lean version quantifies over an arbitrary variable type `X`, not only the
paper's finite set of logical variables, and can therefore include infinite
variable or constraint sets. It also omits the paper's non-redundancy side
conditions on several rules, so `ClosedTree` admits redundant applications too.
That enlarges the class of derivation trees and strengthens the soundness claim
rather than adding an assumption. Conversely, `RuleStep.ConstrBds` explicitly
requires `a ≠ 0`; the paper's displayed rule divides by `a` without displaying
that premise, which is needed for the division to be meaningful.

`ValidConfig C` requires every active modulus to be at least 2 and every
inactive modulus to have empty modular equality and disequality subsystems. The
review reports that moduli at least 2 match the paper's convention that active
moduli are the constants greater than 1 appearing in `C`; the inactive-modulus
clause is a representation invariant arising from encoding the finite family of
subsystems as total functions on natural numbers. The assumption audit says this
clause rules out no paper configuration. The binder `(hprior : Prior)` is also
noted: `Prior` is a `Prop`-valued structure with no fields, so it adds no
mathematical hypothesis. The `hC` hypothesis is reported as used in the proof,
including for rule validity and arithmetic in modular rings.

## Semantic bridge to the paper's calculus

The correspondence evidence reports no standalone Lean predicates named
`Liftable` or `Lowerable`. Their operative content is encoded directly by the
`LiftEq` and `LiftDiseq`, or `LowerEq` and `LowerDiseq`, constructors of
`RuleStep`. Likewise, no standalone Lean statements were supplied for the
equisatisfiability lemmas `lem:eq_lift`, `lem:diseq_lift`, `lem:eq_lower`, and
`lem:diseq_lower`, or their appendix duplicates. Their needed
satisfiability-preservation directions are absorbed into the corresponding cases
of `Analysis.ruleStep_sound`. This placement is the semantic bridge that allows
the selected theorem to be read as soundness of the paper's calculus over tuple
configurations. The appendix duplicate `t16` maps to the same Lean declaration
under the same generalizations.

## Kernel status and trust boundary

The supplied axiom-profile verification reports that the selected declaration
depends on `propext`, `Classical.choice`, and `Quot.sound`, with module
verification messages empty. The assumption audit also reports no custom
`axiom`, `sorry`, `admit`, `native_decide`, or `@[implemented_by]` in the
headline's dependency closure. This supports the kernel proof claim for that
declaration. It does not certify unrelated declarations in the same files or in
imported modules.

Some mechanical flags and `partial` or `opaque` definitions occur in
`Meta/CostSeal.lean`, `Meta/ModelClosure.lean`, `Verify.lean`, and meta-level
recovery tooling. The assumption audit places those declarations outside the
selected theorem's transitive dependency closure. They are separate project
material, not part of this theorem's proof obligations.

## Out-of-scope material

- `thm:termination` and its appendix duplicate have no supplied Lean
counterpart. They are not dependencies of the selected theorem because
`ClosedTree` is directly inductive.
- The `Refute` procedure in `alg:overview` has no supplied formal
counterpart and is outside the requested theorem.
- Weighted Gröbner-basis completeness and integer-linear-constraint
lifting completeness, with their appendix duplicates, have no supplied Lean
counterparts and are separate results.
- The soundness claim is deterministic; the probability audit found no
sampling or probabilistic claim to assess.

## Follow-up

No proof change is required by the noted representation details. Two optional
cleanups are supported by the assumptions audit. First, the theorem
documentation could state explicitly that `ValidConfig` encodes the paper's
active-modulus convention and the total-function inactivity clause. Second,
`(hprior : Prior)` can either be discharged with `⟨⟩` and removed or retained as
documented scaffolding; if borrowed results are later placed there, they would
need to be placed and cited there. Separate work on termination, the `Refute`
procedure, and the completeness results lies outside this selected theorem.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
