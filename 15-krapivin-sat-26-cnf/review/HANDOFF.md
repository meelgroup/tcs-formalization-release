# Handoff check — Multipartite Encoding

> 2026-12-17T05:11:17.919Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization7KrapivinSat26Cnf.multipartite_encoding`. Its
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

# Multipartite Encoding audit

The selected theorem identifies `Program.ME` as a single witness for all four
claims in `thm:am1` (`main.tex:195–197`). For every natural number $n$, it
encodes at-most-one and is propagation complete on the input variables. The same
family has both requested asymptotic bounds, with the stated leading
coefficients. The review found no additional mathematical hypothesis or
unresolved proof obligation for the selected theorem.

## Kernel proof evidence

The supplied compiler output reports that
`Formalization7KrapivinSat26Cnf.multipartite_encoding`
(`Model/Theorem.lean:161`) depends transitively on exactly `propext`,
`Classical.choice`, and `Quot.sound`. The sole outer binder, `(hprior : Prior)`,
adds no mathematical premise. `Prior` has no fields and admits `⟨⟩`. The
construction supplies its own capacity and recursive decrease proofs.

The supplied build succeeded, with zero direct `sorry` warnings across 23
checked files. The program and statement closure checks also succeeded. The
surplus warning comes from a check that starts from theorem types and can flag
helpers used in proofs. All four component theorems are direct proof
dependencies of the selected declaration. The flagged partial definitions belong
to checking and recovery tools.

The readers relied on the supplied source and compiler observations. They did
not rerun the build. The axiom result above applies only to the selected
declaration and does not certify every declaration in its files or imports.

## Correspondence with the paper

The paper asks for existence. Lean names the witness, and the separate
`Formalization7KrapivinSat26Cnf.exists_propComplete_amo_encoding` packages it in
existential form at `Model/Theorem.lean:173–180`.

`Encodes` expresses satisfiability after fixing the inputs. An input assignment
satisfies at-most-one exactly when some auxiliary assignment extends it to a
model of the entire CNF. `PropComplete` requires unit propagation to derive each
entailed input literal or a conflict under arbitrary finite sets of input
literals. Order and repetition in the paper's sequences do not affect either
relation. `MEPropComplete.lean:91–158` connects pairwise propagation to this
full requirement, including inconsistent assumptions. Auxiliary literals may
occur in derivations, but the assumptions and target are input literals.

The proved ceiling identities connect the computed grid dimensions to the
paper's formulas. The edge list has enough distinct cross-part edges for all
$n$, so `Program.ME` assigns inputs deterministically and never needs its
fallback. The construction retains used vertices, adds two endpoint clauses per
input, and combines per-part indicators with an AtMostTwo encoding. At $n=0$ the
CNF is empty and one part indicator is still declared. No sampling or
probability claim is involved.

## Size bounds and differences in the proof

Lean counts distinct clauses in the CNF used for satisfaction and all declared
auxiliaries, including those of nested encodings. For every $n ≥ 1$, the proofs
give two-sided error bounds for the selected family.

- The clause count differs from $2n + 2\sqrt{2n}$ by at most $400n^{1/3}$.
- The auxiliary count differs from $\sqrt{2n}$ by at most $100n^{1/3}$.

The paper leaves the generalized product recursion's stopping point open.
`Program.GPE2` uses direct negative triples for $m ≤ 9$. At $m=9$, each face
would again have nine rods, so recursion would not decrease. The cost proofs
account for all recursive copies. The intermediate bounds of $25p^2$ clauses and
$3p^2$ auxiliaries are weaker than the paper's cited estimates, but both fit the
requested remainder because $p^2 = O(n^{1/3})$.

The supporting results have narrower scope than some paper lemmas. For the
indicator encoding, Lean establishes the semantics, size bounds and three
propagation consequences used by `Program.ME`. The review found no standalone
`PropComplete` theorem for arbitrary assumptions on the indicator and its
inputs. For `lem-project`, the proof uses the three-point, three-coordinate
instance needed by the AtMostTwo cube. Neither broader result is assumed by the
selected theorem.

## Reproducing the compiler evidence

To reproduce the axiom and closure outputs from the project root, run

```sh
cd lean && lake env lean Formalization7KrapivinSat26Cnf/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
