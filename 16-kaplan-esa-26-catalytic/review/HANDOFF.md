# Handoff check — thm:calculating F_k

> 2026-12-17T05:15:38.371Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine`. Its proof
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

# Audit of the four-pass frequency-moment algorithm

The selected Lean theorem gives a concrete deterministic algorithm with the
paper’s register bounds for every $k \ge 2$. The same execution computes the
modular power sum, restores all catalytic registers and makes exactly four
forward scans. It touches at most five regular registers and uses a catalytic
register file of size $n(k+1)$.

The main qualifications concern the memory model. Restoration covers every
assignment of residue values. Arbitrary raw bit patterns and the workspace
needed to generate the binomial coefficients fall outside the proved bounds.

## Kernel proof evidence

The selected declaration is
`Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine` at
`Model/Theorem.lean:215–224`. The supplied compiler records show a successful
build and report exactly three axioms for this declaration, `propext`,
`Classical.choice` and `Quot.sound`. The list excludes `sorryAx`. The explicit
`hprior : Prior` binder adds no mathematical assumption because `Prior` has no
fields and can be constructed with `⟨⟩`.

The selected statement’s closure check reported 111 constants. Direct compiler
diagnostics recorded zero `sorry` warnings across 26 checked files. The readers
used the supplied records without rerunning the build. The selected theorem’s
axiom report does not certify every declaration in those files or their imports.
The flagged partial and opaque declarations belong to audit or recovery tooling.

## Correspondence with Algorithm 1

The paper’s claim appears at `Catalytic-Streaming-Final-Version.tex:204–211`.
`Machine.run` executes one fixed program, `Machine.alg1`, for every stream and
every initial assignment of catalytic and regular registers. The program
initializes its own output and counters. Arbitrary starting values impose a
universal correctness requirement. There is no sampling or probability claim.

The connection to the paper rests on proved relationships between executions.
`Analysis/MachineRefinement.lean` connects the machine instructions to the
pseudocode blocks. `bridge_run` in `Interface/ProgramModel.lean` connects the
program that tracks resource costs to the pseudocode. `MachineOwner.lean`
combines these results so that output, restoration, pass count and workspace all
refer to the same machine run.

The powering blocks read the base register and add each item’s contribution to
the shared output. This clarifies the Powering Lemma’s wording about which
registers are read and how the output is updated. The proof derives the required
identities internally for every residue, including zero and frequencies above
$n$. The last two scans undo the phase effects while moving forward through the
stream, restoring the base and auxiliary registers without changing the output.
Even empty scans count as passes.

The machine’s five regular registers comprise two data registers and three index
registers. The access history only grows, so the bound covers the whole
execution. The separate three-register count concerns the abstraction that
handles whole expressions as assignments. The machine also incurs no address
fault and writes no index above $\max(n,k+1)$. The exact catalytic count follows
from `CatReg n k := Fin n × Fin (k + 1)` and the separate cardinality result
`thm_calculating_Fk_catalytic_space` for that same type.

## Integer recovery and scope

For $k>0$, the canonical output equals the integer power sum whenever $m^k<q$.
Choosing $q=m^k+1$ gives $q\le 2m^k$ for $m\ge 1$, uniformly in $k$. For an
empty stream, $q=1$ suffices. Strict inequality matters. On a stream of $m$
copies of one symbol, $q=m^k$ gives residue zero for the integer $m^k$.

The modular result also permits composite moduli and drops the paper’s $n\le m$
addressing assumption. `ZMod 0` extends the algebra to the integers without
supplying a finite-width register guarantee. At $k=0$, Lean’s power sum equals
$n$ because $0^0=1$. The paper’s separate $F_0$ application counts distinct
symbols, which can give a different answer.

## What stronger memory claims would require

- **Raw-bit restoration.** A bit-level extension would need reversible handling
of unused encodings. For example, a two-bit cell has four patterns, while `ZMod
3` has only three values.
- **Coefficient generation.** `Machine.coefTape` supplies $k+1$ read-only
coefficients fixed by $k$ and $q$, consistent with the paper’s allowance for
additional input. A workspace claim starting from only $n,m,k,q$ would also need
to account for generating those coefficients.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
