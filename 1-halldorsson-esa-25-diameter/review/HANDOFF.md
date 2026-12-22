# Handoff check — th:main

> 2026-12-17T05:21:34.038Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem:
> `Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_main`. Its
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

# Guarded Ball Cover audit — `th:main`

The selected Lean theorem gives both guarantees in `arxiv.tex:253–255` for **the
same surviving cover**. Its closed $(1+\varepsilon)$-expansion contains every
stream point, and its explicit ball count implies the paper’s asymptotic bound
as $\varepsilon$ tends to zero. The proof relies on a supplied minimum enclosing
ball (MEB) oracle. The count covers retained balls only. The Lean state also
stores a history that can grow with the stream.

## Kernel proof evidence

The selected declaration is
`Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_main` at
`lean/Formalization60HalldorssonEsa25D/Model/Theorem.lean:104`.

The supplied compiler evidence reports a successful Lake build, successful
closure checks for `Program.run` and the selected theorem’s type, and zero
direct `sorry` warnings across 27 checked files. The selected declaration
depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The `partial`
and `opaque` markers belong to inspection and recovery tooling outside its proof
dependencies.

The readers reviewed the supplied compiler observations without rerunning Lean.
The axiom result applies only to the selected declaration. It gives no
corresponding assurance for every declaration in its files or imports.

## How the Lean run corresponds to the paper

The theorem ranges over finite-dimensional real inner-product spaces, $0 <
\varepsilon \le 1$ and nonempty ordered lists, with repetitions allowed. It
requires neither positive dimension nor positive starting radius. Applying it to
each nonempty prefix gives the streaming interpretation.

The paper keeps the first point $p_1$ in the coreset but leaves the initial
cover unspecified. Lean starts with `{⟨p1, 0, p1⟩}`. This covers singleton and
all-duplicate streams. There is no empty-stream run. `Interface.coverage_iff`
expresses ordinary containment in a union of closed expanded balls, consistent
with the paper’s proof. On a singleton stream the union equals the singleton, so
proper inclusion and strict distance inequalities would both fail.

`Interface/ProgramModel.lean:34–61` connects initialization, each update, the
fold and the output to the pseudocode. `Program.processOne` discards points
already covered. Otherwise it queries the MEB oracle on the pre-update coreset
plus the arriving point, inserts the new guarded ball of radius $r$, and keeps
exactly the old balls with radius at least $\varepsilon^2r/80$. The coreset
always includes $p_1$. Classical decisions supply exact tests without giving
executable exact-real comparison code. The run is deterministic and involves no
sampling.

## What the proof assumes and derives

`Prior` is an empty proposition inhabited by `⟨⟩`. The substantive external
geometry enters through `Model.MEB`. For nonempty inputs the oracle must supply
containment and a boundary witness in each half-space through the center with
nonzero normal. The latter is the paper’s cited `lm:halfspace`, carried as an
oracle field. Every actual query contains the arriving point.

The contract has no minimum-radius field. `Analysis.cornew4_meb_radius_min`
derives minimality in nontrivial spaces. In dimension zero the half-space
condition is vacuous, but every arrival is already covered by the initial
radius-zero ball, so the run never queries the oracle.

The proof derives the radius growth factor $1+\varepsilon^2/8$ at each creation,
handling the initial zero radius separately. For `lm:close` it establishes the
needed $\varepsilon^2r/40$ estimate for deleted guards outside the new coreset.
The paper states containment for the entire deleted ball.
`Analysis.expand_subset_of_deleted` handles arbitrary expanded points directly
at deletion, and the fold propagates coverage. This bypasses the paper’s
separate `lm:small` claim about every later creation.

## Reading the size bound

`Model.CardBound` counts distinct retained guarded triples and gives

$$
|\mathcal B| \le 1 +
\frac{\log(80/\varepsilon^2)}{\log(1+\varepsilon^2/8)}. $$

For $0<\varepsilon\le 1/80$, put $L=\log(1/\varepsilon)$. The numerator is at
most $3L$ and the denominator is at least $\varepsilon^2/9$. Thus the count is
at most $28L/\varepsilon^2$, uniformly in dimension, oracle, stream and prefix.
This conversion is mathematical review evidence. The supplied Lean inventory
contains no separate Big-O theorem. At $\varepsilon=1$ the paper’s comparison
function vanishes, so no uniform multiple can bound even a singleton across the
whole interval. The explicit Lean bound remains valid.

`State.history`, `State.ghost` and `State.lastBall` do not influence future
cover updates. History can nevertheless grow at every arrival while the cover
retains just one ball. The selected theorem gives no bound on total state
storage or peak memory.

## Separate coreset result

For `cor:new4`, the downstream coreset declarations use an $\varepsilon/4$ run
and require `[Nontrivial E]`. They address $Q\subseteq S$ and the $\sqrt
2+\varepsilon$ expansion of $\mathrm{MEB}(Q)$. Their size bound still counts
balls. Converting it to stored guards uses $|Q|\le 1+|\mathcal B|$, which is not
separately stated as a Lean point-count theorem. This restriction and
measurement distinction do not affect `th:main`.

## Reproducing the proof checks

To reproduce the reported axiom and closure observations, run this command from
the `lean` directory.

```sh
lake env lean Formalization60HalldorssonEsa25D/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
