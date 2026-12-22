# Handoff check — thm:lb_m

> 2026-12-17T05:19:19.013Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization48AssadiStoc25Paths.thm_lb_m`. Its proof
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

# Audit of `thm:lb_m`

The selected Lean theorem agrees with the paper's lower bound at
`main.tex:244–246`. The supplied compiler evidence supports the proof of
`Formalization48AssadiStoc25Paths.thm_lb_m`, and the audit found no additional
substantive mathematical hypothesis. The main qualification concerns the proof
strategy. Lean takes a different route around several problems in the printed
argument, including how to handle arbitrary additional edges.

## What the statement guarantees

The declaration at `lean/Formalization48AssadiStoc25Paths/Model/Theorem.lean:56`
gives arbitrarily large graphs for every sufficiently small positive real ε. The
proof uses ε₀ = 1/730, a lower-bound coefficient of 1 and a polynomial weight
degree of 3. The same family works throughout the interval 0 < ε ≤ ε₀. Its graph
orders are unbounded, with no promise of a witness for every prescribed pair
`(n, m)`. The paper makes no such promise either.

Each graph is chosen before quantifying over covers. Its actual number of arcs
defines m, and its arc weights are positive integers at most n³. Every eligible
cover with at most m^(1+ε) distinct additional edges requires at least n^(1/6)
DAGs. The budget counts each additional ordered pair once across the entire
cover, even if several components use it.

`IsExactDAGCover` specializes the definition at `main.tex:169–184` to exact
preservation. All components share the original vertex set. For every ordered
pair, the infimum of component distances equals the original distance. This is
the minimum for a nonempty finite cover. Zero-length walks and unreachable pairs
are accounted for, and an empty cover fails on the diagonal. Allowing real
component weights imposes no extra restriction on eligible covers.

## Kernel evidence and assumptions

The supplied Lake verification succeeded. For the selected declaration, `#print
axioms` reported exactly `[propext, Classical.choice, Quot.sound]`. The
statement-closure check covered 12 constants, and the compiler reported zero
direct `sorry` warnings across 14 checked files. The readers relied on these
supplied results without independently rerunning Lean. The axiom result applies
to the selected theorem alone and provides no blanket assurance about other
declarations in those files or their imports.

The explicit `(hprior : Prior)` binder adds no mathematical premise. `Prior` has
no fields, so `thm_lb_m ⟨⟩` discharges it unconditionally. `Verify.lean` also
exposes a binder-free theorem. The surplus warning concerns two public wrappers,
`thm_lb_m_family` and `thm_lb_m_cover`. The selected proof uses their proof-side
counterparts. Neither wrapper supplies an extra assumption.

## Where the proof differs from the paper

Lean builds a specific integral grid and proves the properties needed for this
family. Several general intermediate claims in `m_edges.tex` therefore have only
specialized or partial counterparts. For example, at n = p = 64 the printed base
construction gives 16 paths instead of 64. The displayed product route also has
2ℓ−1 vertices where the lemma states 2ℓ. Lean's grid uses 2t^120−1 layers and
gives exactly 4t^732 product routes.

Two differences are especially important for arbitrary covers.

- **Dependence on random labels.** In `clm:matching_bound2`, the printed proof
selects an unhelped subset after the labels and added edges are known. An
independence estimate for a fixed subset alone does not justify that step. Lean
uses slope-sum coloring and disjoint label coordinates to bound failures on
fixed rank tests, then handles subsequently chosen shortcuts deterministically.
- **Reachability within a component.** `lem:path_cover3` requires shortcuts to
be reachable through original arcs retained in the same DAG. Exactness alone
does not imply this. For a unit-weight chain x → y → z, one component can
contain only a weight-two shortcut x → z while another contains the chain. The
cover is exact. Lean uses cut crossings and ranks of arbitrary acyclic
components to avoid that extra premise.

The printed final count also claims a strict asymptotic saving where the shown
exponents give equality at the cutoff. Lean retains the bound of t^731
additional edges and shows that at least t^732 endpoint pairs survive. One DAG
can preserve at most 4t^620 of them. Since n ≤ t^666, fewer than n^(1/6) DAGs
could preserve at most 4t^731 pairs, too few for the chosen t. These bounds
concern the same graph and cover and allow mixed long and short edges.

## Role of randomness

The theorem gives a deterministic lower bound. Randomness enters only in
choosing a witness. In `Analysis/FamilyExclusion.lean`, `load_error_bound` and
`rank_error_bound` each bound failure probability by 1/4 on the same normalized
finite product space. `proveFamilyExclusion` extracts one labeling outside both
bad events before considering arbitrary covers. No bridge to an algorithm's
output distribution is required. The theorem makes no sampling, running-time,
space or algorithmic construction guarantee.

## Follow-up

Update the introductory comment in `Model/Theorem.lean` that describes the
general-shortcut bound as unfinished. It conflicts with the selected proof's
handling of arbitrary additions. For clarity, the public signature could also
omit the fieldless `Prior` binder. Neither change requires a mathematical
repair.

---

The machine-readable audit is in [`handoff.json`](handoff.json).
