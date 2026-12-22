# Handoff check — thm:GrayKN

> 2026-12-17T05:14:56.826Z · ChatGPT subscription · gpt-6.3-astra · Lean project
> `lean`
> This check reads source text and may include Lean answers such as `#print
> axioms`. The correspondence verdicts are readings of statements. Anything not
> established is reported as unknown rather than as a pass.
> Selected theorem: `Formalization77LiuSoda26Gray.gens_pivotGrayCode`. Its proof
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

# Audit of GenS on complete graphs

For every $n \ge 1$ and every admissible sibling selector, the selected Lean
proof establishes that GenS lists every labelled spanning tree of $K_n$ exactly
once and that consecutive trees differ by a single pivot. The main qualification
concerns how to read the algorithm in `thm:GrayKN` (`main.tex:499–501`). The
Lean program follows the paper's operational description, using the appendix to
resolve several ambiguities. The evidence does not establish literal equivalence
to the displayed Python or reproduction of every example order.

## Kernel proof evidence

The selected declaration is `Formalization77LiuSoda26Gray.gens_pivotGrayCode` in
`lean/Formalization77LiuSoda26Gray/Model/Theorem.lean:82–86`. The supplied Lake
build succeeded across 1,360 jobs. The compiler reported only `[propext,
Classical.choice, Quot.sound]` as axioms of this declaration. There were no
direct `sorry` warnings across the 15 checked files. The readers used the
supplied compiler observations without rerunning the build.

The statement closure check succeeded over 42 project constants. Its four
surplus warnings concern `gens_isTree`, `gens_complete`, `gens_nodup` and
`gens_pivot`. The selected proof invokes all four directly, although they do not
occur in its statement. Four `partial` definitions belong to inspection and
recovery tooling outside the selected proof's mathematical dependencies. These
checks give no blanket assurance about other declarations in the same files or
imports.

## What the theorem says about the output

All four properties concern the same list, `(gensListing n sel).map
ParentMap.toGraph`. The conversion matters because uniqueness is established for
undirected graphs, even after parent pointers are forgotten. The vertex type
`Fin n` fixes the full vertex set, with paper vertex 1 relabelled as Lean vertex
0. Every simple graph on that set is a spanning subgraph of $K_n$.

The proof covers every target tree by constructing a rooted representation. It
separately establishes that distinct recursive blocks cannot print the same
undirected tree. This supplies the at-most-once argument that the paper's
missing-tree contradiction alone does not establish. A level word can occur in
several trees within one block. It is the block that GenS visits once.

For each consecutive pair, the pivot removes an existing edge and inserts a
previously absent edge sharing an endpoint with it. The proof tracks the first
printed map and last returned map across recursive blocks. Graph-level
uniqueness rules out equality between consecutive outputs. The theorem requires
no pivot from the last tree back to the first.

## Assumptions and choices

The bound `hn : 1 ≤ n` makes explicit the paper's use of root 1 and initial word
$10^{n-1}$. The theorem covers $n = 1$ and $n = 2$. At $n = 0$ the prescribed
root does not exist. The binder `hprior : Prior` contributes no mathematical
assumption. `Prior` has zero fields and is inhabited by `⟨⟩`.

In case (b), `SiblingSelectorSpec` requires a choice at a positive digit
whenever one exists. Lean imposes this rule even on unreachable inputs. Choosing
the first positive position, with an arbitrary default when none exists,
satisfies the rule. GenS is deterministic for each fixed selector. Neither the
paper's claim nor the Lean theorem involves a probability law. The proof
establishes sufficient recursion fuel and valid indices internally.

## How Lean interprets the algorithms

Three operational choices affect which configurations GenS visits and how it
changes the tree.

- **NextK.** `gensAux` consumes one successor per iteration, following the
prose and appendix iterator. Treating the guard and assignment in Algorithm 1 as
two destructive advances would skip configurations.
- **Lift.** `branchUpdate` saves the old parent, detaches the old child,
reroots and then reattaches the new child, following the appendix. Writing the
new parent before lifting would lose the old ancestor path. `liftAux_spec`,
`bu_swap` and `swap_pivot` establish the rerooting and edge exchange used by the
selected proof.
- **Changed positions.** `genKEmit` removes a repeated index as the appendix
does. For the base-three traversal `1, 0, 2`, only `1, 2` are emitted. Keeping
both changes to the same position would incorrectly invoke case (d).

For binary start `11`, the appendix direction rule gives Lean the order `11, 10,
01`. The example at `main.tex:612` gives `11, 01, 10`. The paper permits
alternative suitable listings, and the selected theorem prescribes no unique
order. `genKAdvance` also reduces digits modulo $k$, as Algorithm 2 requires.
The displayed appendix assignment omits that reduction, so the supplied Python
text cannot establish literal execution equivalence.

## Differences in the supporting mathematics

Lean proves coverage and disjointness for the concrete recursive blocks and
analyzes GenK's digit sweeps directly. This bypasses the general necessity claim
in `lem:exhaust` and the paper's reflectability argument.

The use of `lem:diff` requires a valid nonzero destination word. On $K_2$,
changing the sole digit from 1 to 0 would disconnect vertex 2. `WordOK` excludes
this case, and `genK_contract` establishes validity for emitted words. This adds
no hypothesis to the selected theorem.

The exported `Shape` contract in `genK_contract` is weaker than the paper's
`lem:genk_gc`. It permits agreement at the designated position and swaps of any
common positive symbol. Internally, `fresh_emit` establishes base 2 and symbol 1
for distinct-position swaps. The exported contract drops that restriction. The
selected tree proof needs only a common positive symbol and uses graph-level
uniqueness to obtain strict pivots.

## Scope and follow-up

The selected result gives no time or space bound, derivation of Cayley's
formula, or correctness claim for the general-graph extensions. It supplies no
refinement theorem connecting the list-producing program to the optimized
appendix implementation or its history-dependent linked-list selector.

For a mathematical restatement, make $n \ge 1$ explicit. For a directly
instantiated corollary, supply the first-positive selector and its
`SiblingSelectorSpec` proof. The empty `Prior` binder can be removed without
proving another mathematical result.

To reproduce the axiom and statement closure checks, run this from `lean/`.

```sh
lake env lean Formalization77LiuSoda26Gray/Model/Theorem.lean
```

---

The machine-readable audit is in [`handoff.json`](handoff.json).
