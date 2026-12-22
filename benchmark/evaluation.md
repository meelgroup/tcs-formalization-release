# Evaluating Tex2Lean on the 100 papers

[Read the 100 assignments](main-results.md) · [Load all 138 statements](main-results.csv) · [Compare the original box targets](index.md)

## What earns a point

Group the statement manifest by `slot`. There are 69 single-statement assignments and 31 bundles. Award one point when **all required statements for the paper** pass proof checking and semantic review. Report the sum out of 100. Also report individual statement coverage out of 138 so a partly solved bundle is visible. Keep the 23 historical results separate. Ten papers overlap, and their previous targets or proofs may differ.

This is a proposed selection of central constructive results. It is a judgment about what to evaluate. It does not claim that the authors identify a unique main theorem or that success proves the entire paper. I favored explicit formal versions of advertised algorithmic guarantees, including later restatements that resolve informal introductions. I grouped complementary results such as correctness and complexity or parallel guarantees for two models. When a paper gives several independent algorithms, lower bounds or applications, I chose a representative contribution. The required column settles which results count. For example, slot 22 uses the general disk-graph bound, slot 27 uses the precise approximation with slack, and slot 95 uses the polynomial-time construction.

The original manifest identifies a visually boxed procedure and an associated result. That procedure can be one subroutine, or a different variant from the primary evaluation target. For slot 10, the evaluation requires Proposition 2 and Theorem 1. Prove minimal separation on return, then termination for regular L₁ with both query bounds. A merge invariant alone earns no paper point. Slot 6 similarly requires Theorems 2–4 with their distinct domains for correctness and symbolic resources.

## Cases to record separately

| Slot | Interpretation |
|---|---|
| 5 | Lemma 3 leaves f symbolic. Use the nontrivial factor derived at the end of its proof, 1/((1+α)(d+(d−1)/α)), for α > 0. An arbitrary zero lower bound would be vacuous. |
| 15 | Lemma 2 proves cache-key soundness. I found no stated end-to-end exact-count theorem. This is a component-only assignment. Report its point separately alongside the other 99. A study requiring 100 end-to-end statements would need to replace this paper or explicitly author a new target. |
| 24 | Preserve the whole of Theorem 3.2, including response time. The [historical counterexample](../17-wang-neurips-25-stream/lean/Formalization24WangNeurips25Stre/Model/Theorem.lean#L53) concerns the convention counting every scan. Fix the cost model before running. Report any verified refutation separately. The ratio-only task remains available in the box manifest. |
| 29 | The candidate repository’s FORMALIZATION_AUDIT.md raises a dependence issue in the rounding analysis. Prove Theorem 5.1 for the actual joint distribution. A gap in a supporting argument alone does not refute the theorem. Lemma 5.2 alone only covers fractional regret. |
| 40 | The paper distributes its invariant argument over five lemmas. Require all five. This does not establish correctness of a whole SAT solver. |
| 87 | The numbered results certify the diagram and matrix operations. The matrix-multiplication running time would need a separate analysis beyond these statements. |

## Obtain the exact statements

The pinned TeX environments and their surrounding definitions govern the task. Summaries omit hypotheses and constants. Each row gives a versioned arXiv ID, physical PDF page, relative TeX path, inclusive one-based line range, label when present and SHA-256 of the text span. The label is a hint and can be absent, repeated or attached to a nested equation. The original box links can lead to proceedings with different numbering.

* For 60 retained papers use the source folder in [papers.csv](papers.csv) at candidate revision `bd8495e3be4ab6cc4ff9384a834b029362983962`.
* For the 40 replacements use the source archive at `https://arxiv.org/src/<arxiv_id>` with the version included. Save it as `<slot>.src`, for example `2.src`. The archive hash identifies the bytes inspected. If arXiv repackages a source, investigate and compare the text before accepting a new hash.

From the release root in a compute allocation, set `CANDIDATES` to the candidate checkout and `ARCHIVES` to the archive directory. The first command uses only release metadata. The others verify source text. The last command emits the exact statements with metadata, one JSON object per line. TeX snippets may depend on macros from other files.

```sh
python benchmark/main_results.py
python benchmark/main_results.py --sources "$CANDIDATES" --archives "$ARCHIVES"
python benchmark/main_results.py --slot 10 --sources "$CANDIDATES" --emit
python benchmark/main_results.py --sources "$CANDIDATES" --archives "$ARCHIVES" --emit > "$SCRATCH/targets.jsonl"
```

To regenerate the reading list, run `python benchmark/main_results.py --print-index` and save its output as `benchmark/main-results.md`.

## Run and review

1. Freeze the release revision, model, Tex2Lean revision, Lean and mathlib versions, tool permissions, wall time, token budget and retry policy. Give each paper the same total budget, shared across its required statements. Use a fresh workspace with the source paper and approved dependencies only. Exclude prior Lean projects, blueprints, audit files and experiment logs. Report historical overlaps separately as a contamination check.
2. The Tex2Lean interface inspected was main at `32f92b8450bbe629eafa24993542da6f1ce9762f`. Open the full TeX project, run `/scan`, then `/browse`. Match by file, span and content. Record each local ID. Run `/formalize <id>` for each required statement. IDs depend on the scan. If a wrapper or restatable environment is missed, log the extraction failure. Report any manually supplied statements in an assisted track.
3. Use `/proved <id>` and `/review <id>`, rebuild independently and inspect the axiom dependencies of the final declarations. Reject placeholders, new unproved assumptions, circular definitions and inconsistent premises. Allow standard Lean foundations such as propositional extensionality, choice and quotient soundness. Preserve each target’s quantifiers, definitions, input model, output conditions, probability, approximation and resource bounds. For claims about named procedures verify their actual semantics. For existence statements require a witness satisfying the stated computational model.
4. Have an independent reviewer check equivalence against the pinned text and its context. Record the Lean declaration, proof log, review evidence and outcome for each target. Separate verified proofs, verified refutations, weaker or changed statements, extraction failures and unresolved attempts. Only verified proofs count toward the proof score. Keep the denominator fixed and report human interventions.
