# Algorithm boxes and theoretical results

[Browse all 100 algorithm boxes](index.md) · [Download the manifest](papers.csv) · [Review venue balance](venues.md) · [Review the earlier box screening](changes.md)

For Tex2Lean evaluation see the [main results by paper](main-results.md), [statement manifest](main-results.csv) and [scoring guide](evaluation.md).

## Selection rule

Each selected paper has a standalone sequence of operational steps visually separated by a frame, horizontal rules above and below the steps, or a shaded panel. The usual ruled algorithm float qualifies. A caption, indentation, vertical control-flow lines or a box containing only prose does not suffice. A named procedure or numbered figure can qualify without the word “Algorithm”. The box must be in the paper itself. Each row points to a theorem, lemma, proposition or corollary analyzing the procedure or a specific part of it. The scope column limits what can be claimed.

The [manifest](papers.csv) defines the 100 slots. The venue pass kept 75 papers from the previous revision and changed 25. Relative to the original candidate repository, **60 are original papers and 40 are replacements**. Slot numbers identify candidates in `potential_papers_tex2lean` at `bd8495e3be4ab6cc4ff9384a834b029362983962`. The 23 historical experiments use different numbers. The crosswalk below records paper identity only. A new target, even in the same paper, requires a new evaluation.

## Checking a row

Open `box_url` to see the selected procedure. The fragment uses the one-based physical PDF page, which can differ from the printed page number. If the viewer ignores this fragment, navigate to `pdf_page`. For the original papers, `algorithm_location` and `result_location` give one-based TeX line numbers relative to `source_folder` at the revision above. For replacements, use the publisher PDF. LIPIcs locations give the article number and printed page. Other locations use physical PDF pages. The arXiv link is for cross-referencing and can have different numbering.

I checked rendered pages for the selected blocks and inspected the cited source locations. These checks establish the presence of a procedure and a statement. They do not certify correctness or prove that an algorithm realizes every claim in its paper.

The earlier box screen drew replacements from [ESA 2025](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-351), [ESA 2026](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-388), [ICALP 2025](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-334) and [ICALP 2026](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-374). These proceedings offer stable access to the exact version inspected. The [venue pass](venues.md) reduced the combined ESA and ICALP share from 51 to 26 papers and preserved all ten historical overlaps.

## First screening pass

The following seven swaps predate the box requirement. Six remain. The venue pass changed slot 46 again. The first six originals have public Lean projects for the same arXiv work. Paper-level overlap is sufficient for exclusion, even if the selected statement differs.

| Slot | Original paper | Evidence for exclusion | Replacement in ESA 2025 | Pseudocode and result |
|---:|---|---|---|---|
| 3 | Konrad, ALT auction | [Theorem 3, `alt_approx_of_rounds_ge`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.07439) | [Graphic matroid secretary](https://doi.org/10.4230/LIPIcs.ESA.2025.52) | Algorithm 1, p. 7. Lemma 5, p. 9 proves independence. |
| 7 | Krapivin, cardinality encodings | [Multipartite encoding, `thm_am1`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.28954) | [Min-max correlation clustering](https://doi.org/10.4230/LIPIcs.ESA.2025.41) | Algorithm 1 and Theorem 12, p. 7 bound the clustering objective. |
| 20 | Ferreira, weighted automata | [`learn_partial_correct` and termination results](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2605.07758) | [Parallel derandomization](https://doi.org/10.4230/LIPIcs.ESA.2025.70) | Algorithm 1 and Theorem 12, p. 7 bound resources for Reduce. |
| 46 | CNFs and DNFs with exactly k solutions | [IdealsAndDNF and Theorem 1.3](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.07268) | [Max-distance sparsification](https://doi.org/10.4230/LIPIcs.ESA.2025.46) | Algorithm 1, p. 10. Lemma 17, p. 11 gives the sparsifier property. [Full version, Lemma 3.5](https://arxiv.org/abs/2411.02845). |
| 60 | Halldórsson, streaming diameter | [Guarded Ball Cover, Theorem 5, `guardedBallCover_main`](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2505.16720) | [Imprecise convex hull](https://doi.org/10.4230/LIPIcs.ESA.2025.25) | Algorithm 1, p. 9. Theorem 18, p. 10 proves instance optimality. |
| 92 | Deterministic Reed–Solomon list decoding | [Split implementation and Theorems 1.1–1.2](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2511.05176) | [Core-sparse Monge multiplication](https://doi.org/10.4230/LIPIcs.ESA.2025.74) | Algorithm 1, p. 12 implements Theorem 1.2, p. 3. |
| 75 | [Spork, approximate CTMC bisimulation](https://arxiv.org/abs/2505.15587v2) | Corollary 8 gives O(∣S∣⁷). Its proof specifies a new initial relation and refers to [25] for the unchanged refinement loop. Excluded conservatively because the paper alone leaves the central loop implicit. | [Testing curve similarity](https://doi.org/10.4230/LIPIcs.ESA.2025.84) | Algorithm 1, p. 6. Lemma 17, p. 10 bounds the query count. |

## External formalization screen · 20 December 2026

The November 18 candidate metadata predates [DeepMind’s December release](https://github.com/google-deepmind/formal-papers). I compared versionless IDs against all three untruncated GitHub `arxiv` trees for [2024](https://api.github.com/repos/google-deepmind/formal-papers-2024/git/trees/main:arxiv), [2025](https://api.github.com/repos/google-deepmind/formal-papers-2025/git/trees/main:arxiv) and [2026](https://api.github.com/repos/google-deepmind/formal-papers-2026/git/trees/main:arxiv). They contained 4,075, 4,221 and 4,829 entries respectively. The six exact hits above were checked against their project notes. I did not rebuild the external proofs.

I also searched IDs and normalized titles in [FormalTCS](https://github.com/zirui-HIT/FormalTCS/blob/main/benchmark/collection.json), [FormalArXiv](https://huggingface.co/datasets/uw-math-ai/FormalArXiv), [Papers With Lean](https://paperswithlean.com/site_papers.json) and [TCS500](https://vaclavrozhon.github.io/TCS500/). The TCS500 matches for 12, 32, 50, 55, 61, 92 and 98 were bibliographic references. The [EconCS Tarski entry](https://github.com/aieconcs/econcs-bench) also lists no Lean artifact for the open problem. Related topics, citations, implementations, solver output and formalizations of older background results did not count as matches.

For each original and replacement, I searched the web by title and arXiv ID with proof-assistant and formalization terms, and screened extracted paper text for proof-assistant mentions. I found no additional confirmed paper-specific artifacts. This is a dated negative search result. Unindexed supplements, renamed works, other proof systems and later releases can escape it. Repeat these checks at the evaluation cutoff and record newly found overlaps separately. Prior public availability of our own work is also relevant to model contamination even though it was excluded from this search.

## Target corrections

Seven original target records were algorithm environments. The manifest cites results instead. The following distinctions also matter when choosing a theorem to formalize.

| Original slot | Selected evidence |
|---:|---|
| 5 | Lemma 3 explicitly analyzes the matching returned by Algorithm 2. |
| 15 | Algorithms 1–2 use a cache. Section 3.3 and Lemma 2 justify equality of components under the cache key. This supports a narrower benchmark task than exactness of the whole solver. |
| 35 | Lemma 5 gives an error bound under a condition on the elastic compactor’s space schedule. |
| 57 | Theorem 1.2 gives the perfect sampler guarantee and resource bounds. |
| 58 | Algorithm 5 and Proposition 18 give an explicit sampler and output law. |
| 65 | Algorithm 9 and Lemma 8.4 give a dynamic streaming decision procedure and space guarantee. |
| 97 | Lemma 2 explicitly names ComputePrunedStrategy and proves the budget and runtime guarantees. |
| 24 | Use only the competitive-ratio clause of Theorem 3.2. The [historical experiment](../README.md) refutes a response-time interpretation that counts all scans. |
| 29 | Use Lemma 5.2 on fractional regret. The source collection’s FORMALIZATION_AUDIT.md flags a correlated-distribution issue with the rounding argument for the larger result. |
| 39 | Theorem 11 directly analyzes the running time of bottom-up TDD compilation. |

## Original experiment crosswalk

The folder number alone is ambiguous. For example, original slot 3 is experiment folder 20. The historical directories remain unchanged. Ten correspond to retained papers, and thirteen are historical only. The retained paper in folder 22 now has a different target.

| Experiment folder | Original slot | Membership |
|---:|---:|---|
| [1](../1-halldorsson-esa-25-diameter/) | 60 | Historical only |
| [2](../2-bohn-icalp-25-automata/) | 69 | Historical only |
| [3](../3-abate-cav-25-bisim/) | 30 | Historical only |
| [4](../4-ferreira-cav-26-automata/) | 20 | Historical only |
| [5](../5-yang-sat-25-counting/) | 15 | Retained |
| [6](../6-cari-esa-26-nfa/) | 4 | Historical only |
| [7](../7-kanellopoulos-soda-26-visits/) | 26 | Historical only |
| [8](../8-dalirrooyfard-sosa-26-mis/) | 1 | Retained |
| [9](../9-liu-soda-26-gray/) | 77 | Retained |
| [10](../10-assadi-stoc-25-paths/) | 48 | Historical only |
| [11](../11-pertseva-cav-25-smt/) | 37 | Historical only |
| [12](../12-chechik-icalp-26-stream/) | 8 | Retained |
| [13](../13-reinstadtler-esa-25-hypergraph/) | 5 | Retained |
| [14](../14-avni-cav-26-planning/) | 51 | Historical only |
| [15](../15-krapivin-sat-26-cnf/) | 7 | Historical only |
| [16](../16-kaplan-esa-26-catalytic/) | 70 | Retained |
| [17](../17-wang-neurips-25-stream/) | 24 | Retained |
| [18](../18-bansal-cav-25-mdp/) | 6 | Retained |
| [19](../19-ergen-esa-25-makespan/) | 44 | Retained |
| [20](../20-konrad-esa-26-matching/) | 3 | Historical only |
| [21](../21-duretlutz-cav-26-ltl/) | 31 | Historical only |
| [22](../22-laumen-cav-26-dfa/) | 10 | Retained |
| [23](../23-spork-cav-25-bisim/) | 75 | Historical only |

## Release checks

Run `python benchmark/check.py` from the release root in a compute allocation. It checks the slot sequence, unique IDs, titles and page links, required evidence fields, historical PDF paths, year split, venue cap and agreement with the Markdown index. The `--print-index` option writes the derived index to standard output. The checks are offline. A reviewer still needs to inspect the rendered box, confirm the theorem scope and repeat the external search when adding a paper.
