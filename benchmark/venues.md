# Venue balance · 20 December 2026

[Browse the current benchmark](index.md) · [Review the earlier box screening](changes.md)

## Selection method

The baseline at `15f73df` had 26 ESA papers and 25 ICALP papers. I capped each conference at 13 across both years, matching the previous counts for STOC and SODA. This is the smallest change that achieves that cap. ESA needed 13 removals and ICALP needed 12. All 25 outgoing papers were previous additions. They remain eligible under the algorithm-box rule and are listed below as alternatives.

I selected 14 papers from 2025 and 11 from 2026, replacing eight from 2025 and 17 from 2026. This brings the split from 44/56 to 50/50. All 60 original candidates in the previous manifest remain, including the ten papers also represented in the historical experiment. The historical results apply only to the targets evaluated at the time.

| Venue | Before | Current 2025 | Current 2026 | Current total |
|---|---:|---:|---:|---:|
| ESA | 26 | 10 | 3 | 13 |
| ICALP | 25 | 7 | 6 | 13 |
| STOC | 13 | 4 | 9 | 13 |
| SODA | 13 | 3 | 10 | 13 |
| FOCS | 10 | 5 | 5 | 10 |
| SAT | 5 | 2 | 7 | 9 |
| NEURIPS | 4 | 8 | 0 | 8 |
| SoCG | 0 | 4 | 3 | 7 |
| COLT | 0 | 3 | 2 | 5 |
| ICML | 0 | 2 | 3 | 5 |
| CAV | 3 | 2 | 1 | 3 |
| SOSA | 1 | 0 | 1 | 1 |
| **Total** | **100** | **50** | **50** | **100** |

## Evidence and limitations

I used the publisher versions in [SoCG 2025](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-332), [SoCG 2026](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-367), [SAT 2025](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-341), [SAT 2026](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-377), [COLT 2025](https://proceedings.mlr.press/v291/), [COLT 2026](https://proceedings.mlr.press/v336/), [ICML 2025](https://proceedings.mlr.press/v267/), [ICML 2026](https://proceedings.mlr.press/v306/) and [NeurIPS 2025](https://proceedings.neurips.cc/paper_files/paper/2025). Each incoming paper has a visible ruled procedure and a stated guarantee. The new-paper links below open the selected PDF pages. See [papers.csv](papers.csv) for theorem locations and exact target scopes.

I compared arXiv IDs and normalized titles against the [catalogs in the screening audit](README.md#external-formalization-screen--20-december-2026), searched the web for paper-specific formalizations, and screened the texts for proof-assistant mentions. Two examples excluded at this stage are [Optimal Online Bookmaking](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.16253) and [A General Framework for Dynamic Consistent Submodular Maximization](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.04946). No external formalization was confirmed for the selected additions as of the screening date.

The cap controls venue concentration. The new papers add computational geometry, satisfiability, learning theory and algorithmic machine learning. The collection is still purposively selected, with different topics and proof difficulty across venues. Report results by venue alongside overall results. The swaps below reuse slot identifiers and do not imply matched difficulty.

## Changes from 15f73df

| Slot | Outgoing paper | Previous venue | Incoming algorithm box | New venue | Result |
|---:|---|---|---|---|---|
| 2 | [Testing Sumsets Is Hard](https://doi.org/10.4230/LIPIcs.ESA.2025.14) | ESA 2025 | [Extending CDCL to Disjunctions of Parity Equations](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/LIPIcs.SAT.2026.5/LIPIcs.SAT.2026.5.pdf#page=6) | SAT 2026 | Theorem 4.10 |
| 22 | [Instance Optimal and Universally Optimal Bounds for Imprecise Pareto Fronts](https://doi.org/10.4230/LIPIcs.ESA.2026.106) | ESA 2026 | [Single-Source Shortest Path Problem in Weighted Disk Graphs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.7/LIPIcs.SoCG.2025.7.pdf#page=5) | SoCG 2025 | Lemma 7 |
| 26 | [A Faster Parametric Search for the Integral Quickest Transshipment Problem](https://doi.org/10.4230/LIPIcs.ESA.2025.112) | ESA 2025 | [Online Convex Optimization with a Separation Oracle](https://raw.githubusercontent.com/mlresearch/v291/main/assets/mhammedi25a/mhammedi25a.pdf#page=5) | COLT 2025 | Lemma 2.2 |
| 30 | [The Complexity of Bisimilarity and Model Checking in Finitary Diagrams](https://doi.org/10.4230/LIPIcs.ICALP.2026.166) | ICALP 2026 | [On Knowledge Compilation for Two-Variable First-Order Logic](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/LIPIcs.SAT.2026.26/LIPIcs.SAT.2026.26.pdf#page=9) | SAT 2026 | Theorem 24 |
| 31 | [A Constant-Factor Approximation for Continuous Dynamic Time Warping in 2D](https://doi.org/10.4230/LIPIcs.ICALP.2026.47) | ICALP 2026 | [On Computing the (Exact) Fréchet Distance with a Frog](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.35/LIPIcs.SoCG.2026.35.pdf#page=7) | SoCG 2026 | Theorem 5 |
| 32 | [A Scalable and Unified Framework to Weighted Rank Aggregation](https://doi.org/10.4230/LIPIcs.ICALP.2026.49) | ICALP 2026 | [Corporate Needs You to Find the Difference: Revisiting Submodular and Supermodular Ratio Optimization Problems](https://proceedings.neurips.cc/paper_files/paper/2025/file/b676cbd80be73a4a7af178f12035a801-Paper-Conference.pdf#page=29) | NEURIPS 2025 | Theorem 15 |
| 34 | [Sublinear Algorithms for Estimating Single-Linkage Clustering Costs](https://doi.org/10.4230/LIPIcs.ESA.2026.86) | ESA 2026 | [A Distribution Testing Approach to Clustering Distributions](https://raw.githubusercontent.com/mlresearch/v336/main/assets/kumar26a/kumar26a.pdf#page=19) | COLT 2026 | Lemma 2 |
| 37 | [Near-Optimal Differentially Private Graph Algorithms via the Multidimensional AboveThreshold Mechanism](https://doi.org/10.4230/LIPIcs.ESA.2025.91) | ESA 2025 | [Differentially Private Submodular Maximization with a Knapsack Constraint](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zadicario26a/zadicario26a.pdf#page=8) | ICML 2026 | Lemma 6.3 |
| 40 | [Computing the (k+2)-Edge-Connected Components in k-Edge-Connected Digraphs in Subquadratic Time](https://doi.org/10.4230/LIPIcs.ICALP.2026.95) | ICALP 2026 | [Backtrackable Inprocessing](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/LIPIcs.SAT.2026.27/LIPIcs.SAT.2026.27.pdf#page=9) | SAT 2026 | Lemma 19 |
| 45 | [Faster and Simpler Greedy Algorithm for k-Median and k-Means](https://doi.org/10.4230/LIPIcs.ICALP.2026.84) | ICALP 2026 | [Modified K-means Algorithm with Local Optimality Guarantees](https://raw.githubusercontent.com/mlresearch/v267/main/assets/li25bt/li25bt.pdf#page=6) | ICML 2025 | Theorem 4.4 |
| 46 | [Max-Distance Sparsification for Diversification and Clustering](https://doi.org/10.4230/LIPIcs.ESA.2025.46) | ESA 2025 | [Approximation Preserving Coresets](https://raw.githubusercontent.com/mlresearch/v306/main/assets/prabhu26a/prabhu26a.pdf#page=6) | ICML 2026 | Lemma 3.4 |
| 48 | [Revisiting Diameter in Directed Graphs](https://doi.org/10.4230/LIPIcs.ESA.2026.59) | ESA 2026 | [Efficient Near-Optimal Algorithm for Online Shortest Paths in Directed Acyclic Graphs with Bandit Feedback Against Adaptive Adversaries](https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25a/maiti25a.pdf#page=24) | COLT 2025 | Theorem 21 |
| 62 | [Simultaneously Approximating All Norms for Massively Parallel Correlation Clustering](https://doi.org/10.4230/LIPIcs.ICALP.2025.40) | ICALP 2025 | [An Asymptotically Optimal Approximation Algorithm for Multiobjective Submodular Maximization at Scale](https://raw.githubusercontent.com/mlresearch/v267/main/assets/spaeh25a/spaeh25a.pdf#page=3) | ICML 2025 | Lemma 4.4 |
| 64 | [Time Series Decomposition Using the Fréchet Distance](https://doi.org/10.4230/LIPIcs.ESA.2026.96) | ESA 2026 | [Fréchet Distance in the Imbalanced Case](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.17/LIPIcs.SoCG.2026.17.pdf#page=9) | SoCG 2026 | Lemma 12 |
| 69 | [Local Computation Algorithms for (Minimum) Spanning Trees on Expander Graphs](https://doi.org/10.4230/LIPIcs.ICALP.2026.147) | ICALP 2026 | [Learning-Augmented Online Bipartite Fractional Matching](https://proceedings.neurips.cc/paper_files/paper/2025/file/0b8705a611ed1ce19cdb759031078705-Paper-Conference.pdf#page=16) | NEURIPS 2025 | Theorem 1 |
| 72 | [Drainability and Fillability of Polyominoes in Diverse Models of Global Control](https://doi.org/10.4230/LIPIcs.ICALP.2025.74) | ICALP 2025 | [Unlabeled Multi-Robot Motion Planning with Improved Separation Trade-Offs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.43/LIPIcs.SoCG.2026.43.pdf#page=11) | SoCG 2026 | Theorem 8 |
| 73 | [When Does Sparsity Help for k-Independent Set in Hypergraphs and Other Boolean CSPs?](https://doi.org/10.4230/LIPIcs.ICALP.2026.94) | ICALP 2026 | [Random Local Access for Sampling k-SAT Solutions](https://drops.dagstuhl.de/storage/00lipics/lipics-vol341-sat2025/LIPIcs.SAT.2025.13/LIPIcs.SAT.2025.13.pdf#page=8) | SAT 2025 | Theorem 24 |
| 76 | [Randomized Binary and Tree Search Under Pressure](https://doi.org/10.4230/LIPIcs.ICALP.2025.41) | ICALP 2025 | [Online Convex Optimization with Sublinear Noisy Probes](https://raw.githubusercontent.com/mlresearch/v336/main/assets/di-gregorio26a/di-gregorio26a.pdf#page=7) | COLT 2026 | Theorem 2 |
| 78 | [Optimal Enumeration of Eulerian Trails in Directed Graphs](https://doi.org/10.4230/LIPIcs.ESA.2026.60) | ESA 2026 | [Adapting to Stochastic and Adversarial Losses in Episodic MDPs with Aggregate Bandit Feedback](https://proceedings.neurips.cc/paper_files/paper/2025/file/0a50497b94c379b16dfb9b0c959a708e-Paper-Conference.pdf#page=10) | NEURIPS 2025 | Theorem 3 |
| 81 | [Subtrajectory Clustering and Coverage Maximization in Cubic Time, or Better](https://doi.org/10.4230/LIPIcs.ESA.2025.12) | ESA 2025 | [Tracking the Persistence of Harmonic Chains: Barcode and Stability](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.58/LIPIcs.SoCG.2025.58.pdf#page=9) | SoCG 2025 | Theorem 15 |
| 86 | [Optimal Parallel Basis Finding in Graphic and Related Matroids](https://doi.org/10.4230/LIPIcs.ICALP.2026.125) | ICALP 2026 | [Matroid Algorithms Under Size-Sensitive Independence Oracles](https://raw.githubusercontent.com/mlresearch/v306/main/assets/banihashem26d/banihashem26d.pdf#page=6) | ICML 2026 | Theorem 1.2 |
| 87 | [On the Complexity of Multipacking](https://doi.org/10.4230/LIPIcs.ESA.2026.152) | ESA 2026 | [Persistent (Co)Homology in Matrix Multiplication Time](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.68/LIPIcs.SoCG.2025.68.pdf#page=6) | SoCG 2025 | Theorem 10 |
| 89 | [Bicriteria Polygon Aggregation with Arbitrary Shapes](https://doi.org/10.4230/LIPIcs.ESA.2026.11) | ESA 2026 | [Geometric Spanners of Bounded Tree-Width](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.26/LIPIcs.SoCG.2025.26.pdf#page=4) | SoCG 2025 | Lemma 10 |
| 96 | [On the Adversarial Robustness of Online Importance Sampling](https://doi.org/10.4230/LIPIcs.ESA.2026.113) | ESA 2026 | [A Unified Approach to Submodular Maximization Under Noise](https://proceedings.neurips.cc/paper_files/paper/2025/file/f3064f7a0ca2328ecb41a3aef6177d68-Paper-Conference.pdf#page=6) | NEURIPS 2025 | Theorem 3.4 |
| 99 | [Competitive Bundle Trading](https://doi.org/10.4230/LIPIcs.ICALP.2026.17) | ICALP 2026 | [Capacity-Constrained Online Learning with Delays: Scheduling Frameworks and Regret Trade-offs](https://raw.githubusercontent.com/mlresearch/v291/main/assets/ryabchenko25a/ryabchenko25a.pdf#page=9) | COLT 2025 | Theorem 2 |
