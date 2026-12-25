# Test Documentation

## Evaluation Dataset

We randomly select 23 theoretical computer science papers from top-tier conferences held in 2025 and 2026, such as CAV, SODA, ESA, NeurIPS, and SAT. Each paper presents an explicit algorithm and a theoretical analysis.


## Evaluation Setup

We used DeepSeek V4.1 Flash through OpenCode Go, Claude Opus 5.5 through Claude Code and GPT-6.3 Astra through Codex. For each paper, it randomly selects a model for formalization.  We requested `high` reasoning effort with 2 parallel agents per paper and kept the default context and output limits. 

## Evaluation Metrics

We count a paper as successfully formalized (Success ✅) if (i) a reviewer confirms that the Lean statement matches the selected result, (ii) Lean checks the proof without placeholders such as `sorry` or `admit` and (iii) the proof relies only on Lean’s standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). 
We say that a paper is Qualified ⚠️ if (ii) (iii) hold, but the reviewer judges the formalization to be weaker than the paper, and Refuted 🔍 if it disproved the formalization statement. We record the formalization status, elapsed time, tokens (in million), cost.

The tables below preserve the original experiment’s classifications, timings and costs. They exclude follow-up repairs and reviews.

## Original formalization results


| Paper | Venue | Formalized result | Status | Model | Active time (hh:mm:ss) | Tokens (M) | Cost (USD) | Proof rounds |
| :--- | :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| [Dalirrooyfard et al.](https://arxiv.org/abs/2604.01462v1) | SOSA 2026 | [Expected number of direct recursive calls per ordered edge is at most ½ for greedy MIS with a shared random order](8-dalirrooyfard-sosa-26-mis/lean/Formalization1DalirrooyfardSosa2/Model/Theorem.lean#L48) | Success ✅ | DeepSeek | 04:31:19 | 1.865 / 70.575 / 0.670 | 0.89 | 3 |
| [Konrad et al.](https://arxiv.org/abs/2607.07439v3) | ESA 2026 | [Approximation guarantee for bipartite matching](20-konrad-esa-26-matching/lean/Formalization3KonradEsa26Matchin/Model/Theorem.lean#L290) | Success ✅ | DeepSeek | 08:33:49 | 3.193 / 45.923 / 1.542 | 1.54 | 4 |
| [Reinstädtler et al.](https://arxiv.org/abs/2502.13636v2) | ESA 2025 | [Approximation guarantee for streaming hypergraph matching](13-reinstadtler-esa-25-hypergraph/lean/Formalization5ReinstadtlerEsa25H/Model/Theorem.lean#L120) | Success ✅ | DeepSeek | 03:33:38 | 1.221 / 19.149 / 0.623 | 0.61 | 2 |
| [Ferreira et al.](https://arxiv.org/abs/2605.07758v2) | CAV 2026 | [Correctness and minimality of returned weighted automata](4-ferreira-cav-26-automata/lean/Formalization20FerreiraCav26Auto/Model/Theorem.lean#L114) | Success ✅ | DeepSeek | 02:54:21 | 1.273 / 12.686 / 0.566 | 0.57 | 1 |
| [Abate et al.](https://arxiv.org/abs/2504.12246v2) | CAV 2025 | [After successful verification, label-preserving templates yield a bisimulation and a quotient preserving CTL* without next](3-abate-cav-25-bisim/lean/Formalization30AbateCav25Bisim/Model/Theorem.lean#L77) | Success ✅ | DeepSeek | 02:29:08 | 0.988 / 19.278 / 0.446 | 0.47 | 1 |
| [Pertseva et al.](https://arxiv.org/abs/2505.14998v1) | CAV 2025 | [Soundness of the multimodular integer calculus for closed derivations](11-pertseva-cav-25-smt/lean/Formalization37PertsevaCav25Smt/Model/Theorem.lean#L23) | Success ✅ | DeepSeek | 03:07:54 | 1.391 / 38.798 / 0.480 | 0.61 | 1 |
| [Halldórsson et al.](https://arxiv.org/abs/2505.16720v1) | ESA 2025 | [Coverage and retained-ball bound for Guarded Ball Cover](1-halldorsson-esa-25-diameter/lean/Formalization60HalldorssonEsa25D/Model/Theorem.lean#L104) | Success ✅ | DeepSeek | 07:47:32 | 4.234 / 42.055 / 1.612 | 1.73 | 4 |
| [Yang et al.](https://arxiv.org/abs/2506.05232v1) | SAT 2025 | [Exact counting for a variant of the PBMC algorithm](5-yang-sat-25-counting/lean/Formalization15YangSat25Counting/Model/Theorem.lean#L101) | Qualified ⚠️ | DeepSeek | 03:44:32 | 1.614 / 85.539 / 0.687 | 0.91 | 2 |
| [Ergen](https://arxiv.org/abs/2507.04016v2) | ESA 2025 | [A 5/3-competitive online makespan algorithm for two machines and two scenarios](19-ergen-esa-25-makespan/lean/Formalization44ErgenEsa25Makespa/Model/Theorem.lean#L9) | Success ✅ | DeepSeek | 02:47:27 | 0.994 / 15.649 / 0.546 | 0.52 | 2 |
| [Wang et al.](https://arxiv.org/abs/2601.10901v1) | NEURIPS 2025 | [Counterexample to the O(U) response bound when all scans count](17-wang-neurips-25-stream/lean/Formalization24WangNeurips25Stre/Model/Theorem.lean#L53) | Refuted 🔍 | DeepSeek | 01:20:16 | 0.934 / 18.091 / 0.316 | 0.38 | 0 |
| [Cari et al.](https://arxiv.org/abs/2607.06894v2) | ESA 2026 | [Automaton disambiguation and a quadratic bound for computing the common-future relation and partition oracle](6-cari-esa-26-nfa/lean/Formalization4CariEsa26Nfa/Model/Theorem.lean#L298) | Success ✅ | Opus | 06:26:10 | 2.984 / 26.487 / 0.571 | 42.03 | 8 |
| [Krapivin et al.](https://arxiv.org/abs/2603.28954v2) | SAT 2026 | [Propagation completeness and size bounds for an at-most-one encoding](15-krapivin-sat-26-cnf/lean/Formalization7KrapivinSat26Cnf/Model/Theorem.lean#L161) | Success ✅ | Opus | 03:19:30 | 2.421 / 29.803 / 0.650 | 43.22 | 1 |
| [Laumen et al.](https://arxiv.org/abs/2605.15294v1) | CAV 2026 | [Correctness and minimality of returned separating automata](22-laumen-cav-26-dfa/lean/Formalization10LaumenCav26Dfa/Model/Theorem.lean#L96) | Success ✅ | Opus | 01:49:18 | 0.963 / 8.557 / 0.235 | 14.12 | 1 |
| [Kanellopoulos et al.](https://arxiv.org/abs/2507.11681v4) | SODA 2026 | [Linear-time two-visit scheduling for sorted distinct deadlines](7-kanellopoulos-soda-26-visits/lean/Formalization26KanellopoulosSoda/Model/Theorem.lean#L91) | Success ✅ | Opus | 02:41:00 | 1.821 / 22.116 / 0.499 | 28.96 | 2 |
| [Kaplan et al.](https://arxiv.org/abs/2607.09475v1) | ESA 2026 | [Four-pass computation of frequency moments modulo q with catalytic memory](16-kaplan-esa-26-catalytic/lean/Formalization70KaplanEsa26Cataly/Model/Theorem.lean#L215) | Success ✅ | Opus | 02:18:12 | 1.727 / 14.186 / 0.345 | 23.54 | 1 |
| [Spork et al.](https://arxiv.org/abs/2505.15587v2) | CAV 2025 | [Properties of approximate bisimulation for continuous-time Markov chains](23-spork-cav-25-bisim/lean/Formalization75SporkCav25Bisim/Model/Theorem.lean#L63) | Success ✅ | Opus | 01:44:26 | 0.994 / 5.688 / 0.184 | 12.76 | 1 |
| [Liu et al.](https://arxiv.org/abs/2510.22662v1) | SODA 2026 | [Pivot Gray code for spanning trees of complete graphs](9-liu-soda-26-gray/lean/Formalization77LiuSoda26Gray/Model/Theorem.lean#L82) | Success ✅ | Opus | 02:54:04 | 1.690 / 37.847 / 0.709 | 35.28 | 2 |
| [Assadi et al.](https://arxiv.org/abs/2504.11256v1) | STOC 2025 | [Lower bound on the number of DAGs in exact distance-preserving covers with a limited number of added edges](10-assadi-stoc-25-paths/lean/Formalization48AssadiStoc25Paths/Model/Theorem.lean#L56) | Success ✅ | Astra | 02:30:07 | 1.440 / 54.947 / 0.180 | 40.69 | 1 |
| [Avni et al.](https://arxiv.org/abs/2605.13185v1) | CAV 2026 | [Nonexistence of a universal stochastic scheduler for compatible Büchi objectives](14-avni-cav-26-planning/lean/Formalization51AvniCav26Planning/Model/Theorem.lean#L30) | Success ✅ | Astra | 01:54:00 | 0.938 / 11.992 / 0.093 | 16.03 | 1 |
| [Duret-Lutz et al.](https://arxiv.org/abs/2605.12372v1) | CAV 2026 | [Correctness of obligation translation for a specified representative rule](21-duretlutz-cav-26-ltl/lean/Formalization31DuretlutzCav26Ltl/Model/Theorem.lean#L99) | Qualified ⚠️ | Astra | 03:41:16 | 1.727 / 35.767 / 0.186 | 35.55 | 3 |
| [Bansal et al.](https://arxiv.org/abs/2505.20748v2) | CAV 2025 | [Counterexample to INTERLEAVE when invalid recursive starts count as errors](18-bansal-cav-25-mdp/lean/Formalization6BansalCav25Mdp/Model/Theorem.lean#L27) | Refuted 🔍 | Astra | 02:13:11 | 1.233 / 20.941 / 0.106 | 22.46 | 1 |
| [Chechik et al.](https://arxiv.org/abs/2605.07644v1) | ICALP 2026 | [Counterexample to the all-degree coloring bound under downward rounding](12-chechik-icalp-26-stream/lean/Formalization8ChechikIcalp26Stre/Model/Theorem.lean#L57) | Refuted 🔍 | Astra | 00:55:57 | 0.601 / 10.226 / 0.076 | 11.94 | 0 |
| [Bohn et al.](https://arxiv.org/abs/2506.13197v1) | ICALP 2025 | [Counterexample to the polynomial witness bound for full saturation](2-bohn-icalp-25-automata/lean/Formalization69BohnIcalp25Automa/Analysis/DomainAudit.lean#L160) | Refuted 🔍 | Astra | 03:41:16 | 2.655 / 79.644 / 0.318 | 65.83 | 3 |



## Original aggregate results

| Model | Papers | Success ✅ / Qualified ⚠️ / Refuted 🔍 | Mean active time (hh:mm:ss) | Mean total tokens (M) | Mean cost (USD) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| DeepSeek | 10 | 8 / 1 / 1 | 04:42:32 | 38.37 | 0.92 |
| Opus | 7 | 7 / 0 / 0 | 03:01:49 | 22.93 | 28.56 |
| Astra | 6 | 2 / 1 / 3 | 02:12:04 | 34.80 | 28.36 |
| All models | 23 | 17 / 2 / 4 | 03:39:39 | 31.16 | 16.44 |