# Five papers formalized in Lean by DeepSeek and Claude Opus

We select 5 papers from top tier conference papers in TCS and formalize with DeepSeek-V4.1-Flash and Claude Opus 5.5
| ID | Paper | DeepSeek V4.1 Flash | Claude Opus 5.5 |
|---:|---|---|---|
| 1 | Abate | [Statement](1-abate-cav-25-bisim_deepseek/lean/Formalization30AbateCav25Bisim/Model/Theorem.lean) | [Statement](1-abate-cav-25-bisim_opus/lean/Formalization3AbateCav25Bisim/Model/Theorem.lean) |
| 2 | Dalirrooyfard | [Statement](2-dalirrooyfard-sosa-26-mis_deepseek/lean/Formalization1DalirrooyfardSosa2/Model/Theorem.lean) | [Statement](2-dalirrooyfard-sosa-26-mis_opus/lean/Formalization8DalirrooyfardSosa2/Model/Theorem.lean) |
| 3 | Pertseva | [Statement](3-pertseva-cav-25-smt_deepseek/lean/Formalization37PertsevaCav25Smt/Model/Theorem.lean) | [Statement](3-pertseva-cav-25-smt_opus/lean/Formalization11PertsevaCav25Smt/Model/Theorem.lean) |
| 4 | Reinstädtler | [Statement](4-reinstadtler-esa-25-hypergraph_deepseek/lean/Formalization5ReinstadtlerEsa25H/Model/Theorem.lean) | [Statement](4-reinstadtler-esa-25-hypergraph_opus/lean/Formalization13ReinstadtlerEsa25/Model/Theorem.lean) |
| 5 | Konrad | [Statement](5-konrad-esa-26-matching_deepseek/lean/Formalization3KonradEsa26Matchin/Model/Theorem.lean) | [Statement](5-konrad-esa-26-matching_opus/lean/Formalization20KonradEsa26Matchi/Model/Theorem.lean) |

## Original DeepSeek results
Each paper passes the formalization review, prints no error and only relies on standard axioms (`propext`, `Classical.choice` and `Quot.sound`). 


| ID | Paper | Venue | Formalized result | Status | Model | Active time (hh:mm:ss) | Tokens (M) | Cost (USD) | Proof rounds |
| ---: | :--- | :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| 1 | [Abate et al.](https://arxiv.org/abs/2504.12246v2) | CAV 2025 | [After successful verification, label-preserving templates yield a bisimulation and a quotient preserving CTL* without next](1-abate-cav-25-bisim_deepseek/lean/Formalization30AbateCav25Bisim/Model/Theorem.lean#L77) | Success ✅ | DeepSeek | 02:29:08 | 0.988 / 19.278 / 0.446 | 0.47 | 1 |
| 1 | [Abate et al.](https://arxiv.org/abs/2504.12246v2) | CAV 2025 | [After successful verification, label-preserving templates yield a bisimulation and a quotient preserving CTL* without next](1-abate-cav-25-bisim_opus/lean/Formalization3AbateCav25Bisim/Model/Theorem.lean#L93) | Success ✅ | Claude Opus 5.5 | 03:37:45 | 1.549 / 10.827 / 0.307 | 20.70 | 1 |
| 2 | [Dalirrooyfard et al.](https://arxiv.org/abs/2604.01462v1) | SOSA 2026 | [Expected number of direct recursive calls per ordered edge is at most ½ for greedy MIS with a shared random order](2-dalirrooyfard-sosa-26-mis_deepseek/lean/Formalization1DalirrooyfardSosa2/Model/Theorem.lean#L48) | Success ✅ | DeepSeek | 04:31:19 | 1.865 / 70.575 / 0.670 | 0.89 | 3 |
| 2 | [Dalirrooyfard et al.](https://arxiv.org/abs/2604.01462v1) | SOSA 2026 | [Expected number of direct recursive calls per ordered edge is at most ½ for greedy MIS with a shared random order](2-dalirrooyfard-sosa-26-mis_opus/lean/Formalization8DalirrooyfardSosa2/Model/Theorem.lean#L43) | Success ✅ | Claude Opus 5.5 | 03:43:26 | 1.173 / 14.038 / 0.258 | 17.35 | 1 |
| 3 | [Pertseva et al.](https://arxiv.org/abs/2505.14998v1) | CAV 2025 | [Soundness of the multimodular integer calculus for closed derivations](3-pertseva-cav-25-smt_deepseek/lean/Formalization37PertsevaCav25Smt/Model/Theorem.lean#L23) | Success ✅ | DeepSeek | 03:07:54 | 1.391 / 38.798 / 0.480 | 0.61 | 1 |
| 3 | [Pertseva et al.](https://arxiv.org/abs/2505.14998v1) | CAV 2025 | [Soundness of the multimodular integer calculus for closed derivations](3-pertseva-cav-25-smt_opus/lean/Formalization11PertsevaCav25Smt/Model/Theorem.lean#L42) | Success ✅ | Claude Opus 5.5 | 03:32:03 | 1.269 / 7.509 / 0.260 | 16.86 | 1 |
| 4 | [Reinstädtler et al.](https://arxiv.org/abs/2502.13636v2) | ESA 2025 | [Approximation guarantee for streaming hypergraph matching](4-reinstadtler-esa-25-hypergraph_deepseek/lean/Formalization5ReinstadtlerEsa25H/Model/Theorem.lean#L120) | Success ✅ | DeepSeek | 03:33:38 | 1.221 / 19.149 / 0.623 | 0.61 | 2 |
| 4 | [Reinstädtler et al.](https://arxiv.org/abs/2502.13636v2) | ESA 2025 | [Approximation guarantee for streaming hypergraph matching](4-reinstadtler-esa-25-hypergraph_opus/lean/Formalization13ReinstadtlerEsa25/Model/Theorem.lean#L112) | Success ✅ | Claude Opus 5.5 | 03:43:04 | 1.915 / 8.875 / 0.274 | 22.57 | 1 |
| 5 | [Konrad et al.](https://arxiv.org/abs/2607.07439v3) | ESA 2026 | [Approximation guarantee for bipartite matching](5-konrad-esa-26-matching_deepseek/lean/Formalization3KonradEsa26Matchin/Model/Theorem.lean#L290) | Success ✅ | DeepSeek | 08:33:49 | 3.193 / 45.923 / 1.542 | 1.54 | 4 |
| 5 | [Konrad et al.](https://arxiv.org/abs/2607.07439v3) | ESA 2026 | [Approximation guarantee for bipartite matching](5-konrad-esa-26-matching_opus/lean/Formalization20KonradEsa26Matchi/Model/Theorem.lean#L86) | Success ✅ | Claude Opus 5.5 | 03:44:21 | 1.179 / 9.547 / 0.318 | 17.70 | 1 |

| Model | Mean active time (hh:mm:ss) | Mean total tokens (M) | Mean cost (USD) |
| :--- | ---: | ---: | ---: |
| DeepSeek V4.1 Flash | 04:27:10 | 41.23 | 0.82 |
| Claude Opus 5.5 | 03:40:08 | 11.86 | 19.04 |
