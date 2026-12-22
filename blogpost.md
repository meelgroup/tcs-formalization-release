# Formalizing research papers with open models

Tex2Lean now enables open-weight model through OpenCode Go subscription or connect to a locally deployed model. 

What can you formalize for 61 cents? In one run with DeepSeek V4.1 Flash, Tex2Lean proved the soundness theorem from [Pertseva et al.’s *Integer Reasoning Modulo Different Constants in SMT* (CAV 2025)](https://arxiv.org/abs/2505.14998v1). The theorem tells us when a solver’s deductions rule out every integer solution.

## Why every branch matters

Can an integer square leave a remainder of 2 when divided by 4? In symbols, does any integer satisfy **x² ≡ 2 (mod 4)**?

- If x is even, write x = 2k. Then x² = 4k² ≡ 0 (mod 4).
- If x is odd, write x = 2k + 1. Then x² = 4k(k + 1) + 1 ≡ 1 (mod 4).

Neither branch gives a remainder of 2. The proof works because the two branches cover **every** integer.

Pertseva et al. formalize this style of reasoning as a system of deduction rules. For a well-formed configuration C of encoded constraints, we can summarize their soundness theorem in one line.

> ClosedTree(C) ⇒ ¬(∃ σ, σ satisfies C)

Here σ assigns an integer to each variable. If every deduction follows the rules and every branch closes in a contradiction, no such assignment satisfies C.

Here are the key lines from the [Lean theorem](https://github.com/meelgroup/tcs-formalization-release/blob/3112c162a2b39a5d64b380c61edcbd7d3005e70a/11-pertseva-cav-25-smt/lean/Formalization37PertsevaCav25Smt/Model/Theorem.lean#L23-L26).

```lean
    {X : Type} (C : Config X) (hC : ValidConfig C)
    (hT : ClosedTree (Node.config C)) : ¬ Satisfiable C := by
```

The hypothesis `hC` says that the configuration is well formed. The hypothesis `hT` supplies a closed deduction tree. Its [Lean definition](https://github.com/meelgroup/tcs-formalization-release/blob/3112c162a2b39a5d64b380c61edcbd7d3005e70a/11-pertseva-cav-25-smt/lean/Formalization37PertsevaCav25Smt/Model/Prelude.lean#L414-L419) requires a valid rule at each step and a closed tree for **every** child. Look for `∀ d ∈ children, ClosedTree d`. In the example above, proving only the even case would leave the odd branch open.

## What the runs cost

The soundness proof took 3 hours and 8 minutes of active time with a cost of $0.61 using OpenCode Go API. A second DeepSeek run cost the same and took 3 hours and 34 minutes. That run proved an approximation guarantee from [Reinstädtler et al.’s ESA 2025 paper](https://arxiv.org/abs/2502.13636v2). As weighted hyperedges arrive in a stream, the algorithm can swap out previous choices.

Let M be the matching returned by the algorithm and W(M) its total weight. Suppose each hyperedge has positive weight, contains between 1 and d vertices, and appears only once in the stream. For a swap parameter α > 0, the [Lean proof](https://github.com/meelgroup/tcs-formalization-release/blob/3112c162a2b39a5d64b380c61edcbd7d3005e70a/13-reinstadtler-esa-25-hypergraph/lean/Formalization5ReinstadtlerEsa25H/Model/Theorem.lean#L120-L134) establishes the following bound for **every** feasible matching M* in the stream.

> W(M*) ≤ (1 + α) · (d + (d − 1)/α) · W(M)

Choose M* to be an optimal matching. For example, with d = 2 and α = 1, the factor is 2 · (2 + 1) = 6. The algorithm therefore retains at least one sixth of the optimal weight.

Our [collection of 23 case studies](https://github.com/meelgroup/tcs-formalization-release) includes 16 papers for which Lean checked a proof and the reviewer accepted the match to the selected main result. Seven of those proofs used DeepSeek V4.1 Flash, and rest of them used Claude Opus 5.5 and GPT-6.3 Astra. 

## Try it with your own paper

Install OpenCode on the machine where the Tex2Lean extension runs. In VS Code, open the folder containing your LaTeX sources and choose how you want to run the model.

**OpenCode Subscription.** Make your `OPENCODE_API_KEY` available to the extension host. In **Connect a model**, choose **OpenCode Go** and select a model and reasoning effort. We used high effort for the DeepSeek examples above.

**Self-hosted.** In the Tex2Lean sidebar, open **Settings → Run access** and choose **Local / self-hosted model via OpenCode**. Enter your OpenAI-compatible server address url and select **Connect**. Use **Test generation** to confirm the server can answer a prompt. With Remote SSH, the server must be reachable from the remote host.

Finally, scan the paper and pick one theorem that you want to prove. 

[Follow the VS Code tutorial](https://www.tex2lean.com/tutorial.html) · [Use the CLI](https://www.tex2lean.com/cli.html)
