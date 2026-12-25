import Formalization5ReinstadtlerEsa25H.Model.Prior
import Formalization5ReinstadtlerEsa25H.Model.Program
import Formalization5ReinstadtlerEsa25H.Meta.ModelClosure
import Formalization5ReinstadtlerEsa25H.Analysis.MatchingProof
import Formalization5ReinstadtlerEsa25H.Analysis.QualityProof
import Formalization5ReinstadtlerEsa25H.Analysis.TheoremProof

/-!
# `Formalization5ReinstadtlerEsa25H.Model.Theorem`

The audit surface of the paper's quality lemma for `SwapSet` (Algorithm
`alg:simple:stackless`, paper.tex:467-494), stated in appendix section
`sec:stackless:quality` at paper.tex:698-706 with its proof at paper.tex:707-759.
This file states the result and its two independent claims; the proofs live in
`Analysis/` and are only named here.

## The paper's statement, and its explicit witness

The paper's lemma only asserts the existence of a function `f(alpha, d)` with
`W(M) ≥ f(alpha, d) · W(M*)`; since `f = 0` satisfies this, the lemma as
printed is vacuous.  The intended constant is written out in the appendix
preamble (paper.tex:695) and in the final display (paper.tex:752-754), and this
value gives a positive witness for the printed function.  The headline therefore states

`W(Mstar) ≤ (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) * W(M)`

for **every** matching `Mstar` of stream edges, not only for an optimal one.
The universal form implies the paper's optimal-matching instance and avoids
constructing an argmax.  The direction is `W(Mstar) ≤ c · W(M)`; there is no
existential over `f` and no division by `W(M)`, so the empty stream is allowed
and reads `0 ≤ 0`.

## Inputs and hypotheses

Input conventions: `1 ≤ d`, `0 < alpha`, every hyperedge nonempty,
every hyperedge has at most `d` vertices, every weight is strictly positive,
and the stream is duplicate-free.  `V` and `I` are arbitrary types with
decidable equality; no `Fintype V`, `Fintype I`, `stream ≠ []`, `0 < W(M)` or
`Mstar` optimality is assumed.  The paper's `d` is the maximum hyperedge size;
the formalization uses the upper bound `card(edge i) ≤ d`, which is all the
proof needs (and, since the constant is increasing in `d` for `alpha > 0`, it
cannot overstate the claim).

## What is represented, and what is not

* `M := (run edge wt alpha stream).M` is the paper's returned matching
  `⋃_v B_v`; the per-vertex array `B` is modelled by `M`.
  `Program.SwapSet edge wt alpha stream` is definitionally this same `M`, and
  the program exposes it as the returned value; the theorem writes the run
  projection directly so the statement and the run history `D` share one term.
* The paper's trails `C_i(e)`, `T(e)` and its charging scheme are **not**
  formalized.  The paper's charging case split at paper.tex:732-733 can miss an
  optimal edge that is inserted and later replaced if S denotes the final matching, and the reduction at
  paper.tex:744-746 cuts a trail edge with `t ∩ e`, which can be empty; the
  shared vertex must come from the edge that replaced `t`.  The proof will use
  instead two invariants over streams: `alpha * W(D) ≤ W(M)` and a seen-`M*`
  weight bound with the vertex set `A` of the seen `M*` edges.  These are proof
  obligations, not extra hypotheses of the headline.
* The paper's `O(n)` space and `O(d |E|)` work bounds (paper.tex:510-513) and
  the optimisation `alpha = √((d-1)/d)` (paper.tex:758) are outside this
  target.  No cost currency, randomness, probability monad or machine model is
  introduced; `alpha` remains an arbitrary positive real and the constant is
  the unoptimised `(1 + alpha) * ((d - 1)/alpha + d)`.

## Correspondence ledger

| Paper | Lean |
| --- | --- |
| `H = (V, E, W)` (paper.tex:165-167) | `edge : I → Finset V`, `wt : I → ℝ`, `1 ≤ d`, `card(edge i) ≤ d` |
| `W(M) := ∑_{e∈M} W(e)` (paper.tex:173) | `W wt M` |
| `SwapSet` (paper.tex:467-494) | `Program.run`, `Program.SwapSet` |
| returned `M` (paper.tex:490) | `(run edge wt alpha stream).M`, definitionally `SwapSet edge wt alpha stream` |
| lemma `sec:stackless:quality` (paper.tex:698-706) | `formalization5reinstadtleresa25h_correct_matching`, `formalization5reinstadtleresa25h_correct_quality`, capstone `formalization5reinstadtleresa25h_main` |
| constant (paper.tex:695, 752-754) | `(1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ))` |
-/

set_option autoImplicit false

namespace Formalization5ReinstadtlerEsa25H

open Program

/-- The first claim: the matching returned by `SwapSet` on a duplicate-free
stream is a matching of stream edges.  It is contained in the indices of the
stream and its edges are pairwise vertex-disjoint (paper.tex:490-491 with the
matching definition at paper.tex:172). -/
theorem formalization5reinstadtleresa25h_correct_matching
    (hprior : Prior) {V I : Type} [DecidableEq V] [DecidableEq I]
    (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha)
    (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d)
    (wt : I → ℝ) (hw : ∀ i, 0 < wt i)
    (stream : List I) (hstream : stream.Nodup) :
    IsMatchingOfStream edge stream (run edge wt alpha stream).M := by
    exact Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_correct_matching_proof hprior (V := V) (I := I) d hd alpha halpha edge hne hcard wt hw stream hstream

/-- The second claim, the paper's quality lemma with the constant written out:
every matching `Mstar` of stream edges has weight at most
`(1 + alpha) * (((d : ℝ) - 1) / alpha + d)` times the weight of the matching
returned by `SwapSet` (paper.tex:698-706; constant from paper.tex:695 and
paper.tex:752-754; explicit witness from the appendix preamble).  The
companion matching property of `Mstar` is part of the hypothesis. -/
theorem formalization5reinstadtleresa25h_correct_quality
    (hprior : Prior) {V I : Type} [DecidableEq V] [DecidableEq I]
    (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha)
    (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d)
    (wt : I → ℝ) (hw : ∀ i, 0 < wt i)
    (stream : List I) (hstream : stream.Nodup) :
    ∀ Mstar : Finset I,
      IsMatchingOfStream edge stream Mstar →
        W wt Mstar ≤
          (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) *
            W wt (run edge wt alpha stream).M := by
    exact Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_correct_quality_proof hprior (V := V) (I := I) d hd alpha halpha edge hne hcard wt hw stream hstream

/-- The paper's quality lemma for `SwapSet`, as the conjunction of the returned
matching's structural correctness and the explicit weight bound.  The two parts
above are exactly the two headline claims; this capstone is their assembly. -/
theorem formalization5reinstadtleresa25h_main
    (hprior : Prior) {V I : Type} [DecidableEq V] [DecidableEq I]
    (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha)
    (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d)
    (wt : I → ℝ) (hw : ∀ i, 0 < wt i)
    (stream : List I) (hstream : stream.Nodup) :
    IsMatchingOfStream edge stream (run edge wt alpha stream).M ∧
      ∀ Mstar : Finset I,
        IsMatchingOfStream edge stream Mstar →
          W wt Mstar ≤
            (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) *
              W wt (run edge wt alpha stream).M :=
  Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_main_proof
    hprior (V := V) (I := I) d hd alpha halpha edge hne hcard wt hw stream hstream

end Formalization5ReinstadtlerEsa25H

-- The statement of the capstone lives entirely inside `Model/`.
#modelClosureOfType Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main

-- Nothing under `Model/` is defined there but unreachable from the headline
-- declarations (the two parts and their capstone) together with the program's
-- advertised return value `SwapSet` (which is definitionally the `M` in the
-- weight bound).
#surplusIn Formalization5ReinstadtlerEsa25H.Model from Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main
    Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_correct_matching
    Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_correct_quality
    Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main
    Formalization5ReinstadtlerEsa25H.Program.SwapSet

-- The axiom profile of the headline.  The proofs of the two parts are the
-- remaining `Analysis/` obligations; this command currently reports `sorryAx`.
#print axioms Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main
