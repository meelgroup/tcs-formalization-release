import Mathlib.Data.Finset.Dedup
import Mathlib.Basic.Real.Basic
import Formalization13ReinstadtlerEsa25.Model.Prior
import Formalization13ReinstadtlerEsa25.Model.Prelude
import Formalization13ReinstadtlerEsa25.Model.Program
import Formalization13ReinstadtlerEsa25.Model.Run
import Formalization13ReinstadtlerEsa25.Meta.ModelClosure
import Formalization13ReinstadtlerEsa25.Analysis.MatchingValidity
import Formalization13ReinstadtlerEsa25.Analysis.WeightBound

/-!
# Lemma `experiment:swap`: SwapSet returns a matching with an explicit weight guarantee

Paper: Appendix A, "Quality Guarantee for SwapSet", Lemma `experiment:swap`
(target.tex:698-706). The explicit constant is taken from target.tex:695 and
target.tex:751-755.

> Let `d` be the maximum hyperedge size of `H`, `M` the matching returned by the
> Greedy Swapping Algorithm (Algorithm `alg:simple:stackless`), and `M*` an optimal
> matching. Then `W(M) ≥ f(α,d)·W(M*)`.

## What is stated

Fix a finite vertex type `V`, hyperedges `E`, weights `w` that are positive on
`E`, nonempty hyperedges, `α > 0`, and **every** arrival order `σ` that lists `E`
exactly once. Let `M := Program.swapSet Finset.toList α w σ` be the run of SwapSet
over the reals. Then:

1. `experiment_swap_isMatching`: `M` is a matching of `E`.
2. `experiment_swap_weight`: **every** matching `M'` of `E` satisfies
   `W(M') ≤ (1+α)·((d-1)/α + d)·W(M)`, where `d = rank E` and `d - 1` is computed
   in `ℝ`.

`experiment_swap` is the conjunction of the two.

## Correspondence ledger

* `H = (V, E, W)` (target.tex:165-167) → `{V} [Fintype V] [DecidableEq V]`, `E`, `w`.
* `W : E → ℝ_{>0}` (target.tex:166) → `hw`.
* `d` (target.tex:167, 699) → `rank E`.
* `α` with `α > 0` (target.tex:695; target.tex:517 says that "for `α = 0` the
  algorithm has no guarantee") → `α`, `hα`.
* The stream: "for `e ∈ E` in arbitrary order" (target.tex:476, 186-187) →
  `σ` and `hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E`, universally quantified.
* `M` (target.tex:699) → `Program.swapSet (fun s => s.toList) α w σ`. The inner
  loops `for v ∈ e` and `for w ∈ B_v` are enumerated by `Finset.toList`.
* `M*` "an optimal matching" → any `M'` with `IsMatching E M'`.
* `W(·)` (target.tex:173) → `setWeight w`.

## Decisions taken by the model (not author approvals)

1. **Added hypothesis `hne : ∀ e ∈ E, e.Nonempty`.** The paper never excludes
   empty hyperedges, and allowing an empty edge can falsify the weight bound. Counterexample:
   `V = {a}`, `E = {∅, {a}}`, `W ≡ 1`, `0 < α < 1`, either arrival order. `∅` is
   accepted (`Φ = 0`) but stored at no vertex, so `M = {{a}}` and `W(M) = 1`.
   `M* = {∅, {a}}` is a matching with `W(M*) = 2`, and `d = 1` gives the factor
   `1 + α < 2`. `IsMatching` still allows `∅`, so the comparison domain is the
   paper's. Analysis.MatchingValidity.empty_edge_counterexample proves the
   obstruction in Lean. Analysis.MatchingValidity.swapSet_enumeration proves
   the output is unchanged for every duplicate-free enumeration of each edge. The matching-validity part does not take
   `hne`, `hw` or `hα`.
2. **Explicit constant.** The lemma as written only says that `f(α,d)` "depends
   only on `α` and `d`". That is vacuous, since `f = 0` works. Following the
   author's instruction ("the explicit weight bound"), the statement uses the
   appendix constant `f(α,d) = 1/((1+α)((d-1)/α + d))` (target.tex:695, 751-755),
   in multiplicative form. No `d ≥ 1` guard is needed: when `E = ∅` both sides
   are `0`.
3. **"`1/f(α,d)`-approximate" (target.tex:704-705)** uses the reciprocal
   convention, which contradicts the paper's own ratio convention
   (target.tex:192-196). Only the inequality is formalized.
4. **Proof repairs (for `Analysis/`, not this surface).** The paper's step "the
   charges for `t ∈ T(e)` are reduced to `d-1`" (target.tex:741-746) is justified
   only at vertices of `t ∩ e`. Its charging scheme also omits `M*`-edges that
   were accepted and later displaced. Analysis/WeightBound.lean uses a potential argument to establish
   the inequality directly. None of this changes the statement.

`hprior : Prior` comes first. `Prior` is currently empty: the proof borrows no
result from prior work.
-/

set_option autoImplicit false

namespace Formalization13ReinstadtlerEsa25

/-- **Lemma `experiment:swap`, matching validity** (target.tex:699, 498, 504).
The set returned by SwapSet is a matching of `E`, for every `α`, every weight
function and every arrival order of `E`. -/
theorem experiment_swap_isMatching (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (α : ℝ) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) :
    IsMatching E (Program.swapSet (fun s : Finset V => s.toList) α w σ) := by
    exact Formalization13ReinstadtlerEsa25.Analysis.experiment_swap_isMatching_proof hprior (V := V) E w α σ hσ

/-- **Lemma `experiment:swap`, explicit weight bound** (target.tex:698-706, with
`f` from target.tex:695 and 751-755). For every matching `M'` of `E`,
`W(M') ≤ (1+α)((d-1)/α + d) · W(M)`, where `M` is the SwapSet output and
`d = rank E`. -/
theorem experiment_swap_weight (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (hne : ∀ e ∈ E, e.Nonempty) (α : ℝ) (hα : 0 < α) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) :
    ∀ M' : Finset (Finset V), IsMatching E M' →
      setWeight w M' ≤ (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
        setWeight w (Program.swapSet (fun s : Finset V => s.toList) α w σ) := by
    exact Formalization13ReinstadtlerEsa25.Analysis.experiment_swap_weight_proof hprior (V := V) E w hw hne α hα σ hσ

/-- **Lemma `experiment:swap`** (target.tex:698-706). SwapSet returns a matching
`M` of `E`, and every matching `M'` of `E` satisfies
`W(M') ≤ (1+α)((d-1)/α + d) · W(M)`. This holds for every arrival order of `E`. -/
theorem experiment_swap (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (hne : ∀ e ∈ E, e.Nonempty) (α : ℝ) (hα : 0 < α) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) :
    IsMatching E (Program.swapSet (fun s : Finset V => s.toList) α w σ) ∧
      ∀ M' : Finset (Finset V), IsMatching E M' →
        setWeight w M' ≤ (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
          setWeight w (Program.swapSet (fun s : Finset V => s.toList) α w σ) :=
  ⟨experiment_swap_isMatching hprior E w α σ hσ,
    experiment_swap_weight hprior E w hw hne α hα σ hσ⟩

end Formalization13ReinstadtlerEsa25

#modelClosureOfType Formalization13ReinstadtlerEsa25.experiment_swap
#print axioms Formalization13ReinstadtlerEsa25.experiment_swap

#surplusIn Formalization13ReinstadtlerEsa25.Model from Formalization13ReinstadtlerEsa25.experiment_swap
