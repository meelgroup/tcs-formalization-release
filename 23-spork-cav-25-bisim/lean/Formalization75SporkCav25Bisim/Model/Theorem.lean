import Mathlib.Order.Bounds.Defs
import Formalization75SporkCav25Bisim.Model.Prelude
import Formalization75SporkCav25Bisim.Model.Prior
import Formalization75SporkCav25Bisim.Meta.ModelClosure
import Formalization75SporkCav25Bisim.Analysis.Greatest
import Formalization75SporkCav25Bisim.Analysis.TransAdd
import Formalization75SporkCav25Bisim.Analysis.StrongBisim
import Formalization75SporkCav25Bisim.Analysis.TheoremProof

/-!
# Fundamental properties of (ε, δ)-bisimilarity

`thm:fundamental-properties` (arxiv_approximate_bisimulation_ctmc.tex:415-422; proof in
Appendix A, lines 1047-1090). For a CTMC `M` and states `s, s', s''`:

1. `∼_{ε,δ}` is the largest `(ε, δ)`-bisimulation on `M`;
2. `s ∼_{ε₁,δ₁} s'` and `s' ∼_{ε₂,δ₂} s''` imply `s ∼_{ε₁+ε₂,δ₁+δ₂} s''`;
3. `s ∼ s'` iff `s ∼_{0,0} s'`.

All three are deterministic correctness statements; the theorem makes no
computational claim (the `O(|S|^7)` Corollary at line 428 is a separate result).

The tolerances carry the paper's standing convention `ε, δ ≥ 0` (line 308), which the
theorem line does not repeat. For item 1 it is necessary: on a nonempty `S` with
`ε < 0` (take `A = ∅`) or `δ < 0` (take the pair `(s, s)`) no `(ε, δ)`-bisimulation
exists, so `∼_{ε,δ}` is empty and not reflexive. For item 2 it is redundant — the
premises already force `0 ≤ εᵢ, δᵢ` — and is kept only for fidelity to line 308.
-/

namespace Formalization75SporkCav25Bisim

variable {S AP : Type*} [Fintype S]

/-- **Item 1** (line 418): for `ε, δ ≥ 0`, `∼_{ε,δ}` is the greatest `(ε, δ)`-bisimulation
under inclusion: it is itself an `(ε, δ)`-bisimulation, and every `(ε, δ)`-bisimulation
`R` satisfies `R ≤ ∼_{ε,δ}`. The hypotheses `0 ≤ ε`, `0 ≤ δ` are the line-308
convention and are needed (see the module docstring). -/
theorem epsDeltaBisimilar_isGreatest (hprior : Prior) (M : CTMC S AP)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsGreatest {R | M.IsEpsDeltaBisim ε δ R} (M.EpsDeltaBisimilar ε δ) := by
    exact Formalization75SporkCav25Bisim.Analysis.epsDeltaBisimilar_isGreatest_proof hprior M ε δ hε hδ

/-- **Item 2** (line 419): additivity of `∼_{ε,δ}` in both tolerances. The four
nonnegativity hypotheses are the line-308 convention; they follow from the two
bisimilarity premises and are redundant. -/
theorem epsDeltaBisimilar_trans_add (hprior : Prior) (M : CTMC S AP)
    (ε₁ δ₁ ε₂ δ₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁) (hε₂ : 0 ≤ ε₂) (hδ₂ : 0 ≤ δ₂)
    (s s' s'' : S) (h₁ : M.EpsDeltaBisimilar ε₁ δ₁ s s')
    (h₂ : M.EpsDeltaBisimilar ε₂ δ₂ s' s'') :
    M.EpsDeltaBisimilar (ε₁ + ε₂) (δ₁ + δ₂) s s'' := by
    exact Formalization75SporkCav25Bisim.Analysis.epsDeltaBisimilar_trans_add_proof hprior M ε₁ δ₁ ε₂ δ₂ hε₁ hδ₁ hε₂ hδ₂ s s' s'' h₁ h₂

/-- **Item 3** (line 420): strong bisimilarity `∼`, in its original definition (line 305:
an equivalence with equal labels, equal exit rates and equal class-wise transition
probabilities), coincides with `(0, 0)`-bisimilarity. -/
theorem strongBisimilar_iff_epsDeltaBisimilar_zero (hprior : Prior) (M : CTMC S AP)
    (s s' : S) :
    M.StrongBisimilar s s' ↔ M.EpsDeltaBisimilar 0 0 s s' := by
    exact Formalization75SporkCav25Bisim.Analysis.strongBisimilar_iff_epsDeltaBisimilar_zero_proof hprior M s s'

/-- **`thm:fundamental-properties`** (arxiv_approximate_bisimulation_ctmc.tex:415):
the conjunction of items 1–3 for every finite CTMC `M`. -/
theorem fundamental_properties (hprior : Prior) (M : CTMC S AP) :
    (∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ →
      IsGreatest {R | M.IsEpsDeltaBisim ε δ R} (M.EpsDeltaBisimilar ε δ)) ∧
    (∀ ε₁ δ₁ ε₂ δ₂ : ℝ, 0 ≤ ε₁ → 0 ≤ δ₁ → 0 ≤ ε₂ → 0 ≤ δ₂ →
      ∀ s s' s'' : S, M.EpsDeltaBisimilar ε₁ δ₁ s s' →
        M.EpsDeltaBisimilar ε₂ δ₂ s' s'' →
        M.EpsDeltaBisimilar (ε₁ + ε₂) (δ₁ + δ₂) s s'') ∧
    (∀ s s' : S, M.StrongBisimilar s s' ↔ M.EpsDeltaBisimilar 0 0 s s') :=
  Analysis.fundamental_properties_of_items M (epsDeltaBisimilar_isGreatest hprior M)
    (epsDeltaBisimilar_trans_add hprior M) (strongBisimilar_iff_epsDeltaBisimilar_zero hprior M)

end Formalization75SporkCav25Bisim

#modelClosureOfType Formalization75SporkCav25Bisim.fundamental_properties
#print axioms Formalization75SporkCav25Bisim.fundamental_properties

#surplusIn Formalization75SporkCav25Bisim.Model from Formalization75SporkCav25Bisim.fundamental_properties
