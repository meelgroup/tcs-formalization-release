import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Formalization75SporkCav25Bisim.Model.Prelude
import Formalization75SporkCav25Bisim.Model.Prior
import Formalization75SporkCav25Bisim.Meta.ModelClosure

/-!
# Item 2 of `thm:fundamental-properties`: additive transitivity of `∼_{ε,δ}`

This file proves `epsDeltaBisimilar_trans_add_proof`: if `s ∼_{ε₁,δ₁} s'` and
`s' ∼_{ε₂,δ₂} s''` then `s ∼_{ε₁+ε₂,δ₁+δ₂} s''`
(arxiv_approximate_bisimulation_ctmc.tex:419; proof at lines 1060-1079).

**Departure from the paper.** The paper's witness (lines 1062-1064) is the one-sided
composite `R = {(x,z) | ∃ y, x ∼₁ y ∧ y ∼₂ z}`. It claims this is symmetric, but its
converse is the composite `∼₂ ∘ ∼₁` taken in the other order, which in general differs.
So the paper's `R` need not be an `(ε₁+ε₂, δ₁+δ₂)`-bisimulation. The theorem itself is
still true. Here the witness is the symmetric closure
`R' x z := ∃ y, (R₁ x y ∧ R₂ y z) ∨ (R₂ x y ∧ R₁ y z)`, built from the two witnessing
bisimulations `R₁` and `R₂`. Each disjunct satisfies the ε-condition with `ε₁ + ε₂` (or
`ε₂ + ε₁`) through `R₂(R₁(A)) ⊆ R'(A)` (or `R₁(R₂(A)) ⊆ R'(A)`) and monotonicity of
`P(s, ·)`. The δ-condition is the triangle inequality for `|ln E · − ln E ·|`, and the
labels agree by transitivity of equality.

The nonnegativity hypotheses `hε₁ … hδ₂` and `hprior` are not used.
-/

namespace Formalization75SporkCav25Bisim.Analysis

variable {S AP : Type*} [Fintype S]

/-- INTERNAL: monotonicity of `P(s, ·)` in the set argument, which follows from `P_nonneg`.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1066-1079 -/
theorem probSet_mono_transAdd (M : CTMC S AP) (s : S) {A B : Set S} (h : A ⊆ B) :
    M.probSet s A ≤ M.probSet s B := by
  unfold CTMC.probSet
  refine Finset.sum_le_sum fun t _ => ?_
  exact Set.indicator_le_indicator_of_subset h (fun u => M.P_nonneg s u) t

/-- INTERNAL: one chaining step of the ε-condition through an intermediate state.
If `x R₁ y`, `y R₂ z`, and `R₂(R₁(A)) ⊆ B`, then `P(x, A) ≤ P(z, B) + (ε₁ + ε₂)`.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1066-1079 -/
theorem eps_chain_transAdd (M : CTMC S AP) {ε₁ δ₁ ε₂ δ₂ : ℝ} {R₁ R₂ : S → S → Prop}
    (hR₁ : M.IsEpsDeltaBisim ε₁ δ₁ R₁) (hR₂ : M.IsEpsDeltaBisim ε₂ δ₂ R₂)
    {x y z : S} (hxy : R₁ x y) (hyz : R₂ y z) (A B : Set S)
    (hB : relImage R₂ (relImage R₁ A) ⊆ B) :
    M.probSet x A ≤ M.probSet z B + (ε₁ + ε₂) := by
  have h1 := (hR₁.2.2 x y hxy).2.2 A
  have h2 := (hR₂.2.2 y z hyz).2.2 (relImage R₁ A)
  have h3 := probSet_mono_transAdd M z hB
  linarith

end Formalization75SporkCav25Bisim.Analysis

/-- Proof-side owner for `Formalization75SporkCav25Bisim.epsDeltaBisimilar_trans_add`; its
statement is fixed by the proof charter.

PAPER: arxiv_approximate_bisimulation_ctmc.tex:419 (item 2 of `thm:fundamental-properties`);
proof at lines 1060-1079, which is repaired here with the symmetric-closure witness (see the
module docstring). -/
theorem Formalization75SporkCav25Bisim.Analysis.epsDeltaBisimilar_trans_add_proof {S AP : Type*} [Fintype S] (hprior : Prior) (M : CTMC S AP) (ε₁ δ₁ ε₂ δ₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁) (hε₂ : 0 ≤ ε₂) (hδ₂ : 0 ≤ δ₂) (s s' s'' : S) (h₁ : M.EpsDeltaBisimilar ε₁ δ₁ s s') (h₂ : M.EpsDeltaBisimilar ε₂ δ₂ s' s'') : M.EpsDeltaBisimilar (ε₁ + ε₂) (δ₁ + δ₂) s s'' := by
  obtain ⟨R₁, hR₁, hss'⟩ := h₁
  obtain ⟨R₂, hR₂, hs's''⟩ := h₂
  have refl₁ : ∀ a, R₁ a a := hR₁.1.refl
  have refl₂ : ∀ a, R₂ a a := hR₂.1.refl
  have symm₁ : ∀ a b, R₁ a b → R₁ b a := hR₁.2.1.symm
  have symm₂ : ∀ a b, R₂ a b → R₂ b a := hR₂.2.1.symm
  let R : S → S → Prop := fun x z => ∃ y, (R₁ x y ∧ R₂ y z) ∨ (R₂ x y ∧ R₁ y z)
  refine ⟨R, ⟨⟨fun a => ⟨a, Or.inl ⟨refl₁ a, refl₂ a⟩⟩⟩, ⟨?_⟩, ?_⟩, ⟨s', Or.inl ⟨hss', hs's''⟩⟩⟩
  · rintro x z ⟨y, ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩⟩
    · exact ⟨y, Or.inr ⟨symm₂ y z hyz, symm₁ x y hxy⟩⟩
    · exact ⟨y, Or.inl ⟨symm₁ y z hyz, symm₂ x y hxy⟩⟩
  · rintro x z ⟨y, ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩⟩
    · obtain ⟨hL₁, hE₁, -⟩ := hR₁.2.2 x y hxy
      obtain ⟨hL₂, hE₂, -⟩ := hR₂.2.2 y z hyz
      refine ⟨hL₁.trans hL₂, ?_, fun A => ?_⟩
      · have := abs_sub_le (Real.log (M.E x)) (Real.log (M.E y)) (Real.log (M.E z))
        linarith
      · refine eps_chain_transAdd M hR₁ hR₂ hxy hyz A (relImage R A) ?_
        rintro t ⟨b, ⟨a, ha, hab⟩, hbt⟩
        exact ⟨a, ha, b, Or.inl ⟨hab, hbt⟩⟩
    · obtain ⟨hL₂, hE₂, -⟩ := hR₂.2.2 x y hxy
      obtain ⟨hL₁, hE₁, -⟩ := hR₁.2.2 y z hyz
      refine ⟨hL₂.trans hL₁, ?_, fun A => ?_⟩
      · have := abs_sub_le (Real.log (M.E x)) (Real.log (M.E y)) (Real.log (M.E z))
        linarith
      · have := eps_chain_transAdd M hR₂ hR₁ hxy hyz A (relImage R A) (by
          rintro t ⟨b, ⟨a, ha, hab⟩, hbt⟩
          exact ⟨a, ha, b, Or.inr ⟨hab, hbt⟩⟩)
        linarith

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · symmetric-closure witness; the paper's one-sided composite (1062-1064) is not symmetric
-/
