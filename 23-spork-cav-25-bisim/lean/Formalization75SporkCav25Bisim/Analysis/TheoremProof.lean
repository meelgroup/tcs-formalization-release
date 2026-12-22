import Mathlib.Order.Bounds.Defs
import Formalization75SporkCav25Bisim.Model.Prelude
import Formalization75SporkCav25Bisim.Model.Prior
import Formalization75SporkCav25Bisim.Analysis.Greatest
import Formalization75SporkCav25Bisim.Analysis.TransAdd
import Formalization75SporkCav25Bisim.Analysis.StrongBisim

/-!
# Assembly of `thm:fundamental-properties`

The conjunction of items 1–3 (arxiv_approximate_bisimulation_ctmc.tex:415-422), assembled
from the per-item proofs in `Analysis/Greatest.lean`, `Analysis/TransAdd.lean` and
`Analysis/StrongBisim.lean`. The audit surface `Model/Theorem.lean` closes
`fundamental_properties` with this lemma.
-/

/-- Assembly step of `Formalization75SporkCav25Bisim.fundamental_properties`: items 1–3,
each in the curried form of its surface statement, give the conjunction. The audit
surface passes its own item theorems here, so the headline keeps reaching all three. -/
theorem Formalization75SporkCav25Bisim.Analysis.fundamental_properties_of_items
    {S AP : Type*} [Fintype S] (M : CTMC S AP)
    (h₁ : ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ →
      IsGreatest {R | M.IsEpsDeltaBisim ε δ R} (M.EpsDeltaBisimilar ε δ))
    (h₂ : ∀ ε₁ δ₁ ε₂ δ₂ : ℝ, 0 ≤ ε₁ → 0 ≤ δ₁ → 0 ≤ ε₂ → 0 ≤ δ₂ →
      ∀ s s' s'' : S, M.EpsDeltaBisimilar ε₁ δ₁ s s' →
        M.EpsDeltaBisimilar ε₂ δ₂ s' s'' →
        M.EpsDeltaBisimilar (ε₁ + ε₂) (δ₁ + δ₂) s s'')
    (h₃ : ∀ s s' : S, M.StrongBisimilar s s' ↔ M.EpsDeltaBisimilar 0 0 s s') :
    (∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ →
      IsGreatest {R | M.IsEpsDeltaBisim ε δ R} (M.EpsDeltaBisimilar ε δ)) ∧
    (∀ ε₁ δ₁ ε₂ δ₂ : ℝ, 0 ≤ ε₁ → 0 ≤ δ₁ → 0 ≤ ε₂ → 0 ≤ δ₂ →
      ∀ s s' s'' : S, M.EpsDeltaBisimilar ε₁ δ₁ s s' →
        M.EpsDeltaBisimilar ε₂ δ₂ s' s'' →
        M.EpsDeltaBisimilar (ε₁ + ε₂) (δ₁ + δ₂) s s'') ∧
    (∀ s s' : S, M.StrongBisimilar s s' ↔ M.EpsDeltaBisimilar 0 0 s s') :=
  ⟨fun ε δ hε hδ => h₁ ε δ hε hδ,
   fun ε₁ δ₁ ε₂ δ₂ hε₁ hδ₁ hε₂ hδ₂ s s' s'' hs₁ hs₂ =>
     h₂ ε₁ δ₁ ε₂ δ₂ hε₁ hδ₁ hε₂ hδ₂ s s' s'' hs₁ hs₂,
   fun s s' => h₃ s s'⟩

/-- The proof of `Formalization75SporkCav25Bisim.fundamental_properties`: the conjunction
of items 1–3 of `thm:fundamental-properties` for every finite CTMC `M`. -/
theorem Formalization75SporkCav25Bisim.Analysis.fundamental_properties_proof
    {S AP : Type*} [Fintype S] (hprior : Prior) (M : CTMC S AP) :
    (∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ →
      IsGreatest {R | M.IsEpsDeltaBisim ε δ R} (M.EpsDeltaBisimilar ε δ)) ∧
    (∀ ε₁ δ₁ ε₂ δ₂ : ℝ, 0 ≤ ε₁ → 0 ≤ δ₁ → 0 ≤ ε₂ → 0 ≤ δ₂ →
      ∀ s s' s'' : S, M.EpsDeltaBisimilar ε₁ δ₁ s s' →
        M.EpsDeltaBisimilar ε₂ δ₂ s' s'' →
        M.EpsDeltaBisimilar (ε₁ + ε₂) (δ₁ + δ₂) s s'') ∧
    (∀ s s' : S, M.StrongBisimilar s s' ↔ M.EpsDeltaBisimilar 0 0 s s') :=
  ⟨fun ε δ hε hδ =>
     Formalization75SporkCav25Bisim.Analysis.epsDeltaBisimilar_isGreatest_proof
       hprior M ε δ hε hδ,
   fun ε₁ δ₁ ε₂ δ₂ hε₁ hδ₁ hε₂ hδ₂ s s' s'' h₁ h₂ =>
     Formalization75SporkCav25Bisim.Analysis.epsDeltaBisimilar_trans_add_proof
       hprior M ε₁ δ₁ ε₂ δ₂ hε₁ hδ₁ hε₂ hδ₂ s s' s'' h₁ h₂,
   fun s s' =>
     Formalization75SporkCav25Bisim.Analysis.strongBisimilar_iff_epsDeltaBisimilar_zero_proof
       hprior M s s'⟩
