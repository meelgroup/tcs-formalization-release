import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Formalization75SporkCav25Bisim.Model.Prelude
import Formalization75SporkCav25Bisim.Model.Prior
import Formalization75SporkCav25Bisim.Meta.ModelClosure

/-!
# Item 1: `∼_{ε,δ}` is the largest `(ε, δ)`-bisimulation

Proof of item 1 of `thm:fundamental-properties`
(arxiv_approximate_bisimulation_ctmc.tex:418, proof at lines 1050-1059), under the
standing convention `ε, δ ≥ 0` (line 308).

* Upper bound: every `(ε, δ)`-bisimulation `R` is contained in `∼_{ε,δ}`, immediately from
  the existential definition of `CTMC.EpsDeltaBisimilar`.
* Membership: reflexivity is witnessed by the identity relation, which is an
  `(ε, δ)`-bisimulation exactly because `0 ≤ ε` and `0 ≤ δ` (the paper's "union of
  reflexive relations" silently needs this nonempty union); symmetry is inherited from
  the witnessing relation; the ε-condition transfers along `R ≤ ∼_{ε,δ}` by monotonicity
  of `P(s', ·)` (`probSet_mono`).
-/

namespace Formalization75SporkCav25Bisim.Analysis.Greatest

/-- Monotonicity of `P(s, ·)` in the set argument.
INTERNAL: Lean bookkeeping for `P(s, A) ≤ P(s, B)` when `A ⊆ B`, from `P_nonneg`.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:1050-1057 -/
theorem probSet_mono {S AP : Type*} [Fintype S] (M : CTMC S AP) (s : S) {A B : Set S}
    (h : A ⊆ B) : M.probSet s A ≤ M.probSet s B := by
  unfold CTMC.probSet
  exact Finset.sum_le_sum fun t _ =>
    Set.indicator_le_indicator_of_subset h (fun u => M.P_nonneg s u) t

/-- The identity relation is an `(ε, δ)`-bisimulation when `ε, δ ≥ 0`.
INTERNAL: witness for reflexivity of `∼_{ε,δ}`; the paper's reflexivity argument needs a
nonempty union of bisimulations.
TEXLINE: arxiv_approximate_bisimulation_ctmc.tex:308, arxiv_approximate_bisimulation_ctmc.tex:1050 -/
theorem isEpsDeltaBisim_eq {S AP : Type*} [Fintype S] (M : CTMC S AP) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : M.IsEpsDeltaBisim ε δ (fun s t => s = t) := by
  refine ⟨⟨fun a => rfl⟩, ⟨fun a b h => h.symm⟩, ?_⟩
  rintro s s' rfl
  refine ⟨rfl, by simpa using hδ, fun A => ?_⟩
  have : M.probSet s A ≤ M.probSet s (relImage (fun s t => s = t) A) :=
    probSet_mono M s (fun a ha => ⟨a, ha, rfl⟩)
  linarith

end Formalization75SporkCav25Bisim.Analysis.Greatest

/-- Proof-side owner for `Formalization75SporkCav25Bisim.epsDeltaBisimilar_isGreatest`; its statement is fixed by the proof charter.
PAPER: arxiv_approximate_bisimulation_ctmc.tex:418 (item 1), proof at lines 1050-1059,
under the standing convention `ε, δ ≥ 0` of line 308. -/
theorem Formalization75SporkCav25Bisim.Analysis.epsDeltaBisimilar_isGreatest_proof {S AP : Type*} [Fintype S] (hprior : Prior) (M : CTMC S AP) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsGreatest {R | M.IsEpsDeltaBisim ε δ R} (M.EpsDeltaBisimilar ε δ) := by
  have _ := hprior
  have hub : ∀ R, M.IsEpsDeltaBisim ε δ R → R ≤ M.EpsDeltaBisimilar ε δ :=
    fun R hR s s' h => ⟨R, hR, h⟩
  refine ⟨?_, hub⟩
  refine ⟨⟨fun a => ⟨_, Greatest.isEpsDeltaBisim_eq M ε δ hε hδ, rfl⟩⟩,
    ⟨fun a b ⟨R, hR, h⟩ => ⟨R, hR, hR.2.1.symm a b h⟩⟩, ?_⟩
  rintro s s' ⟨R, hR, h⟩
  obtain ⟨hL, hE, hP⟩ := hR.2.2 s s' h
  refine ⟨hL, hE, fun A => ?_⟩
  have : M.probSet s' (relImage R A) ≤ M.probSet s' (relImage (M.EpsDeltaBisimilar ε δ) A) :=
    Greatest.probSet_mono M s' (fun t ⟨a, ha, hat⟩ => ⟨a, ha, hub R hR a t hat⟩)
  linarith [hP A]

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `epsDeltaBisimilar_isGreatest_proof` via identity witness + `probSet_mono`
-/
