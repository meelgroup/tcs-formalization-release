import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Meta.ModelClosure

/-!
# Language preservation of the oracle-partition framework

`framework M O` accepts the same language as `M` whenever every oracle answer `O S` is a
partition of `S`. The proof tracks the invariant that the union of the framework's current
macro-states equals `M`'s current subset-construction state.
-/

namespace Formalization4CariEsa26Nfa.Analysis

open Formalization4CariEsa26Nfa

/-- INTERNAL: the blocks of a partition of `S` cover exactly `S`; used to collapse each
oracle answer back to the set it partitions.
TEXLINE: sections/app-framework.tex:19-56 -/
theorem sUnion_of_isPartitionOf {σ : Type*} {S : Set σ} {P : Set (Set σ)}
    (h : IsPartitionOf S P) : ⋃₀ P = S := by
  ext q
  constructor
  · rintro ⟨C, hC, hq⟩
    exact h.2.1 C hC hq
  · intro hq
    obtain ⟨B, ⟨hB, hqB⟩, _⟩ := h.2.2 q hq
    exact ⟨B, hB, hqB⟩

/-- INTERNAL: one framework step on a family of macro-states unions to one `M` step on the
union. TEXLINE: sections/app-framework.tex:19-56 -/
theorem sUnion_framework_stepSet {α σ : Type*} (M : NFA α σ) (O : Set σ → Set (Set σ))
    (hO : ∀ S, IsPartitionOf S (O S)) (𝒮 : Set (Set σ)) (a : α) :
    ⋃₀ ((framework M O).stepSet 𝒮 a) = M.stepSet (⋃₀ 𝒮) a := by
  ext q
  constructor
  · rintro ⟨C, hC, hqC⟩
    obtain ⟨B, hB, hCB⟩ := NFA.mem_stepSet.1 hC
    have hq : q ∈ M.stepSet B a := by
      have h' : C ∈ O (M.stepSet B a) := hCB
      rw [← sUnion_of_isPartitionOf (hO (M.stepSet B a))]
      exact ⟨C, h', hqC⟩
    obtain ⟨p, hp, hqp⟩ := NFA.mem_stepSet.1 hq
    exact NFA.mem_stepSet.2 ⟨p, ⟨B, hB, hp⟩, hqp⟩
  · intro hq
    obtain ⟨p, ⟨B, hB, hpB⟩, hqp⟩ := NFA.mem_stepSet.1 hq
    have hq' : q ∈ M.stepSet B a := NFA.mem_stepSet.2 ⟨p, hpB, hqp⟩
    rw [← sUnion_of_isPartitionOf (hO (M.stepSet B a))] at hq'
    obtain ⟨C, hC, hqC⟩ := hq'
    exact ⟨C, NFA.mem_stepSet.2 ⟨B, hB, hC⟩, hqC⟩

/-- INTERNAL: simulation invariant — the union of the framework's reachable macro-states from
a family `𝒮` equals `M`'s subset-construction state from `⋃₀ 𝒮`.
TEXLINE: sections/app-framework.tex:19-56 -/
theorem sUnion_framework_evalFrom {α σ : Type*} (M : NFA α σ) (O : Set σ → Set (Set σ))
    (hO : ∀ S, IsPartitionOf S (O S)) (w : List α) :
    ∀ 𝒮 : Set (Set σ), ⋃₀ ((framework M O).evalFrom 𝒮 w) = M.evalFrom (⋃₀ 𝒮) w := by
  induction w with
  | nil => intro 𝒮; rfl
  | cons a w ih =>
    intro 𝒮
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons, ih, sUnion_framework_stepSet M O hO]

end Formalization4CariEsa26Nfa.Analysis

/-- Proof-side owner for `Formalization4CariEsa26Nfa.framework_accepts_eq`; its statement is fixed by the proof charter.
PAPER: sections/framework.tex:43 (Proposition prop:frameworkEquivalence; proof at sections/app-framework.tex:19-56) -/
theorem Formalization4CariEsa26Nfa.Analysis.framework_accepts_eq_proof (hprior : Prior) {α σ : Type*} (M : NFA α σ) (O : Set σ → Set (Set σ)) (hO : ∀ S, IsPartitionOf S (O S)) : (framework M O).accepts = M.accepts := by
  have hinv : ∀ w : List α, ⋃₀ ((framework M O).eval w) = M.eval w := by
    intro w
    have h := sUnion_framework_evalFrom M O hO w (framework M O).start
    have hs : ⋃₀ (framework M O).start = M.start :=
      sUnion_of_isPartitionOf (hO M.start)
    rw [hs] at h
    exact h
  ext w
  constructor
  · rintro ⟨B, hBacc, hBw⟩
    obtain ⟨q, hqB, hqacc⟩ := (show (B ∩ M.accept).Nonempty from hBacc)
    have hq : q ∈ M.eval w := by
      rw [← hinv w]
      exact ⟨B, hBw, hqB⟩
    exact ⟨q, hqacc, hq⟩
  · rintro ⟨q, hqacc, hq⟩
    rw [← hinv w] at hq
    obtain ⟨B, hBw, hqB⟩ := hq
    exact ⟨B, (show (B ∩ M.accept).Nonempty from ⟨q, hqB, hqacc⟩), hBw⟩

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `framework_accepts_eq_proof` via union invariant `sUnion_framework_evalFrom`
-/
