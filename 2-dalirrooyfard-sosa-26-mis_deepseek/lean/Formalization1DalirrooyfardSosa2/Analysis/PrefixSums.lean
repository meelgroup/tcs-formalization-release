import Formalization1DalirrooyfardSosa2.Analysis.DangerousDrift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sum_penult_filter_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ) (a b : V) :
    ∑ v ∈ unusedVerts t σ,
      ((dangerousPathsAt G π t a b).filter
        (fun R => penult? R = some v)).card =
      (dangerousPathsAt G π t a b).card := by
  classical
  let S := dangerousPathsAt G π t a b
  let A : V → Finset (List V) := fun v =>
    S.filter (fun R => penult? R = some v)
  have hUnion : (unusedVerts t σ).biUnion A = S := by
    ext R
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, _, hRA⟩
      exact (Finset.mem_filter.mp hRA).1
    · intro hR
      have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π
        ((mem_dangerousPathsAt G π t a b R).mp hR).2
      obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
      have hpen : penult? R = some u := by
        rw [hRQ]; exact penult?_append_last_two Q u z
      have hu : u ∈ unusedVerts t σ :=
        mem_unused_of_penult_dangerous G hπ hR hpen
      refine ⟨u, hu, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hR, hpen⟩
  have hdisj : (↑(unusedVerts t σ) : Set V).PairwiseDisjoint A := by
    intro v _ w _ hne
    change Disjoint (A v) (A w)
    rw [Finset.disjoint_left]
    intro R hRv hRw
    rw [Finset.mem_filter] at hRv hRw
    apply hne
    exact Option.some.inj (hRv.2.symm.trans hRw.2)
  calc ∑ v ∈ unusedVerts t σ, (A v).card
      = ((unusedVerts t σ).biUnion A).card := (Finset.card_biUnion hdisj).symm
    _ = S.card := by rw [hUnion]

lemma sum_last_filter_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ) (a b : V) :
    ∑ v ∈ unusedVerts t σ,
      ((dangerousPathsAt G π t a b).filter
        (fun R => R.getLast? = some v)).card =
      (dangerousPathsAt G π t a b).card := by
  classical
  let S := dangerousPathsAt G π t a b
  let A : V → Finset (List V) := fun v =>
    S.filter (fun R => R.getLast? = some v)
  have hUnion : (unusedVerts t σ).biUnion A = S := by
    ext R
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, _, hRA⟩
      exact (Finset.mem_filter.mp hRA).1
    · intro hR
      have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π
        ((mem_dangerousPathsAt G π t a b R).mp hR).2
      obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
      have hlast : R.getLast? = some z := by
        rw [hRQ]; exact getLast?_append_last_two Q u z
      have hz : z ∈ unusedVerts t σ :=
        mem_unused_of_last_dangerous G hπ hR hlast
      refine ⟨z, hz, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hR, hlast⟩
  have hdisj : (↑(unusedVerts t σ) : Set V).PairwiseDisjoint A := by
    intro v _ w _ hne
    change Disjoint (A v) (A w)
    rw [Finset.disjoint_left]
    intro R hRv hRw
    rw [Finset.mem_filter] at hRv hRw
    apply hne
    exact Option.some.inj (hRv.2.symm.trans hRw.2)
  calc ∑ v ∈ unusedVerts t σ, (A v).card
      = ((unusedVerts t σ).biUnion A).card := (Finset.card_biUnion hdisj).symm
    _ = S.card := by rw [hUnion]

lemma sum_penult_ar_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ) (a b : V) :
    ∑ v ∈ unusedVerts t σ,
      ∑ R ∈ (dangerousPathsAt G π t a b).filter
        (fun R => penult? R = some v), (AR G π t R).card =
      ∑ R ∈ dangerousPathsAt G π t a b, (AR G π t R).card := by
  classical
  let S := dangerousPathsAt G π t a b
  let A : V → Finset (List V) := fun v =>
    S.filter (fun R => penult? R = some v)
  have hUnion : (unusedVerts t σ).biUnion A = S := by
    ext R
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, _, hRA⟩
      exact (Finset.mem_filter.mp hRA).1
    · intro hR
      have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π
        ((mem_dangerousPathsAt G π t a b R).mp hR).2
      obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
      have hpen : penult? R = some u := by
        rw [hRQ]; exact penult?_append_last_two Q u z
      have hu : u ∈ unusedVerts t σ :=
        mem_unused_of_penult_dangerous G hπ hR hpen
      refine ⟨u, hu, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hR, hpen⟩
  have hdisj : (↑(unusedVerts t σ) : Set V).PairwiseDisjoint A := by
    intro v _ w _ hne
    change Disjoint (A v) (A w)
    rw [Finset.disjoint_left]
    intro R hRv hRw
    rw [Finset.mem_filter] at hRv hRw
    apply hne
    exact Option.some.inj (hRv.2.symm.trans hRw.2)
  rw [← Finset.sum_biUnion hdisj, hUnion]

lemma sum_ar_membership_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ) (a b : V) :
    ∑ v ∈ unusedVerts t σ,
      ((dangerousPathsAt G π t a b).filter
        (fun R => v ∈ AR G π t R)).card =
      ∑ R ∈ dangerousPathsAt G π t a b, (AR G π t R).card := by
  classical
  let S := dangerousPathsAt G π t a b
  calc ∑ v ∈ unusedVerts t σ,
        (S.filter (fun R => v ∈ AR G π t R)).card
      = ∑ v ∈ unusedVerts t σ,
          ∑ R ∈ S, if v ∈ AR G π t R then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ R ∈ S, ∑ v ∈ unusedVerts t σ,
          if v ∈ AR G π t R then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ R ∈ S, (AR G π t R).card := by
        apply Finset.sum_congr rfl
        intro R hR
        have hfilterEq : (unusedVerts t σ).filter
            (fun v => v ∈ AR G π t R) = AR G π t R := by
          ext v
          rw [Finset.mem_filter]
          constructor
          · rintro ⟨_, hv⟩; exact hv
          · intro hv
            exact ⟨AR_mem_unused_of_dangerous G hπ hR hv, hv⟩
        rw [← Finset.sum_filter]
        rw [hfilterEq]
        exact (Finset.card_eq_sum_ones _).symm

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
