import Formalization1DalirrooyfardSosa2.Analysis.DriftAux

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma queryPathsAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (a b : V) :
    queryPathsAt G π t a b = queryPathsAt G π' t a b := by
  classical
  unfold queryPathsAt
  apply Finset.filter_congr
  intro P _
  exact and_congr_right (fun _ => queryPathAt_congr_prefix G ht h)

lemma dangerousPathsAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (a b : V) :
    dangerousPathsAt G π t a b = dangerousPathsAt G π' t a b := by
  classical
  unfold dangerousPathsAt
  apply Finset.filter_congr
  intro P _
  exact and_congr_right (fun _ => dangerousAt_congr_prefix G ht h)

lemma queryPathCountAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (a b : V) :
    queryPathCountAt G π t a b = queryPathCountAt G π' t a b := by
  unfold queryPathCountAt
  rw [queryPathsAt_congr_prefix G ht h a b]

lemma dangerousPathCountAt_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (a b : V) :
    dangerousPathCountAt G π t a b = dangerousPathCountAt G π' t a b := by
  unfold dangerousPathCountAt
  rw [dangerousPathsAt_congr_prefix G ht h a b]

lemma queryPathsAt_new_eq_dangerous_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    (a b : V) :
    queryPathsAt G π (t + 1) a b \ queryPathsAt G π t a b =
      (dangerousPathsAt G π t a b).filter
        (fun P => penult? P = some (nextV π t (Nat.lt_of_succ_le ht))) := by
  classical
  ext P
  rw [Finset.mem_sdiff, mem_queryPathsAt, mem_queryPathsAt, Finset.mem_filter,
    mem_dangerousPathsAt]
  constructor
  · rintro ⟨⟨hst, hq1⟩, hnq0⟩
    have hq0 : ¬ QueryPathAt G π t P := by
      intro hq; exact hnq0 ⟨hst, hq⟩
    have hnew := (new_query_path_iff_dangerous G π ht).mp ⟨hq1, hq0⟩
    rcases hnew with ⟨hd, Q, u, z, hP, hranku⟩
    refine ⟨⟨hst, hd⟩, ?_⟩
    have hpen : penult? P = some u := by
      rw [hP]; exact penult?_append_last_two Q u z
    have huv : u = nextV π t (Nat.lt_of_succ_le ht) := by
      apply rank_injective
      rw [hranku, rank_nextV]
    rw [hpen, huv]
  · rintro ⟨⟨hst, hd⟩, hpen⟩
    have hlen : 2 ≤ P.length := dangerousAt_length_two_le G π hd
    obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlen
    have hpen' : penult? P = some u := by
      rw [hP]; exact penult?_append_last_two Q u z
    rw [hpen'] at hpen
    have huv : u = nextV π t (Nat.lt_of_succ_le ht) := Option.some.inj hpen
    have hranku : rank π u = t + 1 := by
      rw [huv, rank_nextV]
    have hnew := (new_query_path_iff_dangerous G π ht).mpr
      ⟨hd, Q, u, z, hP, hranku⟩
    refine ⟨⟨hst, hnew.1⟩, ?_⟩
    intro h; exact hnew.2 h.2

lemma queryIncrement_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    (a b : V) :
    queryPathCountAt G π (t + 1) a b =
      queryPathCountAt G π t a b +
        ((dangerousPathsAt G π t a b).filter
          (fun P => penult? P = some (nextV π t (Nat.lt_of_succ_le ht)))).card := by
  classical
  unfold queryPathCountAt
  have hsub : queryPathsAt G π t a b ⊆ queryPathsAt G π (t + 1) a b := by
    intro P hP
    rw [mem_queryPathsAt] at hP ⊢
    exact ⟨hP.1, queryPathAt_up G π (Nat.le_succ t) hP.2⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hdiff := queryPathsAt_new_eq_dangerous_filter G π ht a b
  rw [← hdiff]
  omega

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
