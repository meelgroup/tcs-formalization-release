import Formalization1DalirrooyfardSosa2.Analysis.PrefixFiber

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma dangerousAt_two_of_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    {a b : V} (h : DangerousAt G π (t + 1) [a, b]) :
    DangerousAt G π t [a, b] := by
  have h' : DangerousAt G π (t + 1) ([] ++ [a, b]) := by simpa using h
  have hd := (dangerousAt_append_last G π (t + 1) [] a b).mp h'
  have hgoal := (dangerousAt_append_last G π t [] a b).mpr (by
    refine ⟨hd.1, by omega, by omega, Or.inl rfl, ?_⟩
    intro v hadj hle hmem
    have hmem' : v ∈ IOf G π (t + 1) := IOf_mono_le G π (Nat.le_succ t) hmem
    exact hd.2.2.2.2 v hadj (by omega) hmem')
  simpa using hgoal

lemma new_dangerous_length_ge_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    {P : List V} (h1 : DangerousAt G π (t + 1) P)
    (h0 : ¬ DangerousAt G π t P) : 3 ≤ P.length := by
  have hlen : 2 ≤ P.length := dangerousAt_length_two_le G π h1
  obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlen
  have h1' : DangerousAt G π (t + 1) (Q ++ [u, z]) := by rwa [hP] at h1
  by_cases hQ : Q = []
  · exfalso
    apply h0
    rw [hP]
    have : DangerousAt G π (t + 1) [u, z] := by simpa [hQ] using h1'
    have hd := dangerousAt_two_of_succ G π ht this
    simpa [hQ] using hd
  · have hQpos : 1 ≤ Q.length := by
      cases Q with
      | nil => exact absurd rfl hQ
      | cons _ _ => simp
    rw [hP]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma new_query_path_iff_dangerous (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    {P : List V} :
    (QueryPathAt G π (t + 1) P ∧ ¬ QueryPathAt G π t P) ↔
      (DangerousAt G π t P ∧
        ∃ (Q : List V) (u z : V), P = Q ++ [u, z] ∧ rank π u = t + 1) := by
  constructor
  · rintro ⟨hq1, hq0⟩
    have hd : DangerousAt G π t P := queryPath_new_dangerous G π ht hq1 hq0
    have hlen : 2 ≤ P.length := queryPathAt_length G π hq1
    obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlen
    rw [hP] at hq1 hq0 hd ⊢
    have hql := (queryPathAt_append_last G π (t + 1) Q u z).mp hq1
    have hule : rank π u ≤ t + 1 := hql.2.1
    have hugt : t < rank π u := by
      by_contra hle
      have hule_t : rank π u ≤ t := by omega
      have hpref : Q = [] ∨ QueryPathAt G π t (Q ++ [u]) := by
        rcases hql.2.2 with hnil | hpu
        · exact Or.inl hnil
        · exact queryPathAt_prefix_down G π hpu hql.2.1
      apply hq0
      rw [queryPathAt_append_last]
      exact ⟨hql.1, hule_t, hpref⟩
    exact ⟨hd, Q, u, z, rfl, by omega⟩
  · rintro ⟨hd, Q, u, z, hP, hranku⟩
    rw [hP] at hd ⊢
    rw [dangerousAt_append_last] at hd
    rcases hd with ⟨hadj, hru, hrz, hpref, hnn⟩
    constructor
    · rw [queryPathAt_append_last]
      have huz_ne : u ≠ z := G.ne_of_adj hadj
      have hrankuz : rank π u < rank π z := by
        have hne : rank π u ≠ rank π z := by
          intro heq; exact huz_ne (rank_injective heq)
        omega
      refine ⟨⟨hadj, hrankuz, ?_⟩, by omega, ?_⟩
      · intro w hadjzw hlt hmem
        have hle : rank π w ≤ t := by omega
        have hle_card : t ≤ Fintype.card V := le_trans (Nat.le_succ t) ht
        have hmem_t : w ∈ IOf G π t :=
          (IOf_stable_ge G π hle_card hle).mpr hmem
        exact hnn w hadjzw hle hmem_t
      · rcases hpref with hnil | hp
        · exact Or.inl hnil
        · exact Or.inr (queryPathAt_up G π (Nat.le_succ t) hp)
    · intro hq0
      have hql := (queryPathAt_append_last G π t Q u z).mp hq0
      omega

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
