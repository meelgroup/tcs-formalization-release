import Formalization1DalirrooyfardSosa2.Analysis.QueryPaths

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_append_last_two {p : List V} (h : 2 ≤ p.length) :
    ∃ (Q : List V) (u z : V), p = Q ++ [u, z] := by
  rcases List.eq_nil_or_concat' p with hnil | ⟨Q1, z, rfl⟩
  · rw [hnil] at h; simp at h
  · have hQ1len : Q1.length + 1 ≥ 2 := by simpa using h
    have hQ1ne : Q1 ≠ [] := by
      intro hE; rw [hE] at hQ1len; simp at hQ1len
    rcases List.eq_nil_or_concat' Q1 with hnil | ⟨Q, u, hQ⟩
    · exact absurd hnil hQ1ne
    · refine ⟨Q, u, z, ?_⟩
      rw [hQ]
      simp [List.append_assoc]

lemma queryPathAt_length (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {p : List V}
    (h : QueryPathAt G π t p) : 2 ≤ p.length := by
  rw [QueryPathAt] at h
  cases hp : p.reverse with
  | nil =>
      rw [hp] at h
      simp [QueryPathAux] at h
  | cons x xs =>
      cases xs with
      | nil =>
          rw [hp] at h
          simp [QueryPathAux] at h
      | cons y ys =>
          have hlen : p.reverse.length = (x :: y :: ys).length := by rw [hp]
          rw [List.length_reverse] at hlen
          simp at hlen
          omega

/-- Lowering the time of a query path through its prefix. -/
lemma queryPathAt_prefix_down (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {Q : List V} {u : V}
    (hpu : QueryPathAt G π (t + 1) (Q ++ [u])) (hu : rank π u ≤ t + 1) :
    Q = [] ∨ QueryPathAt G π t (Q ++ [u]) := by
  by_cases hQ : Q = []
  · exact Or.inl hQ
  · right
    rcases List.eq_nil_or_concat' Q with hnil | ⟨Q', v, hQeq⟩
    · exact absurd hnil hQ
    · have hpu' : QueryPathAt G π (t + 1) (Q' ++ [v, u]) := by
        rw [hQeq] at hpu
        simpa [List.append_assoc] using hpu
      have hl := (queryPathAt_append_last G π (t + 1) Q' v u).mp hpu'
      have hvle : rank π v ≤ t := by
        have hvlt : rank π v < rank π u := hl.1.2.1
        omega
      have hdown := queryPathAt_down_append G π (le_of_lt (Nat.lt_succ_self t)) Q' v u hpu' hvle
      have : QueryPathAt G π t (Q ++ [u]) := by
        rw [hQeq]
        simpa [List.append_assoc] using hdown
      exact this

lemma queryPath_new_dangerous (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    {P : List V} (hq1 : QueryPathAt G π (t + 1) P)
    (hq0 : ¬ QueryPathAt G π t P) : DangerousAt G π t P := by
  have hlen : 2 ≤ P.length := queryPathAt_length G π hq1
  obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlen
  rw [hP] at hq1 hq0 ⊢
  have hq1l := (queryPathAt_append_last G π (t + 1) Q u z).mp hq1
  have hpref : Q = [] ∨ QueryPathAt G π t (Q ++ [u]) := by
    rcases hq1l.2.2 with hnil | hpu
    · exact Or.inl hnil
    · exact queryPathAt_prefix_down G π hpu hq1l.2.1
  -- pin the second-to-last rank to t + 1
  have hranku_gt : t < rank π u := by
    by_contra hle
    have hle' : rank π u ≤ t := by omega
    apply hq0
    rw [queryPathAt_append_last]
    exact ⟨hq1l.1, hle', hpref⟩
  have hranku_eq : rank π u = t + 1 := by omega
  rw [dangerousAt_append_last]
  refine ⟨hq1l.1.1, hranku_gt, ?_, hpref, ?_⟩
  · have huz : rank π u < rank π z := hq1l.1.2.1
    omega
  · intro v hadj hle hmem
    have hlt : rank π v < rank π u := by omega
    have hnmem : v ∉ IOf G π (Fintype.card V) := hq1l.1.2.2 v hadj hlt
    apply hnmem
    exact (IOf_stable_ge G π (by omega) hle).mp hmem

lemma dangerous_prefix_new (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    {P : List V} {w : V} (hlenP : 2 ≤ P.length)
    (hnew : DangerousAt G π (t + 1) (P ++ [w]))
    (hnot : ¬ DangerousAt G π t (P ++ [w])) : DangerousAt G π t P := by
  obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlenP
  -- `P ++ [w] = (Q ++ [u]) ++ [z, w]`
  have hPw : P ++ [w] = (Q ++ [u]) ++ [z, w] := by
    rw [hP]
    simp [List.append_assoc]
  have hnew' := (dangerousAt_append_last G π (t + 1) (Q ++ [u]) z w).mp (by
    rwa [hPw] at hnew)
  have hnonempty : Q ++ [u] ≠ [] := by simp
  have hqnext_P : QueryPathAt G π (t + 1) P := by
    rcases hnew'.2.2.2.1 with hnil | hq
    · exact absurd hnil hnonempty
    · rw [hP]
      simpa [List.append_assoc] using hq
  have hqnot_P : ¬ QueryPathAt G π t P := by
    intro hq
    apply hnot
    have hpref : QueryPathAt G π t ((Q ++ [u]) ++ [z]) := by
      simpa [hP, List.append_assoc] using hq
    rw [hPw, dangerousAt_append_last]
    refine ⟨hnew'.1, by omega, by omega, Or.inr hpref, ?_⟩
    intro v hadj hle hmem
    have hmem' : v ∈ IOf G π (t + 1) := IOf_mono_le G π (Nat.le_succ t) hmem
    exact hnew'.2.2.2.2 v hadj (by omega) hmem'
  exact queryPath_new_dangerous G π ht hqnext_P hqnot_P

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
