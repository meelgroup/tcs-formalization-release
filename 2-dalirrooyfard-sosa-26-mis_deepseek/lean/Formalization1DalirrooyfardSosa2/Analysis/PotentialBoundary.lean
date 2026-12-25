import Formalization1DalirrooyfardSosa2.Analysis.FiberDrift

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No query path exists at time `0`: every query path has a second-to-last
vertex whose rank is at most the time, but ranks are at least `1`. -/
-- INTERNAL: boundary value at t = 0, needed for the initial potential main.tex:298-311.
-- TEXLINE: main.tex:298-311
lemma queryPathAux_zero_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) : ∀ L : List V, ¬ QueryPathAux G π 0 L := by
  intro L
  induction L with
  | nil => intro h; exact h
  | cons b L ih =>
      cases L with
      | nil => intro h; exact h
      | cons a rest =>
          intro h
          simp only [QueryPathAux] at h
          have hle : rank π a ≤ 0 := h.2.1
          have hpos := rank_ne_zero π a
          omega

-- INTERNAL: `queryPathsAt` is empty at time 0.
-- TEXLINE: main.tex:298-311
lemma queryPathsAt_zero_eq_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    queryPathsAt G π 0 a b = ∅ := by
  classical
  ext P
  constructor
  · intro hP
    rw [mem_queryPathsAt] at hP
    exact False.elim (queryPathAux_zero_false G π P.reverse hP.2)
  · intro hP
    exact False.elim ((Finset.notMem_empty P) hP)

-- INTERNAL: no query path exists at time 0.
-- TEXLINE: main.tex:298-311
lemma queryPathCountAt_zero_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    queryPathCountAt G π 0 a b = 0 := by
  unfold queryPathCountAt
  rw [queryPathsAt_zero_eq_empty]
  simp

/-- Every dangerous path at time `0` has length exactly `2`. -/
-- INTERNAL: classification of dangerous paths at t = 0.
-- TEXLINE: main.tex:298-311
lemma dangerousAt_zero_eq_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {P : List V} (h : DangerousAt G π 0 P) :
    ∃ u z : V, P = [u, z] := by
  have hlen : 2 ≤ P.length := dangerousAt_length_two_le G π h
  obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlen
  have h' : DangerousAt G π 0 (Q ++ [u, z]) := by rwa [hP] at h
  have hd := (dangerousAt_append_last G π 0 Q u z).mp h'
  rcases hd.2.2.2.1 with hQnil | hq
  · exact ⟨u, z, by rw [hP, hQnil]; simp⟩
  · exfalso
    exact queryPathAux_zero_false G π (Q ++ [u]).reverse hq

-- INTERNAL: the set of dangerous paths at time 0 is the singleton `[a,b]`.
-- TEXLINE: main.tex:298-311
lemma dangerousPathsAt_zero_eq_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) (hab : G.Adj a b) :
    dangerousPathsAt G π 0 a b = {[a, b]} := by
  classical
  ext P
  rw [Finset.mem_singleton]
  constructor
  · intro hP
    rw [mem_dangerousPathsAt] at hP
    rcases hP with ⟨⟨R, hPab⟩, hD⟩
    obtain ⟨u, z, hPuz⟩ := dangerousAt_zero_eq_pair G π hD
    have hEq' : P = a :: b :: R := hPab
    rw [hPuz] at hEq'
    have hRnil : R = [] := by
      have hl := congrArg List.length hEq'
      simpa using hl
    rw [hPab, hRnil]
  · intro hP
    rw [mem_dangerousPathsAt]
    refine ⟨⟨[], ?_⟩, ?_⟩
    · simp [hP]
    · subst hP
      have hda : DangerousAt G π 0 ([] ++ [a, b]) := by
        rw [dangerousAt_append_last]
        refine ⟨hab, ?_, ?_, Or.inl rfl, ?_⟩
        · have := rank_ne_zero π a; omega
        · have := rank_ne_zero π b; omega
        · intro v _ hle hv
          have := rank_ne_zero π v
          omega
      simpa using hda

-- INTERNAL: dangerous-path count at time 0 is 1 on an edge.
-- TEXLINE: main.tex:298-311
lemma dangerousPathCountAt_zero_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) (hab : G.Adj a b) :
    dangerousPathCountAt G π 0 a b = 1 := by
  unfold dangerousPathCountAt
  rw [dangerousPathsAt_zero_eq_singleton G π a b hab]
  simp

/-- Initial potential value: `Φ_0(a,b) = 1/2` for an edge `(a,b)`. -/
-- PAPER: main.tex:298-311
lemma potentialAt_zero_eq_half (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) (hab : G.Adj a b) :
    potentialAt G π 0 a b = (1 / 2 : ℝ) := by
  unfold potentialAt
  rw [queryPathCountAt_zero_eq_zero G π a b,
    dangerousPathCountAt_zero_eq_one G π a b hab]
  norm_num

/-- There are no dangerous paths once all vertices are revealed. -/
-- PAPER: main.tex:307-311
lemma dangerousPathCountAt_card_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    dangerousPathCountAt G π (Fintype.card V) a b = 0 := by
  classical
  unfold dangerousPathCountAt
  rw [Finset.card_eq_zero]
  ext P
  constructor
  · intro hP
    rw [mem_dangerousPathsAt] at hP
    have hD : DangerousAt G π (Fintype.card V) P := hP.2
    have hlen : 2 ≤ P.length := dangerousAt_length_two_le G π hD
    obtain ⟨Q, u, z, hPuz⟩ := exists_append_last_two hlen
    have h' : DangerousAt G π (Fintype.card V) (Q ++ [u, z]) := by rwa [hPuz] at hD
    have hd := (dangerousAt_append_last G π (Fintype.card V) Q u z).mp h'
    have hru : Fintype.card V < rank π u := hd.2.1
    have hle := rank_le_card π u
    omega
  · intro hP
    exact False.elim ((Finset.notMem_empty P) hP)

/-- Terminal potential value: only query paths remain when all vertices are
revealed. -/
-- PAPER: main.tex:307-311
lemma potentialAt_card_eq_queryPathCountAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    potentialAt G π (Fintype.card V) a b =
      (queryPathCountAt G π (Fintype.card V) a b : ℝ) := by
  unfold potentialAt
  rw [dangerousPathCountAt_card_eq_zero G π a b]
  ring

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
