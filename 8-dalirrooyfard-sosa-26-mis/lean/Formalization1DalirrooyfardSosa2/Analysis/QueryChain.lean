import Formalization1DalirrooyfardSosa2.Analysis.PotentialSetup

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma queryPathAt_cons_cons (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) :
    ∀ rest : List V,
      QueryPathAt G π t (a :: b :: rest) ↔
        QueryEdge G π a b ∧ rank π a ≤ t ∧
          (rest = [] ∨ QueryPathAt G π t (b :: rest)) := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil =>
      constructor
      · intro h
        have h1 : QueryPathAt G π t ([] ++ [a, b]) := by simpa using h
        have h2 := (queryPathAt_append_last G π t [] a b).mp h1
        exact ⟨h2.1, h2.2.1, Or.inl rfl⟩
      · rintro ⟨hE, hra, _⟩
        have h := (queryPathAt_append_last G π t [] a b).mpr ⟨hE, hra, Or.inl rfl⟩
        simpa using h
  | append_singleton R z ih =>
      by_cases hR : R = []
      · subst hR
        constructor
        · intro h
          have h1 : QueryPathAt G π t ([a] ++ [b, z]) := by simpa using h
          have h2 := (queryPathAt_append_last G π t [a] b z).mp h1
          rcases h2 with ⟨hEb, hrb, hpref⟩
          have hpref' : QueryPathAt G π t ([a] ++ [b]) := by
            rcases hpref with hnil | hp
            · simp at hnil
            · exact hp
          simp only [List.cons_append, List.nil_append] at hpref'
          have hpref'' := (queryPathAt_append_last G π t [] a b).mp hpref'
          have hQright : QueryPathAt G π t (b :: [z]) := by
            have hq := (queryPathAt_append_last G π t [] b z).mpr ⟨hEb, hrb, Or.inl rfl⟩
            simpa using hq
          exact ⟨hpref''.1, hpref''.2.1, Or.inr hQright⟩
        · rintro ⟨hEab, hra, hrest⟩
          have hQright : QueryPathAt G π t (b :: [z]) := by
            rcases hrest with hnil | hp
            · simp at hnil
            · exact hp
          have hQright' : QueryPathAt G π t ([] ++ [b, z]) := by simpa using hQright
          have hbz := (queryPathAt_append_last G π t [] b z).mp hQright'
          have hQab : QueryPathAt G π t ([a] ++ [b]) := by
            have hq := (queryPathAt_append_last G π t [] a b).mpr ⟨hEab, hra, Or.inl rfl⟩
            simpa using hq
          have h := (queryPathAt_append_last G π t [a] b z).mpr
            ⟨hbz.1, hbz.2.1, Or.inr hQab⟩
          simpa using h
      · rcases List.eq_nil_or_concat' R with hRnil | ⟨R0, u, hReq⟩
        · exact absurd hRnil hR
        · have hRform : R = R0 ++ [u] := hReq
          -- rest = R ++ [z] = R0 ++ [u, z]
          have hrestform : R ++ [z] = R0 ++ [u, z] := by
            rw [hRform]; simp [List.append_assoc]
          -- both paths decompose at last two vertices (u,z)
          have hPform : a :: b :: (R ++ [z]) = (a :: b :: R0) ++ [u, z] := by
            rw [hrestform]; simp [List.append_assoc]
          have hQform : b :: (R ++ [z]) = (b :: R0) ++ [u, z] := by
            rw [hrestform]; simp [List.append_assoc]
          constructor
          · intro h
            have hp : QueryPathAt G π t ((a :: b :: R0) ++ [u, z]) := by
              rwa [← hPform]
            have hlast := (queryPathAt_append_last G π t (a :: b :: R0) u z).mp hp
            rcases hlast with ⟨hEuz, hru, hpref⟩
            have hpref' : QueryPathAt G π t (a :: b :: R) := by
              rcases hpref with hnil | hpreq
              · simp at hnil
              · have : (a :: b :: R0) ++ [u] = a :: b :: (R0 ++ [u]) := by simp
                rw [this] at hpreq
                rw [hRform]; exact hpreq
            have hih := (ih).mp hpref'
            refine ⟨hih.1, hih.2.1, Or.inr ?_⟩
            have hq : QueryPathAt G π t ((b :: R0) ++ [u, z]) := by
              exact (queryPathAt_append_last G π t (b :: R0) u z).mpr
                ⟨hEuz, hru, Or.inr (by
                  have hbR : QueryPathAt G π t (b :: R) := by
                    rcases hih.2.2 with hnil | hbR
                    · exact absurd hnil hR
                    · exact hbR
                  have : (b :: R0) ++ [u] = b :: R := by
                    rw [hRform]; simp
                  rwa [this])⟩
            rw [hQform]
            exact hq
          · rintro ⟨hEab, hra, hrest⟩
            have hbQ : QueryPathAt G π t (b :: (R ++ [z])) := by
              rcases hrest with hnil | hp
              · -- rest = R ++ [z] cannot be []
                have : R ++ [z] = [] := hnil
                simp at this
              · exact hp
            have hQform' : QueryPathAt G π t ((b :: R0) ++ [u, z]) := by
              rw [← hQform]
              exact hbQ
            have hlast := (queryPathAt_append_last G π t (b :: R0) u z).mp hQform'
            have hprefQ : QueryPathAt G π t (b :: R) := by
              rcases hlast.2.2 with hnil | hpreq
              · simp at hnil
              · have : (b :: R0) ++ [u] = b :: R := by rw [hRform]; simp
                rwa [this] at hpreq
            have hbR : QueryPathAt G π t (b :: R) := hprefQ
            have hih := (ih).mpr ⟨hEab, hra, Or.inr hbR⟩
            have hprefP : QueryPathAt G π t (a :: b :: R) := hih
            have hrel : R ≠ [] := hR
            have hp : QueryPathAt G π t ((a :: b :: R0) ++ [u, z]) := by
              exact (queryPathAt_append_last G π t (a :: b :: R0) u z).mpr
                ⟨hlast.1, hlast.2.1,
                  Or.inr (by
                    have : (a :: b :: R0) ++ [u] = a :: b :: R := by
                      rw [hRform]; simp
                    rwa [this])⟩
            rw [hPform]
            exact hp

def QueryChain (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) : List V → Prop
  | [] => False
  | [_] => False
  | a :: b :: rest => QueryEdge G π a b ∧
      (rest = [] ∨ QueryChain G π (b :: rest))

lemma queryPathAt_card_iff_chain (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) :
    ∀ P : List V,
      QueryPathAt G π (Fintype.card V) P ↔ QueryChain G π P := by
  intro P
  induction P with
  | nil => simp [QueryPathAt, QueryPathAux, QueryChain]
  | cons a P1 ih =>
      cases P1 with
      | nil => simp [QueryPathAt, QueryPathAux, QueryChain]
      | cons b rest =>
          rw [queryPathAt_cons_cons]
          simp only [QueryChain]
          have hra : rank π a ≤ Fintype.card V := rank_le_card π a
          constructor
          · rintro ⟨hE, _, hrest⟩
            refine ⟨hE, ?_⟩
            rcases hrest with hnil | hp
            · exact Or.inl hnil
            · exact Or.inr (ih.mp hp)
          · rintro ⟨hE, hrest⟩
            refine ⟨hE, hra, ?_⟩
            rcases hrest with hnil | hc
            · exact Or.inl hnil
            · exact Or.inr (ih.mpr hc)

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
