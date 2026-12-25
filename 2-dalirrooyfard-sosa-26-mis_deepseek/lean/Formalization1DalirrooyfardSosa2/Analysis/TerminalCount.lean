import Formalization1DalirrooyfardSosa2.Analysis.ProgramBridge

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2
open Formalization1DalirrooyfardSosa2.Program

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of nonempty `QueryEdge` chains starting at `v`, counted by well-founded recursion
along strictly increasing rank. -/
noncomputable def pathCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v : V) : ℕ :=
  WellFounded.fix (measure (fun w => Fintype.card V - rank π w)).wf
    (fun w rec =>
      1 + ∑ u : V,
        if hQ : QueryEdge G π w u then
          rec u (by
            have hlt : rank π w < rank π u := hQ.2.1
            have hu := rank_le_card π u
            exact Nat.sub_lt_sub_left (lt_of_lt_of_le hlt hu) hlt)
        else 0) v

lemma pathCount_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v : V) :
    pathCount G π v =
      1 + ∑ u : V, if QueryEdge G π v u then pathCount G π u else 0 := by
  classical
  unfold pathCount
  rw [WellFounded.fix_eq]
  rfl

lemma forestCount_eq_pathCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) :
    ∀ v : V,
      forestCountVertex v (unfoldedForest G π) = pathCount G π v := by
  classical
  let P : ℕ → Prop := fun m => ∀ v : V,
    Fintype.card V - rank π v = m →
      forestCountVertex v (unfoldedForest G π) = pathCount G π v
  have hP : ∀ m, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro v hv
        rw [forestCount_recurrence G π v, pathCount_eq G π v]
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        by_cases hQ : QueryEdge G π v u
        · simp only [hQ, if_true]
          apply ih (Fintype.card V - rank π u)
          · have hlt : rank π v < rank π u := hQ.2.1
            have hvv := rank_le_card π v
            have huu := rank_le_card π u
            omega
          · rfl
        · simp only [hQ, if_false]
  intro v
  exact hP (Fintype.card V - rank π v) v rfl

/-- Terminal number of query paths beginning with the ordered edge `(a,b)`. -/
noncomputable def terminalQueryPathCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) : ℕ :=
  if QueryEdge G π a b then pathCount G π b else 0

lemma directCallCount_eq_terminalQueryPathCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    Program.directCallCount G π a b = terminalQueryPathCount G π a b := by
  classical
  rw [forestDirectCalls_eq_indicator G π a b]
  unfold terminalQueryPathCount
  by_cases hQ : QueryEdge G π a b
  · simp only [hQ, if_true]
    exact forestCount_eq_pathCount G π b
  · simp only [hQ, if_false]

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
