import Formalization1DalirrooyfardSosa2.Analysis.GreedySystem
import Mathlib.Data.List.Chain

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A terminal query edge: caller `v` queries callee `u`.  The no-neighbor clause is
evaluated in the final greedy independent set `IOf G π n`, which is equivalent to the
paper's time-dependent query condition once the rank threshold is revealed. -/
def QueryEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (u v : V) : Prop :=
  G.Adj u v ∧ rank π u < rank π v ∧
    ∀ w, G.Adj v w → rank π w < rank π u →
      w ∉ IOf G π (Fintype.card V)

/-- Query-path predicate, walked from the end of the list (reversed structural recursion). -/
def QueryPathAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) : List V → Prop
  | [] => False
  | [_] => False
  | b :: a :: rest =>
      QueryEdge G π a b ∧ rank π a ≤ t ∧
        (rest = [] ∨ QueryPathAux G π t (a :: rest))

/-- `p` is a query path at time `t`. -/
def QueryPathAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (p : List V) : Prop :=
  QueryPathAux G π t p.reverse

/-- Dangerous-path predicate (simple characterization), walked from the end. -/
def DangerousAux (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) : List V → Prop
  | [] => False
  | [_] => False
  | z :: u :: rest =>
      G.Adj u z ∧
        t < rank π u ∧ t < rank π z ∧
        (rest = [] ∨ QueryPathAux G π t (u :: rest)) ∧
        (∀ v, G.Adj z v → rank π v ≤ t →
          v ∉ IOf G π t)

/-- Combinatorial predicate for a path at time `t`. The counting proof uses
these explicit prefix conditions directly. No identification with the paper’s
conditional-probability definition of danger is needed or claimed. -/
def DangerousAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (p : List V) : Prop :=
  DangerousAux G π t p.reverse

lemma queryPathAt_append_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (Q : List V) (u z : V) :
    QueryPathAt G π t (Q ++ [u, z]) ↔
      QueryEdge G π u z ∧ rank π u ≤ t ∧
        (Q = [] ∨ QueryPathAt G π t (Q ++ [u])) := by
  have hrev : (Q ++ [u, z]).reverse = z :: u :: Q.reverse := by
    simp [List.reverse_append]
  have hrev2 : (Q ++ [u]).reverse = u :: Q.reverse := by
    simp [List.reverse_append]
  rw [QueryPathAt, hrev]
  simp only [QueryPathAux]
  have hq : (Q.reverse = [] ∨ QueryPathAux G π t (u :: Q.reverse)) ↔
      (Q = [] ∨ QueryPathAt G π t (Q ++ [u])) := by
    rw [List.reverse_eq_nil_iff]
    simp only [QueryPathAt, hrev2]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, hq.mp h.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, hq.mpr h.2.2⟩

lemma dangerousAt_append_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (Q : List V) (u z : V) :
    DangerousAt G π t (Q ++ [u, z]) ↔
      G.Adj u z ∧ t < rank π u ∧ t < rank π z ∧
        (Q = [] ∨ QueryPathAt G π t (Q ++ [u])) ∧
        (∀ v, G.Adj z v → rank π v ≤ t → v ∉ IOf G π t) := by
  have hrev : (Q ++ [u, z]).reverse = z :: u :: Q.reverse := by
    simp [List.reverse_append]
  have hrev2 : (Q ++ [u]).reverse = u :: Q.reverse := by
    simp [List.reverse_append]
  rw [DangerousAt, hrev]
  simp only [DangerousAux]
  have hq : (Q.reverse = [] ∨ QueryPathAux G π t (u :: Q.reverse)) ↔
      (Q = [] ∨ QueryPathAt G π t (Q ++ [u])) := by
    rw [List.reverse_eq_nil_iff]
    simp only [QueryPathAt, hrev2]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, hq.mp h.2.2.2.1, h.2.2.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, hq.mpr h.2.2.2.1, h.2.2.2.2⟩

lemma queryPathAux_up (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t t' : ℕ} (ht : t ≤ t') :
    ∀ {L : List V}, QueryPathAux G π t L → QueryPathAux G π t' L
  | [], h => h
  | [_], h => h
  | b :: a :: rest, h => by
      simp only [QueryPathAux] at h ⊢
      exact ⟨h.1, le_trans h.2.1 ht,
        h.2.2.imp id (fun hr => queryPathAux_up G π ht hr)⟩

lemma queryPathAt_up (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t t' : ℕ} (ht : t ≤ t') {p : List V}
    (hp : QueryPathAt G π t p) : QueryPathAt G π t' p := by
  rw [QueryPathAt] at hp ⊢
  exact queryPathAux_up G π ht hp

lemma queryPathAt_down_append (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t t' : ℕ} (ht : t' ≤ t) :
    ∀ (Q : List V) (u z : V),
      QueryPathAt G π t (Q ++ [u, z]) → rank π u ≤ t' →
      QueryPathAt G π t' (Q ++ [u, z]) := by
  intro Q
  induction Q using List.reverseRecOn with
  | nil =>
      intro u z hq hu
      rw [queryPathAt_append_last] at hq ⊢
      exact ⟨hq.1, hu, Or.inl rfl⟩
  | append_singleton Q' v ih =>
      intro u z hq hu
      rw [queryPathAt_append_last] at hq
      rw [queryPathAt_append_last]
      refine ⟨hq.1, hu, ?_⟩
      rcases hq.2.2 with hnil | hpref
      · exact absurd hnil (by simp)
      · -- hpref : QueryPathAt t ((Q' ++ [v]) ++ [u])
        have hpref' : QueryPathAt G π t (Q' ++ [v, u]) := by
          simpa [List.append_assoc] using hpref
        have hpref'' := (queryPathAt_append_last G π t Q' v u).mp hpref'
        have hupper : rank π v ≤ t' := by
          have hvu : rank π v < rank π u := hpref''.1.2.1
          omega
        have hdown : QueryPathAt G π t' (Q' ++ [v, u]) :=
          ih v u hpref' hupper
        have hpref''' : QueryPathAt G π t' ((Q' ++ [v]) ++ [u]) := by
          simpa [List.append_assoc] using hdown
        exact Or.inr hpref'''

/-- If a query path at time `t` has its second-to-last vertex revealed by time `t'`,
it is a query path at time `t'`. -/
lemma queryPathAt_down_of_secondlast (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t t' : ℕ} (hle : t' ≤ t) {Q : List V} {u z : V}
    (hp : QueryPathAt G π t (Q ++ [u, z])) (hu : rank π u ≤ t') :
    QueryPathAt G π t' (Q ++ [u, z]) :=
  queryPathAt_down_append G π hle Q u z hp hu

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
