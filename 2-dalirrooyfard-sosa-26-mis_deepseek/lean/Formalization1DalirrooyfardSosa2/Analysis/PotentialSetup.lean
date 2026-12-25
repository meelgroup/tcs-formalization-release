import Formalization1DalirrooyfardSosa2.Analysis.Evolution
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Length bounds for query and dangerous paths -/

lemma queryPathAux_pairwise_rank (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) :
    ∀ {L : List V}, QueryPathAux G π t L →
      L.Pairwise (fun x y => rank π y < rank π x) := by
  intro L
  induction L with
  | nil => intro h; exact False.elim h
  | cons b L ih =>
      cases L with
      | nil => intro h; exact False.elim h
      | cons a rest =>
          intro h
          simp only [QueryPathAux] at h
          rcases h with ⟨hEdge, hr, hrest⟩
          have hba : rank π a < rank π b := hEdge.2.1
          rcases hrest with hnil | htail
          · subst hnil
            simp [List.pairwise_cons, hba]
          · have hpairTail : (a :: rest).Pairwise (fun x y => rank π y < rank π x) :=
              ih htail
            rw [List.pairwise_cons]
            refine ⟨?_, hpairTail⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hyrest
            · exact hba
            · have hy' : rank π y < rank π a :=
                (List.pairwise_cons.mp hpairTail).1 y hyrest
              omega

lemma nodup_of_pairwise_rank_gt (π : V ≃ Fin (Fintype.card V))
    {L : List V} (h : L.Pairwise (fun x y => rank π y < rank π x)) :
    L.Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      rw [List.pairwise_cons] at h
      rw [List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro ha
      have hlt : rank π a < rank π a := h.1 a ha
      omega

lemma queryPathAt_nodup (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {P : List V}
    (h : QueryPathAt G π t P) : P.Nodup := by
  rw [QueryPathAt] at h
  have hpair := queryPathAux_pairwise_rank G π t h
  have hnd := nodup_of_pairwise_rank_gt π hpair
  exact List.nodup_reverse.mp hnd

lemma queryPathAt_length_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {P : List V}
    (h : QueryPathAt G π t P) : P.length ≤ Fintype.card V :=
  (queryPathAt_nodup G π h).length_le_card

lemma queryPathAt_append_last_rank_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (Q : List V) (u z : V)
    (h : QueryPathAt G π t (Q ++ [u, z])) :
    rank π u ≤ t ∧ ∀ x ∈ Q, rank π x ≤ t := by
  revert u z
  induction Q using List.reverseRecOn with
  | nil =>
      intro u z h
      rw [queryPathAt_append_last] at h
      exact ⟨h.2.1, by simp⟩
  | append_singleton Q' v ih =>
      intro u z h
      rw [queryPathAt_append_last] at h
      refine ⟨h.2.1, ?_⟩
      have hpref : QueryPathAt G π t (Q' ++ [v, u]) := by
        rcases h.2.2 with hnil | hp
        · exfalso
          have : Q' ++ [v] = [] := hnil
          simp at this
        · simpa [List.append_assoc] using hp
      have hrec := ih v u hpref
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxQ | rfl
      · exact hrec.2 x hxQ
      · exact hrec.1

lemma queryPathAt_rank_le_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {P : List V} {u : V}
    (h : QueryPathAt G π t (P ++ [u])) {x : V} (hx : x ∈ P) :
    rank π x ≤ t := by
  rcases List.eq_nil_or_concat' P with rfl | ⟨Q, v, rfl⟩
  · simp at hx
  · have h' : QueryPathAt G π t (Q ++ [v, u]) := by
      simpa [List.append_assoc] using h
    have hle := queryPathAt_append_last_rank_le G π Q v u h'
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hxQ | rfl
    · exact hle.2 x hxQ
    · exact hle.1

lemma dangerousAt_length_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {P : List V}
    (h : DangerousAt G π t P) : 2 ≤ P.length := by
  rw [DangerousAt] at h
  cases hp : P.reverse with
  | nil => rw [hp] at h; simp [DangerousAux] at h
  | cons z xs =>
      cases xs with
      | nil => rw [hp] at h; simp [DangerousAux] at h
      | cons u ys =>
          have hlen : P.reverse.length = (z :: u :: ys).length := by rw [hp]
          rw [List.length_reverse] at hlen
          simp at hlen
          omega

lemma dangerousAt_nodup (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {P : List V}
    (h : DangerousAt G π t P) : P.Nodup := by
  have hlen : 2 ≤ P.length := dangerousAt_length_two_le G π h
  obtain ⟨Q, u, z, hP⟩ := exists_append_last_two hlen
  rw [hP] at h ⊢
  rw [dangerousAt_append_last] at h
  rcases h with ⟨hadj, hru, hrz, hpref, hnn⟩
  have huz : u ≠ z := G.ne_of_adj hadj
  by_cases hQ : Q = []
  · subst hQ
    simp [List.nodup_cons, huz, huz.symm]
  · have hpre : QueryPathAt G π t (Q ++ [u]) := by
      rcases hpref with hnil | hp
      · exact absurd hnil hQ
      · exact hp
    have hndP0 : (Q ++ [u]).Nodup := queryPathAt_nodup G π hpre
    have hznot : z ∉ Q ++ [u] := by
      intro hzmem
      simp only [List.mem_append, List.mem_singleton] at hzmem
      rcases hzmem with hzQ | hzu
      · have hle : rank π z ≤ t := queryPathAt_rank_le_prefix G π hpre hzQ
        omega
      · exact huz hzu.symm
    have hnod : ((Q ++ [u]) ++ [z]).Nodup := by
      refine List.Nodup.append hndP0 (List.nodup_singleton z) ?_
      rw [List.disjoint_iff_ne]
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy
      subst hxy
      exact hznot hx
    simpa [List.append_assoc] using hnod

lemma dangerousAt_length_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} {P : List V}
    (h : DangerousAt G π t P) : P.length ≤ Fintype.card V :=
  (dangerousAt_nodup G π h).length_le_card

/-! ## Finite universe of bounded-length paths and path counts -/

/-- Second-to-last vertex of a list, if it has at least two entries. -/
def penult? {V : Type*} (R : List V) : Option V :=
  R.dropLast.getLast?

lemma penult?_append_last_two {V : Type*} (Q : List V) (u z : V) :
    penult? (Q ++ [u, z]) = some u := by
  simp [penult?]

lemma getLast?_append_last_two {V : Type*} (Q : List V) (u z : V) :
    (Q ++ [u, z]).getLast? = some z := by
  simp

noncomputable def pathUniverse (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) :
    Finset (List V) :=
  (Finset.range (n + 1)).biUnion fun l =>
    (Finset.univ : Finset (Fin l → V)).image (fun f => List.ofFn f)

lemma mem_pathUniverse (n : ℕ) {p : List V} :
    p ∈ pathUniverse V n ↔ p.length ≤ n := by
  classical
  unfold pathUniverse
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, hp⟩
    rw [Finset.mem_image] at hp
    rcases hp with ⟨f, _, rfl⟩
    rw [List.length_ofFn]
    have := Finset.mem_range.mp hl
    omega
  · intro hlen
    refine ⟨p.length, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin p.length => p.get i, Finset.mem_univ _, ?_⟩
    exact List.ofFn_get p

/-- `P` begins with the ordered pair `(a,b)`. -/
def StartsWith (a b : V) (P : List V) : Prop :=
  ∃ R : List V, P = a :: b :: R

lemma startsWith_append_singleton {a b : V} {P : List V} {w : V}
    (hlen : 2 ≤ P.length) :
    StartsWith a b (P ++ [w]) ↔ StartsWith a b P := by
  rcases P with _ | ⟨x, _ | ⟨y, P'⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.cons_append, StartsWith]
    constructor
    · rintro ⟨R, hR⟩
      simp only [List.cons.injEq] at hR
      exact ⟨P', by simp [hR.1, hR.2.1]⟩
    · rintro ⟨R, hR⟩
      simp only [List.cons.injEq] at hR
      exact ⟨P' ++ [w], by simp [hR.1, hR.2.1]⟩

noncomputable def queryPathsAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) : Finset (List V) :=
  by
    classical
    exact (pathUniverse V (Fintype.card V)).filter
      (fun P => StartsWith a b P ∧ QueryPathAt G π t P)

noncomputable def dangerousPathsAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) : Finset (List V) :=
  by
    classical
    exact (pathUniverse V (Fintype.card V)).filter
      (fun P => StartsWith a b P ∧ DangerousAt G π t P)

noncomputable def queryPathCountAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) : ℕ :=
  (queryPathsAt G π t a b).card

noncomputable def dangerousPathCountAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) : ℕ :=
  (dangerousPathsAt G π t a b).card

noncomputable def potentialAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) : ℝ :=
  (queryPathCountAt G π t a b : ℝ) +
    (1 / 2 : ℝ) * (dangerousPathCountAt G π t a b : ℝ)

lemma mem_queryPathsAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) (P : List V) :
    P ∈ queryPathsAt G π t a b ↔
      StartsWith a b P ∧ QueryPathAt G π t P := by
  classical
  unfold queryPathsAt
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro h
    refine ⟨?_, h⟩
    exact (mem_pathUniverse _).mpr (queryPathAt_length_le_card G π h.2)

lemma mem_dangerousPathsAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (a b : V) (P : List V) :
    P ∈ dangerousPathsAt G π t a b ↔
      StartsWith a b P ∧ DangerousAt G π t P := by
  classical
  unfold dangerousPathsAt
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro h
    refine ⟨?_, h⟩
    exact (mem_pathUniverse _).mpr (dangerousAt_length_le_card G π h.2)

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
