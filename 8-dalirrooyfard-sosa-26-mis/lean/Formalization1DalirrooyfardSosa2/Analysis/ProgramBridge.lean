import Formalization1DalirrooyfardSosa2.Analysis.Evolution
import Formalization1DalirrooyfardSosa2.Model.Program
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2
open Formalization1DalirrooyfardSosa2.Program

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The ordered earlier-neighbor list -/

lemma mem_orderedEarlierNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v w : V) :
    w ∈ orderedEarlierNeighbors G π v ↔
      G.Adj v w ∧ rank π w < rank π v := by
  unfold orderedEarlierNeighbors
  dsimp only
  rw [List.mem_insertionSort]
  have hmem : w ∈ (List.finRange (Fintype.card V)).map
      (fun i : Fin (Fintype.card V) => π.symm i) := by
    rw [List.mem_map]
    refine ⟨π w, List.mem_finRange (π w), ?_⟩
    simp
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, hb⟩
    simpa using hb
  · intro h
    refine ⟨hmem, ?_⟩
    simp [h.1, h.2]

lemma orderedEarlierNeighbors_nodup (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v : V) :
    (orderedEarlierNeighbors G π v).Nodup := by
  unfold orderedEarlierNeighbors
  dsimp only
  set allVertices : List V :=
    (List.finRange (Fintype.card V)).map (fun i : Fin (Fintype.card V) => π.symm i) with hAV
  set earlier : List V := allVertices.filter
    (fun w : V => decide (G.Adj v w) && decide (rank π w < rank π v)) with hE
  have hndAll : allVertices.Nodup := by
    rw [hAV]
    exact (List.nodup_finRange _).map (fun a b h => π.symm.injective h)
  have hndEarlier : earlier.Nodup := by
    rw [hE]
    exact hndAll.filter _
  have hperm := List.perm_insertionSort
    (fun w₁ w₂ : V => rank π w₁ < rank π w₂) earlier
  exact hperm.nodup_iff.mpr hndEarlier

lemma orderedInsert_lt_eq_le (π : V ≃ Fin (Fintype.card V)) {a : V} {l : List V}
    (ha : a ∉ l) :
    List.orderedInsert (fun x y : V => rank π x < rank π y) a l =
      List.orderedInsert (fun x y : V => rank π x ≤ rank π y) a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      have hab : a ≠ b := by
        intro h; apply ha; simp [h]
      have hiff : (rank π a < rank π b) ↔ (rank π a ≤ rank π b) := by
        constructor
        · exact Nat.le_of_lt
        · intro hle
          by_contra hlt
          have hge : rank π b ≤ rank π a := Nat.le_of_not_lt hlt
          have heq : rank π a = rank π b := Nat.le_antisymm hle hge
          exact hab (rank_injective heq)
      have ha' : a ∉ l := by intro h; apply ha; simp [h]
      rw [List.orderedInsert_cons, List.orderedInsert_cons]
      by_cases h : rank π a < rank π b
      · have h' : rank π a ≤ rank π b := hiff.mp h
        simp [h, h']
      · have h' : ¬ rank π a ≤ rank π b := fun hle => h (hiff.mpr hle)
        simp [h, h', ih ha']

lemma insertionSort_lt_eq_le (π : V ≃ Fin (Fintype.card V)) :
    ∀ {l : List V}, l.Nodup →
      List.insertionSort (fun x y : V => rank π x < rank π y) l =
        List.insertionSort (fun x y : V => rank π x ≤ rank π y) l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.insertionSort_cons, List.insertionSort_cons, ih hnd.2]
      apply orderedInsert_lt_eq_le (π := π) (l :=
        List.insertionSort (fun x y : V => rank π x ≤ rank π y) l)
      intro hmem
      exact hnd.1 ((List.mem_insertionSort (r := fun x y : V => rank π x ≤ rank π y)).mp hmem)

lemma pairwise_lt_of_pairwise_le_nodup (π : V ≃ Fin (Fintype.card V)) :
    ∀ {l : List V}, l.Nodup →
      l.Pairwise (fun a b : V => rank π a ≤ rank π b) →
      l.Pairwise (fun a b : V => rank π a < rank π b) := by
  intro l
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a l ih =>
      intro hnd hp
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hp
      rw [List.pairwise_cons]
      refine ⟨?_, ih hnd.2 hp.2⟩
      intro b hb
      have hle := hp.1 b hb
      by_contra hlt
      have heq : rank π a = rank π b := Nat.le_antisymm hle (Nat.le_of_not_lt hlt)
      have hab : a = b := rank_injective heq
      subst hab
      exact hnd.1 hb

lemma orderedEarlierNeighbors_pairwise (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (v : V) :
    (orderedEarlierNeighbors G π v).Pairwise (fun a b => rank π a < rank π b) := by
  set allVertices : List V :=
    (List.finRange (Fintype.card V)).map (fun i : Fin (Fintype.card V) => π.symm i) with hAV
  set earlier : List V := allVertices.filter
    (fun w : V => decide (G.Adj v w) && decide (rank π w < rank π v)) with hE
  have hndAll : allVertices.Nodup := by
    rw [hAV]
    exact (List.nodup_finRange _).map (fun a b h => π.symm.injective h)
  have hndEarlier : earlier.Nodup := by
    rw [hE]; exact hndAll.filter _
  have hsortEq := insertionSort_lt_eq_le π hndEarlier
  haveI : Std.Total (fun a b : V => rank π a ≤ rank π b) :=
    ⟨fun a b => Nat.le_total (rank π a) (rank π b)⟩
  haveI : IsTrans V (fun a b : V => rank π a ≤ rank π b) :=
    ⟨fun a b c h1 h2 => Nat.le_trans h1 h2⟩
  have hpLe : (List.insertionSort (fun a b : V => rank π a ≤ rank π b) earlier).Pairwise
      (fun a b : V => rank π a ≤ rank π b) :=
    List.pairwise_insertionSort (fun a b : V => rank π a ≤ rank π b) earlier
  have hndSorted : (List.insertionSort (fun a b : V => rank π a ≤ rank π b) earlier).Nodup :=
    (List.perm_insertionSort (fun a b : V => rank π a ≤ rank π b) earlier).nodup_iff.mpr hndEarlier
  unfold orderedEarlierNeighbors
  dsimp only
  change (List.insertionSort (fun a b : V => rank π a < rank π b) earlier).Pairwise
    (fun a b : V => rank π a < rank π b)
  rw [hsortEq]
  exact pairwise_lt_of_pairwise_le_nodup π hndSorted hpLe

/-! ## Foldl scan and scanTrees -/

/-- One foldl-step of the scan, written out as a named function. -/
def scanStep {V : Type*} (child : V → CallTree V) :
    List (CallTree V) × Bool → V → List (CallTree V) × Bool
  | (childrenRev, stopped), w =>
      if stopped then (childrenRev, stopped)
      else
        let t := child w
        if t.rootResult then (t :: childrenRev, true)
        else (t :: childrenRev, false)

/-- Non-tail-recursive scan of a list of vertices with a fixed child-tree generator. -/
def scanTrees {V : Type*} (child : V → CallTree V) :
    List V → List (CallTree V) × Bool
  | [] => ([], false)
  | w :: rest =>
      let t := child w
      if t.rootResult then ([t], true)
      else
        let r := scanTrees child rest
        (t :: r.1, r.2)

lemma foldl_scanTrees {V : Type*} (child : V → CallTree V) (L : List V) :
    ∀ (acc : List (CallTree V)) (stopped : Bool),
      List.foldl (scanStep child) (acc, stopped) L =
        if stopped then (acc, true)
        else ((scanTrees child L).1.reverse ++ acc, (scanTrees child L).2) := by
  induction L with
  | nil =>
      intro acc stopped
      cases stopped <;> simp [scanTrees]
  | cons w rest ih =>
      intro acc stopped
      cases stopped with
      | true =>
          rw [List.foldl_cons]
          simp only [scanStep, if_true]
          exact ih acc true
      | false =>
          rw [List.foldl_cons]
          simp only [scanStep, Bool.false_eq_true, if_false]
          cases ht : (child w).rootResult with
          | true =>
              simp only [ht, if_true]
              rw [ih (child w :: acc) true]
              simp [scanTrees, ht]
          | false =>
              simp only [ht, Bool.false_eq_true, if_false]
              rw [ih (child w :: acc) false]
              have hscan : scanTrees child (w :: rest) =
                  (child w :: (scanTrees child rest).1, (scanTrees child rest).2) := by
                simp [scanTrees, ht]
              rw [hscan]
              simp only [List.reverse_cons, List.append_assoc]
              rfl

lemma scanTrees_subset {V : Type*} (child : V → CallTree V) {L : List V}
    {t : CallTree V} (ht : t ∈ (scanTrees child L).1) :
    ∃ w ∈ L, child w = t := by
  induction L with
  | nil => simp [scanTrees] at ht
  | cons w rest ih =>
      unfold scanTrees at ht
      dsimp only at ht
      split_ifs at ht with h
      · simp only [List.mem_singleton] at ht
        exact ⟨w, by simp, ht.symm⟩
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | hrest
        · exact ⟨w, by simp, rfl⟩
        · rcases ih hrest with ⟨u, hu, hut⟩
          exact ⟨u, by simp [hu], hut⟩

lemma scanTrees_rootVertex_nodup {V : Type*} (child : V → CallTree V)
    (hvert : ∀ w, (child w).rootVertex = w) :
    ∀ {L : List V}, L.Nodup → ((scanTrees child L).1.map CallTree.rootVertex).Nodup
  | [], _ => by simp [scanTrees]
  | w :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      unfold scanTrees
      dsimp only
      split_ifs with h
      · simp [hvert]
      · have hmap : (List.map CallTree.rootVertex
            ((child w) :: (scanTrees child rest).1)) =
            w :: (List.map CallTree.rootVertex (scanTrees child rest).1) := by
          simp [hvert]
        rw [hmap, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨t, ht, hrt⟩
          rcases scanTrees_subset child ht with ⟨u, hu, hut⟩
          have huw : u = w := by
            calc u = CallTree.rootVertex (child u) := (hvert u).symm
              _ = CallTree.rootVertex t := by rw [hut]
              _ = w := hrt
          exact hnd.1 (huw ▸ hu)
        · exact scanTrees_rootVertex_nodup child hvert hnd.2

lemma scanTrees_stopped_iff {V : Type*} (child : V → CallTree V) (L : List V) :
    (scanTrees child L).2 = true ↔ ∃ w ∈ L, (child w).rootResult = true := by
  induction L with
  | nil => simp [scanTrees]
  | cons w rest ih =>
      unfold scanTrees
      dsimp only
      split_ifs with ht
      · constructor
        · intro _; exact ⟨w, by simp, ht⟩
        · intro _; rfl
      · have hw : (child w).rootResult ≠ true := ht
        simp only [ih]
        constructor
        · rintro ⟨u, hu, hut⟩
          exact ⟨u, by simp [hu], hut⟩
        · rintro ⟨u, hu, hut⟩
          rcases List.mem_cons.mp hu with rfl | hurest
          · exact absurd hut hw
          · exact ⟨u, hurest, hut⟩

lemma scanTrees_mem_iff (π : V ≃ Fin (Fintype.card V)) (child : V → CallTree V)
    (hchild : Function.Injective child) {L : List V}
    (hsort : L.Pairwise (fun a b => rank π a < rank π b))
    {w : V} (hw : w ∈ L) :
    child w ∈ (scanTrees child L).1 ↔
      ∀ u ∈ L, rank π u < rank π w → (child u).rootResult = false := by
  induction L with
  | nil => simp at hw
  | cons a rest ih =>
      rw [List.pairwise_cons] at hsort
      have hrestSorted : rest.Pairwise (fun a b => rank π a < rank π b) := hsort.2
      have haw : ∀ u ∈ rest, rank π a < rank π u := hsort.1
      by_cases hwa : w = a
      · rw [hwa]
        have hnone : ∀ u ∈ a :: rest, rank π u < rank π a → False := by
          intro u hu hlt
          rcases List.mem_cons.mp hu with rfl | hurest
          · omega
          · have := haw u hurest; omega
        have hmem : child a ∈ (scanTrees child (a :: rest)).1 := by
          unfold scanTrees
          dsimp only
          cases hr : (child a).rootResult <;> simp [hr]
        constructor
        · intro _; intro u hu hlt; exact absurd hlt (hnone u hu)
        · intro _; exact hmem
      · have hwrest : w ∈ rest := by
          rcases List.mem_cons.mp hw with h | h
          · exact absurd h hwa
          · exact h
        have hainfo : rank π a < rank π w := haw w hwrest
        have hw_mem := ih hrestSorted hwrest
        cases hr : (child a).rootResult with
        | true =>
            have hscan : scanTrees child (a :: rest) = ([child a], true) := by
              simp [scanTrees, hr]
            rw [hscan]
            have hnotmem : child w ∉ ([child a] : List (CallTree V)) := by
              simp only [List.mem_singleton]
              intro hEq
              exact hwa (hchild hEq)
            constructor
            · intro hmem; exact absurd hmem hnotmem
            · intro hall
              have hfalsea : (child a).rootResult = false := hall a (by simp) hainfo
              rw [hr] at hfalsea
              exact absurd hfalsea (by simp)
        | false =>
            have hscan : scanTrees child (a :: rest) =
                (child a :: (scanTrees child rest).1, (scanTrees child rest).2) := by
              simp [scanTrees, hr]
            rw [hscan, List.mem_cons]
            have hnotfirst : ¬ child w = child a := by
              intro hEq; exact hwa (hchild hEq)
            constructor
            · intro hmem
              rcases hmem with hEq | hrestmem
              · exact absurd hEq hnotfirst
              · intro u hu hlt
                rcases List.mem_cons.mp hu with rfl | hurest
                · exact hr
                · exact (hw_mem.mp hrestmem) u hurest hlt
            · intro hall
              right
              apply hw_mem.mpr
              intro u hu hlt
              exact hall u (by simp [hu]) hlt

/-! ## Semantics of `rgmisTree` -/

lemma rgmisTree_rootVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (fuel : ℕ) (v : V) :
    (rgmisTree G π fuel v).rootVertex = v := by
  cases fuel with
  | zero => rfl
  | succ f =>
      simp only [rgmisTree, CallTree.rootVertex]

lemma rgmisTree_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (fuel : ℕ) (v : V) :
    rgmisTree G π (fuel + 1) v =
      CallTree.node v
        (!(scanTrees (fun w => rgmisTree G π fuel w)
            (orderedEarlierNeighbors G π v)).2)
        ((scanTrees (fun w => rgmisTree G π fuel w)
            (orderedEarlierNeighbors G π v)).1) := by
  simp only [rgmisTree]
  set ws : List V := orderedEarlierNeighbors G π v with hws
  have hstep : (fun (acc : List (CallTree V) × Bool) (w : V) =>
      let (childrenRev, stopped) := acc
      if stopped then acc
      else
        let t := rgmisTree G π fuel w
        if t.rootResult then (t :: childrenRev, true)
        else (t :: childrenRev, false)) =
      scanStep (fun w => rgmisTree G π fuel w) := by
    funext acc w
    rcases acc with ⟨childrenRev, stopped⟩
    cases stopped <;> simp [scanStep]
  rw [hstep]
  have hfold := foldl_scanTrees (fun w => rgmisTree G π fuel w) ws [] false
  simp only [Bool.false_eq_true, if_false] at hfold
  rw [hfold]
  simp [ws]

/-- Children list of a call tree. -/
def childrenOf {W : Type*} : CallTree W → List (CallTree W)
  | .node _ _ ch => ch

/-- A call tree is `Good` when every node has exactly the query-edge children and the
root result matches greedy membership in `I_n`. -/
inductive GoodTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) : CallTree V → Prop
  | node {v : V} {r : Bool} {ch : List (CallTree V)} :
      (∀ c ∈ ch, GoodTree G π c) →
      (ch.map CallTree.rootVertex).Nodup →
      (∀ a, (∃ c ∈ ch, c.rootVertex = a) ↔ QueryEdge G π a v) →
      ((r = true) ↔ v ∈ IOf G π (Fintype.card V)) →
      GoodTree G π (.node v r ch)

lemma GoodTree.children_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : CallTree V} (h : GoodTree G π t) :
    ∀ c ∈ childrenOf t, GoodTree G π c := by
  cases t with
  | node v r ch =>
      cases h with
      | node h1 _ _ _ => exact h1

lemma GoodTree.children_nodup (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : CallTree V} (h : GoodTree G π t) :
    (childrenOf t |>.map CallTree.rootVertex).Nodup := by
  cases t with
  | node v r ch =>
      cases h with
      | node _ h2 _ _ => exact h2

lemma GoodTree.children_rootVertex_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : CallTree V} (h : GoodTree G π t) (a : V) :
    (∃ c ∈ childrenOf t, c.rootVertex = a) ↔ QueryEdge G π a t.rootVertex := by
  cases t with
  | node v r ch =>
      cases h with
      | node _ _ h3 _ => exact h3 a

lemma GoodTree.rootResult_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : CallTree V} (h : GoodTree G π t) :
    (t.rootResult = true) ↔ t.rootVertex ∈ IOf G π (Fintype.card V) := by
  cases t with
  | node v r ch =>
      cases h with
      | node _ _ _ h4 => exact h4

lemma rgmisTree_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) :
    ∀ (fuel : ℕ) (v : V), rank π v ≤ fuel → GoodTree G π (rgmisTree G π fuel v) := by
  intro fuel
  induction fuel with
  | zero =>
      intro v hv
      have := rank_ne_zero π v
      omega
  | succ fuel ih =>
      intro v hv
      let child : V → CallTree V := fun w => rgmisTree G π fuel w
      let L : List V := orderedEarlierNeighbors G π v
      have htree : rgmisTree G π (fuel + 1) v =
          CallTree.node v (!(scanTrees child L).2) (scanTrees child L).1 := by
        simpa [child, L] using rgmisTree_succ G π fuel v
      rw [htree]
      have hchildGood : ∀ w ∈ L, GoodTree G π (child w) := by
        intro w hw
        have hrank : rank π w < rank π v := ((mem_orderedEarlierNeighbors G π v w).mp hw).2
        exact ih w (by omega)
      have hchildInj : Function.Injective child := by
        intro a b hab
        have ha := rgmisTree_rootVertex G π fuel a
        have hb := rgmisTree_rootVertex G π fuel b
        calc a = (child a).rootVertex := ha.symm
          _ = (child b).rootVertex := by rw [hab]
          _ = b := hb
      have hvert : ∀ w, (child w).rootVertex = w := rgmisTree_rootVertex G π fuel
      have hsort : L.Pairwise (fun a b => rank π a < rank π b) :=
        orderedEarlierNeighbors_pairwise G π v
      have hndL : L.Nodup := orderedEarlierNeighbors_nodup G π v
      have hchildResult : ∀ w ∈ L,
          ((child w).rootResult = true ↔ w ∈ IOf G π (Fintype.card V)) := by
        intro w hw
        have h := GoodTree.rootResult_iff G π (hchildGood w hw)
        rw [hvert w] at h
        exact h
      apply GoodTree.node
      · -- every child is good
        intro c hc
        rcases scanTrees_subset child hc with ⟨w, hw, rfl⟩
        exact hchildGood w hw
      · -- children root vertices are nodup
        exact scanTrees_rootVertex_nodup child hvert hndL
      · -- children root vertices are exactly QueryEdge
        intro a
        constructor
        · rintro ⟨c, hc, hroot⟩
          rcases scanTrees_subset child hc with ⟨w, hw, rfl⟩
          have hwa : w = a := by
            rw [hvert w] at hroot
            exact hroot
          subst hwa
          have hLinfo := (mem_orderedEarlierNeighbors G π v w).mp hw
          have hwScan : child w ∈ (scanTrees child L).1 := hc
          have hmem := (scanTrees_mem_iff π child hchildInj hsort hw).mp hwScan
          refine ⟨hLinfo.1.symm, hLinfo.2, ?_⟩
          intro u hadj hlt hmemI
          have huL : u ∈ L := (mem_orderedEarlierNeighbors G π v u).mpr ⟨hadj, by omega⟩
          have hud := hmem u huL hlt
          have htrue : (child u).rootResult = true := (hchildResult u huL).mpr hmemI
          rw [htrue] at hud
          exact absurd hud (by simp)
        · intro hQ
          have haL : a ∈ L := (mem_orderedEarlierNeighbors G π v a).mpr ⟨hQ.1.symm, hQ.2.1⟩
          have hscan : child a ∈ (scanTrees child L).1 := by
            apply (scanTrees_mem_iff π child hchildInj hsort haL).mpr
            intro u hu hlt
            have huLinfo := (mem_orderedEarlierNeighbors G π v u).mp hu
            have hnot : u ∉ IOf G π (Fintype.card V) :=
              hQ.2.2 u huLinfo.1 (by omega)
            cases hr : (child u).rootResult with
            | false => rfl
            | true =>
                have : u ∈ IOf G π (Fintype.card V) := (hchildResult u hu).mp hr
                exact absurd this hnot
          exact ⟨child a, hscan, hvert a⟩
      · -- root result matches greedy membership
        have hstopped : (scanTrees child L).2 = true ↔
            ∃ w, G.Adj v w ∧ rank π w < rank π v ∧
              w ∈ IOf G π (Fintype.card V) := by
          rw [scanTrees_stopped_iff]
          constructor
          · rintro ⟨w, hw, hres⟩
            have hLinfo := (mem_orderedEarlierNeighbors G π v w).mp hw
            have hmem : w ∈ IOf G π (Fintype.card V) := (hchildResult w hw).mp hres
            exact ⟨w, hLinfo.1, hLinfo.2, hmem⟩
          · rintro ⟨w, hadj, hlt, hmem⟩
            have hwL : w ∈ L := (mem_orderedEarlierNeighbors G π v w).mpr ⟨hadj, hlt⟩
            exact ⟨w, hwL, (hchildResult w hwL).mpr hmem⟩
        cases hs : (scanTrees child L).2 with
        | false =>
            simp only [Bool.not_false, true_iff]
            rw [IOf_selected_iff]
            intro w hadj hlt hwmem
            have : (scanTrees child L).2 = true := hstopped.mpr ⟨w, hadj, hlt, hwmem⟩
            rw [hs] at this
            exact absurd this (by simp)
        | true =>
            simp only [Bool.not_true]
            constructor
            · intro h; exact absurd h (by simp)
            · intro hvmem
              have hnot := (IOf_selected_iff G π v).mp hvmem
              rcases (hstopped.mp hs) with ⟨w, hadj, hlt, hwmem⟩
              exact absurd hwmem (hnot w hadj hlt)

/-! ## Occurrence counting and direct calls -/

/-- Multiplicity of a vertex in one call tree. -/
def CallTree.countVertex {W : Type*} [DecidableEq W] (x : W) : CallTree W → ℕ
  | .node v _ ch => (if v = x then 1 else 0) + (ch.map (CallTree.countVertex x)).sum

/-- Multiplicity of a vertex across a forest of call trees. -/
def forestCountVertex {W : Type*} [DecidableEq W] (x : W)
    (forest : List (CallTree W)) : ℕ :=
  (forest.map (CallTree.countVertex x)).sum

lemma sum_indicator_root_eq (π : V ≃ Fin (Fintype.card V))
    (child : V → CallTree V)
    (hchild_inj : Function.Injective child)
    (hvert : ∀ w, (child w).rootVertex = w)
    {L : List V} (hnd : L.Nodup)
    {a : V} (hmem : a ∈ L) :
    (L.map (fun w => if (child w).rootVertex = a then 1 else 0)).sum = 1 := by
  induction L with
  | nil => simp at hmem
  | cons w rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · have hrestZero : (rest.map (fun u => if (child u).rootVertex = a then 1 else 0)).sum = 0 := by
          have : ∀ u ∈ rest, (if (child u).rootVertex = a then 1 else 0) = 0 := by
            intro u hu
            have hne : u ≠ a := fun h => hnd.1 (h ▸ hu)
            have hrv : (child u).rootVertex = u := hvert u
            rw [hrv]
            simp [hne]
          exact List.sum_eq_zero (fun x hx => by
            rw [List.mem_map] at hx
            rcases hx with ⟨u, hu, rfl⟩
            exact this u hu)
        have hrv : (child a).rootVertex = a := hvert a
        simp [hrv, hrestZero]
      · have hne : w ≠ a := by
          intro h; subst h; exact hnd.1 hrest
        have hrv : (child w).rootVertex = w := hvert w
        simp only [List.map_cons, List.sum_cons, hrv]
        have hzero : (if w = a then (1 : ℕ) else 0) = 0 := by simp [hne]
        rw [hzero, zero_add]
        exact ih hnd.2 hrest

lemma sum_indicator_mem_nodup {W : Type*} [DecidableEq W] {a : W} :
    ∀ (l : List W), l.Nodup →
      (l.map fun x => if x = a then (1 : ℕ) else 0).sum =
        if a ∈ l then 1 else 0
  | [], _ => by simp
  | w :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      have ih := sum_indicator_mem_nodup (a := a) rest hnd.2
      by_cases hwa : w = a
      · subst w
        have hnot : a ∉ rest := hnd.1
        have hrest0 : (rest.map fun x => if x = a then (1 : ℕ) else 0).sum = 0 := by
          rw [ih]
          simp [hnot]
        simp [hrest0]
      · have hmem : a ∈ w :: rest ↔ a ∈ rest := by
          simp only [List.mem_cons]
          constructor
          · rintro (h | h)
            · exact absurd h.symm hwa
            · exact h
          · intro h; exact Or.inr h
        have hwa' : (if w = a then (1 : ℕ) else 0) = 0 := by simp [hwa]
        simp only [List.map_cons, List.sum_cons]
        rw [hwa', zero_add, ih]
        by_cases ha : a ∈ rest
        · have hmem2 : a ∈ w :: rest := by
            rw [List.mem_cons]; exact Or.inr ha
          simp [ha, hmem2]
        · have hne : a ≠ w := fun h => hwa h.symm
          have hmem2 : a ∉ w :: rest := by simpa [hne] using ha
          simp [ha, hmem2]

lemma sum_map_add_nat {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

lemma list_sum_map_mul_right_nat {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

noncomputable instance decidableQueryEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (u v : V) :
    Decidable (QueryEdge G π u v) :=
  Classical.propDecidable _

def CallTree.size {W : Type*} : CallTree W → ℕ
  | .node _ _ ch => 1 + (ch.map CallTree.size).sum

lemma list_le_sum_map_nat {α : Type*} {f : α → ℕ} {l : List α} {x : α}
    (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | h
      · rw [List.map_cons, List.sum_cons]; omega
      · rw [List.map_cons, List.sum_cons]
        have := ih h
        omega

lemma goodTree_directCalls (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    ∀ (n : ℕ) (t : CallTree V), CallTree.size t ≤ n → GoodTree G π t →
      CallTree.directCalls a b t =
        if QueryEdge G π a b then CallTree.countVertex b t else 0 := by
  classical
  intro n
  induction n with
  | zero =>
      intro t ht hgood
      cases t with
      | node v r ch => simp [CallTree.size] at ht
  | succ n ih =>
      intro t ht hgood
      cases t with
      | node v r ch =>
          cases hgood with
          | node hgoodch hnd hex hres =>
              have hsumle : (ch.map CallTree.size).sum ≤ n := by
                simp [CallTree.size] at ht
                omega
              have hchild : ∀ c ∈ ch,
                  CallTree.directCalls a b c =
                    if QueryEdge G π a b then CallTree.countVertex b c else 0 := by
                intro c hc
                exact ih c (by
                  have := list_le_sum_map_nat (f := CallTree.size) hc
                  omega) (hgoodch c hc)
              unfold CallTree.directCalls CallTree.countVertex
              have hsum := sum_map_add_nat ch
                (fun child : CallTree V => if v = b ∧ child.rootVertex = a then (1 : ℕ) else 0)
                (fun child : CallTree V => CallTree.directCalls a b child)
              rw [hsum]
              have hsumChild : (ch.map fun child : CallTree V =>
                  CallTree.directCalls a b child).sum =
                  (if QueryEdge G π a b then
                    (ch.map fun child : CallTree V => CallTree.countVertex b child).sum
                  else 0) := by
                have : (ch.map fun child : CallTree V =>
                    CallTree.directCalls a b child) =
                    ch.map fun child : CallTree V =>
                      if QueryEdge G π a b then CallTree.countVertex b child else 0 := by
                  apply List.map_congr_left
                  intro child hc
                  exact hchild child hc
                rw [this]
                by_cases hQ : QueryEdge G π a b <;> simp [hQ]
              have hind : (ch.map fun child : CallTree V =>
                  if v = b ∧ child.rootVertex = a then (1 : ℕ) else 0).sum =
                  if v = b ∧ QueryEdge G π a b then 1 else 0 := by
                by_cases hvb : v = b
                · subst v
                  have hmap2 : (ch.map fun child : CallTree V =>
                      if b = b ∧ child.rootVertex = a then (1 : ℕ) else 0) =
                      (ch.map fun child : CallTree V =>
                        if child.rootVertex = a then (1 : ℕ) else 0) := by
                    apply List.map_congr_left
                    intro child hc; simp
                  rw [hmap2]
                  have hmap3 : (ch.map fun child : CallTree V =>
                      if child.rootVertex = a then (1 : ℕ) else 0) =
                      (ch.map CallTree.rootVertex).map (fun x => if x = a then (1 : ℕ) else 0) := by
                    rw [List.map_map]
                    rfl
                  rw [hmap3]
                  have hmemRoot : a ∈ ch.map CallTree.rootVertex ↔ QueryEdge G π a b := by
                    rw [List.mem_map]
                    constructor
                    · rintro ⟨c, hc, hca⟩
                      rw [← hca]
                      exact (hex c.rootVertex).mp ⟨c, hc, rfl⟩
                    · intro hQ
                      rcases (hex a).mpr hQ with ⟨c, hc, hcr⟩
                      exact ⟨c, hc, hcr⟩
                  rw [sum_indicator_mem_nodup (a := a) (ch.map CallTree.rootVertex) hnd]
                  by_cases hmem : a ∈ ch.map CallTree.rootVertex
                  · have hQab : QueryEdge G π a b := hmemRoot.mp hmem
                    simp [hmem, hQab]
                  · have hQab : ¬ QueryEdge G π a b := fun h => hmem (hmemRoot.mpr h)
                    simp [hmem, hQab]
                · simp [hvb]
              rw [hind, hsumChild]
              by_cases hQ : QueryEdge G π a b
              · by_cases hvb : v = b
                · simp [hQ, hvb, Nat.add_comm]
                · simp [hQ, hvb]
              · simp [hQ]

lemma unfoldedForest_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) :
    ∀ t ∈ unfoldedForest G π, GoodTree G π t := by
  intro t ht
  unfold unfoldedForest at ht
  rw [List.mem_map] at ht
  rcases ht with ⟨i, hi, rfl⟩
  apply rgmisTree_good
  exact rank_le_card π (π.symm i)

lemma forestDirectCalls_eq_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    Program.directCallCount G π a b =
      if QueryEdge G π a b then forestCountVertex b (unfoldedForest G π) else 0 := by
  classical
  unfold Program.directCallCount forestDirectCalls forestCountVertex
  set forest := unfoldedForest G π
  have hmap : (forest.map (CallTree.directCalls a b)) =
      forest.map (fun t : CallTree V =>
        if QueryEdge G π a b then CallTree.countVertex b t else 0) := by
    apply List.map_congr_left
    intro t ht
    exact goodTree_directCalls G π a b (CallTree.size t) t (le_refl _)
      (unfoldedForest_good G π t ht)
  rw [hmap]
  by_cases hQ : QueryEdge G π a b <;> simp [hQ]

lemma countVertex_eq_root_add_children (b : V) (t : CallTree V) :
    CallTree.countVertex b t =
      (if t.rootVertex = b then (1 : ℕ) else 0) +
        (childrenOf t |>.map (CallTree.countVertex b)).sum := by
  cases t with
  | node v r ch =>
      simp only [CallTree.countVertex, childrenOf, CallTree.rootVertex]
      rfl

lemma roots_nodup (π : V ≃ Fin (Fintype.card V)) :
    (((List.finRange (Fintype.card V)).map fun i => π.symm i)).Nodup :=
  (List.nodup_finRange _).map (fun a b h => π.symm.injective h)

lemma mem_roots (π : V ≃ Fin (Fintype.card V)) (b : V) :
    b ∈ (List.finRange (Fintype.card V)).map (fun i => π.symm i) := by
  rw [List.mem_map]
  refine ⟨π b, List.mem_finRange (π b), ?_⟩
  simp

lemma forest_root_indicator_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (b : V) :
    ((unfoldedForest G π).map fun t : CallTree V =>
      if t.rootVertex = b then (1 : ℕ) else 0).sum = 1 := by
  unfold unfoldedForest
  have hmap : ((List.finRange (Fintype.card V)).map
      (fun i : Fin (Fintype.card V) => rgmisTree G π (Fintype.card V) (π.symm i)) |>.map
        (fun t : CallTree V => if t.rootVertex = b then (1 : ℕ) else 0)) =
      (((List.finRange (Fintype.card V)).map fun i => π.symm i)).map
        (fun x => if x = b then (1 : ℕ) else 0) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp [rgmisTree_rootVertex]
  rw [hmap, sum_indicator_mem_nodup (a := b) _ (roots_nodup π)]
  simp [mem_roots π b]

lemma sum_children_root_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {v b : V} {ch : List (CallTree V)}
    (hnd : (ch.map CallTree.rootVertex).Nodup)
    (hex : ∀ a, (∃ c ∈ ch, c.rootVertex = a) ↔ QueryEdge G π a v) :
    (ch.map fun c : CallTree V =>
      if c.rootVertex = b then (1 : ℕ) else 0).sum =
      if QueryEdge G π b v then 1 else 0 := by
  have hmap : (ch.map fun c : CallTree V =>
      if c.rootVertex = b then (1 : ℕ) else 0) =
      (ch.map CallTree.rootVertex).map (fun x => if x = b then (1 : ℕ) else 0) := by
    rw [List.map_map]; rfl
  rw [hmap, sum_indicator_mem_nodup (a := b) (ch.map CallTree.rootVertex) hnd]
  have hmemRoot : b ∈ ch.map CallTree.rootVertex ↔ QueryEdge G π b v := by
    rw [List.mem_map]
    constructor
    · rintro ⟨c, hc, hcb⟩
      rw [← hcb]
      exact (hex c.rootVertex).mp ⟨c, hc, rfl⟩
    · intro hQ
      rcases (hex b).mpr hQ with ⟨c, hc, hcb⟩
      exact ⟨c, hc, hcb⟩
  by_cases hmem : b ∈ ch.map CallTree.rootVertex
  · have hQ : QueryEdge G π b v := hmemRoot.mp hmem
    simp [hmem, hQ]
  · have hQ : ¬ QueryEdge G π b v := fun h => hmem (hmemRoot.mpr h)
    simp [hmem, hQ]

lemma list_sum_finset_sum_swap {α : Type*} (l : List α) (f : α → V → ℕ) :
    (l.map fun a => ∑ v : V, f a v).sum =
      ∑ v : V, (l.map fun a => f a v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Finset.sum_add_distrib]

lemma nonroot_countVertex_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (b : V) :
    ∀ (n : ℕ) (t : CallTree V), CallTree.size t ≤ n → GoodTree G π t →
      ((childrenOf t).map (CallTree.countVertex b)).sum =
        ∑ v : V, CallTree.countVertex v t *
          (if QueryEdge G π b v then (1 : ℕ) else 0) := by
  classical
  intro n
  induction n with
  | zero =>
      intro t ht hgood
      cases t with | node v r ch => simp [CallTree.size] at ht
  | succ n ih =>
      intro t ht hgood
      cases t with
      | node v r ch =>
          cases hgood with
          | node hgoodch hnd hex hres =>
              have hsumle : (ch.map CallTree.size).sum ≤ n := by
                simp [CallTree.size] at ht; omega
              have hchildIH : ∀ c ∈ ch,
                  ((childrenOf c).map (CallTree.countVertex b)).sum =
                    ∑ w : V, CallTree.countVertex w c *
                      (if QueryEdge G π b w then (1 : ℕ) else 0) := by
                intro c hc
                exact ih c (by
                  have := list_le_sum_map_nat (f := CallTree.size) hc
                  omega) (hgoodch c hc)
              -- decompose each child's countVertex
              have hleft : ((childrenOf (CallTree.node v r ch)).map
                  (CallTree.countVertex b)).sum =
                  (ch.map fun c : CallTree V =>
                    if c.rootVertex = b then (1 : ℕ) else 0).sum +
                  (ch.map fun c : CallTree V =>
                    ((childrenOf c).map (CallTree.countVertex b)).sum).sum := by
                change (ch.map (CallTree.countVertex b)).sum = _
                have hpoint : ∀ c ∈ ch,
                    CallTree.countVertex b c =
                      (if c.rootVertex = b then (1 : ℕ) else 0) +
                        ((childrenOf c).map (CallTree.countVertex b)).sum := by
                  intro c hc
                  exact countVertex_eq_root_add_children b c
                have hmapEq : ch.map (CallTree.countVertex b) =
                    ch.map (fun c : CallTree V =>
                      (if c.rootVertex = b then (1 : ℕ) else 0) +
                        ((childrenOf c).map (CallTree.countVertex b)).sum) := by
                  apply List.map_congr_left
                  intro c hc
                  exact hpoint c hc
                rw [hmapEq, sum_map_add_nat]
              rw [hleft]
              have hroot := sum_children_root_indicator G π (b := b) (v := v) hnd hex
              rw [hroot]
              have hchildsum : (ch.map fun c : CallTree V =>
                  ((childrenOf c).map (CallTree.countVertex b)).sum).sum =
                  ∑ w : V, (ch.map fun c : CallTree V =>
                    CallTree.countVertex w c).sum *
                      (if QueryEdge G π b w then (1 : ℕ) else 0) := by
                have hrewrite : (ch.map fun c : CallTree V =>
                    ((childrenOf c).map (CallTree.countVertex b)).sum) =
                    ch.map fun c : CallTree V =>
                      ∑ w : V, CallTree.countVertex w c *
                        (if QueryEdge G π b w then (1 : ℕ) else 0) := by
                  apply List.map_congr_left
                  intro c hc
                  exact hchildIH c hc
                rw [hrewrite, list_sum_finset_sum_swap]
                apply Finset.sum_congr rfl
                intro w hw
                rw [list_sum_map_mul_right_nat]
              rw [hchildsum]
              -- compare with RHS for the node
              have hcount : ∀ w : V,
                  CallTree.countVertex w (CallTree.node v r ch) =
                    (if v = w then (1 : ℕ) else 0) +
                      (ch.map fun c : CallTree V => CallTree.countVertex w c).sum := by
                intro w; simp [CallTree.countVertex]
              set ind : V → ℕ := fun w =>
                if QueryEdge G π b w then (1 : ℕ) else 0 with hinddef
              have hRHS : (∑ w : V, CallTree.countVertex w (CallTree.node v r ch) * ind w) =
                  (if QueryEdge G π b v then (1 : ℕ) else 0) +
                    ∑ w : V, (ch.map fun c : CallTree V => CallTree.countVertex w c).sum *
                      ind w := by
                calc
                  (∑ w : V, CallTree.countVertex w (CallTree.node v r ch) * ind w)
                      = ∑ w : V, (((if v = w then (1 : ℕ) else 0) +
                          (ch.map fun c : CallTree V => CallTree.countVertex w c).sum) * ind w) := by
                        apply Finset.sum_congr rfl
                        intro w hw
                        rw [hcount w]
                  _ = ∑ w : V, ((if v = w then (1 : ℕ) else 0) * ind w +
                          (ch.map fun c : CallTree V => CallTree.countVertex w c).sum * ind w) := by
                        apply Finset.sum_congr rfl
                        intro w hw
                        ring
                  _ = (∑ w : V, (if v = w then (1 : ℕ) else 0) * ind w) +
                        ∑ w : V, (ch.map fun c : CallTree V => CallTree.countVertex w c).sum *
                          ind w := by rw [Finset.sum_add_distrib]
                  _ = _ := by
                        congr 1
                        rw [Finset.sum_eq_single v]
                        · simp [hinddef]
                        · intro w hw hne
                          have hvw : ¬ v = w := fun h => hne h.symm
                          simp [hvw]
                        · intro hv; simp at hv
              rw [hRHS]

lemma forestCount_recurrence (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (b : V) :
    forestCountVertex b (unfoldedForest G π) =
      1 + ∑ u : V,
        if QueryEdge G π b u then forestCountVertex u (unfoldedForest G π) else 0 := by
  classical
  set forest := unfoldedForest G π with hforest
  have hgood : ∀ t ∈ forest, GoodTree G π t := fun t ht => unfoldedForest_good G π t ht
  -- decompose counts per tree
  have hdecomp : forestCountVertex b forest =
      (forest.map fun t : CallTree V => if t.rootVertex = b then (1 : ℕ) else 0).sum +
      (forest.map fun t : CallTree V =>
        ((childrenOf t).map (CallTree.countVertex b)).sum).sum := by
    unfold forestCountVertex
    have hmapEq : forest.map (CallTree.countVertex b) =
        forest.map (fun t : CallTree V =>
          (if t.rootVertex = b then (1 : ℕ) else 0) +
            ((childrenOf t).map (CallTree.countVertex b)).sum) := by
      apply List.map_congr_left
      intro t ht
      exact countVertex_eq_root_add_children b t
    rw [hmapEq, sum_map_add_nat]
  rw [hdecomp, forest_root_indicator_sum G π b]
  congr 1
  have hchildRewrite : (forest.map fun t : CallTree V =>
      ((childrenOf t).map (CallTree.countVertex b)).sum) =
      forest.map fun t : CallTree V =>
        ∑ w : V, CallTree.countVertex w t *
          (if QueryEdge G π b w then (1 : ℕ) else 0) := by
    apply List.map_congr_left
    intro t ht
    exact nonroot_countVertex_sum G π b (CallTree.size t) t (le_refl _) (hgood t ht)
  rw [hchildRewrite, list_sum_finset_sum_swap]
  apply Finset.sum_congr rfl
  intro u hu
  unfold forestCountVertex
  by_cases hQ : QueryEdge G π b u
  · simp [hQ]
  · simp [hQ]

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
