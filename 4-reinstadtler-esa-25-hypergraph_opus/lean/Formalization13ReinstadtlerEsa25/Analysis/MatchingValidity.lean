import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Basic.Real.Basic
import Formalization13ReinstadtlerEsa25.Model.Prior
import Formalization13ReinstadtlerEsa25.Model.Prelude
import Formalization13ReinstadtlerEsa25.Model.Program
import Formalization13ReinstadtlerEsa25.Model.Run
import Formalization13ReinstadtlerEsa25.Meta.ModelClosure

/-!
# Matching validity of SwapSet

Proves that the set returned by `Program.swapSet` (with inner enumeration
`Finset.toList`) is a matching of `E` whenever the stream `σ` lists elements of `E`.
The paper takes this for granted (target.tex:699, "the matching returned by");
here it is proved from the state invariant `MatchingValidity.Consistent`:
every pointer `B v = some g` has `v ∈ g`, `g ∈ E`, and `B u = some g` for all
`u ∈ g`. The invariant holds initially, is preserved by each outer step (via the
closed form `insertEdge_toList_apply` of an accepted step from a consistent
state), and a consistent state's output is a matching.

Neither `hprior`, `σ.Nodup`, positivity of weights, nonemptiness of hyperedges,
nor any condition on `α` is used.
-/

set_option autoImplicit false

namespace Formalization13ReinstadtlerEsa25.Analysis.MatchingValidity

open Formalization13ReinstadtlerEsa25 Program

variable {V : Type*} [DecidableEq V]

/-- INTERNAL: the state invariant for SwapSet. Every pointer `B v = some g` names a
hyperedge `g ∈ E` containing `v`, and every vertex of `g` points back to `g`.
TEXLINE: target.tex:495-513 -/
def Consistent (E : Finset (Finset V)) (B : State V) : Prop :=
  ∀ v g, B v = some g → v ∈ g ∧ g ∈ E ∧ ∀ u ∈ g, B u = some g

/-- INTERNAL: closed form of a fold that resets entries to `none`. -/
theorem foldl_update_none_apply (l : List V) (B : State V) (x : V) :
    (l.foldl (fun B' u => Function.update B' u none) B) x = if x ∈ l then none else B x := by
  induction l generalizing B with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    by_cases hx : x ∈ l
    · simp [hx]
    · by_cases hxa : x = a
      · subst hxa; simp
      · simp [hx, hxa]

/-- INTERNAL: closed form of `unmatchAll` (L10-L11). TEXLINE: target.tex:483-485 -/
theorem unmatchAll_toList_apply (B : State V) (g : Finset V) (x : V) :
    unmatchAll (fun s : Finset V => s.toList) B g x = if x ∈ g then none else B x := by
  unfold unmatchAll
  rw [foldl_update_none_apply]
  simp

/-- INTERNAL: the inner-loop body of `insertEdge` (L9-L14) for `enum := Finset.toList`. -/
noncomputable def insertBody (e : Finset V) (B' : State V) (v : V) : State V :=
  let B'' : State V :=
    match B' v with
    | none => B'
    | some g => unmatchAll (fun s : Finset V => s.toList) B' g
  Function.update B'' v (some e)

/-- INTERNAL: `insertEdge` unfolds to a fold of `insertBody`. -/
theorem insertEdge_eq (B : State V) (e : Finset V) :
    insertEdge (fun s : Finset V => s.toList) B e = e.toList.foldl (insertBody e) B := rfl

/-- INTERNAL: prefix closed form of the inner loop from a consistent state `B0`. After
processing a duplicate-free prefix `l`, vertices of `l` point to `e`, vertices whose old
hyperedge meets `l` are unmatched, and all other entries are unchanged.
TEXLINE: target.tex:481-488 -/
theorem insertBody_prefix (E : Finset (Finset V)) (B0 : State V) (hB : Consistent E B0)
    (e : Finset V) (l : List V) (hl : l.Nodup) (x : V) :
    (l.foldl (insertBody e) B0) x =
      if x ∈ l then some e
      else if ∃ g, B0 x = some g ∧ ∃ u ∈ l, u ∈ g then none else B0 x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp
  | append_singleton l a ih =>
    have hl' : l.Nodup := hl.sublist (List.sublist_append_left _ _)
    have ha : a ∉ l := by
      have := List.nodup_append.mp hl
      intro h; exact this.2.2 a h a (by simp) rfl
    have ih := ih hl'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set Bp := l.foldl (insertBody e) B0 with hBp
    have hBpa : Bp a = if ∃ g, B0 a = some g ∧ ∃ u ∈ l, u ∈ g then none else B0 a := by
      rw [ih a]; simp [ha]
    unfold insertBody
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [Function.update_apply, hxa, ite_false]
      have hmem : (x ∈ l ++ [a]) ↔ x ∈ l := by simp [hxa]
      have hcond : (∃ g, B0 x = some g ∧ ∃ u ∈ l ++ [a], u ∈ g) ↔
          ((∃ g, B0 x = some g ∧ ∃ u ∈ l, u ∈ g) ∨ ∃ g, B0 x = some g ∧ a ∈ g) := by
        constructor
        · rintro ⟨g, hg, u, hu, hug⟩
          rcases List.mem_append.mp hu with hu | hu
          · exact Or.inl ⟨g, hg, u, hu, hug⟩
          · simp at hu; subst hu; exact Or.inr ⟨g, hg, hug⟩
        · rintro (⟨g, hg, u, hu, hug⟩ | ⟨g, hg, hag⟩)
          · exact ⟨g, hg, u, List.mem_append_left _ hu, hug⟩
          · exact ⟨g, hg, a, by simp, hag⟩
      rw [if_congr hmem rfl rfl, if_congr hcond rfl rfl]
      by_cases hxl : x ∈ l
      · simp only [hxl, ite_true]
        cases hA : Bp a with
        | none => simp only; rw [ih x]; simp [hxl]
        | some g =>
          simp only
          rw [unmatchAll_toList_apply, ih x]
          simp only [hxl, ite_true]
          rw [hBpa] at hA
          split_ifs at hA with hc
          have hxg : x ∉ g := fun hxg => hc ⟨g, hA, x, hxl, hxg⟩
          simp [hxg]
      · simp only [hxl, ite_false]
        cases hA : Bp a with
        | none =>
          simp only; rw [ih x]; simp only [hxl, ite_false]
          rw [hBpa] at hA
          by_cases hc : ∃ g, B0 a = some g ∧ ∃ u ∈ l, u ∈ g
          · obtain ⟨g0, hg0, u0, hu0, hug0⟩ := hc
            by_cases h1 : ∃ g, B0 x = some g ∧ ∃ u ∈ l, u ∈ g
            · simp [h1]
            · have h2 : ¬ ∃ g, B0 x = some g ∧ a ∈ g := by
                rintro ⟨g, hg, hag⟩
                have := (hB x g hg).2.2 a hag
                rw [hg0] at this
                cases this
                exact h1 ⟨_, hg, u0, hu0, hug0⟩
              simp [h1, h2]
          · rw [if_neg hc] at hA
            have h2 : ¬ ∃ g, B0 x = some g ∧ a ∈ g := by
              rintro ⟨g, hg, hag⟩
              have := (hB x g hg).2.2 a hag
              rw [hA] at this
              cases this
            simp [h2]
        | some g =>
          simp only
          rw [unmatchAll_toList_apply, ih x]
          simp only [hxl, ite_false]
          rw [hBpa] at hA
          split_ifs at hA with hc
          have hag : a ∈ g := (hB a g hA).1
          by_cases hxg : x ∈ g
          · have hx0 : B0 x = some g := (hB a g hA).2.2 x hxg
            simp [hxg, hx0, hag]
          · have h2 : ¬ ∃ g', B0 x = some g' ∧ a ∈ g' := by
              rintro ⟨g', hg', hag'⟩
              have := (hB x g' hg').2.2 a hag'
              rw [hA] at this
              cases this
              exact hxg (hB x g hg').1
            simp [hxg, h2]

/-- INTERNAL: closed form of an accepted step from a consistent state. TEXLINE: target.tex:481-488 -/
theorem insertEdge_toList_apply (E : Finset (Finset V)) (B0 : State V) (hB : Consistent E B0)
    (e : Finset V) (x : V) :
    insertEdge (fun s : Finset V => s.toList) B0 e x =
      if x ∈ e then some e
      else if ∃ g, B0 x = some g ∧ ∃ u ∈ e, u ∈ g then none else B0 x := by
  rw [insertEdge_eq, insertBody_prefix E B0 hB e _ (Finset.nodup_toList e)]
  simp only [Finset.mem_toList]

/-- INTERNAL: inserting a hyperedge of `E` preserves `Consistent`. -/
theorem insertEdge_consistent (E : Finset (Finset V)) (B0 : State V) (hB : Consistent E B0)
    (e : Finset V) (he : e ∈ E) :
    Consistent E (insertEdge (fun s : Finset V => s.toList) B0 e) := by
  intro v g hv
  rw [insertEdge_toList_apply E B0 hB] at hv
  by_cases hve : v ∈ e
  · rw [if_pos hve] at hv
    cases hv
    refine ⟨hve, he, fun u hu => ?_⟩
    rw [insertEdge_toList_apply E B0 hB, if_pos hu]
  · rw [if_neg hve] at hv
    split_ifs at hv with hc
    obtain ⟨hvg, hgE, hall⟩ := hB v g hv
    refine ⟨hvg, hgE, fun u hu => ?_⟩
    have hu0 : B0 u = some g := hall u hu
    have hue : u ∉ e := fun hue => hc ⟨g, hv, u, hue, hu⟩
    have hcu : ¬ ∃ g', B0 u = some g' ∧ ∃ y ∈ e, y ∈ g' := by
      rintro ⟨g', hg', y, hy, hyg⟩
      rw [hu0] at hg'
      cases hg'
      exact hc ⟨_, hv, y, hy, hyg⟩
    rw [insertEdge_toList_apply E B0 hB, if_neg hue, if_neg hcu, hu0]

/-- INTERNAL: one outer iteration (L5-L16) preserves `Consistent`. -/
theorem swapStep_consistent (E : Finset (Finset V)) (α : ℝ) (w : Finset V → ℝ)
    (B : State V) (hB : Consistent E B) (e : Finset V) (he : e ∈ E) :
    Consistent E (swapStep (fun s : Finset V => s.toList) α w B e) := by
  unfold swapStep
  split_ifs
  · exact insertEdge_consistent E B hB e he
  · exact hB

/-- INTERNAL: the whole pass preserves `Consistent`. TEXLINE: target.tex:476 -/
theorem foldl_swapStep_consistent (E : Finset (Finset V)) (α : ℝ) (w : Finset V → ℝ)
    (l : List (Finset V)) (hl : ∀ e ∈ l, e ∈ E) (B : State V) (hB : Consistent E B) :
    Consistent E (l.foldl (swapStep (fun s : Finset V => s.toList) α w) B) := by
  induction l generalizing B with
  | nil => exact hB
  | cons e l ih =>
    rw [List.foldl_cons]
    exact ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) _
      (swapStep_consistent E α w B hB e (hl e List.mem_cons_self))

omit [DecidableEq V] in
/-- INTERNAL: the initial state (L2) is consistent. -/
theorem initState_consistent (E : Finset (Finset V)) : Consistent E (initState : State V) := by
  intro v g h
  simp [initState] at h

/-- INTERNAL: the output (L18) of a consistent state is a matching of `E`. TEXLINE: target.tex:490 -/
theorem output_isMatching [Fintype V] (E : Finset (Finset V)) (B : State V)
    (hB : Consistent E B) : IsMatching E (output B) := by
  have hmem : ∀ g, g ∈ output B ↔ ∃ v, B v = some g := by
    intro g
    simp [output, Finset.mem_biUnion, Option.mem_toFinset]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (hmem g).1 hg
    exact (hB v g hv).2.1
  · intro g hg g' hg' hne
    obtain ⟨v, hv⟩ := (hmem g).1 (Finset.mem_coe.mp hg)
    obtain ⟨v', hv'⟩ := (hmem g').1 (Finset.mem_coe.mp hg')
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro u hu hu'
    have h1 := (hB v g hv).2.2 u hu
    have h2 := (hB v' g' hv').2.2 u hu'
    rw [h1] at h2
    exact hne (Option.some_inj.mp h2)

end Formalization13ReinstadtlerEsa25.Analysis.MatchingValidity

/-- Proof-side owner for `Formalization13ReinstadtlerEsa25.experiment_swap_isMatching`; its statement is fixed by the proof charter. -/
theorem Formalization13ReinstadtlerEsa25.Analysis.experiment_swap_isMatching_proof (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (α : ℝ) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) :
    IsMatching E (Program.swapSet (fun s : Finset V => s.toList) α w σ) :=
  MatchingValidity.output_isMatching E _
    (MatchingValidity.foldl_swapStep_consistent E α w σ (fun e he => (hσ.2 e).1 he) _
      (MatchingValidity.initState_consistent E))

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `experiment_swap_isMatching_proof` via the `Consistent` state invariant and the prefix closed form of `insertEdge`
-/

namespace Formalization13ReinstadtlerEsa25.Analysis.MatchingValidity

open Formalization13ReinstadtlerEsa25 Program

/-- Any enumeration that lists each vertex of each edge exactly once produces
the same matching. Both the deletion loop and the insertion loop can use it. -/
theorem swapSet_enumeration {V : Type*} [Fintype V] [DecidableEq V]
    (enum : Finset V → List V) (hn : ∀ s, (enum s).Nodup)
    (hm : ∀ s x, x ∈ enum s ↔ x ∈ s)
    (α : ℝ) (w : Finset V → ℝ) (σ : List (Finset V)) :
    swapSet enum α w σ = swapSet (fun s => s.toList) α w σ := by
  have hu : unmatchAll enum = unmatchAll (fun s => s.toList) := by
    funext B g x
    rw [unmatchAll_toList_apply]
    unfold unmatchAll
    simp only [foldl_update_none_apply, hm]
  let E := σ.toFinset
  have insert_eq (B : State V) (hb : Consistent E B) (e : Finset V) :
      insertEdge enum B e = insertEdge (fun s => s.toList) B e := by
    funext x
    rw [insertEdge_toList_apply E B hb]
    unfold insertEdge
    rw [hu]
    change (enum e).foldl (insertBody e) B x = _
    rw [insertBody_prefix E B hb e _ (hn e)]
    simp only [hm]
  have pass (l : List (Finset V)) (hl : ∀ e ∈ l, e ∈ E) (B : State V)
      (hb : Consistent E B) :
      l.foldl (swapStep enum α w) B =
        l.foldl (swapStep (fun s => s.toList) α w) B := by
    induction l generalizing B with
    | nil => rfl
    | cons e l ih =>
      have step : swapStep enum α w B e = swapStep (fun s => s.toList) α w B e := by
        unfold swapStep
        rw [insert_eq B hb]
      rw [List.foldl_cons, List.foldl_cons, step]
      exact ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) _
        (swapStep_consistent E α w B hb e (hl e List.mem_cons_self))
  exact congrArg output (pass σ (by simp [E]) _ (initState_consistent E))

/-- A one-vertex input with one singleton and the empty edge refutes the
explicit inequality if the nonempty-edge condition is dropped. The program
outputs at most one edge, but both edges are a feasible comparison matching. -/
theorem empty_edge_counterexample :
    ∃ (E : Finset (Finset Unit)) (w : Finset Unit → ℝ) (α : ℝ) (σ : List (Finset Unit)),
    (∀ e ∈ E, 0 < w e) ∧ 0 < α ∧ σ.Nodup ∧ (∀ e, e ∈ σ ↔ e ∈ E) ∧
    IsMatching E E ∧
    (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
      setWeight w (swapSet (fun s => s.toList) α w σ) < setWeight w E := by
  let E : Finset (Finset Unit) := {∅, {()}}
  let w : Finset Unit → ℝ := fun _ => 1
  let σ : List (Finset Unit) := [∅, {()}]
  refine ⟨E, w, 1/2, σ, by simp [w], by norm_num, by simp [σ], by simp [σ,E], ?_, ?_⟩
  · refine ⟨Finset.Subset.refl _, ?_⟩
    intro e he f hf hne
    simp only [E, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp_all [Function.onFun]
  · have hr : rank E = 1 := by simp [rank, E]
    have total : setWeight w E = 2 := by norm_num [setWeight,w,E]
    rw [hr, total]
    unfold swapSet output
    rw [show (Finset.univ : Finset Unit) = {()} by ext x; simp]
    simp only [Finset.singleton_biUnion]
    cases finalState (fun s : Finset Unit => s.toList) (1/2 : ℝ) w σ () <;>
      norm_num [setWeight,w]

end Formalization13ReinstadtlerEsa25.Analysis.MatchingValidity
