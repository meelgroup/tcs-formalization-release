import Formalization77LiuSoda26Gray.Model.Prelude
import Formalization77LiuSoda26Gray.Model.Prior
import Formalization77LiuSoda26Gray.Model.Program
import Formalization77LiuSoda26Gray.Meta.ModelClosure
import Formalization77LiuSoda26Gray.Analysis.GensComplete
import Formalization77LiuSoda26Gray.Analysis.GensNodup

/-!
# Consecutive GenS trees differ by a single pivot (thm:GrayKN, pivot half)

PAPER: main.tex:503 ("By Lemma lem:diff, ... consecutive spanning trees differ by a single
pivot change"), main.tex:350-384 (lem:diff, cases (a)-(d)).

The argument:

* `single_eqOrPivot` (cases (a)-(c)) and `swap_pivot` (case (d), with `Lift`): one GenS loop
  step `branchUpdate` either is a pivot or leaves the printed graph unchanged. In case (d),
  `Lift` reverses the parent pointers on the path from `c_{δ₁}` up to `c_{δ₀}`, which does not
  change the undirected edges. So the only change is that `{c_{δ₀}, p}` becomes `{c_{δ₁}, p}`.
  These lemmas reuse the `Good` invariant and the `liftAux_spec` analysis of
  `GensComplete.lean`, plus one extra invariant `PNoC`: the parents of level `ℓ-1` lie outside
  `C`.
* `gensAux_chain`: by induction on the fuel, every GenS call prints a chain of maps in which
  consecutive maps have equal graphs or differ by a pivot. The chain starts at the input map
  and ends at the returned map, so the junctions between recursive calls are exactly the
  `branchUpdate` steps. GenK's step shapes come from `genK_contract`.
* The "equal graph" alternative is what a GenK step leaving its word unchanged would give.
  The no-duplicates theorem `gens_nodup_owner` excludes it, which turns the chain into a
  pivot chain. This file does not prove separately that consecutive GenK words differ.

Nothing here uses `Prior`.
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray.Analysis.GensPivotProof

open Formalization77LiuSoda26Gray Formalization77LiuSoda26Gray.Program SimpleGraph
open Formalization77LiuSoda26Gray.Analysis.GensCompleteProof

variable {n : ℕ}

/-- INTERNAL: consecutive printed maps have equal graphs or differ by a pivot; equality is excluded afterwards by `gens_nodup_owner`. TEXLINE: main.tex:499-507 -/
def EqOrPivot (π π' : ParentMap n) : Prop :=
  π.toGraph = π'.toGraph ∨ IsPivot π.toGraph π'.toGraph

/-- INTERNAL: adjacency in the printed graph of a parent map. -/
theorem toGraph_adj (π : ParentMap n) (a b : Fin n) :
    π.toGraph.Adj a b ↔ a ≠ b ∧ (π a = some b ∨ π b = some a) := by
  rw [ParentMap.toGraph, fromRel_adj]

/-- INTERNAL: re-pointing one parent pointer `c → q0` to `c → q` is a pivot at `c` (or changes nothing when `q = q0`), provided neither endpoint points back at `c`. TEXLINE: main.tex:354-366 -/
theorem eqOrPivot_update (σ : ParentMap n) {c q0 q : Fin n} (hc : σ c = some q0) (hq0 : q0 ≠ c)
    (hq : q ≠ c) (h0 : σ q0 ≠ some c) (h1 : σ q ≠ some c) :
    EqOrPivot σ (Function.update σ c (some q)) := by
  by_cases hqq : q = q0
  · left
    subst hqq
    rw [← hc, Function.update_eq_self]
  · right
    refine ⟨s(c, q0), ?_, s(c, q), ?_, ?_, c, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · rw [mem_edgeSet, toGraph_adj]; exact ⟨hq0.symm, Or.inl hc⟩
    · rw [mem_edgeSet, toGraph_adj]
      rintro ⟨_, h | h⟩
      · rw [hc] at h; exact hqq (Option.some.inj h).symm
      · exact h1 h
    · ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff, mem_edgeSet,
          toGraph_adj, Sym2.eq_iff, Function.update_apply]
        by_cases ha : a = c <;> by_cases hb : b = c
        · subst ha; subst hb; simp; exact fun h => hq h.symm
        all_goals aesop


/-- INTERNAL: parents of the vertices of `P` lie outside `C` (level `ℓ-1` hangs above level `ℓ-2`), the extra invariant that rules out `{p, c}` already being an edge. -/
def PNoC (π : ParentMap n) (P C : List (Fin n)) : Prop := ∀ p ∈ P, ∀ c, π p = some c → c ∉ C

/-- INTERNAL: a vertex of `C` has a parent in `P ∪ C` under the `Good` invariant. -/
theorem good_parent {π : ParentMap n} {P C : List (Fin n)} (hdis : ∀ x, x ∈ P → x ∉ C)
    (hG : Good π P C) {c : Fin n} (hc : c ∈ C) : ∃ q, π c = some q ∧ (q ∈ P ∨ q ∈ C) := by
  obtain ⟨d, hd⟩ := hG c hc
  cases hd with
  | base hb => exact absurd hc (hdis _ hb)
  | @step _ q _ _ hq hr => exact ⟨q, hq, hr.mem⟩

/-- INTERNAL: no 2-cycle through a vertex of `C`. -/
theorem good_no_back {π : ParentMap n} {P C : List (Fin n)} (hdis : ∀ x, x ∈ P → x ∉ C)
    (hG : Good π P C) (hPN : PNoC π P C) {c q : Fin n} (hc : c ∈ C) (hq : π c = some q) :
    q ≠ c ∧ π q ≠ some c := by
  obtain ⟨h, hh⟩ := good_rank hdis hG
  obtain ⟨q', hq', hmem⟩ := good_parent hdis hG hc
  rw [hq] at hq'; cases hq'
  rcases hmem with hqP | hqC
  · exact ⟨fun e => hdis _ hqP (e ▸ hc), fun e => hPN q hqP c e hc⟩
  · have h1 := hh c hc q hq hqC
    refine ⟨fun e => by subst e; omega, fun e => ?_⟩
    have h2 := hh q hqC c e hc
    omega

/-- INTERNAL: lem:diff cases (a)-(c): one loop step with a single changed position (Algorithm 1 lines 16-19) is a pivot at `c_{δ₀}` or leaves the graph unchanged. TEXLINE: main.tex:350-384 -/
theorem single_eqOrPivot (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel)
    {P C : List (Fin n)} (hCnd : C.Nodup) (hdis : ∀ x, x ∈ P → x ∉ C)
    {σ : ParentMap n} (hG : Good σ P C) (hPN : PNoC σ P C) {u u' : List ℕ}
    (hlw : levelWord P C σ = u)
    {i : ℕ} (hi : i < C.length) (hagree : ∀ m, m ≠ i → u.getD m 0 = u'.getD m 0)
    (hok : WordOK (P.length + 1) C.length u') :
    EqOrPivot σ (branchUpdate sel P C σ u' [i]) := by
  obtain ⟨hlen, hlt, hnz⟩ := hok
  set c0 := C[i] with hc0
  have hshape : ∃ q, branchUpdate sel P C σ u' [i] = Function.update σ c0 (some q) ∧
      ((0 < u'.getD i 0 ∧ ∃ hb : u'.getD i 0 - 1 < P.length, q = P[u'.getD i 0 - 1]) ∨
       (u'.getD i 0 = 0 ∧ ∃ j, ∃ hj : j < C.length, 0 < u'.getD j 0 ∧ q = C[j])) := by
    have hCi : C[i]? = some c0 := by simp [hc0, hi]
    by_cases hb : 0 < u'.getD i 0
    · have hb1 : u'.getD i 0 - 1 < P.length := by have := hlt i; omega
      have hPb : P[u'.getD i 0 - 1]? = some P[u'.getD i 0 - 1] := by simp
      refine ⟨P[u'.getD i 0 - 1], ?_, Or.inl ⟨hb, hb1, rfl⟩⟩
      simp only [branchUpdate, List.length_singleton, lt_self_iff_false, if_false,
        List.getD_cons_zero, hCi, hb, if_true, hPb]
    · have hb0 : u'.getD i 0 = 0 := by omega
      have hj := hsel σ C u' hnz
      have hjl : sel σ C u' < C.length := by have := getD_pos_lt hj; omega
      have hCj : C[sel σ C u']? = some C[sel σ C u'] := by simp [hjl]
      refine ⟨C[sel σ C u'], ?_, Or.inr ⟨hb0, sel σ C u', hjl, hj, rfl⟩⟩
      simp only [branchUpdate, List.length_singleton, lt_self_iff_false, if_false,
        List.getD_cons_zero, hCi, hb, if_false, hCj]
  obtain ⟨q, hres, hq⟩ := hshape
  rw [hres]
  have hc0C : c0 ∈ C := List.getElem_mem hi
  obtain ⟨q0, hq0, _⟩ := good_parent hdis hG hc0C
  obtain ⟨hq0ne, hq0back⟩ := good_no_back hdis hG hPN hc0C hq0
  refine eqOrPivot_update (q := q) σ hq0 hq0ne ?_ hq0back ?_
  · rcases hq with ⟨_, hb, rfl⟩ | ⟨hb0, j, hj, hjpos, rfl⟩
    · exact fun e => hdis _ (List.getElem_mem hb) (e ▸ hc0C)
    · intro e
      have hji : j = i := (hCnd.getElem_inj_iff).mp e
      subst hji; omega
  · rcases hq with ⟨_, hb, rfl⟩ | ⟨hb0, j, hj, hjpos, rfl⟩
    · exact fun e => hPN _ (List.getElem_mem hb) c0 e hc0C
    · have hji : j ≠ i := by intro h; subst h; omega
      have hujpos : 0 < u.getD j 0 := by rw [hagree j hji]; exact hjpos
      rw [← hlw, levelWord_getD P C σ hj] at hujpos
      obtain ⟨hb, hpar⟩ := lwEntry_pos_parent P σ C[j] hujpos
      rw [hpar]
      intro e
      exact hdis _ (List.getElem_mem hb) ((Option.some.inj e) ▸ hc0C)


/-- INTERNAL: lem:diff case (d): the swap step with `Lift` (Algorithm 1 lines 14-15) removes `{c_{δ₀}, p}`, adds `{c_{δ₁}, p}`, and keeps every other edge (the reversed path has the same undirected edges), so it is a pivot at `p`. TEXLINE: main.tex:368-376 -/
theorem swap_pivot (sel : SiblingSelector n)
    {P C : List (Fin n)} (hCnd : C.Nodup) (hdis : ∀ x, x ∈ P → x ∉ C)
    {σ : ParentMap n} (hG : Good σ P C) (hPN : PNoC σ P C) {u u' : List ℕ}
    (hlw : levelWord P C σ = u)
    {i0 i1 r : ℕ} (hne : i0 ≠ i1) (hi0 : i0 < C.length) (hi1 : i1 < C.length) (hr : 0 < r)
    (hu : ∀ m, u.getD m 0 = if m = i0 then r else 0) :
    IsPivot σ.toGraph (branchUpdate sel P C σ u' [i0, i1]).toGraph := by
  classical
  set c0 := C[i0] with hc0
  set c1 := C[i1] with hc1
  have hc0C : c0 ∈ C := List.getElem_mem hi0
  have hc1C : c1 ∈ C := List.getElem_mem hi1
  have hc01 : c1 ≠ c0 := fun h => hne ((hCnd.getElem_inj_iff).mp h).symm
  have hent0 : lwEntry P σ c0 = r := by
    rw [← levelWord_getD P C σ hi0, hlw, hu]; simp
  obtain ⟨hrP, hp0⟩ := lwEntry_eq_parent hent0 hr
  set p0 := P[r - 1] with hp0def
  have hp0P : p0 ∈ P := List.getElem_mem hrP
  have hunatt : ∀ c ∈ C, c ≠ c0 → ¬ Att P σ c := by
    intro c hc hcc0
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
    have hmi : m ≠ i0 := fun e => hcc0 (by subst e; rfl)
    rw [← lwEntry_eq_zero_iff, ← levelWord_getD P C σ hm, hlw, hu]; simp [hmi]
  have hparC : ∀ c ∈ C, c ≠ c0 → ∃ q, σ c = some q ∧ q ∈ C := by
    intro c hc hcc0
    obtain ⟨d, hd⟩ := hG c hc
    cases hd with
    | base hb => exact absurd hc (hdis _ hb)
    | @step _ q _ _ hq hrq =>
      refine ⟨q, hq, hrq.mem.resolve_left fun hqP => hunatt c hc hcc0 ⟨q, hqP, hq⟩⟩
  obtain ⟨h, hh⟩ := good_rank hdis hG
  set σ1 := Function.update σ c0 none with hσ1
  have hσ1c0 : σ1 c0 = none := Function.update_self _ _ _
  have hσ1ne : ∀ x, x ≠ c0 → σ1 x = σ x := fun x hx => Function.update_of_ne hx _ _
  have hstep : ∀ x q, x ∈ C → σ1 x = some q → q ∈ C ∧ h q < h x := by
    intro x q hx hxq
    have hx0 : x ≠ c0 := by intro e; rw [e, hσ1c0] at hxq; cases hxq
    rw [hσ1ne x hx0] at hxq
    obtain ⟨q', hq', hq'C⟩ := hparC x hx hx0
    rw [hxq] at hq'; cases hq'
    exact ⟨hq'C, hh x hx q hxq hq'C⟩
  have hfuel : (Finset.univ.filter (fun x => x ∈ C ∧ h x < h c1)).card < n := by
    have : (Finset.univ.filter (fun x => x ∈ C ∧ h x < h c1)) ⊂ (Finset.univ : Finset (Fin n)) := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨c1, Finset.mem_univ _, by simp⟩
    simpa using Finset.card_lt_card this
  obtain ⟨π', hl, hfr, hrev⟩ :=
    liftAux_spec σ1 (· ∈ C) h hstep n c1 hc1C hfuel
  have hlift : lift σ1 c1 = π' := by simp [lift, hl]
  have hres : branchUpdate sel P C σ u' [i0, i1] = Function.update π' c1 (some p0) := by
    have hC0 : C[i0]? = some c0 := by simp [hc0, hi0]
    have hC1 : C[i1]? = some c1 := by simp [hc1, hi1]
    simp only [branchUpdate, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ, hC0, hC1]
    simp only [show 1 < 0 + 1 + 1 from by omega, if_true]
    rw [← hσ1, hlift, hp0]
  rw [hres]
  have hdesc : ∀ b a, Relation.ReflTransGen (PStep σ1) b a → b ∈ C → a ∈ C ∧ h a ≤ h b := by
    intro b a hba hb
    induction hba with
    | refl => exact ⟨hb, le_refl _⟩
    | tail _ hst ih =>
      obtain ⟨h1, h2⟩ := hstep _ _ ih.1 hst
      exact ⟨h1, by omega⟩
  have hU : Relator.RightUnique (PStep σ1) := by
    intro a b c hab hac
    unfold PStep at hab hac
    rw [hab] at hac; exact Option.some.inj hac
  have huniq : ∀ x a b, Relation.ReflTransGen (PStep σ1) c1 x →
      Relation.ReflTransGen (PStep σ1) c1 a → σ1 x = some b → σ1 a = some b → x = a := by
    intro x a b hx ha hxb hab
    have hxC := (hdesc _ _ hx hc1C).1
    have haC := (hdesc _ _ ha hc1C).1
    have key : ∀ x a, x ∈ C → a ∈ C → Relation.ReflTransGen (PStep σ1) x a →
        σ1 x = some b → σ1 a = some b → x = a := by
      intro x a hxC haC hxa hxb hab
      rcases Relation.ReflTransGen.cases_head hxa with e | ⟨y, hxy, hya⟩
      · exact e
      · have hyb : y = b := by unfold PStep at hxy; rw [hxb] at hxy; exact (Option.some.inj hxy).symm
        subst hyb
        have hbC := (hstep _ _ hxC hxb).1
        have h1 := (hdesc _ _ hya hbC).2
        have h2 := (hstep _ _ haC hab).2
        omega
    rcases Relation.ReflTransGen.total_of_right_unique hU hx ha with hxa | hax
    · exact key x a hxC haC hxa hxb hab
    · exact (key a x haC hxC hax hab hxb).symm
  have hreach0 : ∀ x, x ∈ C → x ≠ c0 → Relation.TransGen (PStep σ1) x c0 := by
    intro x
    induction hx : h x using Nat.strong_induction_on generalizing x with
    | _ N ihN =>
      intro hxC hx0
      obtain ⟨q, hq, hqC⟩ := hparC x hxC hx0
      have hq1 : σ1 x = some q := by rw [hσ1ne x hx0]; exact hq
      by_cases hq0 : q = c0
      · subst hq0; exact Relation.TransGen.single hq1
      · have := hh x hxC q hq hqC
        exact Relation.TransGen.head hq1 (ihN (h q) (by omega) q rfl hqC hq0)
  have hc0anc : Relation.TransGen (PStep σ1) c1 c0 := hreach0 c1 hc1C hc01
  set τ : ParentMap n := Function.update π' c1 (some p0) with hτ
  have hτc1 : τ c1 = some p0 := Function.update_self _ _ _
  have hτne : ∀ x, x ≠ c1 → τ x = π' x := fun x hx => Function.update_of_ne hx _ _
  have hc1p0 : c1 ≠ p0 := fun e => hdis _ hp0P (e ▸ hc1C)
  have hc0p0 : c0 ≠ p0 := fun e => hdis _ hp0P (e ▸ hc0C)
  have hσp0 : σ p0 ≠ some c0 := fun e => hPN p0 hp0P c0 e hc0C
  have F1 : ∀ a b, τ a = some b → a ≠ b →
      s(a, b) = s(c1, p0) ∨ (σ.toGraph.Adj a b ∧ s(a, b) ≠ s(c0, p0)) := by
    intro a b hab hne'
    by_cases ha1 : a = c1
    · subst ha1; rw [hτc1] at hab; cases hab; exact Or.inl rfl
    rw [hτne a ha1] at hab
    by_cases hA : Relation.TransGen (PStep σ1) c1 a
    · obtain ⟨x, hx1, hx2, _⟩ := hrev a hA
      rw [hx1] at hab
      have hxb : x = b := Option.some.inj hab
      subst hxb
      have hx0 : x ≠ c0 := by intro e; rw [e, hσ1c0] at hx2; cases hx2
      rw [hσ1ne x hx0] at hx2
      refine Or.inr ⟨(toGraph_adj σ a x).mpr ⟨hne', Or.inr hx2⟩, ?_⟩
      intro e
      rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e1; subst e2; exact hσp0 hx2
      · exact hx0 e2
    · rw [hfr a hA] at hab
      have ha0 : a ≠ c0 := fun e => hA (e ▸ hc0anc)
      rw [hσ1ne a ha0] at hab
      refine Or.inr ⟨(toGraph_adj σ a b).mpr ⟨hne', Or.inl hab⟩, ?_⟩
      intro e
      rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ha0 e1
      · subst e1; subst e2; exact hσp0 hab
  have F2 : ∀ a b, σ a = some b → a ≠ b → s(a, b) ≠ s(c0, p0) → τ.toGraph.Adj a b := by
    intro a b hab hne' hnot
    have ha0 : a ≠ c0 := by
      intro e; rw [e, hp0] at hab
      have hb : b = p0 := (Option.some.inj hab).symm
      exact hnot (by rw [e, hb])
    have hab1 : σ1 a = some b := by rw [hσ1ne a ha0]; exact hab
    by_cases hW : Relation.ReflTransGen (PStep σ1) c1 a
    · have hb : Relation.TransGen (PStep σ1) c1 b := Relation.TransGen.tail' hW hab1
      have hbC := (hdesc _ _ hb.to_reflTransGen hc1C).1
      have hb1 : b ≠ c1 := by
        intro e
        have h1 := (hdesc _ _ hW hc1C)
        have h2 := (hstep _ _ h1.1 hab1).2
        subst e; omega
      obtain ⟨x, hx1, hx2, hx3⟩ := hrev b hb
      have hxW : Relation.ReflTransGen (PStep σ1) c1 x := by
        rcases hx3 with rfl | hx3
        · exact Relation.ReflTransGen.refl
        · exact hx3.to_reflTransGen
      have hxa := huniq x a b hxW hW hx2 hab1
      subst hxa
      exact (toGraph_adj τ x b).mpr ⟨hne', Or.inr (by rw [hτne b hb1]; exact hx1)⟩
    · have ha1 : a ≠ c1 := fun e => hW (e ▸ Relation.ReflTransGen.refl)
      have hA : ¬ Relation.TransGen (PStep σ1) c1 a := fun e => hW e.to_reflTransGen
      exact (toGraph_adj τ a b).mpr ⟨hne', Or.inl (by rw [hτne a ha1, hfr a hA]; exact hab1)⟩
  refine ⟨s(c0, p0), ?_, s(c1, p0), ?_, ?_, p0, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
  · rw [mem_edgeSet, toGraph_adj]; exact ⟨hc0p0, Or.inl hp0⟩
  · rw [mem_edgeSet, toGraph_adj]
    rintro ⟨_, e | e⟩
    · exact hunatt c1 hc1C hc01 ⟨p0, hp0P, e⟩
    · exact hPN p0 hp0P c1 e hc1C
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff, mem_edgeSet]
      constructor
      · intro hadj
        obtain ⟨hab, e | e⟩ := (toGraph_adj τ a b).mp hadj
        · exact F1 a b e hab
        · rcases F1 b a e (Ne.symm hab) with h1 | ⟨h1, h2⟩
          · left; rw [Sym2.eq_swap]; exact h1
          · right; exact ⟨h1.symm, fun e' => h2 (by rw [Sym2.eq_swap]; exact e')⟩
      · rintro (e | ⟨hadj, hnot⟩)
        · rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · subst e1; subst e2; exact (toGraph_adj τ _ _).mpr ⟨hc1p0, Or.inl hτc1⟩
          · subst e1; subst e2; exact (toGraph_adj τ _ _).mpr ⟨hc1p0.symm, Or.inr hτc1⟩
        · obtain ⟨hab, e | e⟩ := (toGraph_adj σ a b).mp hadj
          · exact F2 a b e hab hnot
          · exact (F2 b a e (Ne.symm hab) (fun e' => hnot (by rw [Sym2.eq_swap]; exact e'))).symm


/-- INTERNAL: every GenK step applied by GenS is a pivot or leaves the graph unchanged (lem:diff, all four cases). TEXLINE: main.tex:350-384 -/
theorem step_eqOrPivot (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel)
    {P C : List (Fin n)} (hCnd : C.Nodup) (hdis : ∀ x, x ∈ P → x ∉ C)
    {σ : ParentMap n} (hG : Good σ P C) (hPN : PNoC σ P C) {u u' δ : List ℕ}
    (hlw : levelWord P C σ = u) (hsh : Shape C.length u u' δ)
    (hok : WordOK (P.length + 1) C.length u') :
    EqOrPivot σ (branchUpdate sel P C σ u' δ) := by
  rcases hsh with ⟨i, hi, rfl, hag⟩ | ⟨i0, i1, r, hne, hi0, hi1, rfl, hr, hu, _⟩
  · exact single_eqOrPivot sel hsel hCnd hdis hG hPN hlw hi hag hok
  · exact Or.inr (swap_pivot sel hCnd hdis hG hPN hlw hne hi0 hi1 hr hu)

/-- INTERNAL: the output of a GenS call is an equal-or-pivot chain that starts at the input map and ends at the returned map. -/
def ChainOut (π : ParentMap n) (r : List (ParentMap n) × ParentMap n) : Prop :=
  r.1.IsChain EqOrPivot ∧ r.1.head? = some π ∧ r.1.getLast? = some r.2

/-- INTERNAL: gluing two call outputs at a junction. -/
theorem chainOut_append {π σ' : ParentMap n} {acc r : List (ParentMap n) × ParentMap n}
    (h1 : ChainOut π acc) (h2 : ChainOut σ' r) (hj : EqOrPivot acc.2 σ') :
    ChainOut π (acc.1 ++ r.1, r.2) := by
  obtain ⟨c1, hd1, l1⟩ := h1
  obtain ⟨c2, hd2, l2⟩ := h2
  refine ⟨List.IsChain.append c1 c2 ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [l1, Option.mem_some_iff] at hx
    rw [hd2, Option.mem_some_iff] at hy
    subst hx; subst hy; exact hj
  · simp [List.head?_append, hd1]
  · simp [List.getLast?_append, l2]

/-- INTERNAL: `PNoC` holds for the recursive call's split. -/
theorem pnoc_inner {π : ParentMap n} {P C : List (Fin n)} (hdis : ∀ x, x ∈ P → x ∉ C) :
    PNoC π (splitP C (levelWord P C π)) (splitC C (levelWord P C π)) := by
  intro p hp c hpc hc
  obtain ⟨_, q, hqP, hq⟩ := (mem_splitP_levelWord P C π p).mp hp
  rw [hq] at hpc
  have hcq : q = c := Option.some.inj hpc
  subst hcq
  exact hdis _ hqP (splitC_sub hc)

/-- INTERNAL: each GenS call prints an equal-or-pivot chain from its input map to its returned map; the junctions between recursive calls are single `branchUpdate` steps. TEXLINE: main.tex:439-497 -/
theorem gensAux_chain (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) :
    ∀ fuel (V : List (Fin n)) (t : List ℕ) (π : ParentMap n), V ≠ [] → V.length ≤ fuel →
      V.Nodup → t.length = V.length →
      Good π (splitP V t) (splitC V t) → PNoC π (splitP V t) (splitC V t) →
      ChainOut π (gensAux sel fuel V t π) := by
  intro fuel
  induction fuel with
  | zero =>
    intro V t π hV hlen
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hV
  | succ fuel ih =>
    intro V t π hV hlen hVnd htl hGπ hPNπ
    rw [gensAux_succ]
    set P := splitP V t
    set C := splitC V t
    split_ifs with hC0
    · exact ⟨List.isChain_singleton _, rfl, rfl⟩
    have hPnd : P.Nodup := splitP_nodup t hVnd
    have hCnd : C.Nodup := splitC_nodup t hVnd
    have hdis : ∀ x, x ∈ P → x ∉ C := fun x hP hC => splitP_splitC_disjoint t hVnd hP hC
    have hC : C ≠ [] := fun h => hC0 (by simp [h])
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C hC
    have hokOf : ∀ σ, Good σ P C → WordOK (P.length + 1) C.length (levelWord P C σ) := by
      intro σ hGσ
      obtain ⟨c', hc'C, p, hpP, hcp⟩ := good_exists_att hdis hGσ hc
      refine ⟨levelWord_length P C σ, fun m => ?_, ?_⟩
      · by_cases hm : m < C.length
        · rw [levelWord_getD P C σ hm]; exact lwEntry_lt P σ _
        · simp [List.getD_eq_getElem?_getD, levelWord_length, show C.length ≤ m by omega]
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc'C
        exact ⟨m, by rw [levelWord_getD P C σ hm, lwEntry_pos_iff]; exact ⟨p, hpP, hcp⟩⟩
    obtain ⟨c', hc'C, p, hpP, hcp⟩ := good_exists_att hdis hGπ hc
    have hPne : 1 ≤ P.length := List.length_pos_of_mem hpP
    have hCV : C.length + 1 ≤ V.length := by
      have h2 : P.length + C.length = V.length := splitP_length_add htl
      omega
    have hinner : ∀ σ u, InvS π P C σ u → InvS π P C (gensAux sel fuel C u σ).2 u := by
      intro σ u ⟨hfr, hGσ, hlw⟩
      subst hlw
      obtain ⟨hfr', hG'⟩ :=
        gensAux_frame sel hsel fuel C (levelWord P C σ) σ hCnd (good_inner hdis hGσ)
      obtain ⟨hG'', hlw''⟩ := after_inner hdis hGσ hfr' hG'
      refine ⟨fun v hv => ?_, hG'', hlw''⟩
      rw [hfr' v (fun h => hv (splitC_sub h)), hfr v hv]
    have hstep : ∀ σ u (s : List ℕ × List ℕ), InvS π P C σ u → Shape C.length u s.1 s.2 →
        WordOK (P.length + 1) C.length s.1 →
        InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 ∧
        InvS π P C (gensAux sel fuel C s.1 (branchUpdate sel P C σ s.1 s.2)).2 s.1 := by
      intro σ u s ⟨hfr, hGσ, hlw⟩ hsh hok
      obtain ⟨b1, b2, b3⟩ := bu_step sel hsel hPnd hCnd hdis hGσ hlw hsh hok
      have h1 : InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 :=
        ⟨fun v hv => by rw [b1 v hv, hfr v hv], b2, b3⟩
      exact ⟨h1, hinner _ _ h1⟩
    have hrec : ∀ σ u, InvS π P C σ u → ChainOut σ (gensAux sel fuel C u σ) := by
      intro σ u ⟨_, hGσ, hlw⟩
      subst hlw
      exact ih C _ σ hC (by omega) hCnd (levelWord_length P C σ) (good_inner hdis hGσ)
        (pnoc_inner hdis)
    have hPNof : ∀ σ, (∀ v, v ∉ C → σ v = π v) → PNoC σ P C := by
      intro σ hfr p hp c' hpc hc'
      exact hPNπ p hp c' (by rw [← hfr p (hdis p hp)]; exact hpc) hc'
    have hfold : ∀ (steps : List (List ℕ × List ℕ)) acc u δ, InvS π P C acc.2 u →
        ChainOut π acc →
        List.IsChain (fun a b => Shape C.length a.1 b.1 b.2) ((u, δ) :: steps) →
        (∀ s ∈ steps, WordOK (P.length + 1) C.length s.1) →
        ChainOut π (steps.foldl (loopF sel fuel P C) acc) := by
      intro steps
      induction steps with
      | nil => intro acc u δ _ h _ _; exact h
      | cons s steps ihs =>
        intro acc u δ hinv hco hch hok
        rw [List.isChain_cons_cons] at hch
        obtain ⟨h1, h2⟩ := hstep acc.2 u s hinv hch.1 (hok s (by simp))
        have hpiv : EqOrPivot acc.2 (branchUpdate sel P C acc.2 s.1 s.2) :=
          step_eqOrPivot sel hsel hCnd hdis hinv.2.1 (hPNof _ hinv.1) hinv.2.2 hch.1
            (hok s (by simp))
        have hco' : ChainOut π (loopF sel fuel P C acc s) :=
          chainOut_append hco (hrec _ _ h1) hpiv
        have hinv' : InvS π P C (loopF sel fuel P C acc s).2 s.1 := by simpa [loopF] using h2
        rw [List.foldl_cons]
        exact ihs _ s.1 s.2 hinv' hco' hch.2 (fun s' hs' => hok s' (by simp [hs']))
    obtain ⟨hhead, hwok, _, hchain⟩ :=
      genK_contract (k := P.length + 1) (j := C.length) (by omega)
        (List.length_pos_of_mem hc) (hokOf π hGπ)
    have hinv0 : InvS π P C (gensAux sel fuel C (levelWord P C π) π).2 (levelWord P C π) :=
      hinner π _ ⟨fun _ _ => rfl, hGπ, rfl⟩
    rw [hhead] at hchain
    exact hfold _ _ _ [] hinv0 (hrec π _ ⟨fun _ _ => rfl, hGπ, rfl⟩) hchain
      (fun s hs => hwok s (by rw [hhead]; exact List.mem_cons_of_mem _ hs))


/-- INTERNAL: an equal-or-`R` chain without duplicates is an `R` chain. -/
theorem isChain_of_nodup {α : Type*} {R : α → α → Prop} :
    ∀ l : List α, l.Nodup → l.IsChain (fun a b => a = b ∨ R a b) → l.IsChain R
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: l, hnd, hch => by
    rw [List.isChain_cons_cons] at hch ⊢
    have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    exact ⟨hch.1.resolve_left hab, isChain_of_nodup (b :: l) (List.nodup_cons.mp hnd).2 hch.2⟩

/-- INTERNAL: the GenS listing is an equal-or-pivot chain of parent maps. TEXLINE: main.tex:496 -/
theorem gens_eqOrPivot_chain (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) : (Program.gensListing n sel).IsChain EqOrPivot := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hP := splitP_initial m
  have hC := splitC_initial m
  refine (gensAux_chain sel hsel (m + 1) (List.finRange (m + 1)) (initialWord (m + 1))
    (initialParentMap (m + 1)) (by simp) (by simp) (List.nodup_finRange _)
    (by simp [initialWord]) ?_ ?_).1
  · -- the initial path hangs below the root
    rw [hP, hC]
    intro c hc
    rw [mem_splitC_initial] at hc
    induction hcv : c.val generalizing c with
    | zero => exact absurd (Fin.ext hcv) hc
    | succ k ih =>
      have hpar : initialParentMap (m + 1) c = some ⟨k, by omega⟩ := by
        simp [initialParentMap, hcv]
      by_cases hk : k = 0
      · subst hk
        exact ⟨1, .step ((mem_splitC_initial m c).mpr hc) hpar (.base (by simp))⟩
      · have hne : (⟨k, by omega⟩ : Fin (m + 1)) ≠ 0 := fun e => hk (congrArg Fin.val e)
        obtain ⟨d, hd⟩ := ih ⟨k, by omega⟩ hne rfl
        exact ⟨d + 1, .step ((mem_splitC_initial m c).mpr hc) hpar hd⟩
  · -- the root has no parent
    rw [hP]
    intro p hp c hpc
    rw [List.mem_singleton] at hp
    subst hp
    simp [initialParentMap] at hpc

/-- PAPER: main.tex:503 (proof of thm:GrayKN: consecutive spanning trees differ by a single
pivot change, via lem:diff main.tex:350-384). -/
theorem gens_pivot_proof (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ((Program.gensListing n sel).map ParentMap.toGraph).IsChain IsPivot := by
  apply isChain_of_nodup _ (gens_nodup_owner hprior n hn sel hsel)
  rw [List.isChain_map]
  exact gens_eqOrPivot_chain n hn sel hsel

end Formalization77LiuSoda26Gray.Analysis.GensPivotProof

/-- Proof-side owner for `Formalization77LiuSoda26Gray.gens_pivot`; its statement is fixed by the proof charter.
PAPER: main.tex:503 -/
theorem Formalization77LiuSoda26Gray.Analysis.gens_pivot_owner (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) : ((Program.gensListing n sel).map ParentMap.toGraph).IsChain IsPivot := by
  exact Formalization77LiuSoda26Gray.Analysis.GensPivotProof.gens_pivot_proof hprior n hn sel hsel

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · `gens_pivot_owner` closed via an equal-or-pivot chain (`gensAux_chain`) plus `gens_nodup_owner`
-/
