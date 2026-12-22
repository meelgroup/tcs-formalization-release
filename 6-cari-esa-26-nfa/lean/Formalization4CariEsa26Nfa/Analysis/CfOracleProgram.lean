import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Model.Subroutines
import Formalization4CariEsa26Nfa.Interface.Encoding
import Formalization4CariEsa26Nfa.Interface.ProgramModel
import Formalization4CariEsa26Nfa.Analysis.CfUnambiguous
import Formalization4CariEsa26Nfa.Analysis.CfProgramCorrect
import Formalization4CariEsa26Nfa.Analysis.CfProgramTime

/-!
# Correctness and running time of `cfOracleProgram`

* `cfOracleProgram_correct_proof`: the set view of the returned blocks is exactly
  `cfOracle A.toNFA ↑S`, for every listing of `A` and of `S`.
* `cfOracleProgram_time_proof`: `steps unitRate (cfOracleProgram A L S LS) ≤ 36·|𝒜|² + 36`.

The component phase `cfComponents cf ys` is analysed for an arbitrary roster `cf` whose
relation is symmetric: it returns the `ReflTransGen`-classes of `cf ∩ S × S` (the blocks of
`relOracle`), at a cost of at most `5|S|² + 7|S|` (an amortised potential: every pop removes
one unit of `|Work| + |S \ Assigned|`, and every root removes one unit of `|S \ Assigned|`).
-/

namespace Formalization4CariEsa26Nfa.Analysis.CfOracle

open Arlib.Computation Formalization4CariEsa26Nfa Formalization4CariEsa26Nfa.Program
open Formalization4CariEsa26Nfa.Model.Operations Formalization4CariEsa26Nfa.Interface

section Components

variable {σ : Type} [DecidableEq σ]

/-- INTERNAL: the `Assigned` set of a component-search state. -/
noncomputable def asg (st : CompState σ) : Finset σ := st.1.toFinset

/-- INTERNAL: the current `Block` of a component-search state. -/
noncomputable def blk (st : CompState σ) : Finset σ := st.2.1.toFinset

/-- INTERNAL: the `Work` list of a component-search state, front first. -/
noncomputable def wk (st : CompState σ) : List σ := st.2.2.toList

/-- INTERNAL: the potential `|Work| + |S \ Assigned|` of the component search. -/
noncomputable def pot (S : Finset σ) (st : CompState σ) : ℕ :=
  (wk st).length + (S \ asg st).card

/-- INTERNAL: the edge relation of the graph on `S` whose edges are the pairs of `cf`
(`R ∩ S × S` of disambiguationConditions-new.tex:14).
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
def edge (S : Finset σ) (cf : Roster (σ × σ)) (x y : σ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (x, y) ∈ cf.toFinset

/-- INTERNAL: one candidate step `compVisit` either assigns `y` (exactly when `y` is
unassigned and `(x, y) ∈ cf`) or changes nothing. -/
theorem compVisit_spec (cf : Roster (σ × σ)) (x : σ) (st : CompState σ) (y : σ) :
    ((y ∉ asg st ∧ (x, y) ∈ cf.toFinset) →
      asg (compVisit cf x st y).val = insert y (asg st) ∧
      blk (compVisit cf x st y).val = insert y (blk st) ∧
      wk (compVisit cf x st y).val = wk st ++ [y]) ∧
    (¬ (y ∉ asg st ∧ (x, y) ∈ cf.toFinset) → (compVisit cf x st y).val = st) := by
  by_cases h1 : y ∈ st.1.toFinset
  · refine ⟨fun h => absurd h1 h.1, fun _ => ?_⟩
    simp [compVisit, h1]
  · by_cases h2 : (x, y) ∈ cf.toFinset
    · refine ⟨fun _ => ?_, fun h => absurd ⟨h1, h2⟩ h⟩
      simp [compVisit, h1, h2, asg, blk, wk]
    · refine ⟨fun h => absurd h.2 h2, fun _ => ?_⟩
      simp [compVisit, h1, h2]

/-- INTERNAL: one candidate step costs at most five unit operations. -/
theorem steps_compVisit_le (cf : Roster (σ × σ)) (x : σ) (st : CompState σ) (y : σ) :
    Charged.steps unitRate (compVisit cf x st y) ≤ 5 := by
  unfold compVisit
  simp only [Charged.steps_bind]
  split
  · simp [Charged.steps]
  · simp only [Charged.steps_bind]
    split <;> simp [Charged.steps]

/-- INTERNAL: scanning a list of candidates inside `S` keeps the potential and adds exactly
the unassigned `cf`-neighbours of `x` to `Assigned`, `Block` and the end of `Work`. -/
theorem scan_spec (cf : Roster (σ × σ)) (x : σ) (S : Finset σ) :
    ∀ (l : List σ) (st : CompState σ), (∀ y ∈ l, y ∈ S) →
      pot S (Charged.foldl (compVisit cf x) l st).val = pot S st ∧
      ∃ new : List σ,
        asg (Charged.foldl (compVisit cf x) l st).val = asg st ∪ new.toFinset ∧
        blk (Charged.foldl (compVisit cf x) l st).val = blk st ∪ new.toFinset ∧
        wk (Charged.foldl (compVisit cf x) l st).val = wk st ++ new ∧
        ∀ z, z ∈ new ↔ z ∈ l ∧ z ∉ asg st ∧ (x, z) ∈ cf.toFinset := by
  intro l
  induction l with
  | nil =>
    intro st _
    exact ⟨rfl, [], by simp, by simp, by simp, by simp⟩
  | cons y l ih =>
    intro st hl
    rw [Charged.val_foldl_cons]
    obtain ⟨hp, new, ha, hb, hw, hm⟩ := ih (compVisit cf x st y).val
      (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    obtain ⟨hadd, hkeep⟩ := compVisit_spec cf x st y
    by_cases hc : y ∉ asg st ∧ (x, y) ∈ cf.toFinset
    · obtain ⟨ha1, hb1, hw1⟩ := hadd hc
      refine ⟨?_, y :: new, ?_, ?_, ?_, ?_⟩
      · rw [hp]
        unfold pot
        rw [ha1, hw1, Finset.sdiff_insert,
          Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hl y List.mem_cons_self, hc.1⟩)]
        have : 0 < (S \ asg st).card :=
          Finset.card_pos.2 ⟨y, Finset.mem_sdiff.2 ⟨hl y List.mem_cons_self, hc.1⟩⟩
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [ha, ha1]; ext z; simp [or_comm]
      · rw [hb, hb1]; ext z; simp [or_comm]
      · rw [hw, hw1]; simp
      · intro z
        rw [List.mem_cons, hm, ha1]
        simp only [Finset.mem_insert, List.mem_cons, not_or]
        constructor
        · rintro (rfl | ⟨h1, ⟨h2, h3⟩, h4⟩)
          · exact ⟨Or.inl rfl, hc.1, hc.2⟩
          · exact ⟨Or.inr h1, h3, h4⟩
        · rintro ⟨h1 | h1, h2, h3⟩
          · exact Or.inl h1
          · by_cases hzy : z = y
            · exact Or.inl hzy
            · exact Or.inr ⟨h1, ⟨hzy, h2⟩, h3⟩
    · have he := hkeep hc
      rw [he] at hp ha hb hw hm ⊢
      refine ⟨hp, new, ha, hb, hw, fun z => ?_⟩
      rw [hm, List.mem_cons]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr h1, h2, h3⟩
      · rintro ⟨rfl | h1, h2, h3⟩
        · exact absurd ⟨h2, h3⟩ hc
        · exact ⟨h1, h2, h3⟩

/-- INTERNAL: one pop of the component search, read through the views. -/
theorem compExplore_succ_cons (cf : Roster (σ × σ)) (ys : List σ) (n : ℕ) (st : CompState σ)
    (x : σ) (rest : List σ) (hw : st.2.2.toList = x :: rest) :
    (compExplore cf ys (n + 1) st).val =
      (compExplore cf ys n (Charged.foldl (compVisit cf x) ys
        (st.1, st.2.1, Queue.ofList rest)).val).val ∧
    Charged.steps unitRate (compExplore cf ys (n + 1) st) =
      1 + Charged.steps unitRate (Charged.foldl (compVisit cf x) ys
          (st.1, st.2.1, Queue.ofList rest))
        + Charged.steps unitRate (compExplore cf ys n (Charged.foldl (compVisit cf x) ys
          (st.1, st.2.1, Queue.ofList rest)).val) := by
  constructor
  · simp [compExplore, hw]
  · simp [compExplore, hw, CfProgramTime.steps_dequeue_le]
    omega

/-- INTERNAL: an exhausted `Work` stops the component search after one `dequeue`. -/
theorem compExplore_succ_nil (cf : Roster (σ × σ)) (ys : List σ) (n : ℕ) (st : CompState σ)
    (hw : st.2.2.toList = []) :
    (compExplore cf ys (n + 1) st).val = st ∧
    Charged.steps unitRate (compExplore cf ys (n + 1) st) = 1 := by
  constructor
  · simp [compExplore, hw]
  · simp [compExplore, hw, CfProgramTime.steps_dequeue_le]

/-- INTERNAL: popping the front of `Work` lowers the potential by one. -/
theorem pot_pop (S : Finset σ) (st : CompState σ) (x : σ) (rest : List σ)
    (hw : st.2.2.toList = x :: rest) :
    pot S (st.1, st.2.1, Queue.ofList rest) + 1 = pot S st := by
  simp [pot, wk, asg, hw]
  omega

/-- INTERNAL: amortised cost of the search of one component: with `K = 1 + 5|ys|`, the steps
plus `K` times the final potential are at most `K` times the initial potential plus one, for
any fuel. -/
theorem compExplore_cost (cf : Roster (σ × σ)) (ys : List σ) (S : Finset σ)
    (hys : ∀ y ∈ ys, y ∈ S) : ∀ (n : ℕ) (st : CompState σ),
    Charged.steps unitRate (compExplore cf ys n st)
        + (1 + 5 * ys.length) * pot S (compExplore cf ys n st).val
      ≤ (1 + 5 * ys.length) * pot S st + 1 := by
  intro n
  induction n with
  | zero => intro st; simp [compExplore]
  | succ n ih =>
    intro st
    rcases hw : st.2.2.toList with _ | ⟨x, rest⟩
    · obtain ⟨hv, hs⟩ := compExplore_succ_nil cf ys n st hw
      rw [hv, hs]; omega
    · obtain ⟨hv, hs⟩ := compExplore_succ_cons cf ys n st x rest hw
      rw [hv, hs]
      set st₀ : CompState σ := (st.1, st.2.1, Queue.ofList rest)
      have h0 : pot S st₀ + 1 = pot S st := pot_pop S st x rest hw
      have h1 := (scan_spec cf x S ys st₀ hys).1
      have h2 : Charged.steps unitRate (Charged.foldl (compVisit cf x) ys st₀)
          ≤ ys.length * 5 :=
        Charged.steps_foldl_le unitRate (fun b a => steps_compVisit_le cf x b a) ys st₀
      have h3 := ih (Charged.foldl (compVisit cf x) ys st₀).val
      rw [h1] at h3
      have h4 : (1 + 5 * ys.length) * pot S st
          = (1 + 5 * ys.length) * pot S st₀ + (1 + 5 * ys.length) := by
        rw [← h0]; ring
      rw [h4]
      nlinarith

/-- INTERNAL: the invariant of the search of the component of `q`, with `P` the states
assigned before it started: `Assigned = P ∪ Block`, `Block` lies in the component of `q` and
contains `q`, `Work ⊆ Block`, and every block state no longer in `Work` has all its
neighbours assigned. -/
def Inv (S : Finset σ) (cf : Roster (σ × σ)) (P : Finset σ) (q : σ) (st : CompState σ) :
    Prop :=
  asg st = P ∪ blk st ∧ (∀ z ∈ blk st, Relation.ReflTransGen (edge S cf) q z) ∧
    q ∈ blk st ∧ (∀ z ∈ wk st, z ∈ blk st) ∧
    ∀ x ∈ blk st, x ∉ wk st → ∀ y, edge S cf x y → y ∈ asg st

/-- INTERNAL: the component of a state of `S` stays inside `S`. -/
theorem mem_of_reach {S : Finset σ} {cf : Roster (σ × σ)} {q z : σ} (hq : q ∈ S)
    (h : Relation.ReflTransGen (edge S cf) q z) : z ∈ S := by
  induction h with
  | refl => exact hq
  | tail _ hbc _ => exact hbc.2.1

/-- INTERNAL: with enough fuel the search of one component keeps its invariant and stops
with an empty `Work`.
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
theorem compExplore_correct (cf : Roster (σ × σ)) (ys : List σ) (S : Finset σ)
    (hys : ∀ y ∈ ys, y ∈ S) (hSys : ∀ y ∈ S, y ∈ ys) (P : Finset σ) (q : σ) (hq : q ∈ S) :
    ∀ (n : ℕ) (st : CompState σ), Inv S cf P q st → pot S st < n →
      Inv S cf P q (compExplore cf ys n st).val ∧ wk (compExplore cf ys n st).val = [] := by
  intro n
  induction n with
  | zero => intro st _ h; omega
  | succ n ih =>
    intro st hinv hpot
    rcases hw : st.2.2.toList with _ | ⟨x, rest⟩
    · rw [(compExplore_succ_nil cf ys n st hw).1]
      exact ⟨hinv, hw⟩
    · rw [(compExplore_succ_cons cf ys n st x rest hw).1]
      set st₀ : CompState σ := (st.1, st.2.1, Queue.ofList rest) with hst₀
      have h0 : pot S st₀ + 1 = pot S st := pot_pop S st x rest hw
      obtain ⟨hp, new, ha, hb, hwk, hm⟩ := scan_spec cf x S ys st₀ hys
      set st' := (Charged.foldl (compVisit cf x) ys st₀).val
      obtain ⟨i1, i2, i3, i4, i5⟩ := hinv
      have hwst : wk st = x :: rest := hw
      have ha0 : asg st₀ = asg st := rfl
      have hb0 : blk st₀ = blk st := rfl
      have hw0 : wk st₀ = rest := by simp [st₀, wk]
      rw [ha0] at ha hm
      rw [hb0] at hb
      rw [hw0] at hwk
      have hxb : x ∈ blk st := i4 x (by rw [hwst]; exact List.mem_cons_self)
      have hxS : x ∈ S := mem_of_reach hq (i2 x hxb)
      have hnew : ∀ z ∈ new, Relation.ReflTransGen (edge S cf) q z := by
        intro z hz
        obtain ⟨h1, -, h3⟩ := (hm z).1 hz
        exact (i2 x hxb).tail ⟨hxS, hys z h1, h3⟩
      apply ih
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [ha, hb, i1, Finset.union_assoc]
        · intro z hz
          rw [hb, Finset.mem_union] at hz
          rcases hz with hz | hz
          · exact i2 z hz
          · exact hnew z (List.mem_toFinset.1 hz)
        · rw [hb]; exact Finset.mem_union_left _ i3
        · intro z hz
          rw [hwk, List.mem_append] at hz
          rw [hb]
          rcases hz with hz | hz
          · exact Finset.mem_union_left _ (i4 z (by rw [hwst]; exact List.mem_cons_of_mem _ hz))
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 hz)
        · intro v hv hvw y he
          rw [hwk, List.mem_append, not_or] at hvw
          rw [ha]
          by_cases hvx : v = x
          · subst hvx
            by_cases hy : y ∈ asg st
            · exact Finset.mem_union_left _ hy
            · exact Finset.mem_union_right _
                (List.mem_toFinset.2 ((hm y).2 ⟨hSys y he.2.1, hy, he.2.2⟩))
          · rw [hb, Finset.mem_union] at hv
            rcases hv with hv | hv
            · refine Finset.mem_union_left _ (i5 v hv ?_ y he)
              rw [hwst, List.mem_cons, not_or]; exact ⟨hvx, hvw.1⟩
            · exact absurd (List.mem_toFinset.1 hv) hvw.2
      · rw [hp]; omega

/-- INTERNAL: a finished search (empty `Work`) whose component avoids `P` has found exactly
the component of `q`. -/
theorem blk_eq_component {S : Finset σ} {cf : Roster (σ × σ)} {P : Finset σ} {q : σ}
    {st : CompState σ} (hinv : Inv S cf P q st) (hw : wk st = [])
    (hP : ∀ z, Relation.ReflTransGen (edge S cf) q z → z ∉ P) (z : σ) :
    z ∈ blk st ↔ Relation.ReflTransGen (edge S cf) q z := by
  obtain ⟨i1, i2, i3, -, i5⟩ := hinv
  refine ⟨i2 z, fun h => ?_⟩
  induction h with
  | refl => exact i3
  | @tail b c hqb hbc ih =>
    have hc := i5 b ih (by rw [hw]; exact List.not_mem_nil) c hbc
    rw [i1, Finset.mem_union] at hc
    rcases hc with hc | hc
    · exact absurd hc (hP c (hqb.tail hbc))
    · exact hc

/-- INTERNAL: for a symmetric edge relation, reachability is symmetric. -/
theorem reach_symm {S : Finset σ} {cf : Roster (σ × σ)}
    (hsymm : ∀ x y, (x, y) ∈ cf.toFinset → (y, x) ∈ cf.toFinset) {a b : σ}
    (h : Relation.ReflTransGen (edge S cf) a b) : Relation.ReflTransGen (edge S cf) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hsymm _ _ hbc.2.2⟩ ih

/-- INTERNAL: a set closed under edges contains everything reachable from it. -/
theorem closed_reach {S : Finset σ} {cf : Roster (σ × σ)} {P : Finset σ}
    (hP : ∀ x ∈ P, ∀ y, edge S cf x y → y ∈ P) {a b : σ} (ha : a ∈ P)
    (h : Relation.ReflTransGen (edge S cf) a b) : b ∈ P := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hP _ ih _ hbc

/-- INTERNAL: the invariant of the outer loop over roots: `Assigned` lies in `S`, is closed
under edges, and the listed blocks are exactly the components of the assigned states. -/
def OuterInv (S : Finset σ) (cf : Roster (σ × σ)) (acc : Roster σ × Queue (Roster σ)) : Prop :=
  acc.1.toFinset ⊆ S ∧ (∀ x ∈ acc.1.toFinset, ∀ y, edge S cf x y → y ∈ acc.1.toFinset) ∧
    ∀ B : Set σ, (∃ R ∈ acc.2.toList, B = ↑R.toFinset) ↔
      ∃ q ∈ acc.1.toFinset, B = {z | Relation.ReflTransGen (edge S cf) q z}

/-- INTERNAL: the value of one root step `compStart`. -/
theorem compStart_val (cf : Roster (σ × σ)) (ys : List σ) (acc : Roster σ × Queue (Roster σ))
    (q : σ) :
    (q ∈ acc.1.toFinset → (compStart cf ys acc q).val = acc) ∧
    (q ∉ acc.1.toFinset →
      (compStart cf ys acc q).val =
        ((compExplore cf ys (ys.length + 1)
            ((Roster.insert q acc.1 : CFComp (Roster σ)).val,
             (Roster.insert q Roster.empty : CFComp (Roster σ)).val,
             (enqueue q Queue.empty).val)).val.1,
         (enqueue (compExplore cf ys (ys.length + 1)
            ((Roster.insert q acc.1 : CFComp (Roster σ)).val,
             (Roster.insert q Roster.empty : CFComp (Roster σ)).val,
             (enqueue q Queue.empty).val)).val.2.1 acc.2).val)) := by
  constructor
  · intro h; simp [compStart, h]
  · intro h; simp [compStart, h]

/-- INTERNAL: one root step keeps the outer invariant, only grows `Assigned`, and leaves its
root assigned.
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
theorem compStart_correct (cf : Roster (σ × σ)) (ys : List σ) (S : Finset σ)
    (hys : ∀ y ∈ ys, y ∈ S) (hSys : ∀ y ∈ S, y ∈ ys)
    (hsymm : ∀ x y, (x, y) ∈ cf.toFinset → (y, x) ∈ cf.toFinset)
    (acc : Roster σ × Queue (Roster σ)) (q : σ) (hq : q ∈ S) (hJ : OuterInv S cf acc) :
    OuterInv S cf (compStart cf ys acc q).val ∧
      acc.1.toFinset ⊆ (compStart cf ys acc q).val.1.toFinset ∧
      q ∈ (compStart cf ys acc q).val.1.toFinset := by
  obtain ⟨hseen, hnew⟩ := compStart_val cf ys acc q
  by_cases hqa : q ∈ acc.1.toFinset
  · rw [hseen hqa]; exact ⟨hJ, subset_rfl, hqa⟩
  · rw [hnew hqa]
    obtain ⟨j1, j2, j3⟩ := hJ
    set P := acc.1.toFinset with hPdef
    set st₀ : CompState σ := ((Roster.insert q acc.1 : CFComp (Roster σ)).val,
      (Roster.insert q Roster.empty : CFComp (Roster σ)).val, (enqueue q Queue.empty).val)
      with hst₀
    have ha0 : asg st₀ = insert q P := by simp [st₀, asg, P]
    have hb0 : blk st₀ = {q} := by simp [st₀, blk]
    have hw0 : wk st₀ = [q] := by simp [st₀, wk]
    have hinv0 : Inv S cf P q st₀ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ha0, hb0, Finset.union_comm]; rfl
      · intro z hz; rw [hb0, Finset.mem_singleton] at hz; subst hz
        exact Relation.ReflTransGen.refl
      · rw [hb0]; exact Finset.mem_singleton_self q
      · intro z hz; rw [hw0, List.mem_singleton] at hz; rw [hb0, hz]
        exact Finset.mem_singleton_self q
      · intro x hx hxw; rw [hb0, Finset.mem_singleton] at hx; rw [hw0, hx] at hxw
        exact absurd List.mem_cons_self hxw
    have hpot0 : pot S st₀ < ys.length + 1 := by
      have hlt : (S \ insert q P).card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => by
          have : q ∈ S \ insert q P := by rw [h]; exact hq
          simp at this⟩)
      have hle : S.card ≤ ys.length := by
        calc S.card ≤ ys.toFinset.card :=
              Finset.card_le_card (fun y hy => List.mem_toFinset.2 (hSys y hy))
          _ ≤ ys.length := List.toFinset_card_le ys
      unfold pot
      rw [hw0, ha0]
      simp only [List.length_singleton]
      omega
    obtain ⟨hinv, hwe⟩ := compExplore_correct cf ys S hys hSys P q hq _ st₀ hinv0 hpot0
    set r := (compExplore cf ys (ys.length + 1) st₀).val
    have hdisj : ∀ z, Relation.ReflTransGen (edge S cf) q z → z ∉ P := by
      intro z hz hzP
      exact hqa (closed_reach j2 hzP (reach_symm hsymm hz))
    have hcomp := blk_eq_component hinv hwe hdisj
    obtain ⟨i1, -, -, -, i5⟩ := hinv
    have hr1 : r.1.toFinset = P ∪ blk r := i1
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hr1]
      refine Finset.union_subset j1 (fun z hz => mem_of_reach hq ((hcomp z).1 hz))
    · intro x hx y he
      rw [hr1, Finset.mem_union] at hx
      rcases hx with hx | hx
      · rw [hr1]; exact Finset.mem_union_left _ (j2 x hx y he)
      · exact i5 x hx (by rw [hwe]; exact List.not_mem_nil) y he
    · intro B
      simp only [Interface.enqueue_eq_arlib, Queue.toList_enqueue, List.mem_append,
        List.mem_singleton]
      rw [hr1]
      constructor
      · rintro ⟨R, hR | rfl, rfl⟩
        · obtain ⟨q', hq', hB⟩ := (j3 _).1 ⟨R, hR, rfl⟩
          exact ⟨q', Finset.mem_union_left _ hq', hB⟩
        · refine ⟨q, Finset.mem_union_right _ ((hcomp q).2 Relation.ReflTransGen.refl), ?_⟩
          ext z; simp only [Finset.mem_coe, Set.mem_ofPred_eq]; exact hcomp z
      · rintro ⟨q', hq', rfl⟩
        rw [Finset.mem_union] at hq'
        rcases hq' with hq' | hq'
        · obtain ⟨R, hR, hB⟩ := (j3 _).2 ⟨q', hq', rfl⟩
          exact ⟨R, Or.inl hR, hB⟩
        · refine ⟨r.2.1, Or.inr rfl, ?_⟩
          have hqq' := (hcomp q').1 hq'
          ext z
          simp only [Finset.mem_coe, Set.mem_ofPred_eq]
          change _ ↔ z ∈ blk r
          rw [hcomp z]
          exact ⟨fun h => hqq'.trans h, fun h => (reach_symm hsymm hqq').trans h⟩
    · rw [hr1]; exact Finset.subset_union_left
    · rw [hr1]
      exact Finset.mem_union_right _ ((hcomp q).2 Relation.ReflTransGen.refl)

/-- INTERNAL: the outer loop over roots keeps the outer invariant and assigns every root.
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
theorem compFold_correct (cf : Roster (σ × σ)) (ys : List σ) (S : Finset σ)
    (hys : ∀ y ∈ ys, y ∈ S) (hSys : ∀ y ∈ S, y ∈ ys)
    (hsymm : ∀ x y, (x, y) ∈ cf.toFinset → (y, x) ∈ cf.toFinset) :
    ∀ (l : List σ) (acc : Roster σ × Queue (Roster σ)), (∀ q ∈ l, q ∈ S) →
      OuterInv S cf acc →
      OuterInv S cf (Charged.foldl (compStart cf ys) l acc).val ∧
        ∀ q ∈ l, q ∈ (Charged.foldl (compStart cf ys) l acc).val.1.toFinset := by
  intro l
  induction l with
  | nil => intro acc _ hJ; exact ⟨hJ, by simp⟩
  | cons q l ih =>
    intro acc hl hJ
    rw [Charged.val_foldl_cons]
    obtain ⟨hJ', hsub, hq⟩ :=
      compStart_correct cf ys S hys hSys hsymm acc q (hl q List.mem_cons_self) hJ
    obtain ⟨hJ'', hall⟩ := ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hJ'
    refine ⟨hJ'', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · -- the root stays assigned: `Assigned` only grows along the fold
      have hmono : ∀ (l : List σ) (acc : Roster σ × Queue (Roster σ)), (∀ q ∈ l, q ∈ S) →
          OuterInv S cf acc →
          acc.1.toFinset ⊆ (Charged.foldl (compStart cf ys) l acc).val.1.toFinset := by
        intro l
        induction l with
        | nil => intro acc _ _; exact subset_rfl
        | cons q l ih2 =>
          intro acc hl hJ
          rw [Charged.val_foldl_cons]
          obtain ⟨hJ', hsub, -⟩ :=
            compStart_correct cf ys S hys hSys hsymm acc q (hl q List.mem_cons_self) hJ
          exact hsub.trans (ih2 _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hJ')
      exact hmono l _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hJ' hq
    · exact hall z hz

/-- INTERNAL: the component phase returns exactly the blocks of `relOracle` for the relation
of `cf` on `S`, provided that relation is symmetric and `ys` lists `S`.
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
theorem cfComponents_correct (cf : Roster (σ × σ)) (ys : List σ) (S : Finset σ)
    (hys : ∀ y ∈ ys, y ∈ S) (hSys : ∀ y ∈ S, y ∈ ys)
    (hsymm : ∀ x y, (x, y) ∈ cf.toFinset → (y, x) ∈ cf.toFinset) :
    {B : Set σ | ∃ R ∈ (cfComponents cf ys).val.toList, B = ↑R.toFinset}
      = relOracle (fun x y => (x, y) ∈ cf.toFinset) (↑S : Set σ) := by
  have hJ0 : OuterInv S cf ((Roster.empty : Roster σ), (Queue.empty : Queue (Roster σ))) := by
    refine ⟨by simp, by simp, fun B => ?_⟩
    simp
  obtain ⟨⟨j1, -, j3⟩, hall⟩ := compFold_correct cf ys S hys hSys hsymm ys _ hys hJ0
  set acc := (Charged.foldl (compStart cf ys) ys (Roster.empty, Queue.empty)).val
  have hval : (cfComponents cf ys).val = acc.2 := by simp [cfComponents, acc]
  have heq : acc.1.toFinset = S :=
    Finset.Subset.antisymm j1 (fun y hy => hall y (hSys y hy))
  ext B
  simp only [Set.mem_ofPred_eq, hval]
  rw [j3 B, heq]
  simp only [relOracle, Set.mem_ofPred_eq, Finset.mem_coe]
  rfl

/-- INTERNAL: amortised cost of one root step: with `K = 1 + 5|ys|` and `Φ = |S \ Assigned|`,
`steps + K·Φ(after) ≤ K·Φ(before) + 6`. -/
theorem compStart_cost (cf : Roster (σ × σ)) (ys : List σ) (S : Finset σ)
    (hys : ∀ y ∈ ys, y ∈ S) (acc : Roster σ × Queue (Roster σ)) (q : σ) (hq : q ∈ S) :
    Charged.steps unitRate (compStart cf ys acc q)
        + (1 + 5 * ys.length) * (S \ (compStart cf ys acc q).val.1.toFinset).card
      ≤ (1 + 5 * ys.length) * (S \ acc.1.toFinset).card + 6 := by
  obtain ⟨hseen, hnew⟩ := compStart_val cf ys acc q
  by_cases hqa : q ∈ acc.1.toFinset
  · rw [hseen hqa]
    have : Charged.steps unitRate (compStart cf ys acc q) = 1 := by
      simp [compStart, hqa, Charged.steps]
    omega
  · rw [hnew hqa]
    set st₀ : CompState σ := ((Roster.insert q acc.1 : CFComp (Roster σ)).val,
      (Roster.insert q Roster.empty : CFComp (Roster σ)).val, (enqueue q Queue.empty).val)
      with hst₀
    have hs : Charged.steps unitRate (compStart cf ys acc q)
        = 5 + Charged.steps unitRate (compExplore cf ys (ys.length + 1) st₀) := by
      simp [compStart, hqa, Charged.steps, st₀]
      omega
    have hp0 : pot S st₀ = (S \ acc.1.toFinset).card := by
      have hm : q ∈ S \ acc.1.toFinset := Finset.mem_sdiff.2 ⟨hq, hqa⟩
      simp only [pot, st₀, wk, asg, Roster.toFinset_insert, Interface.enqueue_eq_arlib,
        Queue.toList_enqueue, Queue.toList_empty, List.nil_append, List.length_singleton,
        Finset.sdiff_insert, Finset.card_erase_of_mem hm]
      have := Finset.card_pos.2 ⟨q, hm⟩
      omega
    have he := compExplore_cost cf ys S hys (ys.length + 1) st₀
    have hle : (S \ (compExplore cf ys (ys.length + 1) st₀).val.1.toFinset).card
        ≤ pot S (compExplore cf ys (ys.length + 1) st₀).val := by
      unfold pot asg; omega
    rw [hs]
    rw [hp0] at he
    nlinarith

/-- INTERNAL: amortised cost of a fold with a potential. -/
theorem steps_foldl_pot {β ι : Type} (f : β → ι → CFComp β) (Φ : β → ℕ) (c : ℕ) (l : List ι)
    (h : ∀ b, ∀ a ∈ l, Charged.steps unitRate (f b a) + Φ (f b a).val ≤ Φ b + c) :
    ∀ b, Charged.steps unitRate (Charged.foldl f l b) + Φ (Charged.foldl f l b).val
      ≤ Φ b + l.length * c := by
  induction l with
  | nil => intro b; simp [Charged.steps]
  | cons a l ih =>
    intro b
    have h1 := h b a List.mem_cons_self
    have h2 := ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) (f b a).val
    have hs : Charged.steps unitRate (Charged.foldl f (a :: l) b)
        = Charged.steps unitRate (f b a)
          + Charged.steps unitRate (Charged.foldl f l (f b a).val) := by
      simp only [Charged.steps, Charged.cost_foldl_cons, CostVec.steps_add]
    rw [hs, Charged.val_foldl_cons, List.length_cons]
    nlinarith

/-- INTERNAL: the component phase costs at most `5|ys|² + 7|ys|` steps, for every roster
`cf` (no symmetry is needed for the cost). -/
theorem steps_cfComponents_le (cf : Roster (σ × σ)) (ys : List σ) :
    Charged.steps unitRate (cfComponents cf ys) ≤ 5 * ys.length ^ 2 + 7 * ys.length := by
  set S := ys.toFinset
  have hys : ∀ y ∈ ys, y ∈ S := fun y hy => List.mem_toFinset.2 hy
  have h := steps_foldl_pot (compStart cf ys)
    (fun acc => (1 + 5 * ys.length) * (S \ acc.1.toFinset).card) 6 ys
    (fun b a ha => compStart_cost cf ys S hys b a (hys a ha))
    ((Roster.empty : Roster σ), (Queue.empty : Queue (Roster σ)))
  have hS : S.card ≤ ys.length := List.toFinset_card_le ys
  have hs : Charged.steps unitRate (cfComponents cf ys)
      = Charged.steps unitRate
          (Charged.foldl (compStart cf ys) ys (Roster.empty, Queue.empty)) := by
    simp [cfComponents]
  simp only [Roster.toFinset_empty, Finset.sdiff_empty] at h
  rw [hs]
  nlinarith

end Components

/-- INTERNAL: the relation of the roster returned by `cfProgram` is `CF_𝒜`. -/
theorem mem_cfProgram_iff {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ)
    (L : Listing A) (p q : σ) :
    (p, q) ∈ (cfProgram A L).val.toFinset ↔ commonFuture A.toNFA p q := by
  rw [cfProgram_val_toFinset_eq_cfPseudo A L]
  exact mem_cfPseudo_iff_commonFuture A p q

/-- INTERNAL: membership in a state listing is membership in the listed set. -/
theorem mem_stateListing {σ : Type} {S : Finset σ} (LS : StateListing S) (y : σ) :
    y ∈ LS.elems ↔ y ∈ S := by
  rw [← Multiset.mem_coe, LS.elems_eq]; rfl

/-- INTERNAL: a state listing has length `|S|`. -/
theorem stateListing_length {σ : Type} {S : Finset σ} (LS : StateListing S) :
    LS.elems.length = S.card := by
  rw [← Multiset.coe_card, LS.elems_eq]; rfl

/-- INTERNAL: correctness of `cfOracleProgram`: its blocks are the blocks of `cfOracle`.
TEXLINE: sections/disambiguationConditions-new.tex:14, 35 -/
theorem cfOracleProgram_correct_main {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (A : FinNFA α σ) (L : Listing A) (S : Finset σ) (LS : StateListing S) :
    {B : Set σ | ∃ R ∈ (cfOracleProgram A L S LS).val.toList, B = ↑R.toFinset}
      = cfOracle A.toNFA ↑S := by
  have hval : (cfOracleProgram A L S LS).val = (cfComponents (cfProgram A L).val LS.elems).val := by
    simp [cfOracleProgram]
  have hrel : (fun x y => (x, y) ∈ (cfProgram A L).val.toFinset) = commonFuture A.toNFA := by
    funext x y; exact propext (mem_cfProgram_iff A L x y)
  rw [hval, cfComponents_correct _ LS.elems S (fun y => (mem_stateListing LS y).1)
    (fun y => (mem_stateListing LS y).2) (fun x y h => (mem_cfProgram_iff A L y x).2
      (commonFuture_symm _ _ _ ((mem_cfProgram_iff A L x y).1 h))), hrel]
  rfl

/-- INTERNAL: running time of `cfOracleProgram`, with `C = 36`: `24|𝒜|² + 24` for `CF_𝒜`
(`cfProgram_time_main`) plus `5|S|² + 7|S| ≤ 12|𝒜|²` for the components.
TEXLINE: sections/framework.tex:50-52 -/
theorem cfOracleProgram_time_main : ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ]
    [DecidableEq α] (A : FinNFA α σ) (L : Listing A) (S : Finset σ) (LS : StateListing S),
    Charged.steps unitRate (cfOracleProgram A L S LS) ≤ C * A.size ^ 2 + C := by
  obtain ⟨C₀, hC₀⟩ := CfProgramTime.cfProgram_time_main
  refine ⟨C₀ + 12, ?_⟩
  intro α σ _ _ _ A L S LS
  have h1 := hC₀ α σ A L
  have h2 := steps_cfComponents_le (cfProgram A L).val LS.elems
  have hs : Charged.steps unitRate (cfOracleProgram A L S LS)
      = Charged.steps unitRate (cfProgram A L)
        + Charged.steps unitRate (cfComponents (cfProgram A L).val LS.elems) := by
    simp [cfOracleProgram]
  have hn : LS.elems.length ≤ A.size := by
    rw [stateListing_length]
    exact (Finset.card_le_univ S).trans (Nat.le_add_right _ _)
  rw [hs]
  set n := LS.elems.length
  set s := A.size
  have hnn : n ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hn 2
  have hn2 : n ≤ n ^ 2 := by nlinarith
  nlinarith

end Formalization4CariEsa26Nfa.Analysis.CfOracle

/-- Proof-side owner for `Formalization4CariEsa26Nfa.cfOracleProgram_correct`. -/
theorem Formalization4CariEsa26Nfa.Analysis.cfOracleProgram_correct_proof
    (hprior : Formalization4CariEsa26Nfa.Prior) {α σ : Type} [DecidableEq σ] [DecidableEq α]
    (A : Formalization4CariEsa26Nfa.FinNFA α σ)
    (L : Formalization4CariEsa26Nfa.Program.Listing A) (S : Finset σ)
    (LS : Formalization4CariEsa26Nfa.Program.StateListing S) :
    {B : Set σ | ∃ R ∈ (Formalization4CariEsa26Nfa.Program.cfOracleProgram A L S LS).val.toList,
      B = ↑R.toFinset} = Formalization4CariEsa26Nfa.cfOracle A.toNFA ↑S :=
  Formalization4CariEsa26Nfa.Analysis.CfOracle.cfOracleProgram_correct_main A L S LS

/-- Proof-side owner for `Formalization4CariEsa26Nfa.cfOracleProgram_time`. -/
theorem Formalization4CariEsa26Nfa.Analysis.cfOracleProgram_time_proof
    (hprior : Formalization4CariEsa26Nfa.Prior) :
    ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : Formalization4CariEsa26Nfa.FinNFA α σ)
      (L : Formalization4CariEsa26Nfa.Program.Listing A) (S : Finset σ)
      (LS : Formalization4CariEsa26Nfa.Program.StateListing S),
      Arlib.Computation.Charged.steps Formalization4CariEsa26Nfa.Model.Operations.unitRate
        (Formalization4CariEsa26Nfa.Program.cfOracleProgram A L S LS) ≤ C * A.size ^ 2 + C :=
  Formalization4CariEsa26Nfa.Analysis.CfOracle.cfOracleProgram_time_main
