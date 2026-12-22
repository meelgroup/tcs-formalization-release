import Formalization4CariEsa26Nfa.Model.Program
import Formalization4CariEsa26Nfa.Interface.Pseudocode
import Formalization4CariEsa26Nfa.Interface.Encoding
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Operations
import Arlib.Computation.Std

/-!
# The program and the model are the same algorithm

`Formalization4CariEsa26Nfa.Model.Program` is what the paper's claims are about: a charged
computation whose state is sealed and whose cost is an operator applied to it.
`Formalization4CariEsa26Nfa.Interface.Pseudocode` is the same algorithm as mathematics for the
answer/output object the correctness theorem measures. Time and space stay over
`Formalization4CariEsa26Nfa.Model.Program`; this file is only the transport for correctness.

It is a ladder. Each theorem below is proved from the ones above it, and
`cfProgram_val_toFinset_eq_cfPseudo` is the top: it is the one lemma the analysis rewrites
through, and the only one anything outside this file should need.

Every rung is proved. The `ProgramModel` helpers at the top state what each phase of the
program computes, read through arlib's specification views (`Queue.toList`,
`Roster.toFinset`, `Dict.lookup`); the fuel sufficiency of `edgeFuel` and `popFuel` is
proved here, not assumed.
-/

set_option autoImplicit false

namespace Formalization4CariEsa26Nfa

/-! ## Value-level facts about the program's phases

INTERNAL helpers: what each phase of `Program.cfProgram` computes, read through the
specification views of arlib's `Queue`, `Roster` and `Dict`. They are used by the rungs below. -/

namespace ProgramModel

open Arlib.Computation Formalization4CariEsa26Nfa.Program Formalization4CariEsa26Nfa.Interface
open Formalization4CariEsa26Nfa.Model.Operations

/-- INTERNAL: one S4 visit step: `y` joins `Visited`, and joins `Work` iff it was not visited. -/
theorem visitSucc_val {σ : Type} [DecidableEq σ] (st : SearchState σ) (y : σ × σ) :
    visitedOf (visitSucc st y).val = insert y (visitedOf st) ∧
    workOf (visitSucc st y).val = (if y ∈ visitedOf st then workOf st else workOf st ++ [y]) := by
  by_cases h : y ∈ visitedOf st
  · have h' : y ∈ st.1.toFinset := h
    simp [visitSucc, h', Finset.insert_eq_of_mem h']
  · have h' : y ∉ st.1.toFinset := h
    simp [visitSucc, h']

/-- INTERNAL: visiting a list of targets adds them all to `Visited` and appends to `Work`, without repeats, exactly the previously unvisited ones. -/
theorem foldl_visitSucc {σ : Type} [DecidableEq σ] (l : List (σ × σ)) (st : SearchState σ) :
    visitedOf (Charged.foldl visitSucc l st).val = visitedOf st ∪ l.toFinset ∧
    ∃ new : List (σ × σ), workOf (Charged.foldl visitSucc l st).val = workOf st ++ new ∧
      new.Nodup ∧ new.toFinset = l.toFinset \ visitedOf st := by
  induction l generalizing st with
  | nil => exact ⟨by simp, [], by simp, List.nodup_nil, by simp⟩
  | cons y l ih =>
    obtain ⟨hv, hw⟩ := visitSucc_val st y
    obtain ⟨ihv, new, ihw, ihnd, ihnew⟩ := ih (visitSucc st y).val
    rw [Charged.val_foldl_cons]
    refine ⟨?_, ?_⟩
    · rw [ihv, hv]; ext z; simp
    · by_cases h : y ∈ visitedOf st
      · rw [if_pos h] at hw
        refine ⟨new, by rw [ihw, hw], ihnd, ?_⟩
        rw [ihnew, hv, Finset.insert_eq_of_mem h]
        ext z; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd h h2
          · exact ⟨h1, h2⟩
      · rw [if_neg h] at hw
        refine ⟨y :: new, by rw [ihw, hw]; simp, ?_, ?_⟩
        · refine List.nodup_cons.2 ⟨?_, ihnd⟩
          intro hy
          have : y ∈ new.toFinset := List.mem_toFinset.2 hy
          rw [ihnew, hv] at this
          simp at this
        · rw [List.toFinset_cons, ihnew, hv]
          ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inl rfl, h⟩
            · exact ⟨Or.inr h1, fun h3 => h2 (Or.inr h3)⟩
          · rintro ⟨rfl | h1, h2⟩
            · exact Or.inl rfl
            · by_cases hz : z = y
              · exact Or.inl hz
              · exact Or.inr ⟨h1, by rintro (h3 | h3) <;> contradiction⟩

/-- INTERNAL: with fuel larger than the adjacency list, `scanOutEdges` is the fold of `visitSucc` over the list. -/
theorem scanOutEdges_val {σ : Type} [DecidableEq σ] (n : ℕ) (ys : Queue (σ × σ))
    (st : SearchState σ) (hn : ys.toList.length < n) :
    (scanOutEdges n ys st).val = (Charged.foldl visitSucc ys.toList st).val := by
  induction n generalizing ys st with
  | zero => omega
  | succ n ih =>
    rcases hys : ys.toList with _ | ⟨y, l⟩
    · simp [scanOutEdges, hys]
    · rw [hys] at hn
      simp only [List.length_cons] at hn
      have := ih (Queue.ofList l) (visitSucc st y).val (by simpa using hn)
      simp [scanOutEdges, hys] at this ⊢
      exact this

/-- INTERNAL: the inner S3 loop for a fixed `f` appends the pairs `(f, g)` to `Work` and adds them to `Visited`. -/
theorem seed_inner {σ : Type} [DecidableEq σ] (f : σ) (gs : List σ) (st : SearchState σ) :
    workOf (Charged.foldl (fun st g => seedPair st f g) gs st).val
        = workOf st ++ gs.map (fun g => (f, g)) ∧
    visitedOf (Charged.foldl (fun st g => seedPair st f g) gs st).val
        = visitedOf st ∪ (gs.map (fun g => (f, g))).toFinset := by
  induction gs generalizing st with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := ih (seedPair st f g).val
    rw [Charged.val_foldl_cons, h1, h2]
    constructor
    · simp [seedPair, inspectFinalPair]
    · ext z; simp [seedPair, inspectFinalPair]

/-- INTERNAL: the full S3 double loop appends the listed pairs of `fs × gs` to `Work` and adds them to `Visited`. -/
theorem seed_outer {σ : Type} [DecidableEq σ] (fs gs : List σ) (st : SearchState σ) :
    workOf (Charged.foldl (fun st f => Charged.foldl (fun st g => seedPair st f g) gs st) fs st).val
        = workOf st ++ fs.flatMap (fun f => gs.map (fun g => (f, g))) ∧
    visitedOf (Charged.foldl (fun st f => Charged.foldl (fun st g => seedPair st f g) gs st) fs st).val
        = visitedOf st ∪ (fs.flatMap (fun f => gs.map (fun g => (f, g)))).toFinset := by
  induction fs generalizing st with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨h1, h2⟩ := ih (Charged.foldl (fun st g => seedPair st f g) gs st).val
    obtain ⟨h3, h4⟩ := seed_inner f gs st
    rw [Charged.val_foldl_cons, h1, h2, h3, h4]
    constructor
    · simp
    · ext z; simp only [Finset.mem_union, List.mem_toFinset, List.flatMap_cons, List.mem_append]
      tauto

/-- INTERNAL: membership in the listed final states is membership in `A.final`. -/
theorem mem_listing_final {α σ : Type} {A : FinNFA α σ} (L : Listing A) (f : σ) :
    f ∈ L.final ↔ f ∈ A.final := by
  rw [← Multiset.mem_coe, L.final_eq]; rfl

/-- INTERNAL: membership in the listed transitions is membership in `A.trans`. -/
theorem mem_listing_trans {α σ : Type} {A : FinNFA α σ} (L : Listing A) (t : σ × α × σ) :
    t ∈ L.trans ↔ t ∈ A.trans := by
  rw [← Multiset.mem_coe, L.trans_eq]; rfl

/-- INTERNAL: the listing of the final states has no repeats. -/
theorem listing_final_nodup {α σ : Type} {A : FinNFA α σ} (L : Listing A) : L.final.Nodup := by
  rw [← Multiset.coe_nodup, L.final_eq]; exact A.final.nodup

/-- INTERNAL: the listing of the transitions has length `|Δ|`. -/
theorem listing_trans_length {α σ : Type} {A : FinNFA α σ} (L : Listing A) :
    L.trans.length = A.trans.card := by
  rw [← Multiset.coe_card, L.trans_eq]; rfl

/-- INTERNAL: the seeded `Work` is the list `L.final × L.final`, and `Visited` is its set. -/
theorem seededState_spec {α σ : Type} [DecidableEq σ] {A : FinNFA α σ} (L : Listing A) :
    workOf (seededState L) = L.final.flatMap (fun f => L.final.map (fun g => (f, g))) ∧
    visitedOf (seededState L) = (L.final.flatMap (fun f => L.final.map (fun g => (f, g)))).toFinset := by
  obtain ⟨h1, h2⟩ := seed_outer L.final L.final (Roster.empty, Queue.empty)
  refine ⟨?_, ?_⟩
  · simpa [seededState, seed] using h1
  · simpa [seededState, seed] using h2

/-- INTERNAL: the listed pairs of final states form the set `seedPairs A = F × F`. -/
theorem seedList_toFinset {α σ : Type} [DecidableEq σ] {A : FinNFA α σ} (L : Listing A) :
    (L.final.flatMap (fun f => L.final.map (fun g => (f, g)))).toFinset = seedPairs A := by
  ext ⟨f, g⟩
  simp [mem_seedPairs, mem_listing_final]

/-- INTERNAL: the listed pairs of final states have no repeats. -/
theorem seedList_nodup {α σ : Type} {A : FinNFA α σ} (L : Listing A) :
    (L.final.flatMap (fun f => L.final.map (fun g => (f, g)))).Nodup := by
  have h := listing_final_nodup L
  exact List.Nodup.product h h

/-- INTERNAL: `addEdge x y` appends `y` to the targets of `x` and changes no other key. -/
theorem addEdge_targets {σ : Type} [DecidableEq σ] (x y : σ × σ) (adj : Adjacency σ) (x' : σ × σ) :
    adjTargets (addEdge x y adj).val x' =
      if x' = x then adjTargets adj x ++ [y] else adjTargets adj x' := by
  by_cases h : x' = x
  · subst h
    rcases hl : adj.lookup x' with _ | q <;> simp [addEdge, hl]
  · simp [addEdge, h]

/-- INTERNAL: one S2 step appends the reversed product edge of `(t₁, t₂)` exactly when the letters agree. -/
theorem scanTransPair_targets {α σ : Type} [DecidableEq α] [DecidableEq σ] (adj : Adjacency σ)
    (t₁ t₂ : σ × α × σ) (x : σ × σ) :
    adjTargets (scanTransPair adj t₁ t₂).val x =
      if t₁.2.1 = t₂.2.1 ∧ x = (t₁.2.2, t₂.2.2) then adjTargets adj x ++ [(t₁.1, t₂.1)]
      else adjTargets adj x := by
  by_cases ha : t₁.2.1 = t₂.2.1
  · have hv : (scanTransPair adj t₁ t₂).val = (addEdge (t₁.2.2, t₂.2.2) (t₁.1, t₂.1) adj).val := by
      simp [scanTransPair, inspectTransPair, letterEq, ha]
    rw [hv, addEdge_targets]
    by_cases hx : x = (t₁.2.2, t₂.2.2)
    · subst hx; simp [ha]
    · simp [hx]
  · have hv : (scanTransPair adj t₁ t₂).val = adj := by
      simp [scanTransPair, inspectTransPair, letterEq, ha]
    rw [hv]; simp [ha]

/-- INTERNAL: the reversed product edge `x → y` that phase S2 records for the pair `(t₁, t₂)`. -/
def pairEdge {α σ : Type} (t₁ t₂ : σ × α × σ) (x y : σ × σ) : Prop :=
  t₁.2.1 = t₂.2.1 ∧ x = (t₁.2.2, t₂.2.2) ∧ y = (t₁.1, t₂.1)

/-- INTERNAL: membership form of `scanTransPair_targets`. -/
theorem scanTransPair_mem {α σ : Type} [DecidableEq α] [DecidableEq σ] (adj : Adjacency σ)
    (t₁ t₂ : σ × α × σ) (x y : σ × σ) :
    y ∈ adjTargets (scanTransPair adj t₁ t₂).val x ↔ y ∈ adjTargets adj x ∨ pairEdge t₁ t₂ x y := by
  rw [scanTransPair_targets]
  unfold pairEdge
  split_ifs with h
  · simp only [List.mem_append, List.mem_singleton]; tauto
  · tauto

/-- INTERNAL: one S2 step lengthens each target list by at most one. -/
theorem scanTransPair_length {α σ : Type} [DecidableEq α] [DecidableEq σ] (adj : Adjacency σ)
    (t₁ t₂ : σ × α × σ) (x : σ × σ) :
    (adjTargets (scanTransPair adj t₁ t₂).val x).length ≤ (adjTargets adj x).length + 1 := by
  rw [scanTransPair_targets]; split_ifs <;> simp

/-- INTERNAL: the inner S2 loop for a fixed `t₁`: targets gained and length bound. -/
theorem inner_spec {α σ : Type} [DecidableEq α] [DecidableEq σ] (t₁ : σ × α × σ)
    (ts : List (σ × α × σ)) (adj : Adjacency σ) (x : σ × σ) :
    (∀ y, y ∈ adjTargets (Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts adj).val x ↔
      y ∈ adjTargets adj x ∨ ∃ t₂ ∈ ts, pairEdge t₁ t₂ x y) ∧
    (adjTargets (Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts adj).val x).length
      ≤ (adjTargets adj x).length + ts.length := by
  induction ts generalizing adj with
  | nil => simp
  | cons t₂ ts ih =>
    obtain ⟨h1, h2⟩ := ih (scanTransPair adj t₁ t₂).val
    rw [Charged.val_foldl_cons]
    refine ⟨fun y => ?_, ?_⟩
    · rw [h1, scanTransPair_mem]; simp only [List.mem_cons, exists_eq_or_imp]; tauto
    · have := scanTransPair_length adj t₁ t₂ x
      simp only [List.length_cons]; omega

/-- INTERNAL: the full S2 double loop: the targets of `x` are the reversed product edges of the scanned pairs, and each list has length at most `|ts₁|·|ts₂|`. -/
theorem outer_spec {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (ts₁ ts₂ : List (σ × α × σ)) (adj : Adjacency σ) (x : σ × σ) :
    (∀ y, y ∈ adjTargets (Charged.foldl (fun adj t₁ =>
        Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts₂ adj) ts₁ adj).val x ↔
      y ∈ adjTargets adj x ∨ ∃ t₁ ∈ ts₁, ∃ t₂ ∈ ts₂, pairEdge t₁ t₂ x y) ∧
    (adjTargets (Charged.foldl (fun adj t₁ =>
        Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts₂ adj) ts₁ adj).val x).length
      ≤ (adjTargets adj x).length + ts₁.length * ts₂.length := by
  induction ts₁ generalizing adj with
  | nil => simp
  | cons t₁ ts₁ ih =>
    obtain ⟨h1, h2⟩ := ih (Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts₂ adj).val
    obtain ⟨h3, h4⟩ := inner_spec t₁ ts₂ adj x
    rw [Charged.val_foldl_cons]
    refine ⟨fun y => ?_, ?_⟩
    · rw [h1, h3]; simp only [List.mem_cons, exists_eq_or_imp]; exact or_assoc
    · simp only [List.length_cons, Nat.succ_mul]; omega

end ProgramModel

/-- Phase S2: for every product state x, the set of targets that the Δ×Δ scan stores under x is exactly the set of S2 successors of x in revProdEdges A. If x has no entry, both sides are ∅. The proof also needs an Analysis helper bounding the stored list length by L.trans.length², which is what edgeFuel needs. That helper is program-only and is not a rung. -/
theorem builtAdj_targets_toFinset {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) (x : σ × σ) : (Formalization4CariEsa26Nfa.Interface.adjTargets (Formalization4CariEsa26Nfa.Interface.builtAdj L) x).toFinset = ((Formalization4CariEsa26Nfa.Interface.revProdEdges A).filter (fun e => e.1 = x)).image Prod.snd := by
  ext y
  rw [List.mem_toFinset, Interface.builtAdj, Program.buildAdjacency,
    (ProgramModel.outer_spec L.trans L.trans Arlib.Computation.Dict.empty x).1 y]
  simp only [Interface.adjTargets_def, Arlib.Computation.Dict.lookup_empty, Option.map_none,
    Option.getD_none, List.not_mem_nil, false_or, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t₁, h₁, t₂, h₂, ha, rfl, rfl⟩
    refine ⟨((t₁.2.2, t₂.2.2), (t₁.1, t₂.1)), ⟨?_, rfl⟩, rfl⟩
    rw [Interface.mem_revProdEdges]
    refine ⟨t₁.2.1, ?_, ?_⟩
    · exact (ProgramModel.mem_listing_trans L t₁).1 h₁
    · rw [ha]; exact (ProgramModel.mem_listing_trans L t₂).1 h₂
  · rintro ⟨⟨x', y'⟩, ⟨he, hx⟩, rfl⟩
    simp only at hx
    subst hx
    obtain ⟨a, h₁, h₂⟩ := (Interface.mem_revProdEdges A x' y').1 he
    exact ⟨(y'.1, a, x'.1), (ProgramModel.mem_listing_trans L _).2 h₁,
      (y'.2, a, x'.2), (ProgramModel.mem_listing_trans L _).2 h₂, rfl, rfl, rfl⟩

/-- Phase S3: after seeding, the program's Visited roster is the pseudocode's F × F. This uses the listing's final_eq. -/
theorem seededState_visited {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) : Formalization4CariEsa26Nfa.Interface.visitedOf (Formalization4CariEsa26Nfa.Interface.seededState L) = Formalization4CariEsa26Nfa.Interface.seedPairs A := by
  rw [(ProgramModel.seededState_spec L).2, ProgramModel.seedList_toFinset]

/-- Phase S3: the seeded Work queue lists F × F with each pair exactly once, so its length is L.final.length². The absence of repeats comes from the listing's final_eq against a Finset. -/
theorem seededState_work {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) : (Formalization4CariEsa26Nfa.Interface.workOf (Formalization4CariEsa26Nfa.Interface.seededState L)).Nodup ∧ (Formalization4CariEsa26Nfa.Interface.workOf (Formalization4CariEsa26Nfa.Interface.seededState L)).toFinset = Formalization4CariEsa26Nfa.Interface.seedPairs A := by
  rw [(ProgramModel.seededState_spec L).1]
  exact ⟨ProgramModel.seedList_nodup L, ProgramModel.seedList_toFinset L⟩

/-- One transition of S4, scanning the stored adjacency list of a popped x. Visited gains exactly the S2 successors of x. Work gains, at its end and without repeats, exactly the successors that were not yet visited. edgeFuel is enough because the list has length ≤ |Δ|² (the Analysis length helper). -/
theorem scanOutEdges_builtAdj {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) (x : σ × σ) (ys : Arlib.Computation.Queue (σ × σ)) (hys : (Formalization4CariEsa26Nfa.Interface.builtAdj L).lookup x = some ys) (st : Formalization4CariEsa26Nfa.Program.SearchState σ) : Formalization4CariEsa26Nfa.Interface.visitedOf (Formalization4CariEsa26Nfa.Program.scanOutEdges (Formalization4CariEsa26Nfa.Interface.edgeFuel L) ys st).val = Formalization4CariEsa26Nfa.Interface.visitedOf st ∪ ((Formalization4CariEsa26Nfa.Interface.revProdEdges A).filter (fun e => e.1 = x)).image Prod.snd ∧ ∃ new : List (σ × σ), Formalization4CariEsa26Nfa.Interface.workOf (Formalization4CariEsa26Nfa.Program.scanOutEdges (Formalization4CariEsa26Nfa.Interface.edgeFuel L) ys st).val = Formalization4CariEsa26Nfa.Interface.workOf st ++ new ∧ new.Nodup ∧ new.toFinset = ((Formalization4CariEsa26Nfa.Interface.revProdEdges A).filter (fun e => e.1 = x)).image Prod.snd \ Formalization4CariEsa26Nfa.Interface.visitedOf st := by
  have hlist : ys.toList = Interface.adjTargets (Interface.builtAdj L) x := by
    simp [hys]
  have hlen : ys.toList.length < Interface.edgeFuel L := by
    have h := (ProgramModel.outer_spec L.trans L.trans Arlib.Computation.Dict.empty x).2
    have h0 : Interface.adjTargets (Arlib.Computation.Dict.empty : Program.Adjacency σ) x = [] := by
      simp
    rw [h0] at h
    rw [hlist, Interface.builtAdj, Program.buildAdjacency, Interface.edgeFuel]
    simp only [List.length_nil, zero_add] at h
    omega
  have hT : ys.toList.toFinset
      = ((Interface.revProdEdges A).filter (fun e => e.1 = x)).image Prod.snd := by
    rw [hlist]; exact builtAdj_targets_toFinset A L x
  rw [ProgramModel.scanOutEdges_val _ ys st hlen]
  obtain ⟨hv, new, hw, hnd, hnew⟩ := ProgramModel.foldl_visitSucc ys.toList st
  rw [hT] at hv hnew
  exact ⟨hv, new, hw, hnd, hnew⟩

/-- INTERNAL: `cfPseudo A` is closed under the S2 edges (a successor of a reachable pair is
reachable). Used for the soundness half of the drain invariant.
TEXLINE: sections/app-disambiguationConditions.tex:186-187 -/
theorem ProgramModel.cfPseudo_closed {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (A : FinNFA α σ) {x y : σ × σ} (hx : x ∈ Interface.cfPseudo A)
    (he : (x, y) ∈ Interface.revProdEdges A) : y ∈ Interface.cfPseudo A := by
  rw [Interface.cfPseudo, Interface.mem_reachFrom] at hx ⊢
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz, hzx.tail he⟩

/-- INTERNAL: the seeds `F × F` lie in `cfPseudo A`.
TEXLINE: sections/app-disambiguationConditions.tex:186 -/
theorem ProgramModel.seedPairs_subset_cfPseudo {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (A : FinNFA α σ) : Interface.seedPairs A ⊆ Interface.cfPseudo A := by
  intro x hx
  rw [Interface.cfPseudo, Interface.mem_reachFrom]
  exact ⟨x, hx, Relation.ReflTransGen.refl⟩

/-- INTERNAL: a product state with no adjacency entry in the built adjacency has no S2
out-edges. -/
theorem ProgramModel.no_edge_of_lookup_none {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (A : FinNFA α σ) (L : Program.Listing A) {x : σ × σ}
    (hl : (Interface.builtAdj L).lookup x = none) (y : σ × σ) :
    (x, y) ∉ Interface.revProdEdges A := by
  intro he
  have h := builtAdj_targets_toFinset A L x
  have hy : y ∈ ((Interface.revProdEdges A).filter (fun e => e.1 = x)).image Prod.snd :=
    Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨he, rfl⟩, rfl⟩
  rw [← h] at hy
  simp [hl] at hy

/-- A run of n S4 steps, by induction on n. The proof needs to know what the program does with the worklist. Each pop preserves the invariant: Visited ⊆ cfPseudo, the seeds stay visited, Work ⊆ Visited without repeats, and every popped node is closed under its edges. Each pop also lowers the measure |Work| + |cfPseudo \ Visited| by one. When Work is empty, closure plus the seeds gives Visited = reachFrom. The Analysis helpers are the Queue.dequeue view (Work loses its head) and the closure of cfPseudo under revProdEdges. -/
theorem drain_builtAdj_eq_cfPseudo {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) (n : ℕ) (st : Formalization4CariEsa26Nfa.Program.SearchState σ) (hsound : Formalization4CariEsa26Nfa.Interface.visitedOf st ⊆ Formalization4CariEsa26Nfa.Interface.cfPseudo A) (hseed : Formalization4CariEsa26Nfa.Interface.seedPairs A ⊆ Formalization4CariEsa26Nfa.Interface.visitedOf st) (hwork : ∀ z ∈ Formalization4CariEsa26Nfa.Interface.workOf st, z ∈ Formalization4CariEsa26Nfa.Interface.visitedOf st) (hnodup : (Formalization4CariEsa26Nfa.Interface.workOf st).Nodup) (hclosed : ∀ x ∈ Formalization4CariEsa26Nfa.Interface.visitedOf st, x ∉ Formalization4CariEsa26Nfa.Interface.workOf st → ∀ y, (x, y) ∈ Formalization4CariEsa26Nfa.Interface.revProdEdges A → y ∈ Formalization4CariEsa26Nfa.Interface.visitedOf st) (hfuel : (Formalization4CariEsa26Nfa.Interface.workOf st).length + (Formalization4CariEsa26Nfa.Interface.cfPseudo A \ Formalization4CariEsa26Nfa.Interface.visitedOf st).card < n) : (Formalization4CariEsa26Nfa.Program.drain (Formalization4CariEsa26Nfa.Interface.builtAdj L) (Formalization4CariEsa26Nfa.Interface.edgeFuel L) n st).val.toFinset = Formalization4CariEsa26Nfa.Interface.cfPseudo A := by
  induction n generalizing st with
  | zero => omega
  | succ n ih =>
    rcases hw : st.2.toList with _ | ⟨x, rest⟩
    · -- `Work` is empty: the loop returns `Visited`, which is closed and contains the seeds.
      have hval : (Program.drain (Interface.builtAdj L) (Interface.edgeFuel L) (n + 1) st).val
          = st.1 := by
        simp [Program.drain, hw]
      rw [hval]
      change Interface.visitedOf st = Interface.cfPseudo A
      refine Finset.Subset.antisymm hsound ?_
      intro y hy
      rw [Interface.cfPseudo, Interface.mem_reachFrom] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      induction hzy with
      | refl => exact hseed hz
      | tail _ hbc ihb =>
        refine hclosed _ ihb ?_ _ hbc
        simp [hw]
    · have hxv : x ∈ Interface.visitedOf st := hwork x (by simp [hw])
      have hwork' : Interface.workOf st = x :: rest := by simp [hw]
      rw [hwork'] at hnodup hfuel
      have hxrest : x ∉ rest := (List.nodup_cons.1 hnodup).1
      have hrest : rest.Nodup := (List.nodup_cons.1 hnodup).2
      rcases hl : (Interface.builtAdj L).lookup x with _ | ys
      · -- no adjacency entry: pop `x` and continue
        have hval : (Program.drain (Interface.builtAdj L) (Interface.edgeFuel L) (n + 1) st).val
            = (Program.drain (Interface.builtAdj L) (Interface.edgeFuel L) n
                (st.1, Arlib.Computation.Queue.ofList rest)).val := by
          simp [Program.drain, hw, hl]
        rw [hval]
        have hv : Interface.visitedOf (st.1, Arlib.Computation.Queue.ofList rest)
            = Interface.visitedOf st := rfl
        have hwk : Interface.workOf (st.1, Arlib.Computation.Queue.ofList rest) = rest := by
          simp
        apply ih
        · rw [hv]; exact hsound
        · rw [hv]; exact hseed
        · rw [hv, hwk]; intro z hz; exact hwork z (by rw [hwork']; exact List.mem_cons_of_mem _ hz)
        · rw [hwk]; exact hrest
        · rw [hv, hwk]
          intro v hv' hvr y he
          by_cases hvx : v = x
          · subst hvx; exact absurd he (ProgramModel.no_edge_of_lookup_none A L hl y)
          · refine hclosed v hv' ?_ y he
            rw [hwork']; simp [hvx, hvr]
        · rw [hv, hwk]; simp only [List.length_cons] at hfuel; omega
      · -- scan the adjacency list of `x`, then continue
        have hval : (Program.drain (Interface.builtAdj L) (Interface.edgeFuel L) (n + 1) st).val
            = (Program.drain (Interface.builtAdj L) (Interface.edgeFuel L) n
                (Program.scanOutEdges (Interface.edgeFuel L) ys
                  (st.1, Arlib.Computation.Queue.ofList rest)).val).val := by
          simp [Program.drain, hw, hl]
        rw [hval]
        set st₀ : Program.SearchState σ := (st.1, Arlib.Computation.Queue.ofList rest) with hst₀
        have hv0 : Interface.visitedOf st₀ = Interface.visitedOf st := rfl
        have hw0 : Interface.workOf st₀ = rest := by simp [st₀]
        obtain ⟨hv', new, hw', hnd, hnew⟩ := scanOutEdges_builtAdj A L x ys hl st₀
        rw [hv0] at hv' hnew
        rw [hw0] at hw'
        set T := ((Interface.revProdEdges A).filter (fun e => e.1 = x)).image Prod.snd with hT
        set st' := (Program.scanOutEdges (Interface.edgeFuel L) ys st₀).val with hst'
        have hTmem : ∀ y, y ∈ T ↔ (x, y) ∈ Interface.revProdEdges A := by
          intro y
          simp only [hT, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨a, b⟩, ⟨he, rfl⟩, rfl⟩; exact he
          · intro he; exact ⟨(x, y), ⟨he, rfl⟩, rfl⟩
        have hTsound : T ⊆ Interface.cfPseudo A := by
          intro y hy
          exact ProgramModel.cfPseudo_closed A (hsound hxv) ((hTmem y).1 hy)
        have hnewmem : ∀ z, z ∈ new ↔ z ∈ T ∧ z ∉ Interface.visitedOf st := by
          intro z
          rw [← List.mem_toFinset, hnew, Finset.mem_sdiff]
        apply ih
        · rw [hv']; exact Finset.union_subset hsound hTsound
        · rw [hv']; exact hseed.trans Finset.subset_union_left
        · rw [hv', hw']
          intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact Finset.mem_union_left _ (hwork z (by rw [hwork']; exact List.mem_cons_of_mem _ hz))
          · exact Finset.mem_union_right _ ((hnewmem z).1 hz).1
        · rw [hw']
          refine List.nodup_append.2 ⟨hrest, hnd, ?_⟩
          intro a ha b hb hab
          subst hab
          exact ((hnewmem a).1 hb).2 (hwork a (by rw [hwork']; exact List.mem_cons_of_mem _ ha))
        · rw [hv', hw']
          intro v hv'' hvr y he
          have hvr1 : v ∉ rest := fun h => hvr (List.mem_append_left _ h)
          have hvr2 : v ∉ new := fun h => hvr (List.mem_append_right _ h)
          rcases Finset.mem_union.1 hv'' with hvv | hvT
          · by_cases hvx : v = x
            · subst hvx; exact Finset.mem_union_right _ ((hTmem y).2 he)
            · refine Finset.mem_union_left _ (hclosed v hvv ?_ y he)
              rw [hwork']; simp [hvx, hvr1]
          · by_cases hvv : v ∈ Interface.visitedOf st
            · by_cases hvx : v = x
              · subst hvx; exact Finset.mem_union_right _ ((hTmem y).2 he)
              · refine Finset.mem_union_left _ (hclosed v hvv ?_ y he)
                rw [hwork']; simp [hvx, hvr1]
            · exact absurd ((hnewmem v).2 ⟨hvT, hvv⟩) hvr2
        · rw [hv', hw']
          have hU : Interface.visitedOf st ∪ T = Interface.visitedOf st ∪ new.toFinset := by
            rw [hnew]; simp
          have hsub : new.toFinset ⊆ Interface.cfPseudo A \ Interface.visitedOf st := by
            intro z hz
            rw [List.mem_toFinset, hnewmem] at hz
            exact Finset.mem_sdiff.2 ⟨hTsound hz.1, hz.2⟩
          have hcard : (Interface.cfPseudo A \ (Interface.visitedOf st ∪ new.toFinset)).card
              + new.length = (Interface.cfPseudo A \ Interface.visitedOf st).card := by
            have hsd : Interface.cfPseudo A \ (Interface.visitedOf st ∪ new.toFinset)
                = (Interface.cfPseudo A \ Interface.visitedOf st) \ new.toFinset := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
            rw [hsd, ← List.toFinset_card_of_nodup hnd]
            exact Finset.card_sdiff_add_card_eq_card hsub
          rw [hU, List.length_append]
          simp only [List.length_cons] at hfuel
          omega

/-- INTERNAL: every non-seed pair of `cfPseudo A` is the target of an S2 edge, so
`|cfPseudo A \ F×F| ≤ |revProdEdges A| ≤ |Δ|²`. This is the count behind `popFuel`.
TEXLINE: sections/app-disambiguationConditions.tex:186-187 -/
theorem ProgramModel.card_cfPseudo_sdiff_seed_le {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (A : FinNFA α σ) :
    (Interface.cfPseudo A \ Interface.seedPairs A).card ≤ A.trans.card * A.trans.card := by
  have hsub : Interface.cfPseudo A \ Interface.seedPairs A
      ⊆ (Interface.revProdEdges A).image Prod.snd := by
    intro y hy
    obtain ⟨hy, hns⟩ := Finset.mem_sdiff.1 hy
    rw [Interface.cfPseudo, Interface.mem_reachFrom] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rcases hxy.cases_tail with rfl | ⟨c, -, hc⟩
    · exact absurd hx hns
    · exact Finset.mem_image.2 ⟨(c, y), hc, rfl⟩
  have hE : (Interface.revProdEdges A).card ≤ A.trans.card * A.trans.card := by
    unfold Interface.revProdEdges Interface.prodEdges
    refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_product]
    simp [Interface.revFinNFA]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hE)

/-- The whole S4 run from the seeded state. The seeds satisfy the invariant: Work = Visited = F×F, which is ⊆ cfPseudo by reflexivity. popFuel is enough because |Work| + |cfPseudo \ F×F| = |cfPseudo| ≤ |F|² + |Δ|² < popFuel. That card bound is an Analysis helper, since cfPseudo ⊆ seedPairs ∪ image of revProdEdges. -/
theorem drain_seeded_eq_cfPseudo {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) : (Formalization4CariEsa26Nfa.Program.drain (Formalization4CariEsa26Nfa.Interface.builtAdj L) (Formalization4CariEsa26Nfa.Interface.edgeFuel L) (Formalization4CariEsa26Nfa.Interface.popFuel L) (Formalization4CariEsa26Nfa.Interface.seededState L)).val.toFinset = Formalization4CariEsa26Nfa.Interface.cfPseudo A := by
  obtain ⟨hnd, hwf⟩ := seededState_work A L
  have hvis := seededState_visited A L
  apply drain_builtAdj_eq_cfPseudo
  · rw [hvis]; exact ProgramModel.seedPairs_subset_cfPseudo A
  · rw [hvis]
  · intro z hz; rw [hvis, ← hwf]; exact List.mem_toFinset.2 hz
  · exact hnd
  · intro x hx hxw
    rw [hvis, ← hwf, List.mem_toFinset] at hx
    exact absurd hx hxw
  · rw [hvis]
    have hlen : (Interface.workOf (Interface.seededState L)).length
        = L.final.length * L.final.length := by
      rw [(ProgramModel.seededState_spec L).1]
      exact List.length_product L.final L.final
    have hc := ProgramModel.card_cfPseudo_sdiff_seed_le A
    rw [← ProgramModel.listing_trans_length L] at hc
    rw [hlen, Interface.popFuel]
    omega

/-- The top rung, with no hypotheses and for every listing. The set view of the Visited roster returned by the charged program equals the listing-free pseudocode answer cfPseudo A. It follows by rewriting with Interface.cfProgram_val. Part (3) correctness then reduces to the Analysis fact cfPseudo A = cfRel A.toNFA (soundness plus the omitted completeness). -/
theorem cfProgram_val_toFinset_eq_cfPseudo {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) : (Formalization4CariEsa26Nfa.Program.cfProgram A L).val.toFinset = Formalization4CariEsa26Nfa.Interface.cfPseudo A := by
  rw [Formalization4CariEsa26Nfa.Interface.cfProgram_val]
  exact drain_seeded_eq_cfPseudo A L

end Formalization4CariEsa26Nfa

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · whole ladder closed (S2 adjacency, S3 seeding, S4 scan, drain invariant, fuel bounds); axioms: propext, Classical.choice, Quot.sound
-/
