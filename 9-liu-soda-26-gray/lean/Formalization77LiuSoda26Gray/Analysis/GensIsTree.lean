import Formalization77LiuSoda26Gray.Model.Prelude
import Formalization77LiuSoda26Gray.Model.Prior
import Formalization77LiuSoda26Gray.Model.Program
import Formalization77LiuSoda26Gray.Meta.ModelClosure

/-!
# Every printed graph is a spanning tree of `K_n` (`gens_isTree_owner`)

The tree conjunct of `thm:GrayKN` (main.tex:478, 500). The paper never argues it
separately; it is implicit in `lem:diff` ("there exists a tuple `T'` corresponding to a
spanning tree", main.tex:350-353). This file proves it for the concrete program
`Program.gensListing`, for every admissible case-(b) selector.

## Argument

* **Rooted maps are trees** (`rooted_isTree`). A parent map in which `r` has no parent
  and every vertex's parent chain reaches `r` has a connected graph with `n - 1` edges
  (the map `v ↦ {v, π v}` on `v ≠ r` is a bijection onto the edges), hence is a tree.
* **GenK transitions** (`genK_ok`). For a nonzero start word, the concrete
  `genKListing` starts at that word, emits only nonzero words of the right length and
  alphabet, and each consecutive step is either a change at the single position
  `δ = [a]`, or a move `δ = [a, b]`, `a ≠ b`, of a weight-one word at `a` to a weight-one
  word at `b`. The proof is a phase invariant (`Moved`/`Ready`) for the state
  machine: emission checks and digit moves strictly alternate, so between two emitted
  words lie one move, or two moves through the suppressed `0^j`. This is the part of
  `lem:genk_gc` (main.tex:532-534) that tree-ness needs; equality of the moved symbol is
  not needed and not proved here.
* **The GenS call invariant** (`CallInv` → `Post`, `gensAux_ok`). A call `GenS(V, t)`
  is entered with `π` rooted at `0`, the vertices outside `C` closed under parents, and
  every vertex of `C` pointing into `V = P ∪ C`. It returns having changed only parents
  of vertices in `C`, keeping them pointing into `V` (the frame condition). Inside the
  loop the current word encodes which vertices of `C` hang from `P` (`Cons`), so each
  update of lines 14-19 is safe:
  - cases (a)/(c): the new parent is in `P`, outside the subtree of `c_{δ₀}`;
  - case (b): the selected sibling `c_j` has `t'_j > 0`, hence (single-position step)
    hangs from `P`, so it is not below `c_{δ₀}`;
  - case (d): the old word has weight one at `δ₀`, so all of `C` lies below `c_{δ₀}`,
    in particular `c_{δ₁}`; then `lift_reroot` shows the save/detach/Lift/re-attach
    sequence keeps the map rooted (the Lift fuel `n` always suffices here).
* The initial path and initial word satisfy `CallInv` (`initial_callInv`), so every
  printed map is rooted at `0`.

The `gensAux` fuel fallback is irrelevant here (it only prints less). `hprior` is unused.
The GenK and GenS invariants here (`genK_ok`, `gensAux_ok`, `lift_reroot`) may be
reusable by the pivot and no-duplicate proofs; they live in the namespace
`Formalization77LiuSoda26Gray.Analysis.GensIsTreeProof`.
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray.Analysis.GensIsTreeProof

open Formalization77LiuSoda26Gray Formalization77LiuSoda26Gray.Program

variable {n : ℕ}



/-- INTERNAL: the parent relation `a → π a` of a parent map, as a binary relation. -/
def Par (π : ParentMap n) (a b : Fin n) : Prop := π a = some b

/-- INTERNAL: `Reach π a b`: following parent pointers from `a` reaches `b`. -/
abbrev Reach (π : ParentMap n) : Fin n → Fin n → Prop := Relation.ReflTransGen (Par π)

/-- INTERNAL: `π` is a spanning tree rooted at `r` in parent-pointer form: `r` has no parent and every vertex's parent chain reaches `r`. TEXLINE: main.tex:475-478 -/
def Rooted (π : ParentMap n) (r : Fin n) : Prop := π r = none ∧ ∀ v, Reach π v r

/-- INTERNAL: a parent chain cannot leave a vertex with no parent. -/
theorem reach_terminal {π : ParentMap n} {y z : Fin n} (hy : π y = none) (h : Reach π y z) :
    z = y := by
  rcases h.cases_head with h | ⟨c, hc, _⟩
  · exact h.symm
  · simp [Par, hy] at hc

/-- INTERNAL: parent chains are deterministic: a chain from `v ≠ y` passes through `π v`. -/
theorem reach_step {π : ParentMap n} {v q y : Fin n} (hv : π v = some q) (h : Reach π v y)
    (hne : v ≠ y) : Reach π q y := by
  rcases h.cases_head with h | ⟨c, hc, hcy⟩
  · exact absurd h hne
  · have : c = q := by simp only [Par] at hc; rw [hv] at hc; exact (Option.some.inj hc).symm
    subst this; exact hcy

/-- INTERNAL: two parent chains from the same vertex are comparable. -/
theorem reach_total {π : ParentMap n} {z a b : Fin n} (ha : Reach π z a) (hb : Reach π z b) :
    Reach π a b ∨ Reach π b a :=
  Relation.ReflTransGen.total_of_right_unique
    (fun x y y' h1 h2 => by simp only [Par] at h1 h2; rw [h1] at h2; exact Option.some.inj h2) ha hb

/-- INTERNAL: a parent chain reaches at most one parentless vertex. -/
theorem terminal_unique {π : ParentMap n} {z a b : Fin n} (ha0 : π a = none) (hb0 : π b = none)
    (ha : Reach π z a) (hb : Reach π z b) : a = b := by
  rcases reach_total ha hb with h | h
  · exact (reach_terminal ha0 h).symm
  · exact reach_terminal hb0 h

/-- INTERNAL: a parent chain survives any edit of `π` away from the chain's interior. -/
theorem reach_transfer {π π' : ParentMap n} {x y : Fin n} (h : Reach π x y)
    (hM : ∀ z, Reach π x z → z ≠ y → π' z = π z) : Reach π' x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hac hcy ih =>
    rename_i a c
    by_cases hay : a = y
    · subst hay; exact Relation.ReflTransGen.refl
    · have h1 : π' a = π a := hM a Relation.ReflTransGen.refl hay
      refine Relation.ReflTransGen.head (show Par π' a c by simp only [Par] at hac ⊢; rw [h1, hac]) ?_
      exact ih (fun z hz hzy => hM z (Relation.ReflTransGen.head hac hz) hzy)

/-- INTERNAL: a parent cycle cannot reach a parentless vertex. -/
theorem no_cycle {π : ParentMap n} {v q y : Fin n} (hv : π v = some q) (hqv : Reach π q v)
    (hvy : Reach π v y) (hy : π y = none) : False := by
  have key : ∀ z, Reach π v z → Reach π z v := by
    intro z hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | tail hvz hzz' ih =>
      rename_i z z'
      by_cases hzv : z = v
      · subst hzv
        have : z' = q := by simp only [Par] at hzz'; rw [hv] at hzz'; exact (Option.some.inj hzz').symm
        subst this; exact hqv
      · exact reach_step hzz' ih hzv
  have := reach_terminal hy (key y hvy)
  subst this; simp [hv] at hy

/-- INTERNAL: in a rooted map every non-root vertex has a parent. -/
theorem Rooted.ne_none {π : ParentMap n} {r : Fin n} (h : Rooted π r) {v : Fin n} (hv : v ≠ r) :
    ∃ p, π v = some p := by
  rcases (h.2 v).cases_head with h' | ⟨c, hc, _⟩
  · exact absurd h' hv
  · exact ⟨c, hc⟩

/-- INTERNAL: in a rooted map a vertex is not an ancestor of its own parent. -/
theorem Rooted.not_reach_of_parent {π : ParentMap n} {r : Fin n} (h : Rooted π r) {v q : Fin n}
    (hv : π v = some q) : ¬ Reach π q v :=
  fun hqv => no_cycle hv hqv (h.2 v) h.1

/-- INTERNAL: the undirected graph of a rooted parent map is a tree (connected by following parents; acyclic by the edge count `n - 1`). TEXLINE: main.tex:177-178, 478 -/
theorem rooted_isTree {π : ParentMap n} {r : Fin n} (h : Rooted π r) : π.toGraph.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hadj : ∀ v p, π v = some p → π.toGraph.Adj v p := by
    intro v p hvp
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl hvp⟩
    rintro rfl
    exact h.not_reach_of_parent hvp Relation.ReflTransGen.refl
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨r, fun w => ?_⟩
    have hw := h.2 w
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact SimpleGraph.Reachable.refl _
    | head hac hcy ih => exact ih.trans (hadj _ _ hac).reachable.symm
  · have hsome : ∀ v : {v : Fin n // v ≠ r}, (π v.1).isSome := fun v => by
      obtain ⟨p, hp⟩ := h.ne_none v.2; simp [hp]
    let par : {v : Fin n // v ≠ r} → Fin n := fun v => (π v.1).get (hsome v)
    have hpar : ∀ v, π v.1 = some (par v) := fun v => by simp [par]
    let f : {v : Fin n // v ≠ r} → π.toGraph.edgeSet := fun v => ⟨s(v.1, par v), hadj _ _ (hpar v)⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have hab' := congrArg Subtype.val hab
        simp only [f] at hab'
        rw [Sym2.eq_iff] at hab'
        rcases hab' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          have ha := hpar a
          rw [h2] at ha
          have hb := hpar b
          rw [← h1] at hb
          exact h.not_reach_of_parent ha (Relation.ReflTransGen.single hb)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeSet, ParentMap.toGraph, SimpleGraph.fromRel_adj] at he
          rcases he with ⟨_, hr | hr⟩
          · have har : a ≠ r := by rintro rfl; simp [h.1] at hr
            refine ⟨⟨a, har⟩, Subtype.ext ?_⟩
            have := hpar ⟨a, har⟩
            rw [hr] at this
            simp [f, ← Option.some.inj this]
          · have hbr : b ≠ r := by rintro rfl; simp [h.1] at hr
            refine ⟨⟨b, hbr⟩, Subtype.ext ?_⟩
            have := hpar ⟨b, hbr⟩
            rw [hr] at this
            simp [f, ← Option.some.inj this, Sym2.eq_swap]
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    rw [Fintype.card_subtype_eq]; omega

open Function in
/-- INTERNAL: re-pointing a non-root `v` at a vertex `w` that is not a descendant of `v` keeps the map rooted (cases (a)-(c) of `lem:diff`). TEXLINE: main.tex:355-362 -/
theorem rooted_update_reparent {π : ParentMap n} {r v w : Fin n} (h : Rooted π r) (hvr : v ≠ r)
    (hw : ¬ Reach π w v) : Rooted (update π v (some w)) r := by
  refine ⟨by rw [update_of_ne (Ne.symm hvr)]; exact h.1, fun x => ?_⟩
  have hw' : Reach (update π v (some w)) w r :=
    reach_transfer (h.2 w) (fun z hz _ => update_of_ne (fun (hzv : z = v) => hw (hzv ▸ hz)) _ _)
  by_cases hx : Reach π x v
  · have hxv : Reach (update π v (some w)) x v :=
      reach_transfer hx (fun z _ hzv => update_of_ne hzv _ _)
    exact hxv.trans (Relation.ReflTransGen.head (show Par _ v w by simp [Par]) hw')
  · exact reach_transfer (h.2 x) (fun z hz _ => update_of_ne (fun (hzv : z = v) => hx (hzv ▸ hz)) _ _)

open Function in
/-- INTERNAL: `liftAux` commutes with an edit at a vertex off the walked path. -/
theorem liftAux_update_comm : ∀ (fuel : ℕ) (π0 : ParentMap n) (q v : Fin n) (o : Option (Fin n)),
    (∀ z, Reach π0 q z → z ≠ v) →
    liftAux fuel (update π0 v o) q = (liftAux fuel π0 q).map (fun π1 => update π1 v o) := by
  intro fuel
  induction fuel with
  | zero => intro π0 q v o _; simp [liftAux]
  | succ fuel ih =>
    intro π0 q v o hyp
    have hqv : q ≠ v := hyp q Relation.ReflTransGen.refl
    rcases hq : π0 q with _ | q'
    · simp [liftAux, update_of_ne hqv, hq]
    · have hq'v : q' ≠ v := hyp q' (Relation.ReflTransGen.single hq)
      simp only [liftAux, update_of_ne hqv, hq]
      rw [ih π0 q' v o (fun z hz => hyp z (Relation.ReflTransGen.head hq hz)), Option.map_map,
        Option.map_map]
      congr 1
      funext π1
      simp only [comp_apply]
      exact update_comm (Ne.symm hq'v) _ _ _

open Function in
/-- INTERNAL: generalized Lift invariant. With `c0` detached, lifting from a vertex `v` below `c0` and re-pointing `v` at a vertex `x` of the main tree gives a map in which every vertex reaches `r`; only vertices below `c0` change, and they change to vertices below `c0`. Induction on the fuel, shrinking the detached component. TEXLINE: main.tex:362-365, 486-488 -/
theorem liftAux_claim {r c0 : Fin n} : ∀ (fuel : ℕ) (π0 : ParentMap n) (v x : Fin n),
    π0 c0 = none → π0 r = none → c0 ≠ r →
    (∀ z, Reach π0 z r ∨ Reach π0 z c0) →
    Reach π0 v c0 → Reach π0 x r →
    {z | Reach π0 z c0}.ncard ≤ fuel →
    ∃ π1, liftAux fuel π0 v = some π1 ∧
      (∀ z, Reach (update π1 v (some x)) z r) ∧
      (∀ z, update π1 v (some x) z ≠ π0 z → Reach π0 z c0) ∧
      (∀ z, z ≠ v → update π1 v (some x) z ≠ π0 z →
        ∃ y, update π1 v (some x) z = some y ∧ Reach π0 y c0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro π0 v x _ _ _ _ hv _ hcard
    exfalso
    have : 0 < {z | Reach π0 z c0}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hv⟩
    omega
  | succ fuel ih =>
    intro π0 v x hc0 hr hc0r hall hv hx hcard
    have hxc0 : ¬ Reach π0 x c0 := fun h => hc0r (terminal_unique hc0 hr h hx)
    rcases hpv : π0 v with _ | q
    · have hvc : c0 = v := reach_terminal hpv hv
      subst hvc
      refine ⟨π0, by simp [liftAux, hpv], ?_, ?_, ?_⟩
      · have hx' : Reach (update π0 c0 (some x)) x r :=
          reach_transfer hx (fun z hz _ => update_of_ne
            (fun (hzc : z = c0) => hxc0 (hzc ▸ hz)) _ _)
        intro z
        rcases hall z with hz | hz
        · exact reach_transfer hz (fun w hw _ => update_of_ne (fun hwc => hc0r
            (terminal_unique hc0 hr (hwc ▸ hw) hz)) _ _)
        · exact (reach_transfer hz (fun w _ hwc => update_of_ne hwc _ _)).trans
            (Relation.ReflTransGen.head (show Par _ c0 x by simp [Par]) hx')
      · intro z hz
        by_cases hzc : z = c0
        · subst hzc; exact Relation.ReflTransGen.refl
        · exact absurd (update_of_ne hzc _ _) hz
      · intro z hzc hz
        exact absurd (update_of_ne hzc _ _) hz
    · have hvc0 : v ≠ c0 := by rintro rfl; simp [hc0] at hpv
      have hvr : v ≠ r := by rintro rfl; simp [hr] at hpv
      have hq : Reach π0 q c0 := reach_step hpv hv hvc0
      have hnot : ∀ z, Reach π0 q z → z ≠ v := by
        rintro z hz rfl
        exact no_cycle hpv hz hv hc0
      have hxv : ∀ z, Reach π0 x z → z ≠ v := by
        rintro z hz rfl
        exact hxc0 (hz.trans hv)
      set π0' := update π0 v (some x) with hπ0'
      have hx' : Reach π0' x r := reach_transfer hx (fun z hz _ => update_of_ne (hxv z hz) _ _)
      have hv' : Reach π0' v r := Relation.ReflTransGen.head (show Par _ v x by simp [π0', Par]) hx'
      have hq' : Reach π0' q c0 := reach_transfer hq (fun z hz _ => update_of_ne (hnot z hz) _ _)
      have hc0' : π0' c0 = none := by rw [hπ0', update_of_ne (Ne.symm hvc0)]; exact hc0
      have hr' : π0' r = none := by rw [hπ0', update_of_ne (Ne.symm hvr)]; exact hr
      have hall' : ∀ z, Reach π0' z r ∨ Reach π0' z c0 := by
        intro z
        by_cases hz : Reach π0 z v
        · exact Or.inl ((reach_transfer hz (fun w _ hwv => update_of_ne hwv _ _)).trans hv')
        · rcases hall z with h | h
          · exact Or.inl (reach_transfer h (fun w hw _ => update_of_ne
              (fun (hwv : w = v) => hz (hwv ▸ hw)) _ _))
          · exact Or.inr (reach_transfer h (fun w hw _ => update_of_ne
              (fun (hwv : w = v) => hz (hwv ▸ hw)) _ _))
      have hvD' : ¬ Reach π0' v c0 := fun h => hc0r (terminal_unique hc0' hr' h hv')
      have hsub : ∀ z, Reach π0' z c0 → Reach π0 z c0 := by
        intro z hz
        refine reach_transfer hz (fun w hw _ => ?_)
        have hwv : w ≠ v := by
          rintro rfl
          rcases reach_total hw hz with h | h
          · exact hvD' h
          · exact hvc0 (reach_terminal hc0' h)
        exact (update_of_ne hwv _ _).symm
      have hcard' : {z | Reach π0' z c0}.ncard ≤ fuel := by
        have : {z | Reach π0' z c0} ⊂ {z | Reach π0 z c0} :=
          ⟨fun z hz => hsub z hz, fun hs => hvD' (hs hv)⟩
        have := Set.ncard_lt_ncard this (Set.toFinite _)
        omega
      obtain ⟨π1', hl', hroot', hmod1', hmod2'⟩ :=
        ih π0' q v hc0' hr' hc0r hall' hq' hv' hcard'
      rw [hπ0', liftAux_update_comm fuel π0 q v (some x) hnot, Option.map_eq_some_iff] at hl'
      obtain ⟨π1'', hl'', heq⟩ := hl'
      have hqv : q ≠ v := hnot q Relation.ReflTransGen.refl
      have hG : update (update π1'' q (some v)) v (some x) = update π1' q (some v) := by
        rw [← heq]; exact update_comm hqv _ _ _
      refine ⟨update π1'' q (some v), by simp [liftAux, hpv, hl''], ?_, ?_, ?_⟩
      · rw [hG]; exact hroot'
      · intro z hz
        by_cases hzv : z = v
        · subst hzv; exact hv
        · rw [hG] at hz
          have : π0' z = π0 z := update_of_ne hzv _ _
          rw [← this] at hz
          exact hsub z (hmod1' z hz)
      · intro z hzv hz
        rw [hG] at hz ⊢
        by_cases hzq : z = q
        · subst hzq; exact ⟨v, by simp, hv⟩
        · have : π0' z = π0 z := update_of_ne hzv _ _
          rw [← this] at hz
          obtain ⟨y, hy, hyD⟩ := hmod2' z hzq hz
          exact ⟨y, hy, hsub y hyD⟩



/-- INTERNAL: one GenK digit move `a ↦ (a + d + k) mod k` with `d = ±1`, `k ≥ 2` stays below `k` and changes the digit. TEXLINE: main.tex:543-560 -/
theorem adv_val (k aB : ℕ) (d : ℤ) (hk : 2 ≤ k) (ha : aB < k) (hd : d = 1 ∨ d = -1) :
    (((aB:ℤ) + d + k) % k).toNat < k ∧ (((aB:ℤ) + d + k) % k).toNat ≠ aB := by
  have hk0 : (0:ℤ) < k := by omega
  rcases hd with rfl | rfl
  · by_cases h : aB + 1 < k
    · have : ((aB:ℤ) + 1 + k) % k = aB + 1 := by
        rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this]; omega
    · have : ((aB:ℤ) + 1 + k) % k = 0 := by
        rw [Int.add_emod_right, show (aB:ℤ) + 1 = k by omega, Int.emod_self]
      rw [this]; omega
  · by_cases h : 1 ≤ aB
    · have : ((aB:ℤ) + -1 + k) % k = aB - 1 := by
        rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [this]; omega
    · have : ((aB:ℤ) + -1 + k) % k = k - 1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [this]; omega

/-- INTERNAL: `getD` after `List.set`. -/
theorem getD_set_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) (x m : ℕ) :
    (l.set i x).getD m 0 = if m = i then x else l.getD m 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : m = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

/-- INTERNAL: the digit sum after `List.set`, in `ℤ` (GenK's `s` bookkeeping). -/
theorem sum_set_int {l : List ℕ} {i : ℕ} (hi : i < l.length) (x : ℕ) :
    (((l.set i x).sum : ℕ) : ℤ) = (l.sum : ℤ) + x - l.getD i 0 := by
  have hN : (l.set i x).sum + l[i] = l.sum + x := by
    rw [List.sum_set]
    have h := List.sum_take_add_sum_drop l i
    rw [List.drop_eq_getElem_cons hi, List.sum_cons] at h
    simp only [hi, ite_true]
    omega
  have := congrArg (Nat.cast : ℕ → ℤ) hN
  rw [Nat.cast_add, Nat.cast_add] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  omega

/-- INTERNAL: a word has a positive entry iff its digit sum is nonzero. -/
theorem nz_iff (l : List ℕ) : (∃ i, 0 < l.getD i 0) ↔ ((l.sum : ℕ) : ℤ) ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ hs
    have hs' : l.sum = 0 := by exact_mod_cast hs
    rw [List.sum_eq_zero_iff] at hs'
    rw [List.getD_eq_getElem?_getD] at hi
    rcases h : l[i]? with _ | x
    · simp [h] at hi
    · simp only [h, Option.getD_some] at hi
      have := hs' x (List.mem_iff_getElem?.2 ⟨i, h⟩)
      omega
  · intro hs
    by_contra hne
    push_neg at hne
    apply hs
    have : l.sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have := hne i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
      simp at this
      omega
    simp [this]

/-- INTERNAL: invariant rule for `List.foldl`. -/
theorem foldl_inv {α β : Type*} (P : β → Prop) (f : β → α → β) (l : List α) (b : β)
    (h : ∀ b, ∀ a ∈ l, P b → P (f b a)) (hb : P b) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (f b a) (fun b' a' ha' hb' => h b' a' (List.mem_cons_of_mem _ ha') hb')
      (h b a (List.mem_cons_self) hb)

/-- INTERNAL: a nonzero `k`-ary word of length `j` (what NextK may emit). TEXLINE: main.tex:300, 338-344 -/
def Valid (k j : ℕ) (w : List ℕ) : Prop :=
  w.length = j ∧ (∀ x ∈ w, x < k) ∧ ∃ i, 0 < w.getD i 0

/-- INTERNAL: shape of one GenK transition `w ↦ (t', δ)`, as much as tree-ness needs: either `δ = [a]` and the words agree off `a`, or `δ = [a, b]` with `a ≠ b`, `w` zero off `a` and `t'` zero off `b`. The equal-symbol part of `lem:genk_gc` is not needed here. TEXLINE: main.tex:532-534, 595-605 -/
def GStep (j : ℕ) (w t' δ : List ℕ) : Prop :=
  (∃ a < j, δ = [a] ∧ ∀ i, i ≠ a → t'.getD i 0 = w.getD i 0) ∨
  (∃ a b, a < j ∧ b < j ∧ a ≠ b ∧ δ = [a, b] ∧ (∀ i, i ≠ a → w.getD i 0 = 0) ∧
    (∀ i, i ≠ b → t'.getD i 0 = 0))

/-- INTERNAL: the GenK state invariant common to all phases (shape of `alpha`, `s = Σ alpha`, directions are `±1`, and the emitted list is a `GStep` chain of valid words starting at the start word). -/
def Cm (k j : ℕ) (α0 : List ℕ) (st : GenKState) : Prop :=
  st.alpha.length = j ∧ (∀ x ∈ st.alpha, x < k) ∧ st.s = ((st.alpha.sum : ℕ) : ℤ) ∧
  (∀ i, st.d.getD i 1 = 1 ∨ st.d.getD i 1 = -1) ∧
  st.out.IsChain (fun p q => GStep j p.1 q.1 q.2) ∧ (∀ p ∈ st.out, Valid k j p.1) ∧
  (∀ p ∈ st.out.head?, p.1 = α0)

/-- INTERNAL: GenK phase right after a digit move (or at the start): the pending change list `idx` relative to the last emitted word. -/
def Moved (j : ℕ) (α0 : List ℕ) (st : GenKState) : Prop :=
  (st.out = [] ∧ st.idx = [] ∧ st.alpha = α0) ∨
  (∃ L ∈ st.out.getLast?, ∃ a < j, st.idx = [a] ∧
    ∀ i, i ≠ a → st.alpha.getD i 0 = L.1.getD i 0) ∨
  (∃ L ∈ st.out.getLast?, ∃ a b, a < j ∧ b < j ∧ st.idx = [a, b] ∧
    (∀ i, i ≠ a → L.1.getD i 0 = 0) ∧ (∀ i, i ≠ b → st.alpha.getD i 0 = 0) ∧
    0 < st.alpha.getD b 0)

/-- INTERNAL: GenK phase right after an emission check. -/
def Ready (j : ℕ) (st : GenKState) : Prop :=
  (∃ L ∈ st.out.getLast?, st.idx = [] ∧ st.alpha = L.1) ∨
  (∃ L ∈ st.out.getLast?, ∃ a < j, st.idx = [a] ∧
    (∀ i, i ≠ a → st.alpha.getD i 0 = L.1.getD i 0) ∧ ∀ i, st.alpha.getD i 0 = 0)

/-- INTERNAL: emitting preserves `Cm` and yields `Ready`. -/
theorem emit_ok {k j : ℕ} {α0 : List ℕ} {st : GenKState} (hC : Cm k j α0 st)
    (hV : Valid k j st.alpha)
    (hstep : ∀ L ∈ st.out.getLast?, GStep j L.1 st.alpha
      (if 1 < st.idx.length ∧ st.idx[0]? = st.idx[1]? then st.idx.dropLast else st.idx))
    (hhead : st.out = [] → st.alpha = α0) :
    Cm k j α0 (genKEmit st) ∧ Ready j (genKEmit st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC
  simp only [genKEmit]
  refine ⟨⟨h1, h2, h3, h4, ?_, ?_, ?_⟩, Or.inl ⟨(st.alpha, if 1 < st.idx.length ∧ st.idx[0]? = st.idx[1]? then st.idx.dropLast else st.idx), by simp, rfl, rfl⟩⟩
  · refine List.IsChain.append h5 (List.isChain_singleton _) (fun x hx y hy => ?_)
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hstep x hx
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h6 p hp
    · simp only [List.mem_singleton] at hp
      subst hp; exact hV
  · intro p hp
    rcases hout : st.out with _ | ⟨q, qs⟩
    · rw [hout] at hp
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp; exact hhead hout
    · rw [hout] at hp h7
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp h7
      subst hp; exact h7 _ rfl

/-- INTERNAL: Algorithm 2 lines 4-6 (emit iff `s ≠ 0`) take `Moved` to `Ready`. -/
theorem check_ok {k j : ℕ} {α0 : List ℕ} {st : GenKState} (hα : Valid k j α0)
    (hC : Cm k j α0 st) (hM : Moved j α0 st) :
    Cm k j α0 (if st.s ≠ 0 then genKEmit st else st) ∧
      Ready j (if st.s ≠ 0 then genKEmit st else st) := by
  have hs : st.s ≠ 0 ↔ ∃ i, 0 < st.alpha.getD i 0 := by rw [hC.2.2.1, nz_iff]
  have hval : (∃ i, 0 < st.alpha.getD i 0) → Valid k j st.alpha :=
    fun h => ⟨hC.1, hC.2.1, h⟩
  rcases hM with ⟨hout, hidx, hal⟩ | ⟨L, hL, a, ha, hidx, hag⟩ |
      ⟨L, hL, a, b, ha, hb, hidx, hLz, haz, hpos⟩
  · have hnz : ∃ i, 0 < st.alpha.getD i 0 := hal ▸ hα.2.2
    rw [if_pos (hs.2 hnz)]
    refine emit_ok hC (hval hnz) ?_ (fun _ => hal)
    rw [hout]; intro L hL; simp at hL
  · have hne : st.out ≠ [] := by rintro h; rw [h] at hL; simp at hL
    by_cases hnz : ∃ i, 0 < st.alpha.getD i 0
    · rw [if_pos (hs.2 hnz)]
      refine emit_ok hC (hval hnz) ?_ (fun h => absurd h hne)
      intro L' hL'
      have : L' = L := by rw [hL] at hL'; exact (Option.some.inj hL').symm
      subst this
      rw [hidx]
      exact Or.inl ⟨a, ha, by simp, hag⟩
    · rw [if_neg (fun h => hnz (hs.1 h))]
      refine ⟨hC, Or.inr ⟨L, hL, a, ha, hidx, hag, fun i => ?_⟩⟩
      by_contra h
      exact hnz ⟨i, Nat.pos_of_ne_zero h⟩
  · have hne : st.out ≠ [] := by rintro h; rw [h] at hL; simp at hL
    have hnz : ∃ i, 0 < st.alpha.getD i 0 := ⟨b, hpos⟩
    rw [if_pos (hs.2 hnz)]
    refine emit_ok hC (hval hnz) ?_ (fun h => absurd h hne)
    intro L' hL'
    have : L' = L := by rw [hL] at hL'; exact (Option.some.inj hL').symm
    subst this
    rw [hidx]
    by_cases hab : a = b
    · subst hab
      refine Or.inl ⟨a, ha, by simp, fun i hi => ?_⟩
      rw [haz i hi, hLz i hi]
    · refine Or.inr ⟨a, b, ha, hb, hab, ?_, hLz, haz⟩
      simp [hab]

/-- INTERNAL: Algorithm 2 lines 10-12 (one digit move) take `Ready` to `Moved`. -/
theorem advance_ok {k j i : ℕ} {α0 : List ℕ} {st : GenKState} (hk : 2 ≤ k) (hi : i < j)
    (hC : Cm k j α0 st) (hR : Ready j st) :
    Cm k j α0 (genKAdvance k i st) ∧ Moved j α0 (genKAdvance k i st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC
  have hil : i < st.alpha.length := h1 ▸ hi
  have haB : st.alpha.getD i 0 < k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    exact h2 _ (List.getElem_mem hil)
  obtain ⟨hlt, hne⟩ := adv_val k (st.alpha.getD i 0) (st.d.getD i 1) hk haB (h4 i)
  set aA := (((st.alpha.getD i 0 : ℕ) : ℤ) + st.d.getD i 1 + (k : ℤ)) % (k : ℤ) |>.toNat with haA
  have hset : ∀ m, (st.alpha.set i aA).getD m 0 = if m = i then aA else st.alpha.getD m 0 :=
    fun m => getD_set_eq hil aA m
  simp only [genKAdvance]
  refine ⟨⟨by simp [h1], ?_, ?_, h4, h5, h6, h7⟩, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h2 x hx
    · rw [hx]; exact hlt
  · rw [sum_set_int hil, h3]
  · rcases hR with ⟨L, hL, hidx, hal⟩ | ⟨L, hL, a, ha, hidx, hag, hz⟩
    · refine Or.inr (Or.inl ⟨L, hL, i, hi, by simp [hidx], fun m hm => ?_⟩)
      rw [hset m, if_neg hm, hal]
    · refine Or.inr (Or.inr ⟨L, hL, a, i, ha, hi, by simp [hidx], fun m hm => ?_,
        fun m hm => ?_, ?_⟩)
      · rw [← hag m hm, hz m]
      · rw [hset m, if_neg hm, hz m]
      · rw [hset i, if_pos rfl]
        have := hz i
        omega

/-- INTERNAL: the direction update after a child sweep preserves `Cm`. -/
theorem dset_ok {k j : ℕ} {α0 : List ℕ} {st : GenKState} (p : ℕ) (v : ℤ)
    (hv : v = 1 ∨ v = -1) (hC : Cm k j α0 st) :
    Cm k j α0 { st with d := st.d.set p v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC
  refine ⟨h1, h2, h3, fun m => ?_, h5, h6, h7⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h h'
  · simpa using hv
  · simp
  · simpa [List.getD_eq_getElem?_getD] using h4 m

/-- INTERNAL: the loop `for r < k` with a different invariant on the last iteration. -/
theorem foldl_range_split {β : Type*} (P Q : β → Prop) (f : β → ℕ → β) {k : ℕ} (hk : 1 ≤ k)
    (hstep : ∀ b r, r < k - 1 → P b → P (f b r)) (hlast : ∀ b, P b → Q (f b (k - 1)))
    {b : β} (hb : P b) : Q ((List.range k).foldl f b) := by
  have hrange : List.range k = List.range (k - 1) ++ [k - 1] := by
    rw [← List.range_succ]; congr 1; omega
  rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact hlast _ (foldl_inv P f _ b (fun b r hr hb => hstep b r (List.mem_range.1 hr) hb) hb)

/-- INTERNAL: `genKVisit` takes `Moved` to `Ready`; checks and digit moves alternate. -/
theorem visit_ok {k j : ℕ} {α0 : List ℕ} (hk : 2 ≤ k) (hα : Valid k j α0) :
    ∀ rem i st, i + rem < j → Cm k j α0 st → Moved j α0 st →
      Cm k j α0 (genKVisit k i rem st) ∧ Ready j (genKVisit k i rem st) := by
  intro rem
  induction rem with
  | zero =>
    intro i st hi hC hM
    simp only [genKVisit]
    refine foldl_range_split (fun st => Cm k j α0 st ∧ Moved j α0 st)
      (fun st => Cm k j α0 st ∧ Ready j st) _ (by omega) ?_ ?_ ⟨hC, hM⟩
    · intro st r hr hst
      have hc := check_ok hα hst.1 hst.2
      rw [if_pos hr]
      exact advance_ok hk (by omega) hc.1 hc.2
    · intro st hst
      rw [if_neg (lt_irrefl _)]
      exact check_ok hα hst.1 hst.2
  | succ rem ih =>
    intro i st hi hC hM
    simp only [genKVisit]
    have hdv : ∀ st : GenKState, Cm k j α0 st →
        ((if st.alpha.getD (i + 1) 0 = k - 1 then 1 else -(st.d.getD (i + 1) 1)) = (1:ℤ) ∨
          (if st.alpha.getD (i + 1) 0 = k - 1 then 1 else -(st.d.getD (i + 1) 1)) = (-1:ℤ)) := by
      intro st hst
      split_ifs
      · exact Or.inl rfl
      · rcases hst.2.2.2.1 (i + 1) with h | h <;> rw [h] <;> norm_num
    refine foldl_range_split (fun st => Cm k j α0 st ∧ Moved j α0 st)
      (fun st => Cm k j α0 st ∧ Ready j st) _ (by omega) ?_ ?_ ⟨hC, hM⟩
    · intro st r hr hst
      have hc := ih (i + 1) st (by omega) hst.1 hst.2
      rw [if_pos hr]
      exact advance_ok hk (by omega) (dset_ok _ _ (hdv _ hc.1) hc.1) hc.2
    · intro st hst
      have hc := ih (i + 1) st (by omega) hst.1 hst.2
      rw [if_neg (lt_irrefl _)]
      exact ⟨dset_ok _ _ (hdv _ hc.1) hc.1, hc.2⟩

/-- INTERNAL: for a valid start word, the GenK listing starts at that word, every consecutive pair is a `GStep`, and every emitted word is valid. TEXLINE: main.tex:532-534, 595-605 -/
theorem genK_ok {k j : ℕ} {α : List ℕ} (hα : Valid k j α) :
    (∃ δ0 steps, genKListing k j α = (α, δ0) :: steps) ∧
    (genKListing k j α).IsChain (fun p q => GStep j p.1 q.1 q.2) ∧
    ∀ p ∈ genKListing k j α, Valid k j p.1 := by
  obtain ⟨hlen, hlt, i0, hi0⟩ := hα
  have hk : 2 ≤ k := by
    rw [List.getD_eq_getElem?_getD] at hi0
    rcases h : α[i0]? with _ | x
    · simp [h] at hi0
    · simp only [h, Option.getD_some] at hi0
      have := hlt x (List.mem_iff_getElem?.2 ⟨i0, h⟩)
      omega
  rcases j with _ | j'
  · exfalso
    rw [List.length_eq_zero_iff] at hlen
    subst hlen; simp at hi0
  have hC0 : Cm k (j' + 1) α (GenKState.mk α (α.map (fun a => if a = 1 then -1 else 1)) (α.sum : ℤ) [] []) := by
    refine ⟨hlen, hlt, rfl, fun m => ?_, List.isChain_nil, by simp, by simp⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases α[m]? with _ | a
    · simp
    · by_cases ha : a = 1 <;> simp [ha]
  have hfin := visit_ok hk ⟨hlen, hlt, i0, hi0⟩ j' 0 _ (by omega) hC0 (Or.inl ⟨rfl, rfl, rfl⟩)
  simp only [genKListing]
  obtain ⟨_, _, _, _, h5, h6, h7⟩ := hfin.1
  refine ⟨?_, h5, h6⟩
  have hne : (genKVisit k 0 j' (GenKState.mk α (α.map (fun a => if a = 1 then -1 else 1)) (α.sum : ℤ) [] [])).out ≠ [] := by
    intro h
    rcases hfin.2 with ⟨L, hL, _⟩ | ⟨L, hL, _⟩ <;> rw [h] at hL <;> exact absurd hL (by simp)
  rcases hout : (genKVisit k 0 j' (GenKState.mk α (α.map (fun a => if a = 1 then -1 else 1)) (α.sum : ℤ) [] [])).out with _ | ⟨p, ps⟩
  · exact absurd hout hne
  · rw [hout] at h7
    have := h7 p rfl
    exact ⟨p.2, ps, by rw [← this]⟩



/-- INTERNAL: membership in an order-preserving positional filter (`splitP`/`splitC`). -/
theorem mem_zipFilter {α : Type*} {V : List α} {t : List ℕ} (q : ℕ → Prop) [DecidablePred q]
    (hlen : t.length = V.length) (x : α) :
    x ∈ (V.zip t).filterMap (fun vt => if q vt.2 then some vt.1 else none) ↔
      ∃ i, ∃ hi : i < V.length, V[i] = x ∧ q (t.getD i 0) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
    rw [List.getElem_zip] at hget
    simp only [Prod.mk.injEq] at hget
    have hiV : i < V.length := by simp at hi; omega
    have hit : i < t.length := by simp at hi; omega
    obtain ⟨h1, h2⟩ := hget
    simp only at heq
    split_ifs at heq with hq
    · refine ⟨i, hiV, ?_, ?_⟩
      · rw [h1]; exact Option.some.inj heq
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit, Option.getD_some, h2]
        exact hq
  · rintro ⟨i, hi, hV, hq⟩
    have hit : i < t.length := hlen ▸ hi
    refine ⟨(V[i], t[i]), ?_, ?_⟩
    · rw [← List.getElem_zip (h := by simp; omega)]
      exact List.getElem_mem _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit, Option.getD_some] at hq
      simp [hq, hV]

/-- INTERNAL: a positional filter is a sublist. -/
theorem zipFilter_sublist {α : Type*} (q : ℕ → Prop) [DecidablePred q] :
    ∀ (V : List α) (t : List ℕ),
      ((V.zip t).filterMap (fun vt => if q vt.2 then some vt.1 else none)).Sublist V := by
  intro V
  induction V with
  | nil => intro t; simp
  | cons v V ih =>
    intro t
    rcases t with _ | ⟨a, t⟩
    · simp
    · simp only [List.zip_cons_cons, List.filterMap_cons]
      split_ifs
      · exact (ih t).cons_cons v
      · exact (ih t).cons v


/-- INTERNAL: membership in `splitC` (Algorithm 1 line 3). -/
theorem mem_splitC {V : List (Fin n)} {t : List ℕ} (hlen : t.length = V.length) (x : Fin n) :
    x ∈ splitC V t ↔ ∃ i, ∃ hi : i < V.length, V[i] = x ∧ t.getD i 0 = 0 :=
  mem_zipFilter (fun a => a = 0) hlen x

/-- INTERNAL: membership in `splitP` (Algorithm 1 line 2). -/
theorem mem_splitP {V : List (Fin n)} {t : List ℕ} (hlen : t.length = V.length) (x : Fin n) :
    x ∈ splitP V t ↔ ∃ i, ∃ hi : i < V.length, V[i] = x ∧ 0 < t.getD i 0 :=
  mem_zipFilter (fun a => 0 < a) hlen x

/-- INTERNAL: `splitC V t` is a sublist of `V`. -/
theorem splitC_sublist (V : List (Fin n)) (t : List ℕ) : (splitC V t).Sublist V :=
  zipFilter_sublist (fun a => a = 0) V t

/-- INTERNAL: `splitP V t` is a sublist of `V`. -/
theorem splitP_sublist (V : List (Fin n)) (t : List ℕ) : (splitP V t).Sublist V :=
  zipFilter_sublist (fun a => 0 < a) V t

/-- INTERNAL: for duplicate-free `V`, `V[i] ∈ splitC V t ↔ t_i = 0`. -/
theorem getElem_mem_splitC {V : List (Fin n)} {t : List ℕ} (hnd : V.Nodup)
    (hlen : t.length = V.length) (i : ℕ) (hi : i < V.length) :
    V[i] ∈ splitC V t ↔ t.getD i 0 = 0 := by
  rw [mem_splitC hlen]
  constructor
  · rintro ⟨i', hi', heq, h0⟩
    have : i' = i := (hnd.getElem_inj_iff).1 heq
    subst this; exact h0
  · intro h; exact ⟨i, hi, rfl, h⟩

/-- INTERNAL: for duplicate-free `V`, `V[i] ∈ splitP V t ↔ t_i > 0`. -/
theorem getElem_mem_splitP {V : List (Fin n)} {t : List ℕ} (hnd : V.Nodup)
    (hlen : t.length = V.length) (i : ℕ) (hi : i < V.length) :
    V[i] ∈ splitP V t ↔ 0 < t.getD i 0 := by
  rw [mem_splitP hlen]
  constructor
  · rintro ⟨i', hi', heq, h0⟩
    have : i' = i := (hnd.getElem_inj_iff).1 heq
    subst this; exact h0
  · intro h; exact ⟨i, hi, rfl, h⟩

/-- INTERNAL: `V` is the union of `P` and `C`. -/
theorem mem_V_iff {V : List (Fin n)} {t : List ℕ} (hlen : t.length = V.length) (x : Fin n) :
    x ∈ V ↔ x ∈ splitP V t ∨ x ∈ splitC V t := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    by_cases h : t.getD i 0 = 0
    · exact Or.inr ((mem_splitC hlen _).2 ⟨i, hi, rfl, h⟩)
    · exact Or.inl ((mem_splitP hlen _).2 ⟨i, hi, rfl, Nat.pos_of_ne_zero h⟩)
  · rintro (h | h)
    · exact (splitP_sublist V t).subset h
    · exact (splitC_sublist V t).subset h

/-- INTERNAL: for duplicate-free `V`, `P` and `C` are disjoint. -/
theorem splitP_not_splitC {V : List (Fin n)} {t : List ℕ} (hnd : V.Nodup)
    (hlen : t.length = V.length) {x : Fin n} (hx : x ∈ splitP V t) : x ∉ splitC V t := by
  obtain ⟨i, hi, rfl, hpos⟩ := (mem_splitP hlen _).1 hx
  rw [getElem_mem_splitC hnd hlen i hi]
  omega

open Function in
/-- INTERNAL: the case-(d) update of Algorithm 1 (save `p0 = π c0`, detach `c0`, `Lift(c1)`, set `π c1 := p0`) keeps the map rooted when `c1` lies below `c0`; only vertices below `c0` change, they change to vertices below `c0` (except `c1`, which gets `p0`), and `c0` itself gets a parent below `c0`. TEXLINE: main.tex:362-365, 461-462, 486-488 -/
theorem lift_reroot {π : ParentMap n} {r c0 c1 p0 : Fin n} (h : Rooted π r)
    (hc0 : π c0 = some p0) (h1 : Reach π c1 c0) :
    Rooted (update (lift (update π c0 none) c1) c1 (some p0)) r ∧
    (∀ z, update (lift (update π c0 none) c1) c1 (some p0) z ≠ π z → Reach π z c0) ∧
    (∀ z, z ≠ c1 → update (lift (update π c0 none) c1) c1 (some p0) z ≠ π z →
      ∃ y, update (lift (update π c0 none) c1) c1 (some p0) z = some y ∧ Reach π y c0) ∧
    (c0 ≠ c1 → ∃ y, update (lift (update π c0 none) c1) c1 (some p0) c0 = some y ∧
      Reach π y c0) := by
  have hc0r : c0 ≠ r := by rintro rfl; simp [h.1] at hc0
  set π0 := update π c0 none with hπ0
  have h0c0 : π0 c0 = none := by simp [π0]
  have h0r : π0 r = none := by rw [hπ0, update_of_ne (Ne.symm hc0r)]; exact h.1
  have hmono : ∀ a b, Reach π0 a b → Reach π a b := fun a b hab =>
    Relation.ReflTransGen.mono (fun x y hxy => by
      simp only [Par, π0] at hxy ⊢
      by_cases hx : x = c0
      · subst hx; simp at hxy
      · rwa [update_of_ne hx] at hxy) a b hab
  have hall : ∀ z, Reach π0 z r ∨ Reach π0 z c0 := by
    intro z
    by_cases hz : Reach π z c0
    · exact Or.inr (reach_transfer hz (fun w _ hw => update_of_ne hw _ _))
    · exact Or.inl (reach_transfer (h.2 z) (fun w hw _ => update_of_ne
        (fun (hwc : w = c0) => hz (hwc ▸ hw)) _ _))
  have h1' : Reach π0 c1 c0 := reach_transfer h1 (fun w _ hw => update_of_ne hw _ _)
  have hp0 : Reach π0 p0 r := reach_transfer (h.2 p0) (fun w hw _ => update_of_ne
    (fun (hwc : w = c0) => h.not_reach_of_parent hc0 (hwc ▸ hw)) _ _)
  have hcard : {z | Reach π0 z c0}.ncard ≤ n := (Set.ncard_le_card _).trans (by simp)
  obtain ⟨π1, hl, hroot, hmod1, hmod2⟩ :=
    liftAux_claim n π0 c1 p0 h0c0 h0r hc0r hall h1' hp0 hcard
  have hlift : lift π0 c1 = π1 := by simp [lift, hl]
  rw [hlift]
  have hrc1 : r ≠ c1 := by
    rintro rfl; exact hc0r (reach_terminal h.1 h1)
  have hF : Rooted (update π1 c1 (some p0)) r := by
    refine ⟨?_, hroot⟩
    by_contra hne
    have : update π1 c1 (some p0) r ≠ π0 r := by rw [h0r]; exact hne
    exact hc0r (reach_terminal h0r (hmod1 r this))
  have hc0F : ∀ (hne : c0 ≠ c1), ∃ y, update π1 c1 (some p0) c0 = some y ∧ Reach π y c0 := by
    intro hne
    obtain ⟨y, hy⟩ := hF.ne_none hc0r
    have : update π1 c1 (some p0) c0 ≠ π0 c0 := by rw [h0c0, hy]; simp
    obtain ⟨y', hy', hyD⟩ := hmod2 c0 hne this
    exact ⟨y', hy', hmono _ _ hyD⟩
  refine ⟨hF, ?_, ?_, hc0F⟩
  · intro z hz
    by_cases hzc : z = c0
    · subst hzc; exact Relation.ReflTransGen.refl
    · have : π0 z = π z := update_of_ne hzc _ _
      rw [← this] at hz
      exact hmono _ _ (hmod1 z hz)
  · intro z hzc1 hz
    by_cases hzc : z = c0
    · subst hzc; exact hc0F (fun h => hzc1 h)
    · have : π0 z = π z := update_of_ne hzc _ _
      rw [← this] at hz
      obtain ⟨y, hy, hyD⟩ := hmod2 z hzc1 hz
      exact ⟨y, hy, hmono _ _ hyD⟩

/-- INTERNAL: precondition of a call `GenS(V, t)` from global `π`: `π` is rooted at `r`; `V` is duplicate-free with `|t| = |V|`; every vertex of `C` has its parent in `V = P ∪ C`; and the vertices outside `C` (levels `0..ℓ-1`) are closed under taking parents. TEXLINE: main.tex:283-300, 444-470 -/
def CallInv (r : Fin n) (V : List (Fin n)) (t : List ℕ) (π : ParentMap n) : Prop :=
  Rooted π r ∧ V.Nodup ∧ t.length = V.length ∧
  (∀ c ∈ splitC V t, ∃ p ∈ V, π c = some p) ∧
  (∀ v p, v ∉ splitC V t → π v = some p → p ∉ splitC V t)

/-- INTERNAL: postcondition of a call: every printed map is rooted, the final map is rooted, it agrees with the initial map outside `C`, and it keeps every vertex of `C` pointing into `V` (the frame condition). -/
def Post (r : Fin n) (V : List (Fin n)) (t : List ℕ) (π : ParentMap n)
    (res : List (ParentMap n) × ParentMap n) : Prop :=
  (∀ σ ∈ res.1, Rooted σ r) ∧ Rooted res.2 r ∧ (∀ v, v ∉ splitC V t → res.2 v = π v) ∧
  (∀ c ∈ splitC V t, ∃ p ∈ V, res.2 c = some p)

/-- INTERNAL: invariant of the global map inside the `while` loop of a call. -/
def LoopInv (r : Fin n) (V C : List (Fin n)) (π σ : ParentMap n) : Prop :=
  Rooted σ r ∧ (∀ v, v ∉ C → σ v = π v) ∧ (∀ c ∈ C, ∃ p ∈ V, σ c = some p)

/-- INTERNAL: the loop's word `w` encodes the map at level `ℓ` as far as positivity: `w_i > 0` iff `C[i]`'s parent is in `P`. TEXLINE: main.tex:289-292 -/
def Cons (P C : List (Fin n)) (w : List ℕ) (σ : ParentMap n) : Prop :=
  ∀ i (hi : i < C.length), (0 < w.getD i 0 ↔ ∃ p ∈ P, σ C[i] = some p)

/-- INTERNAL: ancestors of a vertex outside `C` are outside `C`. -/
theorem reach_outside {σ π : ParentMap n} {C : List (Fin n)}
    (hcl : ∀ v p, v ∉ C → π v = some p → p ∉ C) (hag : ∀ v, v ∉ C → σ v = π v)
    {x y : Fin n} (h : Reach σ x y) : x ∉ C → y ∉ C := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact id
  | head hac hcy ih =>
    rename_i a c
    intro ha
    have : π a = some c := by rw [← hag a ha]; exact hac
    exact ih (hcl a c ha this)

/-- INTERNAL: a parent chain from inside `C` to outside `C` leaves `C` through some edge. -/
theorem exit_lemma {π : ParentMap n} {C : List (Fin n)} {x y : Fin n} (h : Reach π x y)
    (hy : y ∉ C) : x ∈ C → ∃ c' ∈ C, ∃ p, p ∉ C ∧ π c' = some p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro hx; exact absurd hx hy
  | head hac hcy ih =>
    rename_i a c
    intro ha
    by_cases hc : c ∈ C
    · exact ih hc
    · exact ⟨a, ha, c, hc, hac⟩

/-- INTERNAL: if every vertex of `C` other than `c0` points into `C`, every vertex of `C` lies below `c0`. -/
theorem reach_to_c0 {σ : ParentMap n} {C : List (Fin n)} {c0 x y : Fin n} (h : Reach σ x y)
    (hy : y ∉ C) (hstay : ∀ c ∈ C, c ≠ c0 → ∃ p ∈ C, σ c = some p) : x ∈ C → Reach σ x c0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro hx; exact absurd hx hy
  | head hac hcy ih =>
    rename_i a c
    intro ha
    by_cases hac0 : a = c0
    · subst hac0; exact Relation.ReflTransGen.refl
    · obtain ⟨p, hpC, hp⟩ := hstay a ha hac0
      have : p = c := by simp only [Par] at hac; rw [hp] at hac; exact Option.some.inj hac
      subst this
      exact Relation.ReflTransGen.head hac (ih hpC)

/-- INTERNAL: a positive `getD` entry is in range. -/
theorem getD_pos_lt {l : List ℕ} {i : ℕ} (h : 0 < l.getD i 0) : i < l.length := by
  by_contra hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

/-- INTERNAL: an in-range `getD` entry is a member. -/
theorem getD_mem {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- INTERNAL: the recursive calls at lines 11 and 20 satisfy `CallInv`. -/
theorem child_callInv {r : Fin n} {V : List (Fin n)} {t w : List ℕ} {π σ : ParentMap n}
    (hCI : CallInv r V t π) (hL : LoopInv r V (splitC V t) π σ)
    (hCons : Cons (splitP V t) (splitC V t) w σ) (hw : w.length = (splitC V t).length) :
    CallInv r (splitC V t) w σ := by
  obtain ⟨_, hnd, hlen, _, hcl⟩ := hCI
  have hndC : (splitC V t).Nodup := hnd.sublist (splitC_sublist V t)
  refine ⟨hL.1, hndC, hw, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl, h0⟩ := (mem_splitC hw c).1 hc
    obtain ⟨p, hpV, hp⟩ := hL.2.2 _ (List.getElem_mem hi)
    refine ⟨p, ?_, hp⟩
    rcases (mem_V_iff hlen p).1 hpV with hP | hC
    · exfalso; have := (hCons i hi).2 ⟨p, hP, hp⟩; omega
    · exact hC
  · intro v p hv hp hpc
    have hpC : p ∈ splitC V t := (splitC_sublist _ _).subset hpc
    by_cases hvC : v ∈ splitC V t
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvC
      have hpos : 0 < w.getD i 0 := by
        rw [getElem_mem_splitC hndC hw i hi] at hv; omega
      obtain ⟨p', hp'P, hp'⟩ := (hCons i hi).1 hpos
      rw [hp] at hp'
      cases hp'
      exact splitP_not_splitC hnd hlen hp'P hpC
    · rw [hL.2.1 v hvC] at hp
      exact hcl v p hvC hp hpC

/-- INTERNAL: a recursive call returns with the loop invariant and the level encoding intact (the frame condition). -/
theorem after_child {r : Fin n} {V : List (Fin n)} {t w : List ℕ} {π σ : ParentMap n}
    {res : List (ParentMap n) × ParentMap n}
    (hCI : CallInv r V t π) (hL : LoopInv r V (splitC V t) π σ)
    (hCons : Cons (splitP V t) (splitC V t) w σ) (hw : w.length = (splitC V t).length)
    (hpost : Post r (splitC V t) w σ res) :
    LoopInv r V (splitC V t) π res.2 ∧ Cons (splitP V t) (splitC V t) w res.2 := by
  obtain ⟨_, hnd, hlen, _, _⟩ := hCI
  have hndC : (splitC V t).Nodup := hnd.sublist (splitC_sublist V t)
  obtain ⟨_, hR', hag', hpar'⟩ := hpost
  refine ⟨⟨hR', fun v hv => (hag' v (fun h => hv ((splitC_sublist _ _).subset h))).trans
    (hL.2.1 v hv), fun c hc => ?_⟩, fun i hi => ?_⟩
  · by_cases hc' : c ∈ splitC (splitC V t) w
    · obtain ⟨p, hpC, hp⟩ := hpar' c hc'
      exact ⟨p, (splitC_sublist V t).subset hpC, hp⟩
    · rw [hag' c hc']; exact hL.2.2 c hc
  · by_cases h0 : w.getD i 0 = 0
    · have hmem : (splitC V t)[i] ∈ splitC (splitC V t) w :=
        (getElem_mem_splitC hndC hw i hi).2 h0
      obtain ⟨p, hpC, hp⟩ := hpar' _ hmem
      rw [hp, h0]
      simp only [lt_irrefl, false_iff]
      rintro ⟨p', hp'P, hp'⟩
      cases hp'
      exact splitP_not_splitC hnd hlen hp'P hpC
    · have hnm : (splitC V t)[i] ∉ splitC (splitC V t) w :=
        fun h => h0 ((getElem_mem_splitC hndC hw i hi).1 h)
      rw [hag' _ hnm]
      exact hCons i hi

/-- INTERNAL: lines 7-10 compute a word consistent with `π`, of length `|C|` and symbols `≤ |P|`. TEXLINE: main.tex:289-292 -/
theorem levelWord_cons (P C : List (Fin n)) (π : ParentMap n) :
    Cons P C (levelWord P C π) π ∧ (levelWord P C π).length = C.length ∧
      ∀ x ∈ levelWord P C π, x < P.length + 1 := by
  refine ⟨fun i hi => ?_, by simp [levelWord], fun x hx => ?_⟩
  · rw [List.getD_eq_getElem?_getD, levelWord, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.getD_some]
    rcases hc : π C[i] with _ | p
    · simp
    · by_cases hp : p ∈ P
      · simp [hp]
      · simp [hp]
  · simp only [levelWord, List.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    rcases π c with _ | p
    · simp
    · by_cases hp : p ∈ P
      · simp only [hp, if_true]
        have := List.idxOf_lt_length_of_mem hp
        omega
      · simp [hp]

/-- INTERNAL: when `C ≠ ∅` the level word is nonzero (some vertex of `C` hangs from `P`). TEXLINE: main.tex:338-340 -/
theorem levelWord_nz {r : Fin n} {V : List (Fin n)} {t : List ℕ} {π : ParentMap n}
    (hCI : CallInv r V t π) (hne : splitC V t ≠ []) :
    ∃ i, 0 < (levelWord (splitP V t) (splitC V t) π).getD i 0 := by
  obtain ⟨hR, _, hlen, hpar, _⟩ := hCI
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  have hrC : r ∉ splitC V t := by
    intro h
    obtain ⟨p, _, hp⟩ := hpar r h
    rw [hR.1] at hp; cases hp
  obtain ⟨c', hc', p, hpC, hp⟩ := exit_lemma (hR.2 c) hrC hc
  obtain ⟨p', hp'V, hp'⟩ := hpar c' hc'
  rw [hp] at hp'
  cases hp'
  have hpP : p ∈ splitP V t := by
    rcases (mem_V_iff hlen p).1 hp'V with h | h
    · exact h
    · exact absurd h hpC
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc'
  exact ⟨i, ((levelWord_cons _ _ π).1 i hi).2 ⟨p, hpP, hp⟩⟩

open Function in
/-- INTERNAL: one NextK step followed by the update of lines 14-19 preserves the loop invariant and re-encodes to the new word; this is the tree-preservation half of `lem:diff` for the concrete updates. TEXLINE: main.tex:350-384, 456-469 -/
theorem branch_ok {r : Fin n} {V : List (Fin n)} {t : List ℕ} {π σ : ParentMap n}
    {sel : SiblingSelector n} (hsel : SiblingSelectorSpec sel) {w t' δ : List ℕ}
    (hCI : CallInv r V t π) (hL : LoopInv r V (splitC V t) π σ)
    (hCons : Cons (splitP V t) (splitC V t) w σ)
    (hwv : Valid ((splitP V t).length + 1) (splitC V t).length w)
    (hstep : GStep (splitC V t).length w t' δ)
    (htv : Valid ((splitP V t).length + 1) (splitC V t).length t') :
    LoopInv r V (splitC V t) π (branchUpdate sel (splitP V t) (splitC V t) σ t' δ) ∧
      Cons (splitP V t) (splitC V t) t' (branchUpdate sel (splitP V t) (splitC V t) σ t' δ) := by
  obtain ⟨_, hnd, hlen, _, hcl⟩ := hCI
  set P := splitP V t with hP
  set C := splitC V t with hC
  have hndC : C.Nodup := hnd.sublist (splitC_sublist V t)
  have hrC : r ∉ C := by
    intro h
    obtain ⟨p, _, hp⟩ := hL.2.2 r h
    rw [hL.1.1] at hp; cases hp
  have hout : ∀ x y, Reach σ x y → x ∉ C → y ∉ C :=
    fun x y h => reach_outside hcl hL.2.1 h
  have hPC : ∀ p ∈ P, p ∉ C := fun p hp => splitP_not_splitC hnd hlen hp
  have hPV : ∀ p ∈ P, p ∈ V := fun p hp => (splitP_sublist V t).subset hp
  have hCV : ∀ c ∈ C, c ∈ V := fun c hc => (splitC_sublist V t).subset hc
  have hne_of : ∀ i j (hi : i < C.length) (hj : j < C.length), i ≠ j → C[i] ≠ C[j] :=
    fun i j hi hj hij h => hij ((hndC.getElem_inj_iff).1 h)
  have hcr : ∀ i (hi : i < C.length), C[i] ≠ r := fun i hi h => hrC (h ▸ List.getElem_mem hi)
  have htlen : t'.length = C.length := htv.1
  rcases hstep with ⟨a, ha, rfl, hag⟩ | ⟨a, b, ha, hb, hab, rfl, hwz, htz⟩
  · -- single-position change: cases (a), (b), (c) of lem:diff
    by_cases hb0 : 0 < t'.getD a 0
    · have hbk : t'.getD a 0 < P.length + 1 := htv.2.1 _ (getD_mem (by omega))
      have hbl : t'.getD a 0 - 1 < P.length := by omega
      have hbu : branchUpdate sel P C σ t' [a] = update σ C[a] (some P[t'.getD a 0 - 1]) := by
        have hb0' := hb0
        have hbl' := hbl
        rw [List.getD_eq_getElem?_getD] at hb0' hbl'
        simp [branchUpdate, List.getElem?_eq_getElem ha, hb0', List.getElem?_eq_getElem hbl',
          List.getD_eq_getElem?_getD]
      rw [hbu]
      have hpP : P[t'.getD a 0 - 1] ∈ P := List.getElem_mem hbl
      refine ⟨⟨rooted_update_reparent hL.1 (hcr a ha)
        (fun h => hout _ _ h (hPC _ hpP) (List.getElem_mem ha)), fun v hv => ?_, fun c hc => ?_⟩,
        fun i hi => ?_⟩
      · have : v ≠ C[a] := fun h => hv (h ▸ List.getElem_mem ha)
        rw [update_of_ne this]; exact hL.2.1 v hv
      · by_cases hca : c = C[a]
        · subst hca; exact ⟨_, hPV _ hpP, update_self _ _ _⟩
        · rw [update_of_ne hca]; exact hL.2.2 c hc
      · by_cases hia : i = a
        · subst hia
          exact iff_of_true hb0 ⟨_, hpP, update_self _ _ _⟩
        · rw [update_of_ne (hne_of i a hi ha hia), hag i hia]
          exact hCons i hi
    · have hj := hsel σ C t' htv.2.2
      have hjl : sel σ C t' < C.length := htlen ▸ getD_pos_lt hj
      have hja : sel σ C t' ≠ a := by rintro h; rw [h] at hj; exact hb0 hj
      have hbu : branchUpdate sel P C σ t' [a] = update σ C[a] (some C[sel σ C t']) := by
        have hb0' := hb0
        rw [List.getD_eq_getElem?_getD] at hb0'
        simp [branchUpdate, List.getElem?_eq_getElem ha, hb0', List.getElem?_eq_getElem hjl]
      rw [hbu]
      have hwj : 0 < w.getD (sel σ C t') 0 := by rw [← hag _ hja]; exact hj
      obtain ⟨p, hpP, hp⟩ := (hCons _ hjl).1 hwj
      have hcjC : C[sel σ C t'] ∈ C := List.getElem_mem hjl
      refine ⟨⟨rooted_update_reparent hL.1 (hcr a ha) (fun h => ?_), fun v hv => ?_,
        fun c hc => ?_⟩, fun i hi => ?_⟩
      · have h' := reach_step hp h (hne_of _ _ hjl ha hja)
        exact hout _ _ h' (hPC p hpP) (List.getElem_mem ha)
      · have : v ≠ C[a] := fun h => hv (h ▸ List.getElem_mem ha)
        rw [update_of_ne this]; exact hL.2.1 v hv
      · by_cases hca : c = C[a]
        · subst hca; exact ⟨_, hCV _ hcjC, update_self _ _ _⟩
        · rw [update_of_ne hca]; exact hL.2.2 c hc
      · by_cases hia : i = a
        · subst hia
          refine iff_of_false hb0 ?_
          rintro ⟨p', hp'P, hp'⟩
          rw [update_self] at hp'
          cases hp'
          exact hPC _ hp'P hcjC
        · rw [update_of_ne (hne_of i a hi ha hia), hag i hia]
          exact hCons i hi
  · -- weight-one swap: case (d) of lem:diff, via Lift
    have hwa : 0 < w.getD a 0 := by
      obtain ⟨i, hi⟩ := hwv.2.2
      by_cases hia : i = a
      · subst hia; exact hi
      · rw [hwz i hia] at hi; omega
    obtain ⟨p0, hp0P, hσc0⟩ := (hCons a ha).1 hwa
    have hstay : ∀ c ∈ C, c ≠ C[a] → ∃ p ∈ C, σ c = some p := by
      intro c hc hca
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hia : i ≠ a := fun h => hca (by subst h; rfl)
      obtain ⟨p, hpV, hp⟩ := hL.2.2 _ hc
      refine ⟨p, ?_, hp⟩
      rcases (mem_V_iff hlen p).1 hpV with h | h
      · exfalso
        have := (hCons i hi).2 ⟨p, h, hp⟩
        rw [hwz i hia] at this; omega
      · exact h
    have h1 : Reach σ C[b] C[a] := reach_to_c0 (hL.1.2 _) hrC hstay (List.getElem_mem hb)
    have hbu : branchUpdate sel P C σ t' [a, b] =
        update (lift (update σ C[a] none) C[b]) C[b] (some p0) := by
      simp [branchUpdate, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hσc0]
    rw [hbu]
    obtain ⟨hF, hmod1, hmod2, hc0F⟩ := lift_reroot hL.1 hσc0 h1
    have hD : ∀ y, Reach σ y C[a] → y ∈ C := by
      intro y hy
      by_contra hyC
      exact hout _ _ hy hyC (List.getElem_mem ha)
    have hc0c1 : C[a] ≠ C[b] := hne_of a b ha hb hab
    refine ⟨⟨hF, fun v hv => ?_, fun c hc => ?_⟩, fun i hi => ?_⟩
    · rw [← hL.2.1 v hv]
      by_contra hne
      exact hv (hD v (hmod1 v hne))
    · by_cases hc1 : c = C[b]
      · subst hc1; exact ⟨p0, hPV _ hp0P, update_self _ _ _⟩
      · by_cases hFc : update (lift (update σ C[a] none) C[b]) C[b] (some p0) c = σ c
        · rw [hFc]; exact hL.2.2 c hc
        · obtain ⟨y, hy, hyD⟩ := hmod2 c hc1 hFc
          exact ⟨y, hCV y (hD y hyD), hy⟩
    · by_cases hib : i = b
      · have hCi : C[i] = C[b] := by subst hib; rfl
        rw [hCi, hib]
        refine iff_of_true ?_ ⟨p0, hp0P, update_self _ _ _⟩
        obtain ⟨m, hm⟩ := htv.2.2
        by_cases hmb : m = b
        · subst hmb; exact hm
        · rw [htz m hmb] at hm; omega
      · rw [htz i hib]
        refine iff_of_false (lt_irrefl 0) ?_
        rintro ⟨p, hpP, hp⟩
        by_cases hia : i = a
        · subst hia
          obtain ⟨y, hy, hyD⟩ := hc0F hc0c1
          rw [hy] at hp; cases hp
          exact hPC _ hpP (hD _ hyD)
        · by_cases hFc : update (lift (update σ C[a] none) C[b]) C[b] (some p0) C[i] = σ C[i]
          · rw [hFc] at hp
            have := (hCons i hi).2 ⟨p, hpP, hp⟩
            rw [hwz i hia] at this; omega
          · obtain ⟨y, hy, hyD⟩ := hmod2 _ (hne_of i b hi hb hib) hFc
            rw [hy] at hp; cases hp
            exact hPC _ hpP (hD _ hyD)

/-- INTERNAL: the `while` loop of lines 12-20, as a fold over the NextK steps, preserves the loop invariant and prints only rooted maps. -/
theorem fold_ok {r : Fin n} {V : List (Fin n)} {t : List ℕ} {π : ParentMap n}
    {sel : SiblingSelector n} (hsel : SiblingSelectorSpec sel) {fuel : ℕ}
    (hIH : ∀ t' σ, CallInv r (splitC V t) t' σ →
      Post r (splitC V t) t' σ (gensAux sel fuel (splitC V t) t' σ))
    (hCI : CallInv r V t π) :
    ∀ (steps : List (List ℕ × List ℕ)) (w δw : List ℕ) (acc : List (ParentMap n) × ParentMap n),
      ((w, δw) :: steps).IsChain (fun p q => GStep (splitC V t).length p.1 q.1 q.2) →
      (∀ p ∈ steps, Valid ((splitP V t).length + 1) (splitC V t).length p.1) →
      Valid ((splitP V t).length + 1) (splitC V t).length w →
      (∀ σ ∈ acc.1, Rooted σ r) → LoopInv r V (splitC V t) π acc.2 →
      Cons (splitP V t) (splitC V t) w acc.2 →
      (∀ σ ∈ (steps.foldl (fun acc step =>
          ((acc.1 ++ (gensAux sel fuel (splitC V t) step.1
            (branchUpdate sel (splitP V t) (splitC V t) acc.2 step.1 step.2)).1),
           (gensAux sel fuel (splitC V t) step.1
            (branchUpdate sel (splitP V t) (splitC V t) acc.2 step.1 step.2)).2)) acc).1,
          Rooted σ r) ∧
      LoopInv r V (splitC V t) π (steps.foldl (fun acc step =>
          ((acc.1 ++ (gensAux sel fuel (splitC V t) step.1
            (branchUpdate sel (splitP V t) (splitC V t) acc.2 step.1 step.2)).1),
           (gensAux sel fuel (splitC V t) step.1
            (branchUpdate sel (splitP V t) (splitC V t) acc.2 step.1 step.2)).2)) acc).2 := by
  intro steps
  induction steps with
  | nil => intro w δw acc _ _ _ h1 h2 _; exact ⟨h1, h2⟩
  | cons s steps ih =>
    intro w δw acc hch hv hw h1 h2 h3
    obtain ⟨t', δ⟩ := s
    rw [List.isChain_cons_cons] at hch
    simp only [List.foldl_cons]
    have hv' := hv (t', δ) List.mem_cons_self
    obtain ⟨hL', hC'⟩ := branch_ok hsel hCI h2 h3 hw hch.1 hv'
    have hlen' : t'.length = (splitC V t).length := hv'.1
    have hchild := hIH t' _ (child_callInv hCI hL' hC' hlen')
    obtain ⟨hL'', hC''⟩ := after_child hCI hL' hC' hlen' hchild
    refine ih t' δ _ hch.2 (fun p hp => hv p (List.mem_cons_of_mem _ hp)) hv' ?_ hL'' hC''
    intro σ hσ
    rcases List.mem_append.1 hσ with h | h
    · exact h1 σ h
    · exact hchild.1 σ h

/-- INTERNAL: `CallInv` before a call gives `Post` after it, for every fuel. -/
theorem gensAux_ok {r : Fin n} {sel : SiblingSelector n} (hsel : SiblingSelectorSpec sel) :
    ∀ fuel V t π, CallInv r V t π → Post r V t π (gensAux sel fuel V t π) := by
  intro fuel
  induction fuel with
  | zero =>
    intro V t π h
    simp only [gensAux]
    exact ⟨by simp, h.1, fun _ _ => rfl, h.2.2.2.1⟩
  | succ fuel ih =>
    intro V t π hCI
    simp only [gensAux]
    split_ifs with hC0
    · exact ⟨by simp [hCI.1], hCI.1, fun _ _ => rfl, hCI.2.2.2.1⟩
    · have hne : splitC V t ≠ [] := fun h => hC0 (by simp [h])
      obtain ⟨hcons0, hlen0, hlt0⟩ := levelWord_cons (splitP V t) (splitC V t) π
      have hval0 : Valid ((splitP V t).length + 1) (splitC V t).length
          (levelWord (splitP V t) (splitC V t) π) := ⟨hlen0, hlt0, levelWord_nz hCI hne⟩
      obtain ⟨⟨δ0, steps, hlist⟩, hchain, hvalid⟩ := genK_ok hval0
      have hL0 : LoopInv r V (splitC V t) π π := ⟨hCI.1, fun _ _ => rfl, hCI.2.2.2.1⟩
      have hfirst := ih _ _ _ (child_callInv hCI hL0 hcons0 hlen0)
      obtain ⟨hL1, hC1⟩ := after_child hCI hL0 hcons0 hlen0 hfirst
      have hsteps : nextKSteps ((splitP V t).length + 1) (splitC V t).length
          (levelWord (splitP V t) (splitC V t) π) = steps := by
        simp [nextKSteps, hlist]
      rw [hsteps]
      rw [hlist] at hchain hvalid
      have := fold_ok hsel (ih _) hCI steps _ δ0 _ hchain
        (fun p hp => hvalid p (List.mem_cons_of_mem _ hp)) hval0 hfirst.1 hL1 hC1
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

/-- INTERNAL: entries of the initial word `1 0^{n-1}`. -/
theorem initialWord_getD (n i : ℕ) (hi : i < n) :
    (initialWord n).getD i 0 = if i = 0 then 1 else 0 := by
  rcases i with _ | i
  · simp [initialWord]
  · simp [initialWord, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-- INTERNAL: the initial call `GenS({1..n}, 10^{n-1})` from the path satisfies `CallInv` with root `0`. TEXLINE: main.tex:476, 496 -/
theorem initial_callInv (hn : 1 ≤ n) :
    CallInv ⟨0, hn⟩ (List.finRange n) (initialWord n) (initialParentMap n) := by
  have hlen : (initialWord n).length = (List.finRange n).length := by
    simp [initialWord]; omega
  have hmem : ∀ x : Fin n, x ∈ splitC (List.finRange n) (initialWord n) ↔ x.val ≠ 0 := by
    intro x
    rw [mem_splitC hlen]
    constructor
    · rintro ⟨i, hi, rfl, h0⟩
      have hi' : i < n := by simpa using hi
      rw [initialWord_getD n i hi'] at h0
      simp only [List.getElem_finRange, Fin.cast_mk]
      by_cases h : i = 0
      · subst h; simp at h0
      · exact h
    · intro hx
      refine ⟨x.val, by simp, by simp [List.getElem_finRange], ?_⟩
      rw [initialWord_getD n x.val x.isLt, if_neg hx]
  have hroot : initialParentMap n ⟨0, hn⟩ = none := by simp [initialParentMap]
  refine ⟨⟨hroot, fun v => ?_⟩, List.nodup_finRange n, hlen, fun c hc => ?_, fun v p hv hp => ?_⟩
  · have key : ∀ m (hm : m < n), Reach (initialParentMap n) ⟨m, hm⟩ ⟨0, hn⟩ := by
      intro m
      induction m with
      | zero => intro hm; exact Relation.ReflTransGen.refl
      | succ m ihm =>
        intro hm
        refine Relation.ReflTransGen.head (show Par _ _ ⟨m, by omega⟩ by
          simp [Par, initialParentMap]) (ihm (by omega))
    exact key v.val v.isLt
  · have hc0 : c.val ≠ 0 := (hmem c).1 hc
    exact ⟨⟨c.val - 1, by omega⟩, List.mem_finRange _, by simp [initialParentMap, hc0]⟩
  · have hv0 : v.val = 0 := by
      by_contra h; exact hv ((hmem v).2 h)
    simp [initialParentMap, hv0] at hp

end Formalization77LiuSoda26Gray.Analysis.GensIsTreeProof

open Formalization77LiuSoda26Gray Formalization77LiuSoda26Gray.Analysis in
/-- Proof-side owner for `Formalization77LiuSoda26Gray.gens_isTree`; its statement is fixed by the proof charter. -/
theorem Formalization77LiuSoda26Gray.Analysis.gens_isTree_owner (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) : ∀ T ∈ (Program.gensListing n sel).map ParentMap.toGraph, T.IsTree := by
  intro T hT
  obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 hT
  exact GensIsTreeProof.rooted_isTree
    ((GensIsTreeProof.gensAux_ok hsel n _ _ _ (GensIsTreeProof.initial_callInv hn)).1 π' hπ')

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `gens_isTree_owner` closed via a rooted-map invariant through `gensAux`, a GenK phase invariant (`genK_ok`), and the Lift reroot lemma (`lift_reroot`)
-/
