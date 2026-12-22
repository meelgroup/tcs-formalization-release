import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Formalization7KrapivinSat26Cnf.Analysis.PEGuard
import Formalization7KrapivinSat26Cnf.Analysis.AMOIndGuard
import Formalization7KrapivinSat26Cnf.Analysis.GPE2Guard
import Formalization7KrapivinSat26Cnf.Analysis.EdgeCapacity
import Formalization7KrapivinSat26Cnf.Analysis.PartsCeil
import Formalization7KrapivinSat26Cnf.Analysis.PartSizeCeil

/-!
# Clause count of the multipartite encoding (`thm:am1`, main.tex:365)

`multipartite_clauses_proof`: `|ME_n| - (2n + 2√(2n)) = O(n^{1/3})`, two-sided.

The proof is a clause sandwich for `meLevel` (`p` parts of `q` vertices, `m_k` used
vertices in part `k`, `N = Σ m_k`):

* upper: `|ME| ≤ 2n + Σ_k |AMOInd m_k| + |GPE2 p| ≤ 2n + 2N + 13 Σ_k ⌈√m_k⌉ + 25p²`
  (`meLevel_card_le`, `AMOInd_card_le`, `GPE2_card_le`), and `N ≤ pq`;
* lower: `2n + 2N ≤ |ME| + p` (`meLevel_card_ge`: the `2n` edge clauses are distinct,
  each `AMO'` copy contributes `2m_k` distinct projection clauses, copies of different
  parts are disjoint), and `N ≥ √(2n)` (`two_mul_le_usedVertex_sq`).

With `t = n^{1/6}`, `p ≤ t + 2` and `q ≤ √2 t² + 1` (`parts_eq_paper_proof`,
`partSize_eq_paper_proof`), every error term is at most a constant times `t² = n^{1/3}`.

Departures from the paper's count (main.tex:365): the sub-encoding sizes are bounded
crudely but uniformly (`|PE m| ≤ 6m`, `|GPE2 m| ≤ 25m²`) instead of by the cited
`2m + O(√m)` and `3m + O(m^{2/3})`; only `O(p²) = O(n^{1/3})` is needed. The paper does
not argue the lower bound; it is proved here because the statement is two-sided.

Depends on the (possibly still open) guard and parameter lemmas `pe_guard_proof`,
`amoInd_guard_proof`, `gpe2_guard_proof`, `edge_capacity_proof`, `parts_eq_paper_proof`,
`partSize_eq_paper_proof`.
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf.Analysis.MECC
open Formalization7KrapivinSat26Cnf Formalization7KrapivinSat26Cnf.Program

/-- INTERNAL: minimality of `leastUpTo`: every index below the result fails the predicate. -/
theorem leastUpTo_min (b : ℕ) (P : ℕ → Bool) (j : ℕ) (hj : j < leastUpTo b P) :
    P j = false := by
  unfold leastUpTo at hj
  cases h : (List.range (b + 1)).find? P with
  | none =>
    rw [h] at hj
    simp only [Option.getD_none] at hj
    rw [List.find?_eq_none] at h
    simpa using h j (List.mem_range.2 (by omega))
  | some r =>
    rw [h] at hj
    simp only [Option.getD_some] at hj
    rw [List.find?_range_eq_some] at h
    simpa using h.2.2 j hj

/-- INTERNAL: `(⌈√m⌉ - 1)² < m`, the minimality half of `ceilSqrt`. -/
theorem ceilSqrt_pred_lt (m : ℕ) (hs : 1 ≤ ceilSqrt m) :
    (ceilSqrt m - 1) * (ceilSqrt m - 1) < m := by
  have := leastUpTo_min m (fun s => decide (m ≤ s * s)) (ceilSqrt m - 1)
    (by show ceilSqrt m - 1 < ceilSqrt m; omega)
  simpa using this

/-- INTERNAL: `(⌈m^{1/3}⌉ - 1)³ < m`, the minimality half of `ceilCbrt`. -/
theorem ceilCbrt_pred_lt (m : ℕ) (hs : 1 ≤ ceilCbrt m) :
    (ceilCbrt m - 1) * (ceilCbrt m - 1) * (ceilCbrt m - 1) < m := by
  have := leastUpTo_min m (fun s => decide (m ≤ s * s * s)) (ceilCbrt m - 1)
    (by show ceilCbrt m - 1 < ceilCbrt m; omega)
  simpa using this

/-- INTERNAL: renaming never increases the number of clauses. -/
theorem card_rename_le {V W : Type} [DecidableEq W] (f : V → W) (φ : CNF V) :
    (rename f φ).card ≤ φ.card := Finset.card_image_le

/-- INTERNAL: crude size bound `|directAMO m| ≤ m²`. -/
theorem directAMO_card_le (m : ℕ) : (directAMO m).clauseCount ≤ m * m := by
  unfold Enc.clauseCount directAMO
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp

/-- INTERNAL: one product level has at most `2m + 2|E|` clauses.
TEXLINE: main.tex:306-310 -/
theorem productLevel_card_le {X : Type} [DecidableEq X] {m s : ℕ} (x : Fin m → X)
    (h : m ≤ s * s) (E : Enc (Fin s)) :
    (productLevel x h E).card ≤ m + m + E.clauseCount + E.clauseCount := by
  unfold productLevel Enc.clauseCount
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_rename_le _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_rename_le _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (by simp)
  · exact Finset.card_image_le.trans (by simp)

/-- INTERNAL: base case `m ≤ 4` of the product encoding is direct. -/
theorem PE_card_small (m : ℕ) (hm : m ≤ 4) : (PE m).clauseCount ≤ m * m := by
  rw [PE, if_pos hm]; exact directAMO_card_le m

/-- INTERNAL: uniform linear bound `|PE m| ≤ 6m` (weaker than Chen's `2m + 4√m + …`, enough here because only `O(√q)` copies' sizes matter).
TEXLINE: main.tex:306-310 -/
theorem PE_card_le (m : ℕ) : (PE m).clauseCount ≤ 6 * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [PE]
    by_cases h4 : m ≤ 4
    · rw [if_pos h4]
      exact (directAMO_card_le m).trans (by nlinarith)
    · rw [if_neg h4]
      have hg := Analysis.pe_guard_proof m (by omega)
      rw [dif_pos hg]
      have hpl := productLevel_card_le id hg.2 (PE (ceilSqrt m))
      have hmin := ceilSqrt_pred_lt m (by nlinarith [hg.2])
      have ihs := ih _ hg.1
      have hsm := hg.2
      show (productLevel id hg.2 (PE (ceilSqrt m))).card ≤ 6 * m
      have hs1 : 1 ≤ ceilSqrt m := by
        rcases Nat.eq_zero_or_pos (ceilSqrt m) with h0 | h0
        · rw [h0] at hsm; omega
        · exact h0
      by_cases hs4 : ceilSqrt m ≤ 4
      · have hsmall := PE_card_small _ hs4
        generalize ceilSqrt m = s at *
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hmin
        nlinarith
      · generalize ceilSqrt m = s at *
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hmin
        nlinarith

/-- INTERNAL: upper half of the `2m + O(√m)` count of `lem-amo-indicator`, with explicit constant: `|AMOInd m| ≤ 2m + 13⌈√m⌉`.
TEXLINE: main.tex:344-349, appendix/amo_proofs.tex:3-11 -/
theorem AMOInd_card_le (m : ℕ) : (AMOInd m).clauseCount ≤ 2 * m + 13 * ceilSqrt m := by
  have hg := Analysis.amoInd_guard_proof m
  rw [AMOInd, dif_pos hg]
  show (productLevel Sum.inl hg (PE (ceilSqrt m)) ∪ _).card ≤ _
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := productLevel_card_le (Sum.inl : Fin m → Fin m ⊕ Unit) hg (PE (ceilSqrt m))
  have h2 := PE_card_le (ceilSqrt m)
  have h3 : (Finset.univ.image fun i : Fin (ceilSqrt m) =>
      ({negLit (prodRow i), posLit (Sum.inl (Sum.inr ()))} :
        Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux))).card ≤ ceilSqrt m :=
    Finset.card_image_le.trans (by simp)
  omega

/-- INTERNAL: `|AMOInd m| ≥ 2m`: the `2m` projection clauses `(¬x_a ∨ r_i)`, `(¬x_a ∨ c_j)` are distinct.
TEXLINE: appendix/amo_proofs.tex:7 -/
theorem AMOInd_card_ge (m : ℕ) : 2 * m ≤ (AMOInd m).clauseCount := by
  have hg := Analysis.amoInd_guard_proof m
  rw [AMOInd, dif_pos hg]
  show _ ≤ (productLevel Sum.inl hg (PE (ceilSqrt m)) ∪ _).card
  refine le_trans ?_ (Finset.card_le_card Finset.subset_union_left)
  unfold productLevel
  refine le_trans ?_ (Finset.card_le_card Finset.subset_union_left)
  refine le_trans ?_ (Finset.card_le_card Finset.subset_union_left)
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp; omega
    · intro a b hab
      have : negLit (Sum.inl (Sum.inl a)) ∈ ({negLit (Sum.inl (Sum.inl b)), posLit (prodCol (gridCell hg b).2)} :
        Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)) := by
        simp only at hab; rw [← hab]; simp
      simpa [negLit, posLit, prodCol] using this
    · intro a b hab
      have : negLit (Sum.inl (Sum.inl a)) ∈ ({negLit (Sum.inl (Sum.inl b)), posLit (prodRow (gridCell hg b).1)} :
        Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)) := by
        simp only at hab; rw [← hab]; simp
      simpa [negLit, posLit, prodRow] using this
  · rw [Finset.disjoint_left]
    intro C hC hC'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hC hC'
    obtain ⟨a, rfl⟩ := hC
    obtain ⟨b, hb⟩ := hC'
    have : posLit (prodRow (gridCell hg a).1) ∈ ({negLit (Sum.inl (Sum.inl b)), posLit (prodCol (gridCell hg b).2)} :
        Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)) := by
      rw [hb]; simp
    simp [negLit, posLit, prodCol, prodRow] at this
    cases this

/-- INTERNAL: crude size bound `|directAMT m| ≤ m³`. -/
theorem directAMT_card_le (m : ℕ) : (directAMT m).clauseCount ≤ m * m * m := by
  unfold Enc.clauseCount directAMT
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Nat.mul_assoc]

/-- INTERNAL: one cube level has at most `3m + 3|E|` clauses.
TEXLINE: main.tex:494-501 -/
theorem cubeLevel_card_le {m s : ℕ} (h : m ≤ s * s * s) (E : Enc (Fin (s * s))) :
    (cubeLevel h E).card ≤ m + m + m + E.clauseCount + E.clauseCount + E.clauseCount := by
  unfold cubeLevel Enc.clauseCount
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_rename_le _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_rename_le _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_rename_le _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  · exact Finset.card_image_le.trans (by simp)

/-- INTERNAL: base case `m ≤ 9` of `GPE2` is direct. -/
theorem GPE2_card_small (m : ℕ) (hm : m ≤ 9) : (GPE2 m).clauseCount ≤ m * m * m := by
  rw [GPE2, if_pos hm]; exact directAMT_card_le m

/-- INTERNAL: `|GPE2 m| ≤ 25 m²`. Much weaker than the cited `3m + O(m^{2/3})`, but `p² = O(n^{1/3})`, which is all `thm:am1` needs.
TEXLINE: main.tex:359, main.tex:492-505 -/
theorem GPE2_card_le (m : ℕ) : (GPE2 m).clauseCount ≤ 25 * (m * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h9 : m ≤ 9
    · exact (GPE2_card_small m h9).trans (by nlinarith)
    · rw [GPE2, if_neg h9]
      have hg := Analysis.gpe2_guard_proof m (by omega)
      rw [dif_pos hg]
      have hcl := cubeLevel_card_le hg.2 (GPE2 (ceilCbrt m * ceilCbrt m))
      have ihs := ih _ hg.1
      show (cubeLevel hg.2 (GPE2 (ceilCbrt m * ceilCbrt m))).card ≤ _
      have hsm := hg.2
      have hs1 : 1 ≤ ceilCbrt m := by
        rcases Nat.eq_zero_or_pos (ceilCbrt m) with h0 | h0
        · rw [h0] at hsm; omega
        · exact h0
      have hmin := ceilCbrt_pred_lt m hs1
      by_cases hs9 : ceilCbrt m * ceilCbrt m ≤ 9
      · have hsmall := GPE2_card_small _ hs9
        have : (GPE2 (ceilCbrt m * ceilCbrt m)).clauseCount ≤ 729 :=
          hsmall.trans (by
            have := Nat.mul_le_mul (Nat.mul_le_mul hs9 hs9) hs9
            simpa using this)
        nlinarith
      · generalize ceilCbrt m = s at *
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hmin
        have hu : 3 ≤ u := by nlinarith
        have key : 75 * ((u + 1) * (u + 1) * ((u + 1) * (u + 1))) + 3 * m ≤ 25 * (m * m) := by
          have hm' : u * u * u + 1 ≤ m := hmin
          have hpoly : 75 * ((u + 1) * (u + 1) * ((u + 1) * (u + 1))) + 3 * (u * u * u + 1)
              ≤ 25 * ((u * u * u + 1) * (u * u * u + 1)) := by
            obtain ⟨w, rfl⟩ : ∃ w, u = w + 3 := ⟨u - 3, by omega⟩
            ring_nf; nlinarith [Nat.zero_le w, Nat.zero_le (w*w), Nat.zero_le (w*w*w)]
          obtain ⟨d, rfl⟩ : ∃ d, m = u * u * u + 1 + d := ⟨m - (u * u * u + 1), by omega⟩
          nlinarith [Nat.zero_le (d * d), Nat.zero_le (d * (u * u * u))]
        nlinarith

section ME
variable {n p q : ℕ} (h : n ≤ (crossEdges p q).length)

/-- INTERNAL: the vertex list of the complete multipartite graph has no repeats. -/
theorem vertexList_nodup : (vertexList p q).Nodup := by
  unfold vertexList
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => (List.nodup_finRange q).map (fun a b hab => by simpa using hab), ?_⟩
  refine (List.nodup_finRange p).imp ?_
  intro k k' hne x h1 h2
  simp only [List.mem_map] at h1 h2
  obtain ⟨t, _, rfl⟩ := h1
  obtain ⟨t', _, he⟩ := h2
  exact hne (congrArg Prod.fst he).symm

/-- INTERNAL: every cross-part edge is listed once. -/
theorem crossEdges_nodup : (crossEdges p q).Nodup := by
  unfold crossEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (vertexList_nodup.filter _).map (fun a b hab => by simpa using hab), ?_⟩
  refine vertexList_nodup.imp ?_
  intro u u' hne x h1 h2
  simp only [List.mem_map] at h1 h2
  obtain ⟨w, _, rfl⟩ := h1
  obtain ⟨w', _, he⟩ := h2
  exact hne (congrArg Prod.fst he).symm

/-- INTERNAL: a listed edge `(u, w)` has `u` in an earlier part than `w`. -/
theorem crossEdges_lt {e : Vertex p q × Vertex p q} (he : e ∈ crossEdges p q) :
    e.1.1 < e.2.1 := by
  unfold crossEdges at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨u, _, w, ⟨_, hlt⟩, rfl⟩ := he
  exact hlt

/-- INTERNAL: the two endpoints of an assigned edge lie in different parts. -/
theorem edgeOf_lt (a : Fin n) : (edgeOf h a).1.1 < (edgeOf h a).2.1 :=
  crossEdges_lt (List.get_mem _ _)

/-- INTERNAL: distinct inputs get distinct edges (main.tex:355 "assign to distinct edges"). -/
theorem edgeOf_injective : Function.Injective (edgeOf h) := by
  intro a b hab
  have := crossEdges_nodup.injective_get hab
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- INTERNAL: a vertex listed for part `k` lies in part `k`. -/
theorem mem_partVertices {k : Fin p} {w : UsedVertex h} (hw : w ∈ partVertices h k) :
    w.1.1 = k := by
  unfold partVertices at hw
  rw [List.mem_filterMap] at hw
  obtain ⟨t, _, ht⟩ := hw
  split at ht
  · obtain rfl := Option.some.inj ht; rfl
  · cases ht

/-- INTERNAL: every used vertex is listed for its own part. -/
theorem self_mem_partVertices (w : UsedVertex h) : w ∈ partVertices h w.1.1 := by
  unfold partVertices
  rw [List.mem_filterMap]
  refine ⟨w.1.2, List.mem_finRange _, ?_⟩
  have hw : ∃ a : Fin n, (edgeOf h a).1 = (w.1.1, w.1.2) ∨ (edgeOf h a).2 = (w.1.1, w.1.2) := w.2
  rw [dif_pos hw]

/-- INTERNAL: the vertex list of a part has no repeats. -/
theorem partVertices_nodup (k : Fin p) : (partVertices h k).Nodup := by
  unfold partVertices
  refine List.Nodup.filterMap ?_ (List.nodup_finRange q)
  intro t t' w h1 h2
  simp only [Option.mem_def] at h1 h2
  split at h1
  · split at h2
    · have e1 := congrArg (fun x : UsedVertex h => x.1.2) (Option.some.inj h1)
      have e2 := congrArg (fun x : UsedVertex h => x.1.2) (Option.some.inj h2)
      simp only at e1 e2
      rw [e1, e2]
    · cases h2
  · cases h1

/-- INTERNAL: a part keeps at most `q` vertices. -/
theorem partVertices_length_le (k : Fin p) : (partVertices h k).length ≤ q :=
  (List.length_filterMap_le _ _).trans (by simp)

/-- INTERNAL: renaming along an injective map preserves the clause count. -/
theorem card_rename_of_injective {V W : Type} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (φ : CNF V) : (rename f φ).card = φ.card := by
  unfold rename
  apply Finset.card_image_of_injective
  apply Finset.image_injective
  intro l l' hl
  simp only [Prod.mk.injEq] at hl
  exact Prod.ext (hf hl.1) hl.2

/-- INTERNAL: every variable of a renamed clause is in the range of the renaming. -/
theorem mem_rename_var {V W : Type} [DecidableEq W] {f : V → W} {φ : CNF V}
    {C : Clause W} (hC : C ∈ rename f φ) {l : Lit W} (hl : l ∈ C) : ∃ v, l.1 = f v := by
  unfold rename at hC
  obtain ⟨D, _, rfl⟩ := Finset.mem_image.1 hC
  obtain ⟨l', _, rfl⟩ := Finset.mem_image.1 hl
  exact ⟨l'.1, rfl⟩

/-- INTERNAL: the part a variable of `ME` belongs to (`none` for inputs and `GPE2` auxiliaries); separates the per-part `AMO'` copies. -/
def tag : Fin n ⊕ MEAux h → Option (Fin p)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl w) => some w.1.1
  | Sum.inr (Sum.inr (Sum.inl k)) => some k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) => some y.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => none

/-- INTERNAL: the renaming used by `partClauses` for part `k`, named. -/
def partRen (k : Fin p) :
    (Fin (partVertices h k).length ⊕ Unit) ⊕ (AMOInd (partVertices h k).length).Aux →
      Fin n ⊕ MEAux h :=
  Sum.elim (Sum.elim (fun i => vtxVar ((partVertices h k).get i)) fun _ => partVar k)
    (amoAuxVar k)

/-- INTERNAL: every variable of part `k`'s `AMO'` copy is tagged `k`. -/
theorem tag_partRen (k : Fin p) (x) : tag h (partRen h k x) = some k := by
  rcases x with (i | u) | y
  · simp only [partRen, Sum.elim_inl, vtxVar, tag]
    rw [mem_partVertices h (List.get_mem _ _)]
  · rfl
  · rfl

/-- INTERNAL: part `k`'s renaming is injective. -/
theorem partRen_injective (k : Fin p) : Function.Injective (partRen h k) := by
  rintro ((i | ⟨⟩) | y) ((i' | ⟨⟩) | y') hxy
  · simp only [partRen, Sum.elim_inl, vtxVar] at hxy
    injection hxy with h1
    injection h1 with h2
    rw [(partVertices_nodup h k).injective_get.eq_iff] at h2
    rw [h2]
  all_goals
    simp only [partRen, Sum.elim_inl, Sum.elim_inr, vtxVar, partVar, amoAuxVar] at hxy
    first
      | rfl
      | (cases hxy; rfl)
      | cases hxy

/-- INTERNAL: `partClauses` with its renaming named `partRen`. -/
theorem partClauses_eq : partClauses h = Finset.univ.biUnion fun k : Fin p =>
    rename (partRen h k) (AMOInd (partVertices h k).length).cnf := rfl

/-- INTERNAL: the `2n` edge clauses `(¬x_{ij} ∨ v_i)`, `(¬x_{ij} ∨ v_j)` are distinct.
TEXLINE: main.tex:357 -/
theorem edgeClauses_card : (edgeClauses h).card = 2 * n := by
  unfold edgeClauses
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · simp; ring
  · intro a b hab
    have := congrArg (fun C => negLit (Sum.inl a) ∈ C) hab
    simpa [negLit, posLit, vtxVar] using this
  · intro a b hab
    have := congrArg (fun C => negLit (Sum.inl a) ∈ C) hab
    simpa [negLit, posLit, vtxVar] using this
  · rw [Finset.disjoint_left]
    intro C hC hC'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hC hC'
    obtain ⟨a, rfl⟩ := hC
    obtain ⟨b, hb⟩ := hC'
    have h1 := congrArg (fun C => negLit (Sum.inl a) ∈ C) hb
    simp [negLit, posLit, vtxVar] at h1
    subst h1
    have h2 := congrArg (fun C => posLit (vtxVar ⟨(edgeOf h a).1, a, Or.inl rfl⟩) ∈ C) hb
    simp [negLit, posLit, vtxVar] at h2
    have hlt := edgeOf_lt h a
    injection h2 with h3
    injection h3 with h4
    have h5 := congrArg (fun w : UsedVertex h => w.1.1) h4
    simp only at h5
    rw [h5] at hlt
    exact lt_irrefl _ hlt

/-- INTERNAL: the part clauses number at most the sum of the `AMO'` sizes. -/
theorem partClauses_card_le :
    (partClauses h).card ≤ ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount := by
  rw [partClauses_eq]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => card_rename_le _ _)

/-- INTERNAL: the part clauses number at least the sum of the `AMO'` sizes minus `p` (one possible empty clause per part). -/
theorem partClauses_card_ge :
    ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount ≤ (partClauses h).card + p := by
  let F : Fin p → CNF (Fin n ⊕ MEAux h) := fun k =>
    (rename (partRen h k) (AMOInd (partVertices h k).length).cnf).filter (fun C => C.Nonempty)
  have hsub : Finset.univ.biUnion F ⊆ partClauses h := by
    rw [partClauses_eq]
    exact Finset.biUnion_mono fun k _ => Finset.filter_subset _ _
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint F := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC hC'
    simp only [F, Finset.mem_filter] at hC hC'
    obtain ⟨l, hl⟩ := hC.2
    obtain ⟨v, hv⟩ := mem_rename_var hC.1 hl
    obtain ⟨v', hv'⟩ := mem_rename_var hC'.1 hl
    have := tag_partRen h k v
    rw [← hv, hv', tag_partRen] at this
    exact hkk' (Option.some.inj this).symm
  have hcard : ∀ k, (AMOInd (partVertices h k).length).clauseCount ≤ (F k).card + 1 := by
    intro k
    have h1 := Finset.card_filter_add_card_filter_not (s := rename (partRen h k)
      (AMOInd (partVertices h k).length).cnf) (fun C => C.Nonempty)
    rw [card_rename_of_injective (partRen_injective h k)] at h1
    have h2 : ((rename (partRen h k) (AMOInd (partVertices h k).length).cnf).filter
        (fun C => ¬ C.Nonempty)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at ha hb
      rw [ha.2, hb.2]
    unfold Enc.clauseCount
    simp only [F]
    omega
  calc ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount
      ≤ ∑ k : Fin p, ((F k).card + 1) := Finset.sum_le_sum fun k _ => hcard k
    _ = (Finset.univ.biUnion F).card + p := by
        rw [Finset.sum_add_distrib, Finset.card_biUnion hdisj]; simp
    _ ≤ (partClauses h).card + p := Nat.add_le_add_right (Finset.card_le_card hsub) _

/-- INTERNAL: no edge clause is a part clause (edge clauses contain an input literal). -/
theorem edge_part_disjoint : Disjoint (edgeClauses h) (partClauses h) := by
  rw [Finset.disjoint_left]
  intro C hC hC'
  have hl : ∃ a : Fin n, negLit (Sum.inl a) ∈ C := by
    unfold edgeClauses at hC
    rcases Finset.mem_union.1 hC with hC | hC <;>
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hC
      exact ⟨a, by simp⟩
  obtain ⟨a, ha⟩ := hl
  rw [partClauses_eq, Finset.mem_biUnion] at hC'
  obtain ⟨k, _, hk⟩ := hC'
  obtain ⟨v, hv⟩ := mem_rename_var hk ha
  have := tag_partRen h k v
  rw [← hv] at this
  cases this

/-- INTERNAL: upper half of the clause sandwich: `|ME| ≤ 2n + Σ_k |AMO'_k| + |GPE2 p|`.
TEXLINE: main.tex:365 -/
theorem meLevel_card_le : (meLevel h).clauseCount ≤
    2 * n + ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount + (GPE2 p).clauseCount := by
  show (edgeClauses h ∪ partClauses h ∪ amtClauses h).card ≤ _
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_rename_le _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (edgeClauses_card h).le
    (partClauses_card_le h))

/-- INTERNAL: lower half of the clause sandwich: `2n + Σ_k |AMO'_k| ≤ |ME| + p`. The paper does not argue a lower bound; the two-sided reading of `2n + 2√(2n) + O(n^{1/3})` needs it.
TEXLINE: main.tex:365 -/
theorem meLevel_card_ge :
    2 * n + ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount ≤
      (meLevel h).clauseCount + p := by
  show _ ≤ (edgeClauses h ∪ partClauses h ∪ amtClauses h).card + p
  have h1 := Finset.card_le_card (Finset.subset_union_left (s₁ := edgeClauses h ∪ partClauses h)
    (s₂ := amtClauses h))
  rw [Finset.card_union_of_disjoint (edge_part_disjoint h), edgeClauses_card] at h1
  have := partClauses_card_ge h
  omega

/-- INTERNAL: the used vertices number at most `Σ_k m_k`. -/
theorem usedVertex_card_le :
    Fintype.card (UsedVertex h) ≤ ∑ k : Fin p, (partVertices h k).length := by
  have hsub : (Finset.univ : Finset (UsedVertex h)) ⊆
      Finset.univ.biUnion fun k => (partVertices h k).toFinset := by
    intro w _
    rw [Finset.mem_biUnion]
    exact ⟨w.1.1, Finset.mem_univ _, List.mem_toFinset.2 (self_mem_partVertices h w)⟩
  calc Fintype.card (UsedVertex h) = (Finset.univ : Finset (UsedVertex h)).card :=
        Finset.card_univ.symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun k _ => List.toFinset_card_le _

/-- INTERNAL: `2n ≤ N²` for `N` used vertices (each edge gives two ordered pairs), so `N ≥ √(2n)`. -/
theorem two_mul_le_usedVertex_sq :
    2 * n ≤ Fintype.card (UsedVertex h) * Fintype.card (UsedVertex h) := by
  let U : Fin n → UsedVertex h := fun a => ⟨(edgeOf h a).1, a, Or.inl rfl⟩
  let W : Fin n → UsedVertex h := fun a => ⟨(edgeOf h a).2, a, Or.inr rfl⟩
  have key : ∀ a b, U a = U b → W a = W b → a = b := by
    intro a b h1 h2
    apply edgeOf_injective h
    exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
  have key2 : ∀ a b, U a = W b → W a = U b → False := by
    intro a b h1 h2
    have e1 := congrArg (fun w : UsedVertex h => w.1.1) h1
    have e2 := congrArg (fun w : UsedVertex h => w.1.1) h2
    simp only [U, W] at e1 e2
    have : (edgeOf h a).1.1 < (edgeOf h a).1.1 :=
      calc (edgeOf h a).1.1 < (edgeOf h a).2.1 := edgeOf_lt h a
        _ = (edgeOf h b).1.1 := e2
        _ < (edgeOf h b).2.1 := edgeOf_lt h b
        _ = (edgeOf h a).1.1 := e1.symm
    exact lt_irrefl _ this
  let g : Fin n × Bool → UsedVertex h × UsedVertex h := fun x =>
    if x.2 then (U x.1, W x.1) else (W x.1, U x.1)
  have hg : Function.Injective g := by
    rintro ⟨a, (_ | _)⟩ ⟨b, (_ | _)⟩ hab <;>
      simp only [g, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hab
    · rw [key a b hab.2 hab.1]
    · exact (key2 a b hab.2 hab.1).elim
    · exact (key2 a b hab.1 hab.2).elim
    · rw [key a b hab.1 hab.2]
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, mul_comm] using this

end ME

/-- INTERNAL: `⌈√m⌉ ≤ √q + 1` for `m ≤ q`. -/
theorem ceilSqrt_le_sqrt_add_one {m q : ℕ} (hmq : m ≤ q) :
    (ceilSqrt m : ℝ) ≤ Real.sqrt q + 1 := by
  rcases Nat.eq_zero_or_pos (ceilSqrt m) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero]; positivity
  · have hlt := ceilSqrt_pred_lt m h0
    obtain ⟨u, hu⟩ : ∃ u, ceilSqrt m = u + 1 := ⟨ceilSqrt m - 1, by omega⟩
    rw [hu, Nat.add_sub_cancel] at hlt
    have h1 : (u : ℝ) ≤ Real.sqrt q := by
      apply Real.le_sqrt_of_sq_le
      have : u * u ≤ q := by omega
      have : ((u * u : ℕ) : ℝ) ≤ q := by exact_mod_cast this
      push_cast at this
      nlinarith
    rw [hu]; push_cast; linarith

section ME
variable {n p q : ℕ} (h : n ≤ (crossEdges p q).length)

/-- INTERNAL: real form of the upper bound: `|ME| ≤ 2n + 2pq + 13p(√q + 1) + 25p²` (paper: `2n + p·(2q + O(√q)) + (3p + O(p^{2/3}))`).
TEXLINE: main.tex:365 -/
theorem meLevel_upper :
    ((meLevel h).clauseCount : ℝ) ≤ 2 * n + 2 * ((p : ℝ) * q) +
      13 * ((p : ℝ) * (Real.sqrt q + 1)) + 25 * ((p : ℝ) * p) := by
  have hU := meLevel_card_le h
  have hA : ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount ≤
      ∑ k : Fin p, (2 * (partVertices h k).length + 13 * ceilSqrt (partVertices h k).length) :=
    Finset.sum_le_sum fun k _ => AMOInd_card_le _
  have hG := GPE2_card_le p
  have hC : ((meLevel h).clauseCount : ℝ) ≤ 2 * n + ∑ k : Fin p,
      (2 * ((partVertices h k).length : ℝ) + 13 * (ceilSqrt (partVertices h k).length : ℝ)) +
      25 * ((p : ℝ) * p) := by
    have := hU.trans (Nat.add_le_add (Nat.add_le_add_left hA _) hG)
    exact_mod_cast this
  have hN : ∑ k : Fin p, ((partVertices h k).length : ℝ) ≤ p * q := by
    calc _ ≤ ∑ _k : Fin p, (q : ℝ) :=
          Finset.sum_le_sum fun k _ => by exact_mod_cast partVertices_length_le h k
      _ = p * q := by simp
  have hS : ∑ k : Fin p, (ceilSqrt (partVertices h k).length : ℝ) ≤ p * (Real.sqrt q + 1) := by
    calc _ ≤ ∑ _k : Fin p, (Real.sqrt q + 1) :=
          Finset.sum_le_sum fun k _ => ceilSqrt_le_sqrt_add_one (partVertices_length_le h k)
      _ = p * (Real.sqrt q + 1) := by simp; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hC
  linarith

/-- INTERNAL: real form of the lower bound: `2n + 2√(2n) ≤ |ME| + p`.
TEXLINE: main.tex:365 -/
theorem meLevel_lower :
    2 * (n : ℝ) + 2 * Real.sqrt (2 * n) ≤ (meLevel h).clauseCount + p := by
  have hL := meLevel_card_ge h
  have hA : ∑ k : Fin p, 2 * (partVertices h k).length ≤
      ∑ k : Fin p, (AMOInd (partVertices h k).length).clauseCount :=
    Finset.sum_le_sum fun k _ => AMOInd_card_ge _
  rw [← Finset.mul_sum] at hA
  have hsq := (two_mul_le_usedVertex_sq h).trans
    (Nat.mul_le_mul (usedVertex_card_le h) (usedVertex_card_le h))
  generalize ∑ k : Fin p, (partVertices h k).length = N at hA hsq
  have h2N : 2 * n + 2 * N ≤ (meLevel h).clauseCount + p := by omega
  have hsqrt : Real.sqrt (2 * n) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((2 * n : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at this; nlinarith
  have : (2 * n + 2 * N : ℝ) ≤ (meLevel h).clauseCount + p := by exact_mod_cast h2N
  linarith

end ME

/-- INTERNAL: `ME n` takes the multipartite branch, by `edge_capacity_proof`. -/
theorem ME_clauseCount_eq (n : ℕ) :
    (ME n).clauseCount = (meLevel (Analysis.edge_capacity_proof n)).clauseCount := by
  unfold ME
  rw [dif_pos (Analysis.edge_capacity_proof n)]

end Formalization7KrapivinSat26Cnf.Analysis.MECC

section
open scoped Filter
open Formalization7KrapivinSat26Cnf Formalization7KrapivinSat26Cnf.Program
  Formalization7KrapivinSat26Cnf.Analysis.MECC

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.multipartite_clauses`; its statement is fixed by the proof charter.
PAPER: main.tex:196, main.tex:365 -/
theorem Formalization7KrapivinSat26Cnf.Analysis.multipartite_clauses_proof (hprior : Prior) : (fun n : ℕ => ((Formalization7KrapivinSat26Cnf.Program.ME n).clauseCount : ℝ) - (2 * (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ)))) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) := by
  refine Asymptotics.IsBigO.of_bound 400 (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have h := Analysis.edge_capacity_proof n
  have hU := meLevel_upper h
  have hL := meLevel_lower h
  rw [← ME_clauseCount_eq] at hU hL
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht2 : (n : ℝ) ^ ((1 : ℝ) / 3) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have ht3 : Real.sqrt (2 * n) = Real.sqrt 2 * t ^ 3 := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (n : ℝ), ht, ← Real.rpow_natCast,
      ← Real.rpow_mul hn0]; norm_num
  have hp : (parts n : ℝ) ≤ t + 2 := by
    rw [Analysis.parts_eq_paper_proof n]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ t by linarith); linarith
  have hq : (partSize n : ℝ) ≤ Real.sqrt 2 * t ^ 2 + 1 := by
    rw [Analysis.partSize_eq_paper_proof n, ht2]
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt 2 * t ^ 2 by positivity); linarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hp0 : (0 : ℝ) ≤ parts n := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ partSize n := Nat.cast_nonneg _
  have hsq : Real.sqrt (partSize n) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hpq : (parts n : ℝ) * partSize n ≤ (t + 2) * (Real.sqrt 2 * t ^ 2 + 1) :=
    mul_le_mul hp hq hq0 (by linarith)
  have hpS : (parts n : ℝ) * (Real.sqrt (partSize n) + 1) ≤ (t + 2) * (2 * t + 1) :=
    mul_le_mul hp (by linarith) (by positivity) (by linarith)
  have hpp : (parts n : ℝ) * parts n ≤ (t + 2) * (t + 2) :=
    mul_le_mul hp hp hp0 (by linarith)
  have hst : Real.sqrt 2 * t ^ 2 ≤ 3 / 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_right hs2 (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ht2, abs_of_nonneg (sq_nonneg t), abs_le]
  constructor
  · nlinarith
  · rw [ht3]
    nlinarith

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · clause sandwich for `meLevel` + explicit sub-encoding bounds; `multipartite_clauses_proof` closed (modulo the cited guard/parameter lemmas)
-/
