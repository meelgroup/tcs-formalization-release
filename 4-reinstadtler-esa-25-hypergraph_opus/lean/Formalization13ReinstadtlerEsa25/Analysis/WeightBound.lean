import Mathlib.Data.Finset.Dedup
import Mathlib.Basic.Real.Basic
import Formalization13ReinstadtlerEsa25.Model.Prior
import Formalization13ReinstadtlerEsa25.Model.Prelude
import Formalization13ReinstadtlerEsa25.Model.Program
import Formalization13ReinstadtlerEsa25.Model.Run
import Formalization13ReinstadtlerEsa25.Meta.ModelClosure

/-!
# Weight bound for SwapSet (Lemma `experiment:swap`, second conjunct)

Proves `Formalization13ReinstadtlerEsa25.Analysis.experiment_swap_weight_proof`: for
positive weights, nonempty hyperedges and `α > 0`, every matching `M'` of `E` satisfies
`W(M') ≤ (1+α)((d-1)/α + d) · W(M)`, where `M` is the SwapSet output at inner enumeration
`Finset.toList` and `d = rank E` (target.tex:698-706, factor at 695 and 751-755).

## Structure

1. *Inner loop.* `Consistent E B` (every entry `B v = some c` has `v ∈ c`, `c ∈ E` and all
   of `c` pointing to `c`) is preserved by accepted insertions, and from a consistent state
   `insertEdge` has the closed form `insertEdge_apply`. Consequently
   `output_insertEdge`: the new matching is `insert g (M \ C)` with `C = conflicts B g`.
2. *Potential.* With `Q(B,P) = ∑_{v ∈ ⋃P} W(B_v)`, the invariant
   `Inv : W(P) ≤ (1+α)·Q(B,P) + (1+α)(d-1)/α · W(M_B)` holds after every prefix of the
   stream, where `P` is the set of comparison edges that have arrived (`step_inv`,
   `fold_inv`). At the end `Q ≤ d·W(M)` (`Q_le_rank`), which gives the bound.

## Departure from the paper

The paper argues with trails of replacement `T(e)`, Claim `claim:weight`
(`W(T(e)) ≤ W(e)/α`) and a proportional charging scheme (target.tex:708-746). This file
does not formalize trails or charges. The potential's `(d-1)/α · W(M)` term absorbs both
the trail weight and the trail charges, and gives the same constant. The paper's
charging text is incomplete as written (it re-attributes only charges at `t ∩ e`, and it
omits comparison edges that were accepted and later displaced); the potential argument
does not depend on that step.

`hne` (nonempty hyperedges) is used in the accepted case, for `|g| ≥ 1` and `d ≥ 1`.
`Prior` is not used.

The inner-loop lemmas (part 1) also give matching validity of the output
(`output_subset` and pairwise disjointness from `Consistent`); they are shared with
`Analysis/MatchingValidity.lean`, which currently proves them separately or not at all.
-/

set_option autoImplicit false

namespace Formalization13ReinstadtlerEsa25.Analysis.SwapWeight

open Formalization13ReinstadtlerEsa25 Program

variable {V : Type*} [DecidableEq V]

/-- Consistency of the best-hyperedge array `B` (the invariant listed in the
`Model/Program.lean` header): an entry `B v = some c` means `v ∈ c`, `c ∈ E`, and every
vertex of `c` points to `c`.
INTERNAL: proof-side invariant; the paper uses it implicitly when it says SwapSet
"removes the conflicting hyperedges at all their vertices".
TEXLINE: target.tex:495-513 -/
def Consistent (E : Finset (Finset V)) (B : State V) : Prop :=
  ∀ v c, B v = some c → v ∈ c ∧ c ∈ E ∧ ∀ u ∈ c, B u = some c

/-- Pointwise effect of the unmatch loop (L10-L11): a fold of `update · u none`
over `l` clears exactly the vertices in `l`.
INTERNAL: list-fold computation for `Program.unmatchAll`.
TEXLINE: target.tex:481-484 -/
theorem unmatch_foldl_apply (l : List V) (B : State V) (x : V) :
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

open Classical in
/-- The state of the inner loop of `insertEdge` after processing the prefix `P` of
the vertex list of `g`, started from `B0`: processed vertices point to `g`, vertices
of a hyperedge met at a processed vertex are cleared, everything else is unchanged.
INTERNAL: loop invariant for the inner loop L8-L14.
TEXLINE: target.tex:479-487 -/
noncomputable def pre (B0 : State V) (g : Finset V) (P : List V) : State V := fun u =>
  if u ∈ P then some g else if ∃ v ∈ P, ∃ c, B0 v = some c ∧ u ∈ c then none else B0 u

/-- INTERNAL: the empty prefix leaves the state unchanged. -/
theorem pre_nil (B0 : State V) (g : Finset V) : pre B0 g [] = B0 := by
  funext u; simp [pre]

/-- The body of the inner loop of `insertEdge` (L9-L14) at enumeration
`Finset.toList`, written as a named function so the fold can be rewritten.
INTERNAL: unfolding aid for `Program.insertEdge`.
TEXLINE: target.tex:479-487 -/
noncomputable def insF (g : Finset V) (B' : State V) (v : V) : State V :=
  let B'' : State V :=
    match B' v with
    | none => B'
    | some c => unmatchAll (fun s : Finset V => s.toList) B' c
  Function.update B'' v (some g)

/-- INTERNAL: `insertEdge` at `Finset.toList` is the fold of `insF`. -/
theorem insertEdge_eq_foldl (B : State V) (g : Finset V) :
    insertEdge (fun s : Finset V => s.toList) B g = g.toList.foldl (insF g) B := rfl

/-- One iteration of the inner loop preserves the prefix description, for a
vertex not processed before and a consistent start state. The case `B_v ≠ ⊥`
uses consistency to see that no previously written `some g` is cleared.
INTERNAL: inductive step of the inner-loop invariant.
TEXLINE: target.tex:479-487 -/
theorem pre_step (E : Finset (Finset V)) (B0 : State V) (hB0 : Consistent E B0)
    (g : Finset V) (P : List V) (v : V) (hv : v ∉ P) :
    insF g (pre B0 g P) v = pre B0 g (P ++ [v]) := by
  unfold insF
  funext u
  by_cases hA : ∃ v' ∈ P, ∃ c, B0 v' = some c ∧ v ∈ c
  · have hSv : pre B0 g P v = none := by simp [pre, hv, hA]
    simp only [hSv]
    by_cases huv : u = v
    · subst huv; simp [pre]
    · rw [Function.update_of_ne huv]
      obtain ⟨v', hv'P, c', hB0v', hvc'⟩ := hA
      have hB0v : B0 v = some c' := ((hB0 v' c' hB0v').2.2 v hvc')
      have key : (∃ x ∈ P ++ [v], ∃ c, B0 x = some c ∧ u ∈ c) ↔
          (∃ x ∈ P, ∃ c, B0 x = some c ∧ u ∈ c) := by
        constructor
        · rintro ⟨x, hx, c, hc, huc⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact ⟨x, hx, c, hc, huc⟩
          · have : x = v := by simpa using hx
            subst this
            rw [hB0v] at hc; cases hc
            exact ⟨v', hv'P, c', hB0v', huc⟩
        · rintro ⟨x, hx, c, hc, huc⟩
          exact ⟨x, List.mem_append_left _ hx, c, hc, huc⟩
      have hmem : (u ∈ P ++ [v]) = (u ∈ P) := by simp [huv]
      simp only [pre, hmem, key]
  · have hSv : pre B0 g P v = B0 v := by simp [pre, hv, hA]
    simp only [hSv]
    cases hB : B0 v with
    | none =>
      by_cases huv : u = v
      · subst huv; simp [pre]
      · simp only
        rw [Function.update_of_ne huv]
        have key : (∃ x ∈ P ++ [v], ∃ c, B0 x = some c ∧ u ∈ c) ↔
            (∃ x ∈ P, ∃ c, B0 x = some c ∧ u ∈ c) := by
          constructor
          · rintro ⟨x, hx, c, hc, huc⟩
            rcases List.mem_append.1 hx with hx | hx
            · exact ⟨x, hx, c, hc, huc⟩
            · have : x = v := by simpa using hx
              subst this
              rw [hB] at hc; cases hc
          · rintro ⟨x, hx, c, hc, huc⟩
            exact ⟨x, List.mem_append_left _ hx, c, hc, huc⟩
        have hmem : (u ∈ P ++ [v]) = (u ∈ P) := by simp [huv]
        simp only [pre, hmem, key]
    | some c =>
      by_cases huv : u = v
      · subst huv; simp [pre]
      · simp only
        rw [Function.update_of_ne huv, unmatchAll, unmatch_foldl_apply]
        have hcons := hB0 v c hB
        have key : (∃ x ∈ P ++ [v], ∃ c', B0 x = some c' ∧ u ∈ c') ↔
            ((∃ x ∈ P, ∃ c', B0 x = some c' ∧ u ∈ c') ∨ u ∈ c) := by
          constructor
          · rintro ⟨x, hx, c', hc, huc⟩
            rcases List.mem_append.1 hx with hx | hx
            · exact Or.inl ⟨x, hx, c', hc, huc⟩
            · have : x = v := by simpa using hx
              subst this
              rw [hB] at hc; cases hc
              exact Or.inr huc
          · rintro (⟨x, hx, c', hc, huc⟩ | huc)
            · exact ⟨x, List.mem_append_left _ hx, c', hc, huc⟩
            · exact ⟨v, by simp, c, hB, huc⟩
        by_cases huP : u ∈ P
        · have huc : u ∉ c := by
            intro huc
            exact hA ⟨u, huP, c, hcons.2.2 u huc, hcons.1⟩
          simp [pre, huP, huc]
        · simp only [Finset.mem_toList]
          have huP' : u ∉ P ++ [v] := by simp [huP, huv]
          simp only [pre, huP, huP', key, ite_false]
          by_cases huc : u ∈ c <;> simp [huc]


/-- INTERNAL: the inner-loop invariant along a duplicate-free vertex list. -/
theorem pre_fold (E : Finset (Finset V)) (B0 : State V) (hB0 : Consistent E B0) (g : Finset V) :
    ∀ (L P : List V), (P ++ L).Nodup →
      L.foldl (insF g) (pre B0 g P) = pre B0 g (P ++ L) := by
  intro L
  induction L with
  | nil => intro P _; simp
  | cons v L ih =>
    intro P hnd
    have hvP : v ∉ P := by
      intro hv
      exact (List.nodup_cons.1 (List.nodup_middle.1 hnd)).1 (List.mem_append_left _ hv)
    rw [List.foldl_cons, pre_step E B0 hB0 g P v hvP]
    have h2 : P ++ [v] ++ L = P ++ v :: L := by simp
    rw [ih (P ++ [v]) (by rw [h2]; exact hnd), h2]

/-- INTERNAL: from a consistent state, `insertEdge` reaches the full-prefix state. -/
theorem insertEdge_eq (E : Finset (Finset V)) (B0 : State V) (hB0 : Consistent E B0)
    (g : Finset V) :
    insertEdge (fun s : Finset V => s.toList) B0 g = pre B0 g g.toList := by
  have h := pre_fold E B0 hB0 g g.toList [] (by simpa using g.nodup_toList)
  rw [pre_nil] at h
  rw [insertEdge_eq_foldl]
  simpa using h

/-- Closed form of an accepted insertion from a consistent state:
`u ↦ if u ∈ g then some g else if u lies in a conflicting hyperedge then none else B0 u`.
INTERNAL: the "closed-form step" obligation listed in the `Model/Program.lean` header.
TEXLINE: target.tex:479-487, 495-513 -/
theorem insertEdge_apply (E : Finset (Finset V)) (B0 : State V) (hB0 : Consistent E B0)
    (g : Finset V) (u : V) :
    insertEdge (fun s : Finset V => s.toList) B0 g u =
      if u ∈ g then some g else if ∃ v ∈ g, ∃ c, B0 v = some c ∧ u ∈ c then none else B0 u := by
  rw [insertEdge_eq E B0 hB0]
  simp only [pre, Finset.mem_toList]

/-- INTERNAL: membership in `conflicts` (L5). -/
theorem mem_conflicts (B : State V) (g c : Finset V) :
    c ∈ conflicts B g ↔ ∃ v ∈ g, B v = some c := by
  simp [conflicts]

/-- INTERNAL: membership in `output` (L18). -/
theorem mem_output [Fintype V] (B : State V) (c : Finset V) :
    c ∈ output B ↔ ∃ u, B u = some c := by
  simp [output]

/-- INTERNAL: an accepted insertion of `g ∈ E` preserves consistency.
TEXLINE: target.tex:495-513 -/
theorem consistent_insertEdge (E : Finset (Finset V)) (B0 : State V) (hB0 : Consistent E B0)
    (g : Finset V) (hgE : g ∈ E) :
    Consistent E (insertEdge (fun s : Finset V => s.toList) B0 g) := by
  intro v c hv
  rw [insertEdge_apply E B0 hB0] at hv
  split_ifs at hv with h1 h2
  · cases hv
    refine ⟨h1, hgE, fun u hu => ?_⟩
    rw [insertEdge_apply E B0 hB0, if_pos hu]
  · obtain ⟨hvc, hcE, hall⟩ := hB0 v c hv
    refine ⟨hvc, hcE, fun u hu => ?_⟩
    have hBu := hall u hu
    have hug : u ∉ g := fun h => h2 ⟨u, h, c, hBu, hvc⟩
    have h2u : ¬∃ x ∈ g, ∃ c', B0 x = some c' ∧ u ∈ c' := by
      rintro ⟨x, hx, c', hBx, huc'⟩
      have := (hB0 x c' hBx).2.2 u huc'
      rw [hBu] at this
      cases this
      exact h2 ⟨x, hx, c, hBx, hvc⟩
    rw [insertEdge_apply E B0 hB0, if_neg hug, if_neg h2u]
    exact hBu

/-- From a consistent state, accepting a nonempty `g` replaces its conflicts by `g`:
`M ← (M \ C) ∪ {g}`.
INTERNAL: matching-level description of L8-L14.
TEXLINE: target.tex:495-513 -/
theorem output_insertEdge [Fintype V] (E : Finset (Finset V)) (B0 : State V)
    (hB0 : Consistent E B0) (g : Finset V) (hg : g.Nonempty) :
    output (insertEdge (fun s : Finset V => s.toList) B0 g) =
      insert g (output B0 \ conflicts B0 g) := by
  ext c
  simp only [mem_output, Finset.mem_insert, Finset.mem_sdiff, mem_conflicts,
    insertEdge_apply E B0 hB0]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with h1 h2
    · cases hu; exact Or.inl rfl
    · refine Or.inr ⟨⟨u, hu⟩, ?_⟩
      rintro ⟨v, hv, hBv⟩
      exact h2 ⟨v, hv, c, hBv, (hB0 u c hu).1⟩
  · rintro (rfl | ⟨⟨u, hu⟩, hnc⟩)
    · obtain ⟨x, hx⟩ := hg
      exact ⟨x, by rw [if_pos hx]⟩
    · refine ⟨u, ?_⟩
      have hug : u ∉ g := fun h => hnc ⟨u, h, hu⟩
      have h2 : ¬∃ v ∈ g, ∃ c', B0 v = some c' ∧ u ∈ c' := by
        rintro ⟨v, hv, c', hBv, huc'⟩
        have := (hB0 v c' hBv).2.2 u huc'
        rw [hu] at this
        cases this
        exact hnc ⟨v, hv, hBv⟩
      rw [if_neg hug, if_neg h2]
      exact hu

/-- INTERNAL: in a consistent state, `g` itself is never a non-conflicting member
of the output (if it were stored, it would conflict with itself). -/
theorem not_mem_output_sdiff [Fintype V] (E : Finset (Finset V)) (B0 : State V)
    (hB0 : Consistent E B0) (g : Finset V) :
    g ∉ output B0 \ conflicts B0 g := by
  rw [Finset.mem_sdiff, mem_output, mem_conflicts]
  rintro ⟨⟨u, hu⟩, hn⟩
  exact hn ⟨u, (hB0 u g hu).1, hu⟩

/-- INTERNAL: conflicting hyperedges are currently in the output. -/
theorem conflicts_subset_output [Fintype V] (B0 : State V) (g : Finset V) :
    conflicts B0 g ⊆ output B0 := by
  intro c hc
  rw [mem_conflicts] at hc
  obtain ⟨v, _, hv⟩ := hc
  exact (mem_output B0 c).2 ⟨v, hv⟩

/-- INTERNAL: the output of a consistent state consists of hyperedges of `E`. -/
theorem output_subset [Fintype V] (E : Finset (Finset V)) (B0 : State V)
    (hB0 : Consistent E B0) : output B0 ⊆ E := by
  intro c hc
  obtain ⟨u, hu⟩ := (mem_output B0 c).1 hc
  exact (hB0 u c hu).2.1


/-- A sum over a `biUnion` is at most the sum of the sums, for nonnegative terms.
INTERNAL: Mathlib has `Finset.sum_biUnion` only for pairwise-disjoint families;
no inequality version was found in the pinned sources. -/
theorem sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq ι] (s : Finset κ)
    (t : κ → Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hf' : ∀ x ∈ s.biUnion t, 0 ≤ f x := fun x hx =>
      hf x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg (fun x hx => hf' x (Finset.mem_inter.1 hx).2)
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [ih hf']

/-- Weight of a best-hyperedge entry: `0` for `⊥` (L3, `W(⊥) := 0`) and `w c` for `c`.
INTERNAL: per-vertex weight used by the potential `Q`. -/
noncomputable def vw (w : Finset V → ℝ) (o : Option (Finset V)) : ℝ := o.elim 0 w

/-- INTERNAL: `vw` at `⊥`. -/
@[simp] theorem vw_none (w : Finset V → ℝ) : vw w (none : Option (Finset V)) = 0 := rfl
/-- INTERNAL: `vw` at a hyperedge. -/
@[simp] theorem vw_some (w : Finset V → ℝ) (c : Finset V) : vw w (some c) = w c := rfl

/-- INTERNAL: entries of a consistent state have nonnegative weight. -/
theorem vw_nonneg (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (B : State V) (hB : Consistent E B) (v : V) : 0 ≤ vw w (B v) := by
  cases h : B v with
  | none => simp
  | some c => simpa using le_of_lt (hw c (hB v c h).2.1)

/-- Per-vertex potential: `Q(B,P) = ∑_{v ∈ ⋃P} W(B_v)`, the weight currently stored
at the vertices covered by the processed part `P` of the comparison matching.
INTERNAL: replaces the paper's charging scheme (target.tex:729-746) by a potential.
TEXLINE: target.tex:729-746 -/
noncomputable def Q (w : Finset V → ℝ) (B : State V) (P : Finset (Finset V)) : ℝ :=
  ∑ v ∈ P.biUnion id, vw w (B v)

/-- INTERNAL: adding a hyperedge disjoint from `⋃P` adds its vertices' entries to `Q`. -/
theorem Q_insert_disjoint (w : Finset V → ℝ) (B : State V) (P : Finset (Finset V))
    (g : Finset V) (hdisj : Disjoint g (P.biUnion id)) :
    Q w B (insert g P) = ∑ v ∈ g, vw w (B v) + Q w B P := by
  unfold Q
  rw [Finset.biUnion_insert]
  exact Finset.sum_union hdisj

/-- `Φ_e = W(C) ≤ ∑_{v ∈ e} W(B_v)`: each conflicting hyperedge is stored at some
vertex of `e`.
INTERNAL: used for a rejected comparison edge (the paper's "charge `W(f)` to the at most
`d` conflicting hyperedges", target.tex:735-739). -/
theorem conflicts_weight_le (E : Finset (Finset V)) (w : Finset V → ℝ)
    (hw : ∀ e ∈ E, 0 < w e) (B : State V) (hB : Consistent E B) (g : Finset V) :
    setWeight w (conflicts B g) ≤ ∑ v ∈ g, vw w (B v) := by
  unfold setWeight conflicts
  refine (sum_biUnion_le_of_nonneg _ _ _ ?_).trans (le_of_eq ?_)
  · intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨v, _, hv⟩ := hc
    rw [Option.mem_toFinset] at hv
    exact le_of_lt (hw c (hB v c (Option.mem_def.1 hv)).2.1)
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    cases h : B v <;> simp

/-- When `g` is accepted, the potential over the old processed set drops by at most
`(d - 1)·W(C)`: a vertex of `g` only gains (`W(B_v) ≤ W(C) ≤ W(g)`), and each conflicting
`c` loses its at most `|c \ g| ≤ d - 1` vertices outside `g`.
INTERNAL: replaces the paper's trail argument (Claim `claim:weight` and the
`d - 1` re-attribution, target.tex:716-746).
TEXLINE: target.tex:716-746 -/
theorem Q_insertEdge_lower [Fintype V] (E : Finset (Finset V)) (w : Finset V → ℝ) (α : ℝ) (hα : 0 < α)
    (hw : ∀ e ∈ E, 0 < w e) (B : State V) (hB : Consistent E B) (g : Finset V)
    (hgE : g ∈ E) (hacc : (1 + α) * setWeight w (conflicts B g) ≤ w g)
    (P : Finset (Finset V)) :
    Q w B P - ((rank E : ℝ) - 1) * setWeight w (conflicts B g) ≤
      Q w (insertEdge (fun s : Finset V => s.toList) B g) P := by
  classical
  set C := conflicts B g with hCdef
  set B' := insertEdge (fun s : Finset V => s.toList) B g with hB'def
  have hCnn : ∀ c ∈ C, 0 ≤ w c := by
    intro c hc
    obtain ⟨x, _, hBx⟩ := (mem_conflicts B g c).1 hc
    exact le_of_lt (hw c (hB x c hBx).2.1)
  have hwC : 0 ≤ setWeight w C := Finset.sum_nonneg hCnn
  have hCg : setWeight w C ≤ w g := by nlinarith [mul_nonneg hα.le hwC]
  let h : V → ℝ := fun v =>
    if v ∉ g ∧ ∃ x ∈ g, ∃ c, B x = some c ∧ v ∈ c then vw w (B v) else 0
  have hh0 : ∀ v, 0 ≤ h v := by
    intro v
    simp only [h]
    split_ifs
    · exact vw_nonneg E w hw B hB v
    · exact le_refl 0
  have hpt : ∀ v, vw w (B v) - h v ≤ vw w (B' v) := by
    intro v
    rw [hB'def, insertEdge_apply E B hB]
    by_cases hvg : v ∈ g
    · have h0 : h v = 0 := if_neg (fun hc => hc.1 hvg)
      rw [h0, sub_zero, if_pos hvg, vw_some]
      cases hBv : B v with
      | none => simpa using le_of_lt (hw g hgE)
      | some c =>
        have hcC : c ∈ C := (mem_conflicts B g c).2 ⟨v, hvg, hBv⟩
        have : w c ≤ setWeight w C := Finset.single_le_sum hCnn hcC
        simp only [vw_some]
        linarith
    · rw [if_neg hvg]
      by_cases hc : ∃ x ∈ g, ∃ c, B x = some c ∧ v ∈ c
      · have h1 : h v = vw w (B v) := if_pos ⟨hvg, hc⟩
        rw [if_pos hc, h1]
        simp
      · have h0 : h v = 0 := if_neg (fun h' => hc h'.2)
        rw [if_neg hc, h0]
        simp
  have hsum : ∑ v ∈ P.biUnion id, h v ≤ ((rank E : ℝ) - 1) * setWeight w C := by
    calc ∑ v ∈ P.biUnion id, h v ≤ ∑ v ∈ (Finset.univ : Finset V), h v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hh0 v)
      _ = ∑ v ∈ C.biUnion (fun c => c \ g), h v := by
          refine (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)).symm
          show (if v ∉ g ∧ ∃ x ∈ g, ∃ c, B x = some c ∧ v ∈ c then vw w (B v) else 0) = 0
          rw [if_neg]
          rintro ⟨hvg, x, hx, c, hBx, hvc⟩
          apply hv
          rw [Finset.mem_biUnion]
          exact ⟨c, (mem_conflicts B g c).2 ⟨x, hx, hBx⟩, Finset.mem_sdiff.2 ⟨hvc, hvg⟩⟩
      _ ≤ ∑ c ∈ C, ∑ v ∈ c \ g, h v :=
          sum_biUnion_le_of_nonneg _ _ _ (fun v _ => hh0 v)
      _ ≤ ∑ c ∈ C, ((rank E : ℝ) - 1) * w c := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          obtain ⟨x, hx, hBx⟩ := (mem_conflicts B g c).1 hc
          obtain ⟨hxc, hcE, hall⟩ := hB x c hBx
          have hin : ∑ v ∈ c \ g, h v = ∑ v ∈ c \ g, w c := by
            refine Finset.sum_congr rfl (fun v hv => ?_)
            obtain ⟨hvc, hvg⟩ := Finset.mem_sdiff.1 hv
            show (if v ∉ g ∧ ∃ x ∈ g, ∃ c, B x = some c ∧ v ∈ c then vw w (B v) else 0) = w c
            rw [if_pos ⟨hvg, x, hx, c, hBx, hvc⟩, hall v hvc, vw_some]
          rw [hin, Finset.sum_const, nsmul_eq_mul]
          have hcard : (c \ g).card + 1 ≤ rank E := by
            have h1 := Finset.card_sdiff_add_card_inter c g
            have h2 : 0 < (c ∩ g).card := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxc, hx⟩⟩
            have h3 : c.card ≤ rank E := Finset.le_sup (f := Finset.card) hcE
            omega
          have hcardR : ((c \ g).card : ℝ) ≤ (rank E : ℝ) - 1 := by
            have : (((c \ g).card + 1 : ℕ) : ℝ) ≤ (rank E : ℝ) := by exact_mod_cast hcard
            push_cast at this
            linarith
          exact mul_le_mul_of_nonneg_right hcardR (le_of_lt (hw c hcE))
      _ = ((rank E : ℝ) - 1) * setWeight w C := by
          rw [setWeight, Finset.mul_sum]
  have hQ : Q w B P - ∑ v ∈ P.biUnion id, h v ≤ Q w B' P := by
    unfold Q
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun v _ => hpt v)
  linarith


section Potential

variable [Fintype V]

/-- The potential invariant: `W(P) ≤ (1+α)·Q(B,P) + (1+α)(d-1)/α · W(M_B)`,
where `P` is the part of the comparison matching whose hyperedges have arrived.
INTERNAL: a single potential in place of trails `T(e)` and proportional charges;
at the end it yields exactly the paper's factor `(1+α)((d-1)/α + d)`.
TEXLINE: target.tex:698-755 -/
def Inv (E : Finset (Finset V)) (w : Finset V → ℝ) (α : ℝ) (B : State V)
    (P : Finset (Finset V)) : Prop :=
  ∑ f ∈ P, w f ≤
    (1 + α) * Q w B P + (1 + α) * (((rank E : ℝ) - 1) / α) * setWeight w (output B)

/-- INTERNAL: accepting `g` changes the matching weight to `W(M) - W(C) + W(g)`. -/
theorem setWeight_insertEdge (E : Finset (Finset V)) (w : Finset V → ℝ) (B : State V)
    (hB : Consistent E B) (g : Finset V) (hg : g.Nonempty) :
    setWeight w (output (insertEdge (fun s : Finset V => s.toList) B g)) =
      w g + setWeight w (output B) - setWeight w (conflicts B g) := by
  unfold setWeight
  rw [output_insertEdge E B hB g hg, Finset.sum_insert (not_mem_output_sdiff E B hB g)]
  have := Finset.sum_sdiff (conflicts_subset_output B g) (f := w)
  linarith

omit [Fintype V] in
/-- INTERNAL: a hyperedge of a matching is disjoint from the union of other members. -/
theorem disjoint_of_matching (E M' : Finset (Finset V)) (hM : IsMatching E M')
    (P : Finset (Finset V)) (hPM : P ⊆ M') (g : Finset V) (hgM : g ∈ M') (hgP : g ∉ P) :
    Disjoint g (P.biUnion id) := by
  rw [Finset.disjoint_biUnion_right]
  intro f hf
  have hne : g ≠ f := fun h => hgP (h ▸ hf)
  exact hM.2 (Finset.mem_coe.2 hgM) (Finset.mem_coe.2 (hPM hf)) hne

/-- One outer iteration (L5-L16) preserves the potential invariant. Rejected `g ∈ M'`:
`W(g) < (1+α)W(C) ≤ (1+α)∑_{v∈g}W(B_v)`. Accepted `g`: the `(d-1)/α·W` term grows by at
least `(d-1)·W(C)`, which pays for the loss in `Q`, and `g ∈ M'` adds `|g|·W(g) ≥ W(g)`.
INTERNAL: replaces the paper's charging scheme; `hne` is used for `|g| ≥ 1` and `d ≥ 1`.
TEXLINE: target.tex:729-746 -/
theorem step_inv (E : Finset (Finset V)) (w : Finset V → ℝ) (α : ℝ) (hα : 0 < α)
    (hw : ∀ e ∈ E, 0 < w e) (hne : ∀ e ∈ E, e.Nonempty) (M' : Finset (Finset V))
    (hM : IsMatching E M') (B : State V) (hB : Consistent E B) (P : Finset (Finset V))
    (hPM : P ⊆ M') (g : Finset V) (hgE : g ∈ E) (hgP : g ∉ P) (hI : Inv E w α B P) :
    Inv E w α (swapStep (fun s : Finset V => s.toList) α w B g)
      (if g ∈ M' then insert g P else P) := by
  have h1α : (0:ℝ) ≤ 1 + α := by linarith
  unfold swapStep
  by_cases hacc : (1 + α) * phi w B g ≤ w g
  · rw [if_pos hacc]
    unfold phi at hacc
    set C := conflicts B g with hCdef
    set B' := insertEdge (fun s : Finset V => s.toList) B g with hB'def
    have hW := setWeight_insertEdge E w B hB g (hne g hgE)
    have hQ := Q_insertEdge_lower E w α hα hw B hB g hgE hacc P
    have hd1 : (1:ℝ) ≤ rank E := by
      have h1 : g.card ≤ rank E := Finset.le_sup (f := Finset.card) hgE
      have h2 : 0 < g.card := Finset.card_pos.2 (hne g hgE)
      exact_mod_cast (by omega : 1 ≤ rank E)
    have hwC : 0 ≤ setWeight w C := Finset.sum_nonneg (fun c hc => by
      obtain ⟨x, _, hBx⟩ := (mem_conflicts B g c).1 hc
      exact le_of_lt (hw c (hB x c hBx).2.1))
    have hk : ((rank E : ℝ) - 1) * setWeight w C ≤
        ((rank E : ℝ) - 1) / α * (w g - setWeight w C) := by
      have hk0 : 0 ≤ ((rank E : ℝ) - 1) / α := div_nonneg (by linarith) hα.le
      have h3 : α * setWeight w C ≤ w g - setWeight w C := by linarith
      calc ((rank E : ℝ) - 1) * setWeight w C
          = ((rank E : ℝ) - 1) / α * (α * setWeight w C) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hk0
    unfold Inv at hI ⊢
    rw [hW]
    have hQ' := mul_le_mul_of_nonneg_left hQ h1α
    have hk' := mul_le_mul_of_nonneg_left hk h1α
    by_cases hgM : g ∈ M'
    · rw [if_pos hgM, Finset.sum_insert hgP,
        Q_insert_disjoint w B' P g (disjoint_of_matching E M' hM P hPM g hgM hgP)]
      have hgsum : w g ≤ ∑ v ∈ g, vw w (B' v) := by
        have h4 : ∑ v ∈ g, vw w (B' v) = ∑ v ∈ g, w g :=
          Finset.sum_congr rfl (fun v hv => by
            rw [hB'def, insertEdge_apply E B hB, if_pos hv, vw_some])
        rw [h4, Finset.sum_const, nsmul_eq_mul]
        have hc : (1:ℝ) ≤ g.card := by exact_mod_cast Finset.card_pos.2 (hne g hgE)
        nlinarith [hw g hgE]
      have hg' := mul_le_mul_of_nonneg_left hgsum h1α
      have hag : 0 ≤ α * w g := mul_nonneg hα.le (hw g hgE).le
      linarith
    · rw [if_neg hgM]
      linarith
  · rw [if_neg hacc]
    rw [not_le] at hacc
    unfold phi at hacc
    by_cases hgM : g ∈ M'
    · rw [if_pos hgM]
      unfold Inv at hI ⊢
      rw [Finset.sum_insert hgP,
        Q_insert_disjoint w B P g (disjoint_of_matching E M' hM P hPM g hgM hgP)]
      have hc := conflicts_weight_le E w hw B hB g
      have hc' := mul_le_mul_of_nonneg_left hc h1α
      linarith
    · rw [if_neg hgM]
      exact hI

/-- INTERNAL: the invariant along the stream, with the processed comparison edges
`P ∪ {f ∈ M' | f ∈ l}`. -/
theorem fold_inv (E : Finset (Finset V)) (w : Finset V → ℝ) (α : ℝ) (hα : 0 < α)
    (hw : ∀ e ∈ E, 0 < w e) (hne : ∀ e ∈ E, e.Nonempty) (M' : Finset (Finset V))
    (hM : IsMatching E M') :
    ∀ (l : List (Finset V)) (B : State V) (P : Finset (Finset V)),
      Consistent E B → P ⊆ M' → l.Nodup → (∀ g ∈ l, g ∈ E) → (∀ g ∈ l, g ∉ P) →
      Inv E w α B P →
      Consistent E (l.foldl (swapStep (fun s : Finset V => s.toList) α w) B) ∧
        Inv E w α (l.foldl (swapStep (fun s : Finset V => s.toList) α w) B)
          (P ∪ M'.filter (· ∈ l)) := by
  intro l
  induction l with
  | nil =>
    intro B P hB _ _ _ _ hI
    simpa using ⟨hB, hI⟩
  | cons g l ih =>
    intro B P hB hPM hnd hE hnP hI
    rw [List.foldl_cons]
    have hgE : g ∈ E := hE g List.mem_cons_self
    have hcons1 : Consistent E (swapStep (fun s : Finset V => s.toList) α w B g) := by
      unfold swapStep
      split_ifs
      · exact consistent_insertEdge E B hB g hgE
      · exact hB
    have hstep := step_inv E w α hα hw hne M' hM B hB P hPM g hgE
      (hnP g List.mem_cons_self) hI
    have hnd' := List.nodup_cons.1 hnd
    have hP1M : (if g ∈ M' then insert g P else P) ⊆ M' := by
      split_ifs with hgM
      · exact Finset.insert_subset hgM hPM
      · exact hPM
    have hnP1 : ∀ g' ∈ l, g' ∉ (if g ∈ M' then insert g P else P) := by
      intro g' hg'
      have h1 : g' ≠ g := fun h => hnd'.1 (h ▸ hg')
      have h2 : g' ∉ P := hnP g' (List.mem_cons_of_mem _ hg')
      split_ifs
      · rw [Finset.mem_insert]
        rintro (h | h)
        · exact h1 h
        · exact h2 h
      · exact h2
    obtain ⟨h1, h2⟩ := ih _ _ hcons1 hP1M hnd'.2
      (fun g' hg' => hE g' (List.mem_cons_of_mem _ hg')) hnP1 hstep
    refine ⟨h1, ?_⟩
    have hset : (if g ∈ M' then insert g P else P) ∪ M'.filter (· ∈ l) =
        P ∪ M'.filter (· ∈ g :: l) := by
      ext f
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
      by_cases hgM : g ∈ M'
      · rw [if_pos hgM, Finset.mem_insert]
        constructor
        · rintro ((h | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨h ▸ hgM, Or.inl h⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, h | h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h1, h2⟩
      · rw [if_neg hgM]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, h | h2⟩)
          · exact Or.inl h
          · exact absurd (h ▸ h1) hgM
          · exact Or.inr ⟨h1, h2⟩
    rw [← hset]
    exact h2

/-- `Q(B,P) ≤ d · W(M_B)`: every stored hyperedge sits at at most `d` vertices.
INTERNAL: the paper's "a survivor has at most `d` charge slots" (target.tex:740-742).
TEXLINE: target.tex:740-742 -/
theorem Q_le_rank (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (B : State V) (hB : Consistent E B) (P : Finset (Finset V)) :
    Q w B P ≤ (rank E : ℝ) * setWeight w (output B) := by
  calc Q w B P ≤ ∑ v ∈ (Finset.univ : Finset V), vw w (B v) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => vw_nonneg E w hw B hB v)
    _ = ∑ v ∈ (output B).biUnion id, vw w (B v) := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)).symm
        cases h : B v with
        | none => simp
        | some c =>
          exfalso
          apply hv
          rw [Finset.mem_biUnion]
          exact ⟨c, (mem_output B c).2 ⟨v, h⟩, (hB v c h).1⟩
    _ ≤ ∑ c ∈ output B, ∑ v ∈ id c, vw w (B v) :=
        sum_biUnion_le_of_nonneg _ _ _ (fun v _ => vw_nonneg E w hw B hB v)
    _ ≤ ∑ c ∈ output B, (rank E : ℝ) * w c := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        obtain ⟨u, hu⟩ := (mem_output B c).1 hc
        obtain ⟨_, hcE, hall⟩ := hB u c hu
        have hin : ∑ v ∈ id c, vw w (B v) = ∑ v ∈ c, w c :=
          Finset.sum_congr rfl (fun v hv => by rw [hall v hv, vw_some])
        rw [hin, Finset.sum_const, nsmul_eq_mul]
        have hcard : (c.card : ℝ) ≤ rank E := by
          exact_mod_cast (Finset.le_sup (f := Finset.card) hcE)
        exact mul_le_mul_of_nonneg_right hcard (le_of_lt (hw c hcE))
    _ = (rank E : ℝ) * setWeight w (output B) := by
        rw [setWeight, Finset.mul_sum]

/-- The weight bound of Lemma `experiment:swap` with the explicit factor
`f(α,d)^{-1} = (1+α)((d-1)/α + d)`: every matching `M'` of `E` has
`W(M') ≤ (1+α)((d-1)/α + d) · W(M)` for the SwapSet output `M`.
PAPER: target.tex:698-706 (with the explicit factor at target.tex:695, 751-755) -/
theorem weight_bound (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (hne : ∀ e ∈ E, e.Nonempty) (α : ℝ) (hα : 0 < α) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) :
    ∀ M' : Finset (Finset V), IsMatching E M' →
      setWeight w M' ≤ (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
        setWeight w (Program.swapSet (fun s : Finset V => s.toList) α w σ) := by
  intro M' hM
  have hcons0 : Consistent E (initState : State V) := by
    intro v c h
    simp [initState] at h
  have hout0 : output (initState : State V) = ∅ := by
    ext c
    simp [mem_output, initState]
  have hinv0 : Inv E w α initState ∅ := by
    simp [Inv, Q, setWeight, hout0]
  obtain ⟨hc, hi⟩ := fold_inv E w α hα hw hne M' hM σ initState ∅ hcons0
    (Finset.empty_subset _) hσ.1 (fun g hg => (hσ.2 g).1 hg) (fun g _ => by simp) hinv0
  have hP : (∅ ∪ M'.filter (· ∈ σ)) = M' := by
    ext f
    simp only [Finset.empty_union, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (hσ.2 f).2 (hM.1 h)⟩⟩
  rw [hP] at hi
  have hQ := Q_le_rank E w hw _ hc M'
  have h1α : (0:ℝ) ≤ 1 + α := by linarith
  have hQ' := mul_le_mul_of_nonneg_left hQ h1α
  unfold Inv at hi
  show ∑ f ∈ M', w f ≤ _ * setWeight w (output (σ.foldl (swapStep (fun s : Finset V => s.toList) α w) initState))
  have hring : (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
      setWeight w (output (σ.foldl (swapStep (fun s : Finset V => s.toList) α w) initState)) =
      (1 + α) * (((rank E : ℝ) - 1) / α) *
        setWeight w (output (σ.foldl (swapStep (fun s : Finset V => s.toList) α w) initState)) +
      (1 + α) * ((rank E : ℝ) *
        setWeight w (output (σ.foldl (swapStep (fun s : Finset V => s.toList) α w) initState))) := by
    ring
  rw [hring]
  linarith

end Potential

end Formalization13ReinstadtlerEsa25.Analysis.SwapWeight

/-- Proof-side owner for `Formalization13ReinstadtlerEsa25.experiment_swap_weight`; its statement is fixed by the proof charter.
PAPER: target.tex:698-706 (explicit factor target.tex:695, 751-755) -/
theorem Formalization13ReinstadtlerEsa25.Analysis.experiment_swap_weight_proof (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (hne : ∀ e ∈ E, e.Nonempty) (α : ℝ) (hα : 0 < α) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) :
    ∀ M' : Finset (Finset V), IsMatching E M' →
      setWeight w M' ≤ (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
        setWeight w (Program.swapSet (fun s : Finset V => s.toList) α w σ) := by
  exact SwapWeight.weight_bound E w hw hne α hα σ hσ

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · potential-function proof (`SwapWeight.step_inv`, `fold_inv`, `Q_le_rank`); no `sorry`
-/

namespace Formalization13ReinstadtlerEsa25.Analysis

/-- Fraction of optimum in target.tex:695. The reciprocal is the
approximation ratio. An empty family already satisfies the weight bound
with zero on both sides and has no positive maximum edge size. -/
theorem fraction_of_optimum (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (hne : ∀ e ∈ E, e.Nonempty) (α : ℝ) (hα : 0 < α) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E) (hE : E.Nonempty) :
    let c := (1 + α) * (((rank E : ℝ) - 1) / α + rank E)
    0 < c⁻¹ ∧ 1 / c⁻¹ = c ∧ ∀ M' : Finset (Finset V), IsMatching E M' →
      c⁻¹ * setWeight w M' ≤ setWeight w (Program.swapSet (fun s => s.toList) α w σ) := by
  obtain ⟨e, he⟩ := hE
  have hd : 1 ≤ rank E := (Nat.succ_le_of_lt (Finset.card_pos.mpr (hne e he))).trans (Finset.le_sup (f := Finset.card) he)
  have hr : (1 : ℝ) ≤ rank E := by exact_mod_cast hd
  have hs : (0 : ℝ) ≤ rank E - 1 := sub_nonneg.mpr hr
  have ht : (0 : ℝ) < rank E := by linarith
  have hp : 0 < (1 + α) * (((rank E : ℝ) - 1) / α + rank E) := by positivity
  refine ⟨inv_pos.mpr hp, by simp, ?_⟩
  intro M' hM
  exact (inv_mul_le_iff₀ hp).mpr (experiment_swap_weight_proof hprior E w hw hne α hα σ hσ M' hM)

end Formalization13ReinstadtlerEsa25.Analysis
namespace Formalization13ReinstadtlerEsa25.Analysis
open Program

/-- Unrestricted streams. Empty edges do not change the program state, so
the same factor controls exactly the nonempty part of any competitor. -/
theorem bound_without_empty_weight (hprior : Prior)
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ e ∈ E, 0 < w e)
    (α : ℝ) (hα : 0 < α) (σ : List (Finset V))
    (hσ : σ.Nodup ∧ ∀ e, e ∈ σ ↔ e ∈ E)
    (M : Finset (Finset V)) (hM : IsMatching E M) :
    setWeight w (M.erase ∅) ≤ (1 + α) * (((rank E : ℝ) - 1) / α + rank E) *
      setWeight w (swapSet (fun s => s.toList) α w σ) := by
  let keep := fun e : Finset V => decide (e ≠ ∅)
  have skip (l : List (Finset V)) (B : State V) :
      (l.filter keep).foldl (swapStep (fun s => s.toList) α w) B =
        l.foldl (swapStep (fun s => s.toList) α w) B := by
    induction l generalizing B with
    | nil => rfl
    | cons e l ih =>
      by_cases he : e = ∅
      · subst e
        simp [keep, swapStep, insertEdge] at *
        exact ih B
      · simp [keep, he] at *
        exact ih _
  have hr : rank (E.erase ∅) = rank E := by
    apply le_antisymm (Finset.sup_mono (Finset.erase_subset _ _))
    apply Finset.sup_le
    intro e he
    by_cases h : e = ∅
    · simp [h]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_erase.mpr ⟨h,he⟩)
  have hs : (σ.filter keep).Nodup ∧ ∀ e, e ∈ σ.filter keep ↔ e ∈ E.erase ∅ := by
    exact ⟨hσ.1.filter _, fun e => by simp [keep, hσ.2, and_comm]⟩
  have h := experiment_swap_weight_proof hprior (E.erase ∅) w
    (fun e he => hw e (Finset.mem_of_mem_erase he))
    (fun e he => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp he).1)
    α hα _ hs (M.erase ∅) ⟨Finset.erase_subset_erase _ hM.1,
      fun _ hx _ hy hne => hM.2 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hne⟩
  rw [hr] at h
  unfold swapSet finalState at h ⊢
  rw [skip] at h
  exact h

end Formalization13ReinstadtlerEsa25.Analysis
