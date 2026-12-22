import Formalization48AssadiStoc25Paths.Model.Prelude
import Formalization48AssadiStoc25Paths.Model.Prior
import Formalization48AssadiStoc25Paths.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Arlib.Probability.CondExpProd
import Arlib.Probability.DisjointCoords
import Arlib.Probability.UnionBound

/-!
# A family excluding small exact DAG covers

For a scale `t ≥ 2^21`, the alternating grid has `4 * t^732` critical routes.
The source interval in `grid_routes` corrects the count in m_edges.tex:43-59.
An integer potential forces every sufficiently cheap walk through the prescribed
clique visits. Expanding walks across cuts handles arbitrary real component weights
and does not require shortcuts to be reachable within the original arcs of a DAG.

For this grid, coloring by the sum of the slopes gives disjoint label pairs
at internal visits within each color. This replaces the rectangle matching
argument of m_edges.tex:934-1052. A single choice of labels controls both crossing
loads and all rank tests. Filtering routes against the global set of extra edges leaves
at least `t^732` endpoint pairs, of which each DAG preserves at most `4 * t^620`.
-/

namespace Formalization48AssadiStoc25Paths.Analysis

open scoped Classical

/-- INTERNAL: Count endpoint pairs at a maximizing member of a finite exact cover.
The finite-distance hypothesis rules out an empty cover.
TEXLINE: m_edges.tex:1159-1165 -/
theorem exists_component_preserving_many_pairs {n g : ℕ}
    {G : WeightedDigraph (Fin n) ℕ} {D : Fin g → WeightedDigraph (Fin n) ℝ}
    (hc : IsExactDAGCover G D) (P : Finset (Fin n × Fin n)) (hne : P.Nonempty)
    (hfin : ∀ z ∈ P, dist (castWeights G) z.1 z.2 ≠ ⊤) :
    ∃ i : Fin g, P.card ≤ g * (P.filter fun z =>
      dist (D i) z.1 z.2 = dist (castWeights G) z.1 z.2).card := by
  have : Nonempty (Fin g) := by
    by_contra! hempty
    obtain ⟨z, hz⟩ := hne
    apply hfin z hz
    rw [← hc.2, iInf_of_isEmpty, sInf_empty]
  let Q (i : Fin g) := P.filter fun z =>
    dist (D i) z.1 z.2 = dist (castWeights G) z.1 z.2
  have hcov : P ⊆ Finset.univ.biUnion Q := by
    intro z hz
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun i => dist (D i) z.1 z.2) Finset.univ_nonempty
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hz, ?_⟩⟩
    rw [← hc.2]
    exact le_antisymm (le_iInf fun j => hmin j (Finset.mem_univ _)) (iInf_le _ i)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (Q i).card) Finset.univ_nonempty
  refine ⟨i, (Finset.card_le_card hcov).trans ?_⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul Finset.univ Q (Q i).card hmax

/-- INTERNAL: Discard paths with at least `cap` incidences. Using a cap of one
removes every path hit by a long shortcut.
TEXLINE: m_edges.tex:1122-1143 -/
theorem discard_high_incidence {α β : Type*} (P : Finset α) (F : Finset β)
    (hit : α → β → Prop) {cap k : ℕ} (hcap : 0 < cap)
    (hload : ∀ e ∈ F, (P.filter fun z => hit z e).card ≤ k * cap) :
    P.card ≤ (P.filter fun z => (F.filter (hit z)).card < cap).card + F.card * k := by
  let keep z := (F.filter (hit z)).card < cap
  let bad := P.filter fun z => ¬ keep z
  have hcount : bad.card * cap ≤ F.card * (k * cap) := by
    apply Finset.card_mul_le_card_mul hit
    · intro z hz
      exact le_of_not_gt (Finset.mem_filter.mp hz).2
    · intro e he
      exact (Finset.card_le_card (Finset.filter_subset_filter (fun z => hit z e)
        (Finset.filter_subset _ _))).trans (hload e he)
  rw [← Nat.mul_assoc] at hcount
  calc
    P.card = (P.filter keep).card + bad.card :=
      (P.card_filter_add_card_filter_not keep).symm
    _ ≤ _ := Nat.add_le_add_left (Nat.le_of_mul_le_mul_right hcount hcap) _

/-- INTERNAL: Compare both real powers in the exclusion with integer powers
of the same construction parameter.
TEXLINE: m_edges.tex:1116-1118,1160-1165 -/
theorem rpow_le_integral_power {m t b d : ℕ} {x : ℝ} (hm : m ≤ t ^ b)
    (hx : 0 ≤ x) (he : (b : ℝ) * x = d) :
    (m : ℝ) ^ x ≤ ((t ^ d : ℕ) : ℝ) := by
  calc
    (m : ℝ) ^ x ≤ ((t : ℝ) ^ b) ^ x :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) hx
    _ = _ := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg t), he, Real.rpow_natCast, Nat.cast_pow]

/-- INTERNAL: Filter the common endpoint family against the *union* of additions.
The two incidence relations include the short or long classification of the edge.
Keeping the bound on the budget until after double counting leaves a factor of `t`.
TEXLINE: m_edges.tex:1116-1143 -/
theorem surviving_endpoint_pairs {α β : Type*} (P : Finset α) (F : Finset β)
    (long short : α → β → Prop) {t : ℕ} (ht : 32 ≤ t)
    (hp : 4 * t ^ 732 ≤ P.card) (hf : F.card ≤ t ^ 731)
    (hl : ∀ e ∈ F, (P.filter fun z => long z e).card ≤ 1)
    (hs : ∀ e ∈ F, (P.filter fun z => short z e).card ≤ 16 * t ^ 114) :
    ∃ S ⊆ P, t ^ 732 ≤ S.card ∧
      ∀ z ∈ S, (∀ e ∈ F, ¬ long z e) ∧ (F.filter (short z)).card < t ^ 114 := by
  let R := P.filter fun z => (F.filter (long z)).card < 1
  let S := R.filter fun z => (F.filter (short z)).card < t ^ 114
  have hR : R ⊆ P := Finset.filter_subset _ _
  have hS : S ⊆ R := Finset.filter_subset _ _
  refine ⟨S, hS.trans hR, ?_, ?_⟩
  · have h₁ : P.card ≤ R.card + F.card * 1 :=
      discard_high_incidence P F long (cap := 1) (k := 1) (by decide) hl
    have ht0 : 0 < t := by omega
    have h₂ : R.card ≤ S.card + F.card * 16 :=
      discard_high_incidence R F short (cap := t ^ 114) (k := 16) (by positivity)
        fun e he => (Finset.card_le_card (Finset.filter_subset_filter _ hR)).trans (hs e he)
    have h₃ : F.card * 32 ≤ t ^ 732 := by
      rw [show 732 = 731 + 1 by rfl, pow_succ]
      exact Nat.mul_le_mul hf ht
    omega
  · intro z hz
    refine ⟨?_, (Finset.mem_filter.mp hz).2⟩
    intro e he hhit
    have hzero : (F.filter (long z)).card < 1 := (Finset.mem_filter.mp (hS hz)).2
    exact Nat.not_le_of_lt hzero (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hhit⟩⟩)

/-- INTERNAL: Acyclicity gives a finite rank increasing on every arc. Two
incomparable vertices can tie, so our comparison test accepts equality only
when the two vertices coincide.
TEXLINE: m_edges.tex:690-705 -/
theorem acyclic_rank {n : ℕ} {H : WeightedDigraph (Fin n) ℝ} (ha : Acyclic H) :
    ∃ ρ : Fin n → Fin n, ∀ u v, H.support.Adj u v → ρ u < ρ v := by
  let pred v := Finset.univ.filter fun u => Relation.TransGen H.support.Adj u v
  have hsize (v : Fin n) : (pred v).card < n := by
    have h : pred v ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ _, ha v⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card h
  refine ⟨fun v => ⟨_, hsize v⟩, ?_⟩
  intro u v huv
  apply Fin.mk_lt_mk.mpr
  apply Finset.card_lt_card
  constructor
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hw).2).tail huv⟩
  · intro h
    have hu : u ∈ pred v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩
    exact ha u (Finset.mem_filter.mp (h hu)).2

/-- INTERNAL: The infimum used by the model measures the same weights
as the natural-valued sum on a construction walk.
TEXLINE: m_edges.tex:604 -/
theorem walk_cost_nat {V : Type} (G : WeightedDigraph V ℕ) {s t : V} :
    letI := G.quiver
    ∀ p : Quiver.Path s t,
      p.addWeightOfEPs (castWeights G).w = ((p.addWeightOfEPs G.w : ℕ) : ℝ) := by
  let _ := G.quiver
  intro p
  induction p with
  | nil => rw [Quiver.Path.addWeightOfEPs_nil, Quiver.Path.addWeightOfEPs_nil, Nat.cast_zero]
  | cons p e ih =>
    rw [Quiver.Path.addWeightOfEPs_cons, Quiver.Path.addWeightOfEPs_cons, ih, Nat.cast_add]
    rfl

/-- INTERNAL: Every finite upper bound on the original distance is
realized or improved by an original walk, by discreteness of the weights.
TEXLINE: m_edges.tex:1149-1159 -/
theorem original_walk_le {V : Type} (G : WeightedDigraph V ℕ) {s t : V} {r : ℝ}
    (h : dist (castWeights G) s t ≤ (r : EReal)) :
    letI := G.quiver
    ∃ p : Quiver.Path s t, ((p.addWeightOfEPs G.w : ℕ) : ℝ) ≤ r := by
  let _ := G.quiver
  change (⨅ p : Quiver.Path s t, ((p.addWeightOfEPs (castWeights G).w : ℝ) : EReal)) ≤
    (r : EReal) at h
  have hr : 0 ≤ r := by
    apply EReal.coe_le_coe_iff.mp
    refine le_trans ?_ h
    apply le_iInf
    intro p
    rw [walk_cost_nat G p]
    exact EReal.coe_le_coe_iff.mpr (Nat.cast_nonneg _)
  have hlt := h.trans_lt (EReal.coe_lt_coe_iff.mpr (Nat.lt_floor_add_one r))
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hlt
  rw [walk_cost_nat G p, EReal.coe_lt_coe_iff, ← Nat.cast_succ, Nat.cast_lt] at hp
  exact ⟨p, (Nat.cast_le.mpr (Nat.le_of_lt_succ hp)).trans (Nat.floor_le hr)⟩

/-- INTERNAL: Split a walk at an actual arc leaving a cut. The two remaining
walks have exactly the costs needed for the expansion argument.
TEXLINE: m_edges.tex:1149-1159 -/
theorem split_walk_cut {V : Type} (H : WeightedDigraph V ℝ) (U : Set V) {s t : V}
    (hs : s ∈ U) (ht : t ∉ U) :
    letI := H.quiver
    ∀ p : Quiver.Path s t, ∃ u v, u ∈ U ∧ v ∉ U ∧ H.support.Adj u v ∧
      ∃ (a : Quiver.Path s u) (b : Quiver.Path v t),
        p.addWeightOfEPs H.w = a.addWeightOfEPs H.w + H.w u v + b.addWeightOfEPs H.w := by
  let _ := H.quiver
  intro p
  induction p with
  | nil => exact (ht hs).elim
  | @cons u v p e ih =>
    by_cases hu : u ∈ U
    · refine ⟨u, v, hu, ht, e.down, p, .nil, ?_⟩
      rw [Quiver.Path.addWeightOfEPs_cons, Quiver.Path.addWeightOfEPs_nil, add_zero]
    · obtain ⟨x, y, hx, hy, hxy, a, b, h⟩ := ih hu
      refine ⟨x, y, hx, hy, hxy, a, b.cons e, ?_⟩
      rw [Quiver.Path.addWeightOfEPs_cons, h, Quiver.Path.addWeightOfEPs_cons, add_assoc]

/-- INTERNAL: An original walk through the two endpoints of a candidate
shortcut in order, of total cost at most the critical path cost.
TEXLINE: m_edges.tex:919-924 -/
def forward_segment {V : Type} (G : WeightedDigraph V ℕ) (z : V × V) (d : ℕ)
    (e : V × V) : Prop :=
  letI := G.quiver
  ∃ (a : Quiver.Path z.1 e.1) (b : Quiver.Path e.1 e.2) (c : Quiver.Path e.2 z.2),
    a.addWeightOfEPs G.w + b.addWeightOfEPs G.w + c.addWeightOfEPs G.w ≤ d

/-- INTERNAL: Expand a walk of a single component under pointwise distance
domination. This applies to individual arcs too, even with arbitrary real weights.
TEXLINE: main.tex:180-184 -/
theorem cover_walk_expansion {V : Type} {G : WeightedDigraph V ℕ} {H : WeightedDigraph V ℝ}
    (hdom : ∀ u v, dist (castWeights G) u v ≤ dist H u v) {u v : V} :
    letI := H.quiver
    ∀ p : Quiver.Path u v, let r := p.addWeightOfEPs H.w
    letI := G.quiver
    ∃ q : Quiver.Path u v, ((q.addWeightOfEPs G.w : ℕ) : ℝ) ≤ r := by
  intro p
  apply original_walk_le
  exact (hdom u v).trans (iInf_le _ p)

/-- INTERNAL: A component preserving a critical pair crosses every separating
cut by an arc whose endpoints occur in order on an original walk of cost at
most `d`. Taking a walk within one unit of the infimum avoids any assumption
that a minimum over component walks is attained.
TEXLINE: m_edges.tex:1149-1159 -/
theorem crossing_of_exact {V : Type} {G : WeightedDigraph V ℕ} {H : WeightedDigraph V ℝ}
    (hdom : ∀ u v, dist (castWeights G) u v ≤ dist H u v)
    {z : V × V} {d : ℕ} (hd : dist (castWeights G) z.1 z.2 ≤ ((d : ℝ) : EReal))
    (heq : dist H z.1 z.2 = dist (castWeights G) z.1 z.2)
    (U : Set V) (hs : z.1 ∈ U) (ht : z.2 ∉ U) :
    ∃ u v, u ∈ U ∧ v ∉ U ∧ H.support.Adj u v ∧ forward_segment G z d (u, v) := by
  let _ := H.quiver
  have hlt : dist H z.1 z.2 < (((d : ℝ) + 1) : ℝ) := by
    rw [heq]
    exact hd.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one _))
  unfold dist at hlt
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hlt
  obtain ⟨u, v, hu, hv, huv, a, b, hcost⟩ := split_walk_cut H U hs ht p
  refine ⟨u, v, hu, hv, huv, ?_⟩
  let e : @Quiver.Hom V H.quiver u v := ⟨huv⟩
  obtain ⟨x, hx⟩ := cover_walk_expansion hdom a
  obtain ⟨y, hy⟩ := cover_walk_expansion hdom (Quiver.Path.nil.cons e)
  obtain ⟨w, hw⟩ := cover_walk_expansion hdom b
  rw [Quiver.Path.addWeightOfEPs_cons, Quiver.Path.addWeightOfEPs_nil, zero_add] at hy
  rw [EReal.coe_lt_coe_iff, hcost] at hp
  have hsum := (add_le_add (add_le_add hx hy) hw).trans_lt hp
  rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_succ, Nat.cast_lt] at hsum
  exact ⟨x, y, w, Nat.le_of_lt_succ hsum⟩

/-- INTERNAL: A strict forward incidence is classified by whether it
advances one layer. A nonedge with no such segment contributes to neither count.
TEXLINE: m_edges.tex:731-742,919-924 -/
def critical_incidence {V : Type} (G : WeightedDigraph V ℕ) (level : V → ℕ)
    (cost : V × V → ℕ) (short : Prop) (z e : V × V) : Prop :=
  e.1 ≠ e.2 ∧ forward_segment G z (cost z) e ∧ (level e.2 = level e.1 + 1 ↔ short)

/-- INTERNAL: The cut immediately after entry to the tested clique.
TEXLINE: m_edges.tex:768-772 -/
def center_cut {V : Type} (level : V → ℕ) (j : ℕ) (entry : V) : Set V :=
  {x | level x < j ∨ x = entry}

/-- INTERNAL: A failed test requires distinct labels and no strict increase.
TEXLINE: m_edges.tex:768-772,961-982 -/
noncomputable def failed_centers {n : ℕ} (J : Finset ℕ) (test : ℕ → Fin n × Fin n)
    (ρ : Fin n → Fin n) : Finset ℕ :=
  J.filter fun j => (test j).1 ≠ (test j).2 ∧ ¬ ρ (test j).1 < ρ (test j).2

/-- INTERNAL: Local consequence required of unique shortest routes. At a
nontrivial center, every original arc crossing the cut on a minimum route
is the internal edge from entry to exit.
TEXLINE: m_edges.tex:649-667,768-772 -/
def critical_cut {V : Type} (G : WeightedDigraph V ℕ) (level : V → ℕ)
    (z : V × V) (d j : ℕ) (a : V × V) : Prop :=
  a.1 ≠ a.2 →
    let U := center_cut level j a.1
    level a.1 = j ∧ z.1 ∈ U ∧ z.2 ∉ U ∧
    ∀ u v, u ∈ U → v ∉ U → G.support.Adj u v → forward_segment G z d (u, v) →
      (u, v) = a

/-- INTERNAL: Every failed comparison has an adjacent short incidence.
A single short shortcut has only two adjacent levels, even when the set of
shortcuts is chosen after the labels. No original-arc reachability in the
component is required.
TEXLINE: m_edges.tex:961-982,1148-1159 -/
theorem few_spoiled_centers {n : ℕ} {G : WeightedDigraph (Fin n) ℕ}
    {H : WeightedDigraph (Fin n) ℝ} {F : Finset (Fin n × Fin n)}
    {level : Fin n → ℕ} {cost : Fin n × Fin n → ℕ} {z : Fin n × Fin n}
    {J : Finset ℕ} {test : ℕ → Fin n × Fin n} {ρ : Fin n → Fin n}
    (hd : dist (castWeights G) z.1 z.2 ≤ ((cost z : ℝ) : EReal))
    (hcut : ∀ j ∈ J, critical_cut G level z (cost z) j (test j))
    (hdom : ∀ u v, dist (castWeights G) u v ≤ dist H u v)
    (heq : dist H z.1 z.2 = dist (castWeights G) z.1 z.2)
    (hrank : ∀ u v, H.support.Adj u v → ρ u < ρ v)
    (hextra : ∀ u v, H.support.Adj u v → ¬ G.support.Adj u v → (u, v) ∈ F)
    (hl : ∀ e ∈ F, ¬ critical_incidence G level cost False z e) :
    (failed_centers J test ρ).card ≤
      (F.filter (critical_incidence G level cost True z)).card * 2 := by
  let S := F.filter (critical_incidence G level cost True z)
  let ends (e : Fin n × Fin n) : Finset ℕ := {level e.1, level e.2}
  have hsub : failed_centers J test ρ ⊆ S.biUnion ends := by
    intro j hj
    obtain ⟨hjJ, hne, hfail⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlevel, hstart, hfinish, harc⟩ := hcut j hjJ hne
    obtain ⟨u, v, hu, hv, huv, hseg⟩ :=
      crossing_of_exact hdom hd heq _ hstart hfinish
    have hnot : ¬ G.support.Adj u v := by
      intro he
      have htest := harc u v hu hv he hseg
      apply hfail
      rw [← htest]
      exact hrank u v huv
    have hF := hextra u v huv hnot
    have hdiff : u ≠ v := fun h => hv (h ▸ hu)
    have hadj : level v = level u + 1 := by
      by_contra h
      exact hl _ hF ⟨hdiff, hseg, iff_false_intro h⟩
    have hS : (u, v) ∈ S := Finset.mem_filter.mpr
      ⟨hF, hdiff, hseg, iff_true_intro hadj⟩
    refine Finset.mem_biUnion.mpr ⟨(u, v), hS, ?_⟩
    have hlow : level u ≤ j := by
      rcases hu with h | h
      · exact h.le
      · exact (congrArg level h).trans hlevel |>.le
    have hhigh : j ≤ level v := le_of_not_gt fun h => hv (Or.inl h)
    simp only [ends, Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul S ends 2 fun _ _ => Finset.card_le_two)

/-- INTERNAL: Fixed tests for monochromatic subsets, before any shortcuts are
selected. The slope-sum coloring replaces the rectangle matching
argument. Its full color factor is charged in `rank_color_bound`.
TEXLINE: m_edges.tex:934-982,993-1052 -/
def rank_obstruction {n : ℕ} (P : Finset (Fin n × Fin n)) (J : Finset ℕ)
    (test : Fin n × Fin n → ℕ → Fin n × Fin n) (color : Fin n × Fin n → ℕ)
    (K : ℕ) : Prop :=
  ∀ (ρ : Fin n → Fin n) (c : ℕ) (T : Finset (Fin n × Fin n)), T ⊆ P →
    T.card = K → (∀ z ∈ T, color z = c) →
      T.card * J.card < 8 * ∑ z ∈ T, (failed_centers J (test z) ρ).card

/-- INTERNAL: Recover the global capacity with the entire number of colors.
Each rank function is fixed while testing every subset of size `K`.
TEXLINE: m_edges.tex:1033-1052 -/
theorem rank_color_bound {n K C b : ℕ} {P Q : Finset (Fin n × Fin n)}
    {J : Finset ℕ} {test : Fin n × Fin n → ℕ → Fin n × Fin n}
    {color : Fin n × Fin n → ℕ} {ρ : Fin n → Fin n}
    (hobs : rank_obstruction P J test color K)
    (hcol : ∀ z ∈ P, color z < C) (hsize : 8 * b ≤ J.card)
    (hsub : Q ⊆ P) (hfew : ∀ z ∈ Q, (failed_centers J (test z) ρ).card ≤ b) :
    Q.card ≤ K * C := by
  have hmap : ∀ z ∈ Q, color z ∈ Finset.range C :=
    fun z hz => Finset.mem_range.mpr (hcol z (hsub hz))
  suffices h : Q.card ≤ K * (Finset.range C).card by simpa using h
  apply Finset.card_le_mul_card_image_of_maps_to hmap
  intro c _
  by_contra! h
  obtain ⟨T, ht, hK⟩ := Finset.exists_subset_card_eq h.le
  have hT : T ⊆ Q := ht.trans (Finset.filter_subset _ _)
  have hbad := hobs ρ c T (hT.trans hsub) hK fun z hz => (Finset.mem_filter.mp (ht hz)).2
  have hsum : (∑ z ∈ T, (failed_centers J (test z) ρ).card) ≤ T.card * b :=
    T.sum_le_card_nsmul _ _ fun z hz => hfew z (hT hz)
  apply hbad.not_ge
  calc
    _ ≤ 8 * (T.card * b) := Nat.mul_le_mul_left _ hsum
    _ = T.card * (8 * b) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hsize

/-- INTERNAL: Expose the union and difference in the model before
specializing the vertex type to a finite interval.
TEXLINE: main.tex:169-174 -/
theorem mem_extra_iff {V : Type} [Fintype V] {g : ℕ} {G : WeightedDigraph V ℕ}
    {D : Fin g → WeightedDigraph V ℝ} {e : V × V} :
    e ∈ extra G D ↔ (∃ i, e ∈ edges (D i)) ∧ e ∉ edges G := by
  simp only [extra, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- INTERNAL: Deterministic exclusion on the integral scales with ℓ = t^120,
r = 2t^123 and c = t^9. The hypotheses describe a single realization of
the lift independently of any cover. All nonedges are eligible for counting.
TEXLINE: m_edges.tex:1108-1166 -/
theorem integral_cover_exclusion {t n : ℕ} (ht : 32 ≤ t) (hn : n ≤ t ^ 666)
    {G : WeightedDigraph (Fin n) ℕ} (hm : (edges G).card ≤ t ^ 730)
    {P : Finset (Fin n × Fin n)} {J : Finset ℕ}
    {level : Fin n → ℕ} {cost color : Fin n × Fin n → ℕ}
    {test : Fin n × Fin n → ℕ → Fin n × Fin n}
    (hp : 4 * t ^ 732 ≤ P.card)
    (hd : ∀ z ∈ P, dist (castWeights G) z.1 z.2 ≤ ((cost z : ℝ) : EReal))
    (hl : ∀ e ∉ edges G, (P.filter fun z => critical_incidence G level cost False z e).card ≤ 1)
    (hs : ∀ e ∉ edges G,
      (P.filter fun z => critical_incidence G level cost True z e).card ≤ 16 * t ^ 114)
    (hcut : ∀ z ∈ P, ∀ j ∈ J, critical_cut G level z (cost z) j (test z j))
    (hcol : ∀ z ∈ P, color z < 4 * t ^ 123)
    (hJ : 8 * (t ^ 114 * 2) ≤ J.card)
    (hobs : rank_obstruction P J test color (t ^ 497))
    (g : ℕ) (D : Fin g → WeightedDigraph (Fin n) ℝ) (hc : IsExactDAGCover G D)
    (hg : (g : ℝ) < 1 * (n : ℝ) ^ (1 / 6 : ℝ)) :
    ((edges G).card : ℝ) ^ (1 + (1 / 730 : ℝ)) < ((extra G D).card : ℝ) := by
  by_contra! hbudget
  have hb : (extra G D).card ≤ t ^ 731 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hbudget.trans (rpow_le_integral_power hm (by norm_num) (by norm_num))
  have hnG (e) (he : e ∈ extra G D) : e ∉ edges G := (mem_extra_iff.mp he).2
  obtain ⟨S, hS, hlarge, hkeep⟩ := surviving_endpoint_pairs P (extra G D)
    (critical_incidence G level cost False) (critical_incidence G level cost True)
    ht hp hb (fun e he => hl e (hnG e he)) (fun e he => hs e (hnG e he))
  have ht0 : 0 < t := by omega
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hlarge)
  obtain ⟨i, hi⟩ := exists_component_preserving_many_pairs hc S hne
    fun z hz => ((hd z (hS hz)).trans_lt (EReal.coe_lt_top _)).ne
  obtain ⟨ρ, hrank⟩ := acyclic_rank (hc.1 i)
  have hdom (u v) : dist (castWeights G) u v ≤ dist (D i) u v := by
    rw [← hc.2]
    exact iInf_le _ i
  have hextra (u v) (he : (D i).support.Adj u v) (hno : ¬ G.support.Adj u v) :
      (u, v) ∈ extra G D := by
    exact mem_extra_iff.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩,
      fun h => hno (Finset.mem_filter.mp h).2⟩
  let Q := S.filter fun z => dist (D i) z.1 z.2 = dist (castWeights G) z.1 z.2
  have hQ : Q.card ≤ t ^ 497 * (4 * t ^ 123) := by
    apply rank_color_bound (ρ := ρ) hobs hcol hJ ((Finset.filter_subset _ _).trans hS)
    intro z hz
    obtain ⟨hzS, heq⟩ := Finset.mem_filter.mp hz
    obtain ⟨havoid, hfew⟩ := hkeep z hzS
    exact (few_spoiled_centers (hd z (hS hzS)) (hcut z (hS hzS)) hdom heq
      hrank hextra havoid).trans (Nat.mul_le_mul_right 2 hfew.le)
  rw [one_mul] at hg
  have hg' : g ≤ t ^ 111 := Nat.cast_le (α := ℝ) |>.mp
    (hg.le.trans (rpow_le_integral_power hn (by norm_num) (by norm_num)))
  have hsmall : g * Q.card < t ^ 732 := by
    calc
      _ ≤ t ^ 111 * (t ^ 497 * (4 * t ^ 123)) := Nat.mul_le_mul hg' hQ
      _ = t ^ 731 * 4 := by
        rw [Nat.mul_comm 4, ← Nat.mul_assoc, ← Nat.mul_assoc,
          ← pow_add, ← pow_add]
      _ < t ^ 731 * t := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = t ^ 732 := by rw [show 732 = 731 + 1 by rfl, pow_succ t 731]
  exact hsmall.not_ge (hlarge.trans hi)

/-- INTERNAL: The two base source/slope pairs. Slopes use zero-based
indices, so the actual increments start at one.
TEXLINE: m_edges.tex:43-59,207-219 -/
abbrev GridRoute := (ℕ × ℕ) × (ℕ × ℕ)

/-- INTERNAL: Zero-based product layer. The first coordinate advances
on the first crossing of a round and the second on the next crossing.
TEXLINE: m_edges.tex:207-219 -/
def grid_position (p : GridRoute) (j : ℕ) : ℕ × ℕ :=
  (p.1.1 + ((j + 1) / 2) * (p.1.2 + 1), p.2.1 + (j / 2) * (p.2.2 + 1))

/-- INTERNAL: Recover a source and slope from two different base layers.
TEXLINE: m_edges.tex:43-59 -/
theorem affine_recovery {a b x y i j : ℕ} (hij : i < j)
    (hi : a + i * (x + 1) = b + i * (y + 1))
    (hj : a + j * (x + 1) = b + j * (y + 1)) : (a, x) = (b, y) := by
  have h : (j - i) * (x + 1) = (j - i) * (y + 1) := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have he := Nat.mul_left_cancel (by omega : 0 < j - i) h
  have hxy : x = y := by omega
  subst y
  exact Prod.ext (Nat.add_right_cancel hi) rfl

/-- INTERNAL: Two positions determine a route if they are separated by
at least two crossings. For one crossing the same holds within a fixed
slope-sum color, in either orientation.
TEXLINE: m_edges.tex:252-260,440-450 -/
theorem grid_recovery {p q : GridRoute} {i j : ℕ} (hij : i < j)
    (hi : grid_position p i = grid_position q i)
    (hj : grid_position p j = grid_position q j)
    (h : i + 1 < j ∨ p.1.2 + p.2.2 = q.1.2 + q.2.2) : p = q := by
  obtain ⟨hi₁, hi₂⟩ := Prod.mk.inj hi
  obtain ⟨hj₁, hj₂⟩ := Prod.mk.inj hj
  have h₁ (a : (i + 1) / 2 < (j + 1) / 2) : p.1 = q.1 :=
    affine_recovery a hi₁ hj₁
  have h₂ (a : i / 2 < j / 2) : p.2 = q.2 :=
    affine_recovery a hi₂ hj₂
  rcases h with hgap | hsum
  · exact Prod.ext (h₁ (by omega)) (h₂ (by omega))
  by_cases a : (i + 1) / 2 < (j + 1) / 2
  · have he := h₁ a
    rw [he] at hsum
    have hs : p.2.2 = q.2.2 := by omega
    rw [hs] at hi₂
    exact Prod.ext he (Prod.ext (Nat.add_right_cancel hi₂) hs)
  · have he := h₂ (by omega)
    rw [he] at hsum
    have hs : p.1.2 = q.1.2 := by omega
    rw [hs] at hi₁
    exact Prod.ext (Prod.ext (Nat.add_right_cancel hi₁) hs) he

/-- INTERNAL: Candidate witnesses for short incidences are crossings
immediately before the tail or immediately after the head.
TEXLINE: m_edges.tex:1077-1094 -/
noncomputable def boundary_neighbors {n : ℕ} (G : WeightedDigraph (Fin n) ℕ)
    (level : Fin n → ℕ) (e : Fin n × Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun w => G.support.Adj w e.1 ∧ level w + 1 = level e.1) ∪
  (Finset.univ.filter fun w => G.support.Adj e.2 w ∧ level e.2 + 1 = level w)

/-- INTERNAL: Project an ordered segment of a lifted critical route onto
its grid positions. For a one-layer nonedge, one endpoint differs from
the actual crossing, so a neighboring crossing witnesses that endpoint.
TEXLINE: m_edges.tex:609-618,1077-1094 -/
def grid_projection {n : ℕ} (G : WeightedDigraph (Fin n) ℕ)
    (level : Fin n → ℕ) (xy : Fin n → ℕ × ℕ) (z : Fin n × Fin n)
    (d : ℕ) (p : GridRoute) : Prop :=
  ∀ e ∉ edges G, e.1 ≠ e.2 → forward_segment G z d e →
    level e.1 < level e.2 ∧ grid_position p (level e.1) = xy e.1 ∧
    grid_position p (level e.2) = xy e.2 ∧
    (level e.2 = level e.1 + 1 → ∃ w ∈ boundary_neighbors G level e,
      grid_position p (level w) = xy w)

/-- INTERNAL: A long incidence determines both slopes directly. At a short
incidence it suffices to specify one neighboring crossing, which gives a
second position two layers away. The two directions include the endpoint cases.
TEXLINE: m_edges.tex:754-760,1077-1104 -/
theorem grid_incidence_bounds {n : ℕ} {G : WeightedDigraph (Fin n) ℕ}
    {level : Fin n → ℕ} {xy : Fin n → ℕ × ℕ} {cost : Fin n × Fin n → ℕ}
    {route : Fin n × Fin n → GridRoute} {P : Finset (Fin n × Fin n)}
    (hinj : Set.InjOn route ↑P)
    (hproj : ∀ z ∈ P, grid_projection G level xy z (cost z) (route z))
    (e : Fin n × Fin n) (he : e ∉ edges G) :
    (P.filter fun z => critical_incidence G level cost False z e).card ≤ 1 ∧
    (P.filter fun z => critical_incidence G level cost True z e).card ≤
      (boundary_neighbors G level e).card := by
  constructor
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haP, hne, haSeg, hl⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbP, _, hbSeg, _⟩ := Finset.mem_filter.mp hb
    obtain ⟨hlt, ha₁, ha₂, _⟩ := hproj a haP e he hne haSeg
    obtain ⟨_, hb₁, hb₂, _⟩ := hproj b hbP e he hne hbSeg
    have hgap : level e.2 ≠ level e.1 + 1 := hl.mp
    exact hinj haP hbP (grid_recovery hlt (ha₁.trans hb₁.symm)
      (ha₂.trans hb₂.symm) (.inl (by omega)))
  let S := P.filter fun z => critical_incidence G level cost True z e
  let A (w : Fin n) := S.filter fun z => grid_position (route z) (level w) = xy w
  have hsub : S ⊆ (boundary_neighbors G level e).biUnion A := by
    intro z hz
    obtain ⟨hzP, hne, hseg, hs⟩ := Finset.mem_filter.mp hz
    obtain ⟨w, hw, hpos⟩ := (hproj z hzP e he hne hseg).2.2.2 (hs.mpr trivial)
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hz, hpos⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  suffices h : ((boundary_neighbors G level e).biUnion A).card ≤
      (boundary_neighbors G level e).card * 1 by simpa using h
  apply Finset.card_biUnion_le_card_mul
  intro w hw
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haS, hwa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hwb⟩ := Finset.mem_filter.mp hb
  obtain ⟨haP, hne, haSeg, _⟩ := Finset.mem_filter.mp haS
  obtain ⟨hbP, _, hbSeg, _⟩ := Finset.mem_filter.mp hbS
  obtain ⟨hlt, ha₁, ha₂, _⟩ := hproj a haP e he hne haSeg
  obtain ⟨_, hb₁, hb₂, _⟩ := hproj b hbP e he hne hbSeg
  apply hinj haP hbP
  rcases Finset.mem_union.mp hw with hw | hw
  · have hprev : level w + 1 = level e.1 := (Finset.mem_filter.mp hw).2.2
    exact grid_recovery (by omega) (hwa.trans hwb.symm) (ha₂.trans hb₂.symm) (.inl (by omega))
  · have hnext : level e.2 + 1 = level w := (Finset.mem_filter.mp hw).2.2
    exact grid_recovery (by omega) (ha₁.trans hb₁.symm) (hwa.trans hwb.symm) (.inl (by omega))

/-- INTERNAL: Corrected integral source interval. At base order and path
parameter 64 the printed interval has two sources and eight slopes, giving
16 paths. Here the source count is t^243 and the slope count is 2t^123.
TEXLINE: m_edges.tex:43-59,1108-1116 -/
def grid_routes (t : ℕ) : Finset GridRoute :=
  let base := Finset.range (t ^ 243) ×ˢ Finset.range (2 * t ^ 123)
  base ×ˢ base

/-- INTERNAL: Count the ordered pairs of corrected base paths.
TEXLINE: m_edges.tex:241-251 -/
theorem grid_route_count (t : ℕ) : (grid_routes t).card = 4 * t ^ 732 := by
  simp only [grid_routes, Finset.card_product, Finset.card_range]
  rw [Nat.mul_left_comm (t ^ 243), ← pow_add, Nat.mul_mul_mul_comm, ← pow_add]

/-- INTERNAL: Product sites with exactly 2ℓ−1 layers and width b/ℓ
in each base direction.
TEXLINE: m_edges.tex:207-219 -/
abbrev GridSite (t : ℕ) :=
  Fin (2 * t ^ 120 - 1) × Fin (4 * t ^ 243) × Fin (4 * t ^ 243)

/-- INTERNAL: A site and its label in the bidirectional clique.
TEXLINE: m_edges.tex:599-604 -/
abbrev GridVertex (t : ℕ) := GridSite t × Fin (t ^ 9)

/-- INTERNAL: One pair of labels per ordered site pair, shared by all
routes through the crossing. Values on unused pairs have no effect.
TEXLINE: m_edges.tex:602-603 -/
abbrev GridLabels (t : ℕ) := GridSite t → GridSite t → Fin (t ^ 9) × Fin (t ^ 9)

/-- INTERNAL: The final order used to index the vertices of the lift.
TEXLINE: m_edges.tex:1112-1116 -/
abbrev lift_order (t : ℕ) := Fintype.card (GridVertex t)

/-- INTERNAL: Decode the common vertex set of the graph and every cover.
TEXLINE: main.tex:169-174 -/
noncomputable def grid_decode (t : ℕ) : Fin (lift_order t) ≃ GridVertex t :=
  (Fintype.equivFin _).symm

/-- INTERNAL: Read off the two spatial coordinates.
TEXLINE: m_edges.tex:207-219 -/
def grid_xy {t : ℕ} (a : GridSite t) : ℕ × ℕ := (a.2.1.val, a.2.2.val)

/-- INTERNAL: The magnitude of an alternating crossing.
TEXLINE: m_edges.tex:220-232 -/
def grid_delta {t : ℕ} (a b : GridSite t) : ℕ :=
  (b.2.1.val - a.2.1.val) + (b.2.2.val - a.2.2.val)

/-- INTERNAL: Consecutive sites on a product route.
TEXLINE: m_edges.tex:217-232 -/
def grid_step {t : ℕ} (a b : GridSite t) : Prop :=
  b.1.val = a.1.val + 1 ∧ ∃ p ∈ grid_routes t,
    grid_position p a.1.val = grid_xy a ∧ grid_position p b.1.val = grid_xy b

/-- INTERNAL: The integral clique lift on the same vertex type used by
the cover. A crossing has weight ten times the base layer count times
the squared increment. Coincident labels require no clique loop.
TEXLINE: m_edges.tex:595-618 -/
noncomputable def lift_graph {t : ℕ} (ω : GridLabels t) :
    WeightedDigraph (Fin (lift_order t)) ℕ where
  support := ⟨fun u v =>
    let a := grid_decode t u
    let b := grid_decode t v
    (a.1 = b.1 ∧ u ≠ v) ∨ (grid_step a.1 b.1 ∧ ω a.1 b.1 = (a.2, b.2))⟩
  w u v :=
    let a := (grid_decode t u).1
    let b := (grid_decode t v).1
    if a = b then 1 else 10 * t ^ 120 * grid_delta a b ^ 2

/-- INTERNAL: Bound the number of product sites, retaining enough of the
lower bound to dominate each factor of the edge weights.
TEXLINE: m_edges.tex:241-251,1112-1114 -/
theorem grid_sites_card {t : ℕ} (ht : 32 ≤ t) :
    16 * t ^ 243 ≤ Fintype.card (GridSite t) ∧
      Fintype.card (GridSite t) ≤ 32 * t ^ 606 := by
  have ht0 : 0 < t := by omega
  have hp : 0 < t ^ 120 := by positivity
  simp only [GridSite, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.mul_mul_mul_comm 4 _ 4, ← pow_add]
  constructor
  · have hpow : t ^ 243 ≤ t ^ (243 + 243) := by
      rw [pow_add]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.mul_le_mul_left 16 hpow).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  · calc
      _ ≤ 2 * t ^ 120 * (4 * 4 * t ^ (243 + 243)) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = _ := by rw [Nat.mul_mul_mul_comm, ← pow_add]

/-- INTERNAL: Relate the growth parameter to the final vertex count.
TEXLINE: m_edges.tex:1112-1116,1160-1165 -/
theorem lift_order_bounds {t : ℕ} (ht : 32 ≤ t) :
    16 * t ^ 243 ≤ lift_order t ∧ lift_order t ≤ t ^ 666 := by
  have ht0 : 0 < t := by omega
  obtain ⟨hl, hu⟩ := grid_sites_card ht
  unfold lift_order GridVertex
  rw [Fintype.card_prod, Fintype.card_fin]
  constructor
  · exact hl.trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ 32 * t ^ 606 * t ^ 9 := Nat.mul_le_mul_right _ hu
    _ = 32 * t ^ 615 := by rw [Nat.mul_assoc, ← pow_add]
    _ ≤ t ^ 51 * t ^ 615 := by
      have h : t ^ 1 ≤ t ^ 51 := Nat.pow_le_pow_right ht0 (by decide)
      rw [pow_one] at h
      exact Nat.mul_le_mul_right _ (ht.trans h)
    _ = t ^ 666 := by rw [← pow_add]

/-- INTERNAL: The parity of a site determines the advancing coordinate.
The increment recovers the next site and lies in the base slope interval.
TEXLINE: m_edges.tex:207-232 -/
theorem grid_step_spec {t : ℕ} {a b : GridSite t} (h : grid_step a b) :
    1 ≤ grid_delta a b ∧ grid_delta a b ≤ 2 * t ^ 123 ∧
    grid_xy b = if a.1.val % 2 = 0 then (a.2.1.val + grid_delta a b, a.2.2.val)
      else (a.2.1.val, a.2.2.val + grid_delta a b) := by
  obtain ⟨hl, p, hp, ha, hb⟩ := h
  simp only [grid_routes, Finset.mem_product, Finset.mem_range] at hp
  simp only [grid_position, grid_xy, Prod.mk.injEq, hl] at ha hb
  have hx : (a.1.val + 1 + 1) / 2 = a.1.val / 2 + 1 := by omega
  rw [hx, Nat.succ_mul] at hb
  unfold grid_delta grid_xy
  split
  · have hy : (a.1.val + 1) / 2 = a.1.val / 2 := by omega
    rw [hy] at ha hb
    rw [Prod.mk.injEq]
    omega
  · have hy : (a.1.val + 1) / 2 = a.1.val / 2 + 1 := by omega
    rw [hy, Nat.succ_mul (a.1.val / 2) (p.1.2 + 1)] at ha
    rw [hy, Nat.succ_mul (a.1.val / 2) (p.2.2 + 1)] at hb
    rw [Prod.mk.injEq]
    omega

/-- INTERNAL: Every arc of the lift has positive weight at most the cube
of the final order, uniformly over the shared crossing labels.
TEXLINE: main.tex:244-246, m_edges.tex:604 -/
theorem grid_weight_bound {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    (u v : Fin (lift_order t)) (h : (lift_graph ω).support.Adj u v) :
    1 ≤ (lift_graph ω).w u v ∧ (lift_graph ω).w u v ≤ lift_order t ^ 3 := by
  have ht0 : 0 < t := by omega
  have hsize := (lift_order_bounds ht).1
  have hpow : t ^ 120 ≤ t ^ 243 := Nat.pow_le_pow_right ht0 (by decide)
  have hpow' : t ^ 123 ≤ t ^ 243 := Nat.pow_le_pow_right ht0 (by decide)
  have hn : 0 < lift_order t := lt_of_lt_of_le (by positivity) hsize
  simp only [lift_graph] at h ⊢
  split
  · exact ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
  · rename_i hne
    obtain ⟨hl, hu, _⟩ := grid_step_spec (h.resolve_left (fun h => hne h.1)).1
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · rw [show 3 = 2 + 1 by rfl, pow_succ (lift_order t) 2, Nat.mul_comm _ (lift_order t)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

/-- INTERNAL: From a fixed site an increment specifies at most one target.
TEXLINE: m_edges.tex:220-232,281-297 -/
theorem grid_step_unique {t : ℕ} {a b c : GridSite t}
    (hb : grid_step a b) (hc : grid_step a c) (hd : grid_delta a b = grid_delta a c) :
    b = c := by
  have hxy := (grid_step_spec hb).2.2
  rw [hd, ← (grid_step_spec hc).2.2] at hxy
  exact Prod.ext (Fin.ext (hb.1.trans hc.1.symm))
    (Prod.ext (Fin.ext (Prod.mk.inj hxy).1) (Fin.ext (Prod.mk.inj hxy).2))

/-- INTERNAL: Record the source site and either both clique labels or
the crossing increment. Each crossing uses a single shared pair of labels.
TEXLINE: m_edges.tex:599-604,622-630 -/
noncomputable def lift_edge_code {t : ℕ} (e : Fin (lift_order t) × Fin (lift_order t)) :
    GridSite t × ((Fin (t ^ 9) × Fin (t ^ 9)) ⊕ ℕ) :=
  let a := grid_decode t e.1
  let b := grid_decode t e.2
  (a.1, if a.1 = b.1 then Sum.inl (a.2, b.2) else Sum.inr (grid_delta a.1 b.1))

/-- INTERNAL: The edge code is injective on the actual support.
TEXLINE: m_edges.tex:599-604,622-630 -/
theorem lift_edge_code_inj {t : ℕ} (ω : GridLabels t) :
    Set.InjOn (lift_edge_code (t := t)) ↑(edges (lift_graph ω)) := by
  intro e he f hf h
  have he' := (Finset.mem_filter.mp he).2
  have hf' := (Finset.mem_filter.mp hf).2
  simp only [lift_graph] at he' hf'
  simp only [lift_edge_code, Prod.mk.injEq] at h
  obtain ⟨ha, hcode⟩ := h
  suffices heq : grid_decode t e.1 = grid_decode t f.1 ∧
      grid_decode t e.2 = grid_decode t f.2 from
    Prod.ext ((grid_decode t).injective heq.1) ((grid_decode t).injective heq.2)
  ·
    split at hcode <;> split at hcode <;> try contradiction
    · rename_i heq hfeq
      have hl := Prod.mk.inj (Sum.inl.inj hcode)
      exact ⟨Prod.ext ha hl.1, Prod.ext (heq.symm.trans (ha.trans hfeq)) hl.2⟩
    · rename_i heq hfeq
      obtain ⟨heStep, heLab⟩ := he'.resolve_left fun h => heq h.1
      obtain ⟨hfStep, hfLab⟩ := hf'.resolve_left fun h => hfeq h.1
      have hd := Sum.inr.inj hcode
      rw [ha] at heStep heLab hd
      have hb := grid_step_unique heStep hfStep hd
      rw [hb] at heLab
      have hl := Prod.mk.inj (heLab.symm.trans hfLab)
      exact ⟨Prod.ext ha hl.1, Prod.ext hb hl.2⟩

/-- INTERNAL: The support has at most one crossing per site and slope
and at most c² clique arcs per site. Absorb constants into one power of t.
TEXLINE: m_edges.tex:622-630,1112-1116 -/
theorem lift_edge_count {t : ℕ} (ht : 128 ≤ t) (ω : GridLabels t) :
    (edges (lift_graph ω)).card ≤ t ^ 730 := by
  let codes := (Finset.univ : Finset (GridSite t)) ×ˢ
    (Finset.univ : Finset (Fin (t ^ 9) × Fin (t ^ 9))).disjSum (Finset.range (2 * t ^ 123 + 1))
  have hmap : Set.MapsTo (lift_edge_code (t := t)) ↑(edges (lift_graph ω)) ↑codes := by
    intro e he
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [lift_edge_code]
    split
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · rename_i hne
      have ha := (Finset.mem_filter.mp he).2
      simp only [lift_graph] at ha
      have hstep := (ha.resolve_left fun h => hne h.1).1
      exact Finset.inr_mem_disjSum.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (grid_step_spec hstep).2.1))
  refine (Finset.card_le_card_of_injOn _ hmap (lift_edge_code_inj ω)).trans ?_
  have hcodes : codes.card = Fintype.card (GridSite t) *
      (t ^ (9 + 9) + (2 * t ^ 123 + 1)) := by
    unfold codes
    rw [Finset.card_product, Finset.card_univ, Finset.card_disjSum, Finset.card_univ,
      Fintype.card_prod (Fin (t ^ 9)) (Fin (t ^ 9)), Fintype.card_fin, Finset.card_range, pow_add]
  rw [hcodes]
  have ht0 : 0 < t := by omega
  have hpow : t ^ (9 + 9) ≤ t ^ 123 := Nat.pow_le_pow_right ht0 (by decide)
  have hp : 0 < t ^ 123 := by positivity
  have hc : t ^ (9 + 9) + (2 * t ^ 123 + 1) ≤ 4 * t ^ 123 := by omega
  calc
    _ ≤ 32 * t ^ 606 * (4 * t ^ 123) :=
      Nat.mul_le_mul (grid_sites_card (by omega : 32 ≤ t)).2 hc
    _ = 128 * t ^ 729 := by rw [Nat.mul_mul_mul_comm, ← pow_add]
    _ ≤ t * t ^ 729 := Nat.mul_le_mul_right _ ht
    _ = t ^ 730 := by rw [show 730 = 729 + 1 by rfl, pow_succ' t 729]

/-- INTERNAL: Zero-based sum of the two slope indices. This partitions
the routes into fewer than twice as many classes as there are slopes.
TEXLINE: m_edges.tex:440-450,1009-1017 -/
def grid_color (p : GridRoute) : ℕ := p.1.2 + p.2.2

/-- INTERNAL: The fixed-subset event required of the random lift, on product
routes whose crossing keys are disjoint at each layer. Different layers
use different keys because a site includes its layer.
TEXLINE: m_edges.tex:768-811,934-982,1033-1040 -/
def grid_obstruction {n : ℕ} (t : ℕ) (J : Finset ℕ)
    (test : GridRoute → ℕ → Fin n × Fin n) : Prop :=
  ∀ (ρ : Fin n → Fin n) (T : Finset GridRoute), T ⊆ grid_routes t →
    T.card = t ^ 497 →
    (∀ j : ℕ, Set.InjOn (fun p => (grid_position p j, grid_position p (j + 1))) ↑T) →
    T.card * J.card < 8 * ∑ p ∈ T, (failed_centers J (test p) ρ).card

/-- INTERNAL: Pull a subset of endpoints back to the chosen routes.
In a single color, one crossing determines its entire route.
TEXLINE: m_edges.tex:1009-1052 -/
theorem rank_obstruction_of_grid {n t : ℕ} {P : Finset (Fin n × Fin n)}
    {route : Fin n × Fin n → GridRoute} {J : Finset ℕ}
    {test : GridRoute → ℕ → Fin n × Fin n}
    (hinj : Set.InjOn route ↑P) (hmem : ∀ z ∈ P, route z ∈ grid_routes t)
    (hobs : grid_obstruction t J test) :
    rank_obstruction P J (fun z => test (route z)) (fun z => grid_color (route z))
      (t ^ 497) := by
  intro ρ c T hT hK hcol
  have hinjT := hinj.mono (Finset.coe_subset.mpr hT)
  have hcard := Finset.card_image_of_injOn hinjT
  have hsub : T.image route ⊆ grid_routes t := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact hmem z (hT hz)
  have hcolor (p) (hp : p ∈ T.image route) : grid_color p = c := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact hcol z hz
  have hdisj (j : ℕ) :
      Set.InjOn (fun p => (grid_position p j, grid_position p (j + 1))) ↑(T.image route) := by
    intro p hp q hq he
    exact grid_recovery (Nat.lt_succ_self j) (Prod.mk.inj he).1 (Prod.mk.inj he).2
      (.inr ((hcolor p hp).trans (hcolor q hq).symm))
  have h := hobs ρ _ hsub (hcard.trans hK) hdisj
  rw [hcard, Finset.sum_image hinjT] at h
  exact h

/-- INTERNAL: The last zero-based product layer.
TEXLINE: m_edges.tex:207-219 -/
def grid_last (t : ℕ) : ℕ := 2 * t ^ 120 - 2

/-- INTERNAL: Encode a route position as a finite site. The modulo operations
totalize the map outside the route domain.
TEXLINE: m_edges.tex:207-219 -/
def grid_site_at {t : ℕ} (ht : 32 ≤ t) (p : GridRoute) (j : ℕ) : GridSite t :=
  have ht0 : 0 < t := by omega
  have hl : 0 < t ^ 120 := by positivity
  have hn : 0 < 2 * t ^ 120 - 1 := by omega
  have hw : 0 < 4 * t ^ 243 := by positivity
  (⟨j % _, Nat.mod_lt _ hn⟩, ⟨(grid_position p j).1 % _, Nat.mod_lt _ hw⟩,
    ⟨(grid_position p j).2 % _, Nat.mod_lt _ hw⟩)

/-- INTERNAL: Both coordinates stay inside the corrected grid throughout
the alternating product, so the finite encoding never wraps.
TEXLINE: m_edges.tex:43-59,207-219 -/
theorem grid_containment {t : ℕ} (ht : 32 ≤ t) {p : GridRoute} (hp : p ∈ grid_routes t)
    {j : ℕ} (hj : j ≤ grid_last t) :
    (grid_site_at ht p j).1.val = j ∧ grid_xy (grid_site_at ht p j) = grid_position p j := by
  simp only [grid_routes, Finset.mem_product, Finset.mem_range] at hp
  have ht0 : 0 < t := by omega
  have hl : 0 < t ^ 120 := by positivity
  unfold grid_last at hj
  have hb {a x i : ℕ} (ha : a < t ^ 243) (hx : x < 2 * t ^ 123) (hi : i ≤ t ^ 120) :
      a + i * (x + 1) < 4 * t ^ 243 := by
    have h := Nat.mul_le_mul hi (Nat.succ_le_of_lt hx)
    rw [Nat.mul_left_comm (t ^ 120) 2, ← pow_add] at h
    change i * (x + 1) ≤ 2 * t ^ 243 at h
    omega
  exact ⟨Nat.mod_eq_of_lt (by omega), Prod.ext
    (Nat.mod_eq_of_lt (hb hp.1.1 hp.1.2 (by omega : (j + 1) / 2 ≤ t ^ 120)))
    (Nat.mod_eq_of_lt (hb hp.2.1 hp.2.2 (by omega : j / 2 ≤ t ^ 120)))⟩

/-- INTERNAL: Actual entry and exit of the clique at layer j. At the
initial layer the exit is also the entry. At the final layer the entry
is also the exit. Coincident labels are a single visited vertex.
TEXLINE: m_edges.tex:609-618 -/
noncomputable def grid_visit {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    (p : GridRoute) (j : ℕ) : Fin (lift_order t) × Fin (lift_order t) :=
  let site := grid_site_at ht p
  let enter := (ω (site (j - 1)) (site j)).2
  let leave := (ω (site j) (site (j + 1))).1
  ((grid_decode t).symm (site j, if j = 0 then leave else enter),
    (grid_decode t).symm (site j, if j = grid_last t then enter else leave))

/-- INTERNAL: All internal layers are tested. They accommodate eight
times the maximum number of failed comparisons on a retained path.
TEXLINE: m_edges.tex:961-982 -/
theorem grid_centers {t : ℕ} (ht : 32 ≤ t) :
    8 * (t ^ 114 * 2) ≤ (Finset.Ico 1 (grid_last t)).card := by
  have ht0 : 0 < t := by omega
  have hpow := Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 6)
  rw [pow_one] at hpow
  have h := Nat.mul_le_mul_right (t ^ 114) (ht.trans hpow)
  rw [← pow_add] at h
  change 32 * t ^ 114 ≤ t ^ 120 at h
  have hp : 0 < t ^ 114 := by positivity
  rw [Nat.card_Ico, grid_last]
  omega

/-- INTERNAL: The lifted crossing between consecutive visits is an
actual support arc carrying the shared labels.
TEXLINE: m_edges.tex:603-618 -/
theorem visit_crossing {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) {j : ℕ} (hj : j < grid_last t) :
    (lift_graph ω).support.Adj (grid_visit ht ω p j).2 (grid_visit ht ω p (j + 1)).1 := by
  obtain ⟨ha, hxy⟩ := grid_containment ht hp hj.le
  obtain ⟨hb, hxy'⟩ := grid_containment ht hp (Nat.succ_le_of_lt hj)
  have hstep : grid_step (grid_site_at ht p j) (grid_site_at ht p (j + 1)) := by
    unfold grid_step
    rw [ha, hb]
    exact ⟨rfl, p, hp, hxy.symm, hxy'.symm⟩
  right
  simpa only [grid_visit, Equiv.apply_symm_apply, ite_eq_right hj.ne, Nat.succ_ne_zero,
    ite_false, Nat.add_sub_cancel, and_true] using hstep

/-- INTERNAL: Cost up to entry into layer j. A visit costs one precisely
when the path must change labels in that clique.
TEXLINE: m_edges.tex:604-618 -/
noncomputable def visit_cost {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t) (p : GridRoute) :
    ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let v := grid_visit ht ω p j
    visit_cost ht ω p j + (if v.1 = v.2 then 0 else 1) +
      (lift_graph ω).w v.2 (grid_visit ht ω p (j + 1)).1

/-- INTERNAL: The route up to each entry is a walk of its stated cost,
including when consecutive crossings meet without a clique step.
TEXLINE: m_edges.tex:609-618 -/
theorem walk_to_visit {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) {j : ℕ} (hj : j ≤ grid_last t) :
    letI := (lift_graph ω).quiver
    ∃ q : Quiver.Path (grid_visit ht ω p 0).1 (grid_visit ht ω p j).1,
      q.addWeightOfEPs (lift_graph ω).w = visit_cost ht ω p j := by
  let _ := (lift_graph ω).quiver
  induction j with
  | zero => exact ⟨.nil, Quiver.Path.addWeightOfEPs_nil _ _⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hj)
    let v := grid_visit ht ω p j
    have hmid : ∃ q' : Quiver.Path (grid_visit ht ω p 0).1 v.2,
        q'.addWeightOfEPs (lift_graph ω).w =
          visit_cost ht ω p j + (if v.1 = v.2 then 0 else 1) := by
      by_cases h : v.1 = v.2
      · rw [ite_eq_left h, Nat.add_zero, ← h]
        exact ⟨q, hq⟩
      · have hsite : (grid_decode t v.1).1 = (grid_decode t v.2).1 := by
          simp only [v, grid_visit, Equiv.apply_symm_apply]
        have ha : (lift_graph ω).support.Adj v.1 v.2 := Or.inl ⟨hsite, h⟩
        have hw : (lift_graph ω).w v.1 v.2 = 1 := by
          simp only [lift_graph, ite_eq_left hsite]
        refine ⟨q.cons ⟨ha⟩, ?_⟩
        rw [Quiver.Path.addWeightOfEPs_cons, hq, ite_eq_right h, hw]
    obtain ⟨q', hq'⟩ := hmid
    refine ⟨q'.cons ⟨visit_crossing ht ω hp hj⟩, ?_⟩
    rw [Quiver.Path.addWeightOfEPs_cons, hq']
    rfl

/-- INTERNAL: The layer of a vertex of the lifted graph.
TEXLINE: m_edges.tex:207-219,599-604 -/
noncomputable def grid_level {t : ℕ} (u : Fin (lift_order t)) : ℕ :=
  (grid_decode t u).1.1.val

/-- INTERNAL: A vertex is one of the two (possibly equal) labels of a visit.
TEXLINE: m_edges.tex:609-618 -/
def on_visit {V : Type} (u : V) (a : V × V) : Prop := u = a.1 ∨ u = a.2

/-- INTERNAL: Every nontrivial ordered segment of a cheapest walk lies
in the canonical sequence of visits. In a single layer its only possible
direction is entry to exit.
TEXLINE: m_edges.tex:643-675 -/
def grid_ordered {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t) (p : GridRoute) : Prop :=
  let visit := grid_visit ht ω p
  let ends := ((visit 0).1, (visit (grid_last t)).1)
  ∀ u v, u ≠ v →
    forward_segment (lift_graph ω) ends (visit_cost ht ω p (grid_last t)) (u, v) →
      grid_level u ≤ grid_level v ∧ on_visit u (visit (grid_level u)) ∧
      on_visit v (visit (grid_level v)) ∧
      (grid_level u = grid_level v → (u, v) = visit (grid_level u))

/-- INTERNAL: Entry and exit decode to the same product site.
TEXLINE: m_edges.tex:609-618 -/
theorem visit_decode {t : ℕ} {ht : 32 ≤ t} {ω : GridLabels t}
    {p : GridRoute} {j : ℕ} {u : Fin (lift_order t)}
    (h : on_visit u (grid_visit ht ω p j)) :
    (grid_decode t u).1 = grid_site_at ht p j := by
  rcases h with rfl | rfl <;> simp only [grid_visit, Equiv.apply_symm_apply]

/-- INTERNAL: A visit in the product layer range lies at its assigned layer.
TEXLINE: m_edges.tex:207-219,609-618 -/
theorem visit_layer {t : ℕ} {ht : 32 ≤ t} {ω : GridLabels t}
    {p : GridRoute} (hp : p ∈ grid_routes t) {j : ℕ} (hj : j ≤ grid_last t)
    {u : Fin (lift_order t)} (h : on_visit u (grid_visit ht ω p j)) :
    grid_level u = j := by
  unfold grid_level
  rw [visit_decode h]
  exact (grid_containment ht hp hj).1

/-- INTERNAL: Every vertex lies at or before the last product layer.
TEXLINE: m_edges.tex:207-219 -/
theorem grid_level_le {t : ℕ} (u : Fin (lift_order t)) : grid_level u ≤ grid_last t := by
  have h := (grid_decode t u).1.1.isLt
  unfold grid_last grid_level
  omega

/-- INTERNAL: Recover the grid coordinates of either vertex at a visit.
TEXLINE: m_edges.tex:609-618 -/
theorem visit_xy {t : ℕ} {ht : 32 ≤ t} {ω : GridLabels t}
    {p : GridRoute} (hp : p ∈ grid_routes t) {j : ℕ} (hj : j ≤ grid_last t)
    {u : Fin (lift_order t)} (h : on_visit u (grid_visit ht ω p j)) :
    grid_position p (grid_level u) = grid_xy (grid_decode t u).1 := by
  rw [visit_layer hp hj h, visit_decode h]
  exact (grid_containment ht hp hj).2.symm

/-- INTERNAL: For a one-layer nonedge a differing tail forces a previous
crossing, and a differing head forces a next crossing. At an endpoint the
respective difference is impossible because the two visit labels agree.
TEXLINE: m_edges.tex:1077-1094 -/
theorem visit_projection {t : ℕ} {ht : 32 ≤ t} {ω : GridLabels t}
    {p : GridRoute} (hp : p ∈ grid_routes t) (hord : grid_ordered ht ω p) :
    let visit := grid_visit ht ω p
    grid_projection (lift_graph ω) grid_level (fun u => grid_xy (grid_decode t u).1)
      ((visit 0).1, (visit (grid_last t)).1) (visit_cost ht ω p (grid_last t)) p := by
  intro visit e he hne hseg
  obtain ⟨hle, ha, hb, _⟩ := hord e.1 e.2 hne hseg
  have hnot : ¬ (lift_graph ω).support.Adj e.1 e.2 :=
    fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hlt : grid_level e.1 < grid_level e.2 := by
    refine lt_of_le_of_ne hle fun h => hnot (Or.inl ⟨?_, hne⟩)
    rw [visit_decode ha, visit_decode hb, h]
  refine ⟨hlt, visit_xy hp (grid_level_le _) ha, visit_xy hp (grid_level_le _) hb, ?_⟩
  intro hadj
  have hlast := grid_level_le e.2
  by_cases htail : e.1 = (visit (grid_level e.1)).2
  · have hhead : e.2 ≠ (visit (grid_level e.2)).1 := by
      intro h
      rw [hadj] at h
      exact hnot (htail.symm ▸ h.symm ▸ visit_crossing ht ω hp
        (by omega : grid_level e.1 < grid_last t))
    have hout : e.2 = (visit (grid_level e.2)).2 := hb.resolve_left hhead
    have hnext : grid_level e.2 < grid_last t := by
      refine lt_of_le_of_ne hlast fun h => hhead (hout.trans ?_)
      rw [h]
      have hl : grid_last t ≠ 0 := by omega
      simp only [visit, grid_visit, ite_eq_right hl, ↓reduceIte]
    let w := (visit (grid_level e.2 + 1)).1
    have hw : on_visit w (grid_visit ht ω p (grid_level e.2 + 1)) := Or.inl rfl
    have harc := visit_crossing ht ω hp hnext
    rw [← hout] at harc
    refine ⟨w, Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, harc, (visit_layer hp hnext hw).symm⟩)), visit_xy hp hnext hw⟩
  · have hin : e.1 = (visit (grid_level e.1)).1 := ha.resolve_right htail
    have hpos : grid_level e.1 ≠ 0 := by
      intro h
      apply htail
      refine hin.trans ?_
      rw [h]
      have hl : 0 ≠ grid_last t := by omega
      simp only [visit, grid_visit, ite_eq_right hl, ↓reduceIte]
    let i := grid_level e.1 - 1
    have hi : i + 1 = grid_level e.1 := by unfold i; omega
    have hprev : i < grid_last t := by omega
    let w := (visit i).2
    have hw : on_visit w (grid_visit ht ω p i) := Or.inr rfl
    have harc := visit_crossing ht ω hp hprev
    rw [hi, ← hin] at harc
    refine ⟨w, Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, harc, ?_⟩)), visit_xy hp hprev.le hw⟩
    rw [visit_layer hp hprev.le hw, hi]

/-- INTERNAL: A crossing on the projected route has both prescribed labels.
TEXLINE: m_edges.tex:603-618 -/
theorem unique_crossing {t : ℕ} {ht : 32 ≤ t} {ω : GridLabels t} {p : GridRoute}
    {u v : Fin (lift_order t)}
    (hu : on_visit u (grid_visit ht ω p (grid_level u)))
    (hv : on_visit v (grid_visit ht ω p (grid_level v)))
    (hs : grid_step (grid_decode t u).1 (grid_decode t v).1)
    (hlab : ω (grid_decode t u).1 (grid_decode t v).1 =
      ((grid_decode t u).2, (grid_decode t v).2)) :
    u = (grid_visit ht ω p (grid_level u)).2 ∧
      v = (grid_visit ht ω p (grid_level v)).1 := by
  have hstep : grid_level v = grid_level u + 1 := hs.1
  have hlast := grid_level_le v
  have hn : grid_level u ≠ grid_last t := by omega
  have hz : grid_level v ≠ 0 := by omega
  have hpre : grid_level v - 1 = grid_level u := by omega
  rw [visit_decode hu, visit_decode hv] at hlab
  constructor
  · apply (grid_decode t).injective
    simp only [grid_visit, Equiv.apply_symm_apply, ite_eq_right hn, ← hstep, hlab]
    exact Prod.ext (visit_decode hu) rfl
  · apply (grid_decode t).injective
    simp only [grid_visit, Equiv.apply_symm_apply, ite_eq_right hz, hpre, hlab]
    exact Prod.ext (visit_decode hv) rfl

/-- INTERNAL: On an ordered segment the only original arc that can
cross immediately after entry is the clique step itself.
TEXLINE: m_edges.tex:768-772,1148-1159 -/
theorem visit_cut {t : ℕ} {ht : 32 ≤ t} {ω : GridLabels t}
    {p : GridRoute} (hp : p ∈ grid_routes t) (hord : grid_ordered ht ω p)
    {j : ℕ} (hj : j ∈ Finset.Ico 1 (grid_last t)) :
    let visit := grid_visit ht ω p
    critical_cut (lift_graph ω) grid_level ((visit 0).1, (visit (grid_last t)).1)
      (visit_cost ht ω p (grid_last t)) j (visit j) := by
  intro visit hne U
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
  have hstart : grid_level (visit 0).1 = 0 :=
    visit_layer (ht := ht) (ω := ω) hp (Nat.zero_le _) (Or.inl rfl)
  have hend : grid_level (visit (grid_last t)).1 = grid_last t :=
    visit_layer (ht := ht) (ω := ω) hp (le_refl _) (Or.inl rfl)
  have hjlev : grid_level (visit j).1 = j :=
    visit_layer (ht := ht) (ω := ω) hp hj₁.le (Or.inl rfl)
  refine ⟨hjlev, Or.inl (hstart.trans_lt hj₀), ?_, ?_⟩
  · change (visit (grid_last t)).1 ∉ U
    rintro (hlt | he)
    · exact hj₁.not_ge (hend.symm.trans_le hlt.le)
    · rw [he, hjlev] at hend
      exact hj₁.ne hend
  intro u v hu hv he hseg
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  obtain ⟨_, ha, hb, hsame⟩ := hord u v huv hseg
  have hl : grid_level u ≤ j := by
    rcases hu with h | h
    · exact h.le
    · exact ((congrArg grid_level h).trans hjlev).le
  have hr : j ≤ grid_level v := le_of_not_gt fun h => hv (Or.inl h)
  rcases he with ⟨heq, _⟩ | ⟨hstep, hlab⟩
  · have heq' : grid_level u = grid_level v := congrArg (fun a : GridSite t => a.1.val) heq
    have h := hsame heq'
    rw [show grid_level u = j by omega] at h
    exact h
  · obtain ⟨hout, hin⟩ := unique_crossing ha hb hstep hlab
    have hnext : grid_level v = grid_level u + 1 := hstep.1
    rcases hu with h | h
    · rw [show grid_level v = j by omega] at hin
      exact (hv (Or.inr hin)).elim
    · rw [show grid_level u = j from (congrArg grid_level h).trans hjlev] at hout
      exact (hne (h.symm.trans hout)).elim

/-- INTERNAL: Sum a doubled integral potential inequality along a walk.
Equality on a nonempty walk forces both ends onto the designated visits.
TEXLINE: m_edges.tex:643-675 -/
theorem potential_walk {V : Type} (G : WeightedDigraph V ℕ) (φ : V → ℤ)
    (level : V → ℕ) (marked : V → Prop)
    (harc : ∀ u v, G.support.Adj u v → level u ≤ level v ∧
      φ v ≤ φ u + 2 * (G.w u v : ℤ) ∧
      (φ v = φ u + 2 * (G.w u v : ℤ) → φ u < φ v ∧ marked u ∧ marked v))
    {s t : V} :
    letI := G.quiver
    ∀ p : Quiver.Path s t, level s ≤ level t ∧
      φ t ≤ φ s + 2 * ((p.addWeightOfEPs G.w : ℕ) : ℤ) ∧
      (φ t = φ s + 2 * ((p.addWeightOfEPs G.w : ℕ) : ℤ) →
        s = t ∨ (φ s < φ t ∧ marked s ∧ marked t)) := by
  let _ := G.quiver
  intro p
  induction p with
  | nil => simp [Quiver.Path.addWeightOfEPs_nil]
  | @cons u v p e ih =>
    obtain ⟨hle, hw, htight⟩ := harc u v e.down
    obtain ⟨hpre, hp, heq⟩ := ih
    rw [Quiver.Path.addWeightOfEPs_cons, Nat.cast_add]
    refine ⟨hpre.trans hle, by omega, fun h => .inr ?_⟩
    obtain ⟨hlt, hu, hv⟩ := htight (by omega)
    rcases heq (by omega) with hsu | ⟨h', hs, _⟩
    · subst u
      exact ⟨hlt, hu, hv⟩
    · exact ⟨h'.trans hlt, hs, hv⟩

/-- INTERNAL: Twice the canonical cost uses two units per clique step.
An unused label in the right clique gets the intermediate value one.
Off the route the penalty drops by three per layer, more than the largest
clique step. A wrong crossing pays for the entire range of these penalties.
TEXLINE: m_edges.tex:649-675 -/
noncomputable def visit_penalty {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    (p : GridRoute) (j : ℕ) (u : Fin (lift_order t)) : ℤ :=
  if (grid_decode t u).1 = grid_site_at ht p j then
    if u = (grid_visit ht ω p j).1 then 0 else
    if u = (grid_visit ht ω p j).2 then 2 else 1
  else -3 * (j : ℤ)

/-- INTERNAL: Pair the spatial coordinates with the desired increments.
TEXLINE: m_edges.tex:83-91,252-273 -/
def grid_dot (p : GridRoute) (z : ℕ × ℕ) : ℤ :=
  (p.1.2 + 1 : ℤ) * z.1 + (p.2.2 + 1 : ℤ) * z.2

/-- INTERNAL: The affine tangent to the two squared crossing costs,
with a correction for each clique visit.
TEXLINE: m_edges.tex:83-91,649-675 -/
noncomputable def grid_potential {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    (p : GridRoute) (u : Fin (lift_order t)) : ℤ :=
  let j := grid_level u
  2 * (visit_cost ht ω p j : ℤ) + 4 * (↑(10 * t ^ 120 : ℕ) : ℤ) *
    (grid_dot p (grid_xy (grid_decode t u).1) - grid_dot p (grid_position p j)) +
    visit_penalty ht ω p j u

/-- INTERNAL: Relate the spatial gain to the crossing increment.
TEXLINE: m_edges.tex:207-232 -/
theorem step_progress {t : ℕ} {a b : GridSite t} (h : grid_step a b) (p : GridRoute) :
    grid_dot p (grid_xy b) - grid_dot p (grid_xy a) =
      (if a.1.val % 2 = 0 then (p.1.2 + 1 : ℤ) else (p.2.2 + 1 : ℤ)) * grid_delta a b := by
  rw [(grid_step_spec h).2.2]
  split <;> simp only [grid_dot, grid_xy, Nat.cast_add] <;> ring

/-- INTERNAL: For the canonical crossing the magnitude is the desired
increment selected by parity, and its cost is the scaled square.
TEXLINE: m_edges.tex:220-232,604 -/
theorem grid_increment {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) {j : ℕ} (hj : j < grid_last t) :
    let a := grid_site_at ht p j
    let b := grid_site_at ht p (j + 1)
    grid_step a b ∧
    (grid_delta a b : ℤ) = (if j % 2 = 0 then (p.1.2 + 1 : ℤ) else (p.2.2 + 1 : ℤ)) ∧
    (lift_graph ω).w (grid_visit ht ω p j).2 (grid_visit ht ω p (j + 1)).1 =
      10 * t ^ 120 * grid_delta a b ^ 2 := by
  intro a b
  obtain ⟨ha, hxy⟩ := grid_containment ht hp hj.le
  obtain ⟨hb, hxy'⟩ := grid_containment ht hp (Nat.succ_le_of_lt hj)
  have hs : grid_step a b := by
    unfold grid_step a b
    rw [ha, hb]
    exact ⟨rfl, p, hp, hxy.symm, hxy'.symm⟩
  refine ⟨hs, ?_, ?_⟩
  · have h := (grid_step_spec hs).2.2
    change grid_xy b = if a.1.val % 2 = 0 then
      ((grid_xy a).1 + grid_delta a b, (grid_xy a).2)
      else ((grid_xy a).1, (grid_xy a).2 + grid_delta a b) at h
    unfold a b at h
    rw [ha, hxy', hxy] at h
    split at h
    · rename_i hpar
      have h₁ := congrArg Prod.fst h
      have hx : (j + 1 + 1) / 2 = (j + 1) / 2 + 1 := by omega
      simp only [grid_position, hx, Nat.succ_mul ((j + 1) / 2) (p.1.2 + 1)] at h₁
      rw [ite_eq_left hpar]
      unfold a b
      omega
    · rename_i hpar
      have h₂ := congrArg Prod.snd h
      have hy : (j + 1) / 2 = j / 2 + 1 := by omega
      simp only [grid_position, hy, Nat.succ_mul (j / 2) (p.2.2 + 1)] at h₂
      rw [ite_eq_right hpar]
      unfold a b
      omega
  · have hne : a ≠ b := by
      intro he
      have h := hs.1
      rw [he] at h
      omega
    simp only [lift_graph, grid_visit, Equiv.apply_symm_apply]
    exact ite_eq_right hne

/-- INTERNAL: A wrong slope loses twice the crossing scale times the
squared deviation. The remaining terms involve only the two clique labels.
TEXLINE: m_edges.tex:83-91,649-675 -/
theorem grid_potential_jump {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) {u v : Fin (lift_order t)}
    (hs : grid_step (grid_decode t u).1 (grid_decode t v).1) :
    let j := grid_level u
    let x := grid_delta (grid_site_at ht p j) (grid_site_at ht p (j + 1))
    let y := grid_delta (grid_decode t u).1 (grid_decode t v).1
    let a := grid_visit ht ω p j
    grid_potential ht ω p v - grid_potential ht ω p u -
        2 * ((lift_graph ω).w u v : ℤ) =
      2 * ((if a.1 = a.2 then 0 else 1 : ℕ) : ℤ) +
        visit_penalty ht ω p (j + 1) v - visit_penalty ht ω p j u -
        2 * (↑(10 * t ^ 120 : ℕ) : ℤ) * ((x : ℤ) - y) ^ 2 := by
  intro j x y a
  have hlev : grid_level v = j + 1 := hs.1
  have hj : j < grid_last t := hlev.symm.trans_le (grid_level_le v)
  obtain ⟨hc, hx, hw⟩ := grid_increment ht ω hp hj
  have hs₁ := step_progress hs p
  have hs₂ := step_progress hc p
  obtain ⟨ha, hxy⟩ := grid_containment ht hp hj.le
  obtain ⟨_, hxy'⟩ := grid_containment ht hp (Nat.succ_le_of_lt hj)
  rw [ha, hxy, hxy', ← hx] at hs₂
  change _ = (if j % 2 = 0 then (p.1.2 + 1 : ℤ) else (p.2.2 + 1 : ℤ)) * (y : ℤ) at hs₁
  rw [← hx] at hs₁
  have hne : (grid_decode t u).1 ≠ (grid_decode t v).1 := by
    intro he
    have h := hs.1
    rw [he] at h
    omega
  have hw' : (lift_graph ω).w u v = 10 * t ^ 120 * y ^ 2 := ite_eq_right hne
  have hcst : visit_cost ht ω p (grid_level v) = visit_cost ht ω p j +
      (if a.1 = a.2 then 0 else 1) + 10 * t ^ 120 * x ^ 2 := by
    rw [hlev, ← hw]
    rfl
  have hdot₁ := sub_eq_iff_eq_add.mp hs₁
  have hdot₂ := sub_eq_iff_eq_add.mp hs₂
  unfold grid_potential
  dsimp only
  rw [hcst, hw', hlev, hdot₁, hdot₂]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  unfold x y j
  ring

/-- INTERNAL: Equal increments into the same site have a unique predecessor.
TEXLINE: m_edges.tex:207-232 -/
theorem grid_step_reverse {t : ℕ} {a b c : GridSite t}
    (ha : grid_step a c) (hb : grid_step b c) (hd : grid_delta a c = grid_delta b c) :
    a = b := by
  have hj := Nat.add_right_cancel (ha.1.symm.trans hb.1)
  have he := (grid_step_spec ha).2.2.symm.trans (grid_step_spec hb).2.2
  rw [hd, hj] at he
  refine Prod.ext (Fin.ext hj) ?_
  split at he
  · exact Prod.ext (Fin.ext (Nat.add_right_cancel (Prod.mk.inj he).1))
      (Fin.ext (Prod.mk.inj he).2)
  · exact Prod.ext (Fin.ext (Prod.mk.inj he).1)
      (Fin.ext (Nat.add_right_cancel (Prod.mk.inj he).2))

/-- INTERNAL: Uniform range of the potential correction at layer j.
TEXLINE: m_edges.tex:649-675 -/
theorem grid_penalty_bound {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    (p : GridRoute) (j : ℕ) (u : Fin (lift_order t)) :
    -3 * (j : ℤ) ≤ visit_penalty ht ω p j u ∧ visit_penalty ht ω p j u ≤ 2 := by
  unfold visit_penalty
  split_ifs <;> omega

/-- INTERNAL: At a crossing with no slack the square vanishes. An off-route
site would still lose one unit, so both sites and labels are prescribed.
TEXLINE: m_edges.tex:649-675 -/
theorem tight_crossing {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) {u v : Fin (lift_order t)}
    (hs : grid_step (grid_decode t u).1 (grid_decode t v).1)
    (hlab : ω (grid_decode t u).1 (grid_decode t v).1 =
      ((grid_decode t u).2, (grid_decode t v).2))
    (hge : grid_potential ht ω p u + 2 * ((lift_graph ω).w u v : ℤ) ≤ grid_potential ht ω p v) :
    grid_potential ht ω p v = grid_potential ht ω p u + 2 * ((lift_graph ω).w u v : ℤ) ∧
    on_visit u (grid_visit ht ω p (grid_level u)) ∧
    on_visit v (grid_visit ht ω p (grid_level v)) := by
  let j := grid_level u
  let a := grid_site_at ht p j
  let b := grid_site_at ht p (j + 1)
  let x := grid_delta a b
  let y := grid_delta (grid_decode t u).1 (grid_decode t v).1
  let visit := grid_visit ht ω p
  let fee : ℕ := if (visit j).1 = (visit j).2 then 0 else 1
  have hf : fee ≤ 1 := by unfold fee; split <;> decide
  have hv : grid_level v = j + 1 := hs.1
  have hj : j < grid_last t := hv.symm.trans_le (grid_level_le v)
  have hc : grid_step a b := (grid_increment ht ω hp hj).1
  have hjump := grid_potential_jump ht ω hp hs
  change grid_potential ht ω p v - grid_potential ht ω p u -
      2 * ((lift_graph ω).w u v : ℤ) =
      2 * (fee : ℤ) + visit_penalty ht ω p (j + 1) v - visit_penalty ht ω p j u -
        2 * (↑(10 * t ^ 120 : ℕ) : ℤ) * ((x : ℤ) - y) ^ 2 at hjump
  have heq : x = y := by
    by_contra hne
    have hne' : (x : ℤ) - y ≠ 0 := by omega
    have hsq : (1 : ℤ) ≤ ((x : ℤ) - y) ^ 2 := sq_pos_of_ne_zero hne'
    have hgap := mul_le_mul_of_nonneg_left hsq
      (by positivity : (0 : ℤ) ≤ 2 * (↑(10 * t ^ 120 : ℕ) : ℤ))
    rw [mul_one] at hgap
    have hlo := (grid_penalty_bound ht ω p j u).1
    have hhi := (grid_penalty_bound ht ω p (j + 1) v).2
    unfold grid_last at hj
    omega
  rw [heq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hjump
  have hb : (grid_decode t v).1 = b := by
    by_contra hno
    have hno' : (grid_decode t u).1 ≠ a := by
      intro he
      change grid_delta a b = grid_delta (grid_decode t u).1 (grid_decode t v).1 at heq
      rw [he] at hs heq
      exact hno (grid_step_unique hs hc heq.symm)
    unfold visit_penalty at hjump
    rw [ite_eq_right hno, ite_eq_right hno'] at hjump
    omega
  have ha : (grid_decode t u).1 = a := by
    change grid_delta a b = grid_delta (grid_decode t u).1 (grid_decode t v).1 at heq
    rw [hb] at hs heq
    exact grid_step_reverse hs hc heq.symm
  rw [ha, hb] at hlab
  have hout : u = (visit j).2 := by
    apply (grid_decode t).injective
    simp only [visit, grid_visit, Equiv.apply_symm_apply, ite_eq_right hj.ne]
    exact Prod.ext ha (congrArg Prod.fst hlab).symm
  have hin : v = (visit (j + 1)).1 := by
    apply (grid_decode t).injective
    simp only [visit, grid_visit, Equiv.apply_symm_apply, Nat.succ_ne_zero,
      ite_false, Nat.add_sub_cancel]
    exact Prod.ext hb (congrArg Prod.snd hlab).symm
  refine ⟨?_, Or.inr hout, ?_⟩
  · have hpu : visit_penalty ht ω p j u = 2 * (fee : ℤ) := by
      unfold visit_penalty
      rw [ite_eq_left ha, ite_eq_left hout]
      unfold fee
      by_cases h : (visit j).1 = (visit j).2
      · rw [ite_eq_left h, ite_eq_left (hout.trans h.symm)]
        norm_num
      · rw [ite_eq_right h, ite_eq_right (show u ≠ (visit j).1 from fun h' =>
          h (h'.symm.trans hout))]
        norm_num
    have hpv : visit_penalty ht ω p (j + 1) v = 0 := by
      unfold visit_penalty
      rw [ite_eq_left hb, ite_eq_left hin]
    omega
  · rw [hv]
    exact Or.inl hin

/-- INTERNAL: The potential is feasible on every arc. Equality forces
both vertices to belong to the prescribed visits.
TEXLINE: m_edges.tex:649-675 -/
theorem grid_potential_arc {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) (u v : Fin (lift_order t))
    (he : (lift_graph ω).support.Adj u v) :
    let φ := grid_potential ht ω p
    grid_level u ≤ grid_level v ∧ φ v ≤ φ u + 2 * ((lift_graph ω).w u v : ℤ) ∧
    (φ v = φ u + 2 * ((lift_graph ω).w u v : ℤ) → φ u < φ v ∧
      on_visit u (grid_visit ht ω p (grid_level u)) ∧
      on_visit v (grid_visit ht ω p (grid_level v))) := by
  intro φ
  have hpos := (grid_weight_bound ht ω u v he).1
  rcases he with ⟨hs, _⟩ | ⟨hs, hw⟩
  · have hlev : grid_level u = grid_level v := congrArg (fun a : GridSite t => a.1.val) hs
    have hw : (lift_graph ω).w u v = 1 := ite_eq_left hs
    have hdiff : φ v - φ u = visit_penalty ht ω p (grid_level v) v -
        visit_penalty ht ω p (grid_level v) u := by
      simp only [φ, grid_potential, hlev, hs]
      omega
    refine ⟨hlev.le, ?_, fun heq => ⟨by omega, ?_⟩⟩
    · unfold visit_penalty at hdiff
      rw [hs] at hdiff
      split_ifs at hdiff <;> omega
    · rw [hlev]
      unfold visit_penalty at hdiff
      rw [hs] at hdiff
      split_ifs at hdiff <;> first | omega | exact ⟨Or.inl (by assumption), Or.inr (by assumption)⟩
  · have hlev : grid_level v = grid_level u + 1 := hs.1
    have htight := tight_crossing ht ω hp hs hw
    refine ⟨by omega, ?_, fun heq => ⟨by omega, (htight heq.ge).2⟩⟩
    exact le_of_not_gt fun h => h.ne (htight h.le).1.symm

/-- INTERNAL: The potential at each entry equals twice the cost of the
canonical prefix. Its value at the exit cannot be smaller.
TEXLINE: m_edges.tex:609-618,649-667 -/
theorem grid_potential_entry {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) {j : ℕ} (hj : j ≤ grid_last t) :
    let φ := grid_potential ht ω p
    let a := grid_visit ht ω p j
    φ a.1 = 2 * (visit_cost ht ω p j : ℤ) ∧ φ a.1 ≤ φ a.2 := by
  intro φ a
  have ha : on_visit a.1 (grid_visit ht ω p j) := Or.inl rfl
  have hb : on_visit a.2 (grid_visit ht ω p j) := Or.inr rfl
  have hxy := (grid_containment ht hp hj).2
  unfold φ grid_potential
  dsimp only
  rw [visit_layer hp hj ha, visit_layer hp hj hb, visit_decode ha, visit_decode hb, hxy]
  unfold visit_penalty
  rw [visit_decode ha, visit_decode hb]
  simp only [sub_self, mul_zero, add_zero, ↓reduceIte, a, true_and]
  split <;> simp

/-- INTERNAL: All cost-bounded ordered segments follow the grid visits.
The inequality on the competitor is an upper bound on its cost. Summing
the potential inequalities in the other direction forces equality.
TEXLINE: m_edges.tex:83-91,649-675 -/
theorem grid_routes_ordered {t : ℕ} (ht : 32 ≤ t) (ω : GridLabels t)
    {p : GridRoute} (hp : p ∈ grid_routes t) : grid_ordered ht ω p := by
  let φ := grid_potential ht ω p
  let marked (u : Fin (lift_order t)) := on_visit u (grid_visit ht ω p (grid_level u))
  have hwalk := @potential_walk _ (lift_graph ω) φ grid_level marked
    (grid_potential_arc ht ω hp)
  unfold grid_ordered
  intro visit ends u v hne hseg
  obtain ⟨a, b, c, hcost⟩ := hseg
  obtain ⟨_, ha, _⟩ := hwalk a
  obtain ⟨hle, hb, htight⟩ := hwalk b
  obtain ⟨_, hc, _⟩ := hwalk c
  have hstart : φ ends.1 = 0 := by
    rw [show ends.1 = (grid_visit ht ω p 0).1 from rfl,
      show φ = grid_potential ht ω p from rfl, (grid_potential_entry ht ω hp (Nat.zero_le _)).1]
    simp [visit_cost]
  have hend : φ ends.2 = 2 * (visit_cost ht ω p (grid_last t) : ℤ) :=
    (grid_potential_entry ht ω hp le_rfl).1
  obtain ⟨hlt, hu, hv⟩ := (htight (by omega)).resolve_left hne
  refine ⟨hle, hu, hv, ?_⟩
  intro heq
  have horder : φ (visit (grid_level u)).1 ≤ φ (visit (grid_level u)).2 :=
    (grid_potential_entry ht ω hp (grid_level_le u)).2
  change on_visit v (visit (grid_level v)) at hv
  rw [← heq] at hv
  change on_visit u (visit (grid_level u)) at hu
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact Prod.ext hu hv
  · rw [hu, hv] at hlt
    exact (hlt.not_ge horder).elim
  · exact (hne (hu.trans hv.symm)).elim

open Arlib.Probability

/-- INTERNAL: The finite product of uniform endpoint labels. The two ends
of a crossing use distinct coordinates, permitting tests at adjacent sites.
TEXLINE: m_edges.tex:599-604,768-811 -/
noncomputable abbrev label_coins (ι : Type) [Fintype ι] [DecidableEq ι] {c : ℕ}
    (hc : 0 < c) : CoinSpace :=
  prodSpace (fun (_ : ι) (_ : Fin c) => (c : ℝ)⁻¹)
    (by intros; positivity) (by
      intro i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (by positivity)])

/-- INTERNAL: A separate coordinate for each end of each ordered site pair.
The first bit value labels the tail, the second labels the head.
TEXLINE: m_edges.tex:603 -/
abbrev GridKey (t : ℕ) := Bool × GridSite t × GridSite t

/-- INTERNAL: Reassemble independent coordinate labels into one assignment.
TEXLINE: m_edges.tex:603 -/
def sample_labels {t : ℕ} (σ : GridKey t → Fin (t ^ 9)) : GridLabels t :=
  fun a b => (σ (false, a, b), σ (true, a, b))

/-- INTERNAL: A uniform tail with two extra bits of saving leaves at most a
quarter of the probability mass in the union.
TEXLINE: m_edges.tex:1033-1040,1062-1074 -/
theorem small_union (P : FinProb) {ι : Type} [DecidableEq ι] (I : Finset ι)
    (E : ι → P.Event) {k : ℕ} (hsize : I.card ≤ 2 ^ k)
    (htail : ∀ i ∈ I, P.Pr (E i) ≤ 1 / (2 : ℝ) ^ (k + 2)) :
    P.Pr (I.biUnion E) ≤ 1 / 4 := by
  apply (P.Pr_biUnion_le_card_mul I E htail).trans
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, pow_add]
  have h : (I.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hsize
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)

/-- INTERNAL: For at most 2bc independent coordinates, the number
hitting a specified label has exponential moment at most 2^(4b).
TEXLINE: m_edges.tex:1062-1074 -/
theorem load_moment {ι : Type} [Fintype ι] [DecidableEq ι] {c b : ℕ}
    (hc : 0 < c) (s : Finset ι) (a : Fin c) (hs : s.card ≤ c * (2 * b)) :
    (label_coins ι hc).toFinProb.Ex
      (fun σ => (2 : ℝ) ^ (s.filter fun i => σ i = a).card) ≤ (2 : ℝ) ^ (4 * b) := by
  let f (_ : ι) (x : Fin c) : ℝ := if x = a then 2 else 1
  have hf (i : ι) : (∑ x : Fin c, (c : ℝ)⁻¹ * f i x) = 1 + (c : ℝ)⁻¹ := by
    have h (x : Fin c) : (c : ℝ)⁻¹ * f i x =
        (c : ℝ)⁻¹ + if x = a then (c : ℝ)⁻¹ else 0 := by
      unfold f
      split <;> ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
    simp
  have hprod (σ : ι → Fin c) :
      (2 : ℝ) ^ (s.filter fun i => σ i = a).card = ∏ i ∈ s, f i (σ i) := by
    rw [← Finset.prod_const]
    exact Finset.prod_filter (fun i => σ i = a) (fun _ => (2 : ℝ))
  simp_rw [hprod]
  unfold label_coins
  rw [Ex_prod_apply, Finset.prod_congr rfl (fun i _ => hf i), Finset.prod_const]
  calc
    _ ≤ (1 + (c : ℝ)⁻¹) ^ (c * (2 * b)) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hs
    _ ≤ ((2 : ℝ) ^ 2) ^ (2 * b) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_three.le.trans (by norm_num))
    _ = _ := by rw [← pow_mul, ← Nat.mul_assoc]

/-- INTERNAL: Markov in the form used by both finite union bounds.
TEXLINE: m_edges.tex:1033-1040,1062-1074 -/
theorem tail_of_moment (P : FinProb) (X : P.Ω → ℝ) (E : P.Event)
    {b : ℝ} {k : ℕ} (hb : 0 < b) (hx : ∀ σ, 0 ≤ X σ) (hex : P.Ex X ≤ b)
    (h : ∀ σ ∈ E, b * 2 ^ k ≤ X σ) : P.Pr E ≤ 1 / (2 : ℝ) ^ k := by
  have hsub : E ⊆ Finset.univ.filter fun σ => b * 2 ^ k ≤ X σ :=
    fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h σ hσ⟩
  apply ((P.Pr_mono hsub).trans (P.markov X hx (by positivity))).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right hex (by positivity)

/-- INTERNAL: Keys for incoming (true) or outgoing (false) crossing
labels at a product site.
TEXLINE: m_edges.tex:1062-1074 -/
noncomputable def load_keys {t : ℕ} (d : Bool) (a : GridSite t) : Finset (GridKey t) :=
  Finset.univ.filter fun k => k.1 = d ∧ (if d then k.2.2 else k.2.1) = a ∧
    grid_step k.2.1 k.2.2

/-- INTERNAL: There is at most one incident key of a given direction and
slope. The resulting degree bound is twice the label count times t^114.
TEXLINE: m_edges.tex:281-297,1062-1074 -/
theorem key_count {t : ℕ} (d : Bool) (a : GridSite t) :
    (load_keys d a).card ≤ t ^ 9 * (2 * t ^ 114) := by
  let f (k : GridKey t) := grid_delta k.2.1 k.2.2 - 1
  have hmap : Set.MapsTo f ↑(load_keys d a) ↑(Finset.range (2 * t ^ 123)) := by
    intro k hk
    obtain ⟨hl, hu, _⟩ := grid_step_spec (Finset.mem_filter.mp hk).2.2.2
    exact Finset.mem_range.mpr (by unfold f; omega)
  have hinj : Set.InjOn f ↑(load_keys d a) := by
    rintro ⟨d₁, a₁, b₁⟩ h₁ ⟨d₂, a₂, b₂⟩ h₂ he
    simp only [Finset.mem_coe, load_keys, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨hd₁, h₁, hs₁⟩ := h₁
    obtain ⟨hd₂, h₂, hs₂⟩ := h₂
    subst d₁ d₂
    have hl₁ := (grid_step_spec hs₁).1
    have hl₂ := (grid_step_spec hs₂).1
    have hd : grid_delta a₁ b₁ = grid_delta a₂ b₂ := by
      change grid_delta a₁ b₁ - 1 = grid_delta a₂ b₂ - 1 at he
      omega
    cases d
    · change a₁ = a at h₁
      change a₂ = a at h₂
      subst a₁ a₂
      rw [grid_step_unique hs₁ hs₂ hd]
    · change b₁ = a at h₁
      change b₂ = a at h₂
      subst b₁ b₂
      rw [grid_step_reverse hs₁ hs₂ hd]
  have h := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.card_range] at h
  rw [Nat.mul_left_comm, ← pow_add]
  exact h

/-- INTERNAL: Count the coordinates of one direction landing on a vertex.
TEXLINE: m_edges.tex:1062-1074 -/
noncomputable def key_load {t : ℕ} (σ : GridKey t → Fin (t ^ 9)) (d : Bool)
    (u : GridVertex t) : ℕ :=
  ((load_keys d u.1).filter fun k => σ k = u.2).card

/-- INTERNAL: The two directed loads bound the neighboring crossings
available to a short edge. Identify the opposite vertex by its site and
the other sampled label.
TEXLINE: m_edges.tex:1062-1094 -/
theorem boundary_load {t : ℕ} (σ : GridKey t → Fin (t ^ 9))
    (h : ∀ d u, key_load σ d u ≤ 8 * t ^ 114) (e : Fin (lift_order t) × Fin (lift_order t)) :
    (boundary_neighbors (lift_graph (sample_labels σ)) grid_level e).card ≤ 16 * t ^ 114 := by
  let G := lift_graph (sample_labels σ)
  let f := grid_decode t
  have cross {u v} (ha : G.support.Adj u v) (hl : grid_level u + 1 = grid_level v) :
      grid_step (f u).1 (f v).1 ∧ σ (false, (f u).1, (f v).1) = (f u).2 ∧
      σ (true, (f u).1, (f v).1) = (f v).2 := by
    rcases ha with ⟨he, _⟩ | ⟨hs, hω⟩
    · have hlev : grid_level u = grid_level v :=
        congrArg (fun a : GridSite t => a.1.val) he
      omega
    exact ⟨hs, Prod.mk.inj hω⟩
  unfold boundary_neighbors
  refine Finset.card_union_le _ _ |>.trans ?_
  have hadd := Nat.add_le_add (h true (f e.1)) (h false (f e.2))
  refine (Nat.add_le_add ?_ ?_).trans (hadd.trans (by omega))
  · apply Finset.card_le_card_of_injOn (fun w => (true, (f w).1, (f e.1).1))
    · intro w hw
      obtain ⟨hs, _, hσ⟩ := cross (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, rfl, hs⟩, hσ⟩
    · intro w hw z hz he
      have hw' := (cross (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2).2.1
      have hz' := (cross (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2).2.1
      have he' : (f w).1 = (f z).1 := (Prod.mk.inj (Prod.mk.inj he).2).1
      rw [he'] at hw'
      exact f.injective (Prod.ext he' (hw'.symm.trans hz'))
  · apply Finset.card_le_card_of_injOn (fun w => (false, (f e.2).1, (f w).1))
    · intro w hw
      obtain ⟨hs, hσ, _⟩ := cross (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, rfl, hs⟩, hσ⟩
    · intro w hw z hz he
      have hw' := (cross (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2).2.2
      have hz' := (cross (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2).2.2
      have he' : (f w).1 = (f z).1 := (Prod.mk.inj (Prod.mk.inj he).2).2
      rw [he'] at hw'
      exact f.injective (Prod.ext he' (hw'.symm.trans hz'))

/-- INTERNAL: Uniform independent labels on both ends of every crossing.
The finite Arlib product exposes disjoint-block expectation factorization
directly for the finite sums used here.
TEXLINE: m_edges.tex:599-604 -/
noncomputable abbrev grid_experiment {t : ℕ} (ht : 2 ^ 21 ≤ t) : FinProb :=
  (label_coins (GridKey t) (show 0 < t ^ 9 by
    have : 0 < t := by omega
    positivity)).toFinProb

/-- INTERNAL: Failure of one of the two load bounds at one vertex.
TEXLINE: m_edges.tex:1062-1074 -/
noncomputable def bad_load {t : ℕ} (ht : 2 ^ 21 ≤ t) (i : Bool × GridVertex t) :
    (grid_experiment ht).Event :=
  Finset.univ.filter fun σ => 8 * t ^ 114 < key_load σ i.1 i.2

/-- INTERNAL: Convert polynomial cardinalities into powers of two for
the finite union bounds.
TEXLINE: m_edges.tex:1033-1040 -/
theorem power_envelope {x t b : ℕ} (h : x ≤ t ^ b) : x ≤ 2 ^ (t * b) := by
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b)

/-- INTERNAL: Simultaneously bound all directed crossing loads, reserving
probability for the fixed-rank tests.
TEXLINE: m_edges.tex:1062-1074 -/
theorem load_error_bound {t : ℕ} (ht : 2 ^ 21 ≤ t) :
    (grid_experiment ht).Pr (Finset.univ.biUnion (bad_load ht)) ≤ 1 / 4 := by
  have ht0 : 0 < t := by omega
  have hc : 0 < t ^ 9 := by positivity
  apply small_union (k := t * 667)
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have hn := (lift_order_bounds (by omega : 32 ≤ t)).2
    apply power_envelope
    calc
      _ ≤ t * t ^ 666 := Nat.mul_le_mul (by omega : 2 ≤ t) hn
      _ = t ^ 667 := by rw [show 667 = 666 + 1 by rfl, pow_succ' t 666]
  intro i _
  have hm := load_moment hc (load_keys i.1 i.2.1) i.2.2 (key_count _ _)
  apply tail_of_moment (grid_experiment ht) (fun σ => (2 : ℝ) ^ key_load σ i.1 i.2)
    _ (by positivity : (0 : ℝ) < 2 ^ (4 * t ^ 114)) (fun _ => by positivity) hm
  intro σ hσ
  have h : 8 * t ^ 114 < key_load σ i.1 i.2 := (Finset.mem_filter.mp hσ).2
  have ht2 : 667 * t ≤ t ^ 114 := by
    have hle : 667 * t ≤ t ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hle.trans (Nat.pow_le_pow_right ht0 (by decide))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  omega

/-- INTERNAL: A function of two distinct label coordinates has the
uniform two-label average.
TEXLINE: m_edges.tex:768-772 -/
theorem pair_average {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (hc : 0 < c)
    {i j : ι} (hij : i ≠ j) (F : Fin c → Fin c → ℝ) :
    (label_coins ι hc).toFinProb.Ex (fun σ => F (σ i) (σ j)) =
      (c : ℝ)⁻¹ * ((c : ℝ)⁻¹ * ∑ x, ∑ y, F x y) := by
  let P := (label_coins ι hc).toFinProb
  let A (x : Fin c) (σ : ι → Fin c) : ℝ := if σ i = x then 1 else 0
  let B (x : Fin c) (σ : ι → Fin c) := F x (σ j)
  have hpoint (σ : ι → Fin c) : F (σ i) (σ j) = ∑ x, A x σ * B x σ := by
    simp [A, B]
  simp_rw [hpoint]
  rw [P.Ex_sum Finset.univ (fun x σ => A x σ * B x σ), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hind : P.Ex (fun σ => A x σ * B x σ) = P.Ex (A x) * P.Ex (B x) := by
    unfold P label_coins
    apply Ex_prodSpace_mul_of_disjoint _ _ _ (Finset.disjoint_singleton.mpr hij)
    · intro σ τ h
      unfold A
      rw [h i (Finset.mem_singleton_self _)]
    · intro σ τ h
      unfold B
      rw [h j (Finset.mem_singleton_self _)]
  have ha : P.Ex (A x) = (c : ℝ)⁻¹ := by
    unfold P label_coins A
    rw [Ex_apply _ _ _ i (fun z => if z = x then 1 else 0)]
    simp
  have hb : P.Ex (B x) = (c : ℝ)⁻¹ * ∑ y, F x y := by
    unfold P label_coins B
    rw [Ex_apply _ _ _ j (F x), Finset.mul_sum]
  exact hind.trans (congrArg₂ (· * ·) ha hb)

/-- INTERNAL: For a fixed rank test, give a factor two to success and
one to failure. Off the diagonal, at most one ordering can succeed, even
with tied ranks. Thus the mean factor is at most 7/4.
TEXLINE: m_edges.tex:768-772, n_edges.tex:107-125 -/
theorem comparison_average {ι : Type} [Fintype ι] [DecidableEq ι] {c n : ℕ}
    (hc : 2 ≤ c) {i j : ι} (hij : i ≠ j)
    (f : Fin c → Fin n) (hf : Function.Injective f) (ρ : Fin n → Fin n) :
    (label_coins ι (show 0 < c by omega)).toFinProb.Ex (fun σ =>
      if f (σ i) ≠ f (σ j) ∧ ¬ ρ (f (σ i)) < ρ (f (σ j)) then 1 else 2) ≤ 7 / 4 := by
  let F (x y : Fin c) : ℝ := if f x ≠ f y ∧ ¬ ρ (f x) < ρ (f y) then 1 else 2
  have hpair (x y : Fin c) : F x y + F y x ≤ 3 + if x = y then 1 else 0 := by
    by_cases he : x = y
    · subst y
      norm_num [F]
    · have hne := hf.ne he
      simp only [F, ne_eq, hne, hne.symm, he, not_false_eq_true, true_and, ↓reduceIte]
      rcases le_total (ρ (f x)) (ρ (f y)) with h | h
      · rw [ite_eq_left h.not_gt]
        split <;> norm_num
      · rw [ite_eq_left h.not_gt]
        split <;> norm_num
  have hsum : (∑ x, ∑ y, F x y) + (∑ x, ∑ y, F x y) ≤
      (c : ℝ) * ((c : ℝ) * 3 + 1) := by
    calc
      _ = (∑ x, ∑ y, F x y) + (∑ y, ∑ x, F x y) := congrArg _ Finset.sum_comm
      _ = ∑ x, ∑ y, (F x y + F y x) := by simp only [Finset.sum_add_distrib]
      _ ≤ ∑ x : Fin c, ∑ y : Fin c, (3 + if x = y then 1 else 0 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y
      _ = _ := by simp [Finset.sum_add_distrib, mul_add]
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  rw [pair_average _ hij F, inv_mul_le_iff₀ hc0, inv_mul_le_iff₀ hc0]
  nlinarith

/-- INTERNAL: Coordinate pair used by a single internal comparison.
TEXLINE: m_edges.tex:768-811 -/
def test_keys {t : ℕ} (ht : 32 ≤ t) (r : GridRoute × ℕ) : GridKey t × GridKey t :=
  let a := grid_site_at ht r.1
  ((true, a (r.2 - 1), a r.2), (false, a r.2, a (r.2 + 1)))

/-- INTERNAL: Layer tags distinguish different positions. At a fixed
position, injectivity of the projected crossings distinguishes the routes.
Head and tail coordinates are always distinct, including at consecutive tests.
TEXLINE: m_edges.tex:780-811,934-982 -/
theorem test_keys_disjoint {t : ℕ} (ht : 32 ≤ t) {T : Finset GridRoute}
    (hT : T ⊆ grid_routes t)
    (hinj : ∀ i : ℕ, Set.InjOn (fun p => (grid_position p i, grid_position p (i + 1))) ↑T)
    (r : GridRoute × ℕ) (hr : r ∈ T ×ˢ Finset.Ico 1 (grid_last t))
    (s : GridRoute × ℕ) (hs : s ∈ T ×ˢ Finset.Ico 1 (grid_last t)) (hne : r ≠ s) :
    Disjoint {(test_keys ht r).1, (test_keys ht r).2}
      ({(test_keys ht s).1, (test_keys ht s).2} : Finset (GridKey t)) := by
  obtain ⟨hp, hj⟩ := Finset.mem_product.mp hr
  obtain ⟨hq, hk⟩ := Finset.mem_product.mp hs
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
  obtain ⟨hk₀, hk₁⟩ := Finset.mem_Ico.mp hk
  have hmid (e : grid_site_at ht r.1 r.2 = grid_site_at ht s.1 s.2) : r.2 = s.2 := by
    have h := (grid_containment ht (hT hp) hj₁.le).1
    rw [e, (grid_containment ht (hT hq) hk₁.le).1] at h
    exact h.symm
  have hpos (i : ℕ) (hi : i ≤ grid_last t)
      (e : grid_site_at ht r.1 i = grid_site_at ht s.1 i) :
      grid_position r.1 i = grid_position s.1 i := by
    rw [← (grid_containment ht (hT hp) hi).2, ← (grid_containment ht (hT hq) hi).2, e]
  rw [Finset.disjoint_left]
  intro k hr' hs'
  simp only [Finset.mem_insert, Finset.mem_singleton, test_keys] at hr' hs'
  rcases hr' with rfl | rfl <;> rcases hs' with h | h
  · obtain ⟨ha, hb⟩ := Prod.mk.inj (Prod.mk.inj h).2
    have he := hmid hb
    rw [← he] at ha hb
    apply hne
    refine Prod.ext (hinj (r.2 - 1) hp hq (Prod.ext (hpos _ (by omega) ha) ?_)) he
    simp only [show r.2 - 1 + 1 = r.2 by omega]
    exact hpos _ hj₁.le hb
  · cases (Prod.mk.inj h).1
  · cases (Prod.mk.inj h).1
  · obtain ⟨ha, hb⟩ := Prod.mk.inj (Prod.mk.inj h).2
    have he := hmid ha
    rw [← he] at ha hb
    exact hne (Prod.ext (hinj r.2 hp hq
      (Prod.ext (hpos _ hj₁.le ha) (hpos _ hj₁ hb))) he)

/-- INTERNAL: Exponential factor for a comparison, with value two exactly
at a success. The product is over the original fixed set of tests.
TEXLINE: m_edges.tex:961-982 -/
noncomputable def rank_factor {t : ℕ} (ht : 32 ≤ t) (ρ : Fin (lift_order t) → Fin (lift_order t))
    (r : GridRoute × ℕ) (σ : GridKey t → Fin (t ^ 9)) : ℝ :=
  let a := grid_visit ht (sample_labels σ) r.1 r.2
  if a.1 ≠ a.2 ∧ ¬ ρ a.1 < ρ a.2 then 1 else 2

/-- INTERNAL: Factor the expectation over the pairwise disjoint blocks of
actual labels read by a fixed set of comparisons. This establishes joint
independence for the moment argument, even at adjacent layers.
TEXLINE: m_edges.tex:780-811,934-982 -/
theorem rank_moment {t : ℕ} (ht : 2 ^ 21 ≤ t) (ht32 : 32 ≤ t)
    (ρ : Fin (lift_order t) → Fin (lift_order t)) {T : Finset GridRoute}
    (hT : T ⊆ grid_routes t)
    (hinj : ∀ i : ℕ, Set.InjOn (fun p => (grid_position p i, grid_position p (i + 1))) ↑T) :
    let J := Finset.Ico 1 (grid_last t)
    (grid_experiment ht).Ex (fun σ => ∏ r ∈ T ×ˢ J, rank_factor ht32 ρ r σ) ≤
      (7 / 4 : ℝ) ^ (T.card * J.card) := by
  intro J
  have ht0 : 0 < t := by omega
  have hc : 2 ≤ t ^ 9 := by
    have h : t ^ 1 ≤ t ^ 9 := Nat.pow_le_pow_right ht0 (by decide)
    rw [pow_one] at h
    omega
  let C := label_coins (GridKey t) (show 0 < t ^ 9 by omega)
  let D (r : GridRoute × ℕ) : Finset (GridKey t) :=
    {(test_keys ht32 r).1, (test_keys ht32 r).2}
  let f (r : GridRoute × ℕ) (x : Fin (t ^ 9)) :=
    (grid_decode t).symm (grid_site_at ht32 r.1 r.2, x)
  have hrepr (r) (hr : r ∈ T ×ˢ J) (σ : GridKey t → Fin (t ^ 9)) :
      rank_factor ht32 ρ r σ =
        (if f r (σ (test_keys ht32 r).1) ≠ f r (σ (test_keys ht32 r).2) ∧
          ¬ ρ (f r (σ (test_keys ht32 r).1)) < ρ (f r (σ (test_keys ht32 r).2))
        then 1 else 2) := by
    obtain ⟨hj, hk⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hr).2
    have hne : r.2 ≠ 0 := by omega
    simp only [rank_factor, grid_visit, ite_eq_right hne, ite_eq_right hk.ne, f, test_keys,
      sample_labels]
    rfl
  have hpos : ∀ i x, 0 < C.coinMass i x := by
    intro i x
    change 0 < (↑(t ^ 9 : ℕ) : ℝ)⁻¹
    positivity
  have hdep : ∀ r ∈ T ×ˢ J, ∀ σ τ : GridKey t → Fin (t ^ 9),
      (∀ i ∈ D r, σ i = τ i) → rank_factor ht32 ρ r σ = rank_factor ht32 ρ r τ := by
    intro r hr σ τ he
    rw [hrepr r hr, hrepr r hr, he (test_keys ht32 r).1 (by simp [D]),
      he (test_keys ht32 r).2 (by simp [D])]
  have hfact := C.Ex_prod_of_disjoint hpos D (rank_factor ht32 ρ) (T ×ˢ J)
    hdep (test_keys_disjoint ht32 hT hinj)
  refine hfact.trans_le ?_
  rw [← Finset.card_product]
  refine (Finset.prod_le_prod₀ ?_ ?_).trans (Finset.prod_const (s := T ×ˢ J) (7 / 4 : ℝ)).le
  · intro r _
    apply FinProb.Ex_nonneg
    intro σ
    unfold rank_factor
    dsimp only
    split <;> norm_num
  · intro r hr
    have he : (test_keys ht32 r).1 ≠ (test_keys ht32 r).2 := by
      intro he
      cases (Prod.mk.inj he).1
    have hf : Function.Injective (f r) := fun _ _ h =>
      (Prod.mk.inj ((grid_decode t).symm.injective h)).2
    have heq := funext (hrepr r hr)
    rw [heq]
    exact comparison_average hc he (f r) hf ρ

/-- INTERNAL: Multiplying by a factor two for every failure recovers
two to the full number of tests. No adaptive subset occurs in this identity.
TEXLINE: m_edges.tex:961-982 -/
theorem rank_product {t : ℕ} (ht : 32 ≤ t) (ρ : Fin (lift_order t) → Fin (lift_order t))
    (T : Finset GridRoute) (J : Finset ℕ) (σ : GridKey t → Fin (t ^ 9)) :
    (∏ r ∈ T ×ˢ J, rank_factor ht ρ r σ) *
        2 ^ (∑ p ∈ T, (failed_centers J (grid_visit ht (sample_labels σ) p) ρ).card) =
      (2 : ℝ) ^ (T.card * J.card) := by
  rw [Finset.prod_product, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    Nat.mul_comm T.card, pow_mul, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p _
  let a := grid_visit ht (sample_labels σ) p
  let fail (j : ℕ) := (a j).1 ≠ (a j).2 ∧ ¬ ρ (a j).1 < ρ (a j).2
  change (∏ j ∈ J, if fail j then (1 : ℝ) else 2) * 2 ^ (J.filter fail).card = 2 ^ J.card
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul, ← pow_add,
    Nat.add_comm, Finset.card_filter_add_card_filter_not]

/-- INTERNAL: At most one eighth failures give a gain of at least
one bit per sixteen tests over the moment bound.
TEXLINE: m_edges.tex:961-982,1033-1040 -/
theorem comparison_decay {M F k : ℕ} {X : ℝ} (hF : 8 * F ≤ M) (hk : 16 * k ≤ M)
    (hX : X * 2 ^ F = (2 : ℝ) ^ M) :
    (7 / 4 : ℝ) ^ M * 2 ^ k ≤ X := by
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ F)
  rw [hX, mul_assoc, ← pow_add]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm M 16, pow_mul, ← pow_mul (2 : ℝ) (k + F),
    ← pow_mul (2 : ℝ) M]
  calc
    _ ≤ ((7 / 4 : ℝ) ^ 16) ^ M * (2 : ℝ) ^ M * 2 ^ (M * 2) := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity)
    _ = ((7 / 4 : ℝ) ^ 16 * 2) ^ M * 2 ^ (M * 2) := by rw [mul_pow]
    _ ≤ ((2 : ℝ) ^ 14) ^ M * 2 ^ (M * 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) M)
        (by positivity)
    _ = (2 : ℝ) ^ (M * 16) := by rw [← pow_mul, ← pow_add, show 14 * M + M * 2 = M * 16 by omega]

/-- INTERNAL: Only fixed sets with disjoint crossing keys enter the
union. All rank functions are allowed, including those with ties.
TEXLINE: m_edges.tex:993-1040 -/
noncomputable def rank_trials (t : ℕ) :
    Finset ((Fin (lift_order t) → Fin (lift_order t)) × Finset GridRoute) :=
  Finset.univ ×ˢ (((grid_routes t).powersetCard (t ^ 497)).filter fun T : Finset GridRoute =>
    ∀ i : ℕ, Set.InjOn (fun p => (grid_position p i, grid_position p (i + 1))) ↑T)

/-- INTERNAL: Count at most N^N rank assignments and |Π|^K choices of
routes. Keep the sharper order bound 32t^615 in the exponent.
TEXLINE: m_edges.tex:1033-1040 -/
theorem rank_trial_count {t : ℕ} (ht : 32 ≤ t) :
    (rank_trials t).card ≤ 2 ^ (32768 * t ^ 616) := by
  have ht0 : 0 < t := by omega
  have hn : lift_order t ≤ 32 * t ^ 615 := by
    unfold lift_order GridVertex
    rw [Fintype.card_prod, Fintype.card_fin]
    have h := Nat.mul_le_mul_right (t ^ 9) (grid_sites_card ht).2
    rw [Nat.mul_assoc, ← pow_add, show 606 + 9 = 615 by rfl] at h
    exact h
  have hm : (grid_routes t).card ≤ t ^ 733 := by
    rw [grid_route_count, show 733 = 732 + 1 by rfl, pow_succ' t 732]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc : (t * 666) * lift_order t ≤ 21312 * t ^ 616 := by
    calc
      _ ≤ (t * 666) * (32 * t ^ 615) := Nat.mul_le_mul_left _ hn
      _ = _ := by
        rw [Nat.mul_comm t 666, Nat.mul_mul_mul_comm, show 616 = 615 + 1 by rfl, pow_succ' t 615]
  have hd : (t * 733) * t ^ 497 ≤ 733 * t ^ 616 := by
    rw [Nat.mul_comm t 733, Nat.mul_assoc, ← pow_succ', show 497 + 1 = 498 by rfl]
    rw [show 616 = 498 + 118 by rfl, pow_add t 498 118]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  unfold rank_trials
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (power_envelope (lift_order_bounds ht).2) _)
    ((Finset.card_filter_le _ _).trans (c := (2 ^ (t * 733)) ^ (t ^ 497)) ?_)).trans ?_
  · rw [Finset.card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (power_envelope hm) _)
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- INTERNAL: Too few failed comparisons on one fixed trial.
TEXLINE: m_edges.tex:934-982,1033-1040 -/
noncomputable def bad_rank {t : ℕ} (ht : 2 ^ 21 ≤ t) (ht32 : 32 ≤ t)
    (i : (Fin (lift_order t) → Fin (lift_order t)) × Finset GridRoute) :
    (grid_experiment ht).Event :=
  let J := Finset.Ico 1 (grid_last t)
  Finset.univ.filter fun σ => 8 * (∑ p ∈ i.2,
    (failed_centers J (grid_visit ht32 (sample_labels σ) p) i.1).card) ≤ i.2.card * J.card

/-- INTERNAL: The error for all rank trials is at most a quarter. The
fixed test count is at least t^617, enough to pay for the entire union.
TEXLINE: m_edges.tex:1033-1040 -/
theorem rank_error_bound {t : ℕ} (ht : 2 ^ 21 ≤ t) (ht32 : 32 ≤ t) :
    (grid_experiment ht).Pr ((rank_trials t).biUnion (bad_rank ht ht32)) ≤ 1 / 4 := by
  apply small_union _ _ _ (rank_trial_count ht32)
  rintro ⟨ρ, T⟩ hi
  obtain ⟨_, hT⟩ := Finset.mem_product.mp hi
  obtain ⟨hpow, hinj⟩ := Finset.mem_filter.mp hT
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpow
  let J := Finset.Ico 1 (grid_last t)
  have ht0 : 0 < t := by omega
  have hJ : t ^ 120 ≤ J.card := by
    have h : t ^ 1 ≤ t ^ 120 := Nat.pow_le_pow_right ht0 (by decide)
    rw [pow_one] at h
    rw [Nat.card_Ico, grid_last]
    omega
  have hsize : 16 * (32768 * t ^ 616 + 2) ≤ T.card * J.card := by
    rw [hcard]
    refine le_trans ?_ (Nat.mul_le_mul_left _ hJ)
    rw [← pow_add, show 497 + 120 = 617 by rfl, show 617 = 616 + 1 by rfl, pow_succ' t 616]
    have h := Nat.mul_le_mul_right (t ^ 616) ht
    have hp : 0 < t ^ 616 := by positivity
    omega
  apply tail_of_moment (grid_experiment ht) (fun σ => ∏ r ∈ T ×ˢ J, rank_factor ht32 ρ r σ)
    _ (by positivity : (0 : ℝ) < (7 / 4 : ℝ) ^ (T.card * J.card)) _ (rank_moment ht ht32 ρ hsub hinj)
  · intro σ hσ
    exact comparison_decay (Finset.mem_filter.mp hσ).2 hsize (rank_product ht32 ρ T J σ)
  · intro σ
    apply Finset.prod_nonneg
    intro r _
    unfold rank_factor
    dsimp only
    split <;> norm_num

end Formalization48AssadiStoc25Paths.Analysis

open Formalization48AssadiStoc25Paths Formalization48AssadiStoc25Paths.Analysis
open scoped Classical

/-- INTERNAL: Proof-side owner for `Formalization48AssadiStoc25Paths.thm_lb_m_family`.
TEXLINE: main.tex:244-246 -/
theorem Formalization48AssadiStoc25Paths.Analysis.proveFamilyExclusion (hprior : Formalization48AssadiStoc25Paths.Prior) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∃ a : ℝ, 0 < a ∧
    ∃ B : ℕ, ∀ L : ℕ, ∃ n : ℕ, max 2 L ≤ n ∧
    ∃ G : Formalization48AssadiStoc25Paths.WeightedDigraph (Fin n) ℕ,
      (∀ u v, G.support.Adj u v → 1 ≤ G.w u v ∧ G.w u v ≤ n ^ B) ∧
      ∀ (g : ℕ) (D : Fin g → Formalization48AssadiStoc25Paths.WeightedDigraph (Fin n) ℝ),
        Formalization48AssadiStoc25Paths.IsExactDAGCover G D →
        (g : ℝ) < a * (n : ℝ) ^ (1 / 6 : ℝ) →
        ((Formalization48AssadiStoc25Paths.edges G).card : ℝ) ^ (1 + ε₀) < ((Formalization48AssadiStoc25Paths.extra G D).card : ℝ) := by
  cases hprior
  refine ⟨1 / 730, by norm_num, 1, by norm_num, 3, ?_⟩
  intro L
  let t := max (2 ^ 21) L
  have ht : 2 ^ 21 ≤ t := le_max_left _ _
  have ht32 : 32 ≤ t := by omega
  suffices lift :
      ∃ n : ℕ, t ≤ n ∧ n ≤ t ^ 666 ∧
      ∃ G : WeightedDigraph (Fin n) ℕ,
        (∀ u v, G.support.Adj u v → 1 ≤ G.w u v ∧ G.w u v ≤ n ^ 3) ∧
        (edges G).card ≤ t ^ 730 ∧
      ∃ (P : Finset (Fin n × Fin n)) (J : Finset ℕ) (level : Fin n → ℕ)
        (xy : Fin n → ℕ × ℕ) (route : Fin n × Fin n → GridRoute)
        (cost color : Fin n × Fin n → ℕ) (test : Fin n × Fin n → ℕ → Fin n × Fin n),
        4 * t ^ 732 ≤ P.card ∧
        (∀ z ∈ P, dist (castWeights G) z.1 z.2 ≤ ((cost z : ℝ) : EReal)) ∧
        Set.InjOn route ↑P ∧
        (∀ z ∈ P, grid_projection G level xy z (cost z) (route z)) ∧
        (∀ e, (boundary_neighbors G level e).card ≤ 16 * t ^ 114) ∧
        (∀ z ∈ P, ∀ j ∈ J, critical_cut G level z (cost z) j (test z j)) ∧
        (∀ z ∈ P, color z < 4 * t ^ 123) ∧
        8 * (t ^ 114 * 2) ≤ J.card ∧ rank_obstruction P J test color (t ^ 497) by
    obtain ⟨n, htn, hn, G, hw, hm, P, J, level, xy, route, cost, color, test, hp, hd,
      hinj, hproj, hload, hcut, hcol, hJ, hobs⟩ := lift
    refine ⟨n, (max_le (by omega : 2 ≤ t) (le_max_right _ _)).trans htn, G, hw, ?_⟩
    have hinc := grid_incidence_bounds hinj hproj
    exact integral_cover_exclusion ht32 hn hm hp hd (fun e he => (hinc e he).1)
      (fun e he => (hinc e he).2.trans (hload e)) hcut hcol hJ hobs
  let level (u : Fin (lift_order t)) := (grid_decode t u).1.1.val
  let xy (u : Fin (lift_order t)) := grid_xy (grid_decode t u).1
  let last := grid_last t
  suffices realization :
      ∃ (ω : GridLabels t) (endpts : GridRoute → Fin (lift_order t) × Fin (lift_order t))
        (d : GridRoute → ℕ) (J : Finset ℕ)
        (compareAt : GridRoute → ℕ → Fin (lift_order t) × Fin (lift_order t)),
      (∀ p ∈ grid_routes t,
        xy (endpts p).1 = grid_position p 0 ∧ xy (endpts p).2 = grid_position p last ∧
        dist (castWeights (lift_graph ω)) (endpts p).1 (endpts p).2 ≤ ((d p : ℝ) : EReal) ∧
        grid_projection (lift_graph ω) level xy (endpts p) (d p) p ∧
        ∀ j ∈ J, critical_cut (lift_graph ω) level (endpts p) (d p) j (compareAt p j)) ∧
      (∀ e, (boundary_neighbors (lift_graph ω) level e).card ≤ 16 * t ^ 114) ∧
      8 * (t ^ 114 * 2) ≤ J.card ∧ grid_obstruction t J compareAt by
    obtain ⟨ω, endpts, d, J, compareAt, hroute, hload, hJ, hobs⟩ := realization
    obtain ⟨hlow, hupp⟩ := lift_order_bounds ht32
    have ht0 : 0 < t := by omega
    have ht1 (i : ℕ) (hi : 1 ≤ i) : t ≤ t ^ i := by
      simpa only [pow_one] using Nat.pow_le_pow_right ht0 hi
    have htn : t ≤ lift_order t := by
      have := ht1 243 (by decide)
      omega
    have hlast : 1 < last := by
      have := ht1 120 (by decide)
      unfold last grid_last
      omega
    have he : Set.InjOn endpts ↑(grid_routes t) := by
      intro p hp q hq heq
      obtain ⟨hp₀, hp₁, _⟩ := hroute p hp
      obtain ⟨hq₀, hq₁, _⟩ := hroute q hq
      rw [heq] at hp₀ hp₁
      exact grid_recovery (by omega) (hp₀.symm.trans hq₀) (hp₁.symm.trans hq₁) (.inl hlast)
    let P := (grid_routes t).image endpts
    let route := Function.invFunOn endpts ↑(grid_routes t)
    have hinj : Set.InjOn route ↑P := by
      unfold P
      rw [Finset.coe_image]
      exact Function.invFunOn_injOn_image _ _
    have hback (z) (hz : z ∈ P) : route z ∈ grid_routes t ∧ endpts (route z) = z := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      have h : route (endpts p) = p := he.leftInvOn_invFunOn hp
      exact ⟨h.symm ▸ hp, congrArg endpts h⟩
    have hmem := fun z hz => (hback z hz).1
    refine ⟨lift_order t, htn, hupp, lift_graph ω, grid_weight_bound ht32 ω,
      lift_edge_count (by omega : 128 ≤ t) ω, P, J, level, xy, route,
      (fun z => d (route z)), (fun z => grid_color (route z)), (fun z => compareAt (route z)),
      ?_, ?_, hinj, ?_, hload, ?_, ?_, hJ, rank_obstruction_of_grid hinj hmem hobs⟩
    · exact ((Finset.card_image_of_injOn he).trans (grid_route_count t)).ge
    · intro z hz
      simpa only [(hback z hz).2] using (hroute _ (hmem z hz)).2.2.1
    · intro z hz
      simpa only [(hback z hz).2] using (hroute _ (hmem z hz)).2.2.2.1
    · intro z hz
      simpa only [(hback z hz).2] using (hroute _ (hmem z hz)).2.2.2.2
    · intro z hz
      have hp := hmem z hz
      simp only [grid_routes, Finset.mem_product, Finset.mem_range] at hp
      change (route z).1.2 + (route z).2.2 < 4 * t ^ 123
      omega
  let ends (ω : GridLabels t) (p : GridRoute) :=
    ((grid_visit ht32 ω p 0).1, (grid_visit ht32 ω p last).1)
  let cost (ω : GridLabels t) (p : GridRoute) := visit_cost ht32 ω p last
  let J := Finset.Ico 1 last
  suffices good : ∃ ω : GridLabels t,
      (∀ p ∈ grid_routes t,
        grid_projection (lift_graph ω) level xy (ends ω p) (cost ω p) p ∧
        ∀ j ∈ J, critical_cut (lift_graph ω) level (ends ω p) (cost ω p) j
          (grid_visit ht32 ω p j)) ∧
      (∀ e, (boundary_neighbors (lift_graph ω) level e).card ≤ 16 * t ^ 114) ∧
      grid_obstruction t J (grid_visit ht32 ω) by
    obtain ⟨ω, hgeom, hload, hobs⟩ := good
    refine ⟨ω, ends ω, cost ω, J, grid_visit ht32 ω, ?_, hload, grid_centers ht32, hobs⟩
    intro p hp
    refine ⟨?_, ?_, ?_, hgeom p hp⟩
    · simpa only [xy, ends, grid_visit, Equiv.apply_symm_apply] using
        (grid_containment ht32 hp (Nat.zero_le _)).2
    · simpa only [xy, ends, grid_visit, Equiv.apply_symm_apply] using
        (grid_containment ht32 hp (le_refl (grid_last t))).2
    · obtain ⟨q, hq⟩ := walk_to_visit ht32 ω hp (le_refl (grid_last t))
      have hw := (walk_cost_nat (lift_graph ω) q).trans (congrArg Nat.cast hq)
      exact (iInf_le _ q).trans (EReal.coe_le_coe_iff.mpr hw.le)
  suffices joint : ∃ ω : GridLabels t,
      (∀ p ∈ grid_routes t, grid_ordered ht32 ω p) ∧
      (∀ e, (boundary_neighbors (lift_graph ω) grid_level e).card ≤ 16 * t ^ 114) ∧
      grid_obstruction t J (grid_visit ht32 ω) by
    obtain ⟨ω, hord, hload, hobs⟩ := joint
    refine ⟨ω, ?_, hload, hobs⟩
    intro p hp
    exact ⟨visit_projection hp (hord p hp), fun _ hj => visit_cut hp (hord p hp) hj⟩
  suffices labels : ∃ ω : GridLabels t,
      (∀ e, (boundary_neighbors (lift_graph ω) grid_level e).card ≤ 16 * t ^ 114) ∧
      grid_obstruction t J (grid_visit ht32 ω) by
    obtain ⟨ω, hload, hobs⟩ := labels
    exact ⟨ω, fun _ hp => grid_routes_ordered ht32 ω hp, hload, hobs⟩
  let P := grid_experiment ht
  let A := Finset.univ.biUnion (bad_load ht)
  let B := (rank_trials t).biUnion (bad_rank ht ht32)
  have hsmall : P.Pr (A ∪ B) < 1 := by
    refine (P.Pr_union_le A B).trans_lt ?_
    exact (add_le_add (load_error_bound ht) (rank_error_bound ht ht32)).trans_lt (by norm_num)
  have hex : ∃ σ : P.Ω, σ ∉ A ∪ B := by
    by_contra! h
    have hle := P.Pr_mono (show Finset.univ ⊆ A ∪ B from fun σ _ => h σ)
    rw [P.Pr_univ] at hle
    exact hsmall.not_ge hle
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨sample_labels σ, boundary_load σ ?_, ?_⟩
  · intro d u
    by_contra! h
    exact hσ (Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
      ⟨(d, u), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)))
  · intro ρ T hT hcard hinj
    apply lt_of_not_ge
    intro hbad
    have hi : (ρ, T) ∈ rank_trials t :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hT, hcard⟩, hinj⟩⟩
    exact hσ (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨(ρ, T), hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩)))

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · combined the load and rank bounds for the same lift and closed family exclusion.
* r1 · revised · counted strict predecessors to rank a DAG without the unavailable linear extension module.
-/
