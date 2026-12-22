import Formalization26KanellopoulosSoda.Model.Prelude
import Formalization26KanellopoulosSoda.Model.Prior
import Formalization26KanellopoulosSoda.Model.Operations
import Formalization26KanellopoulosSoda.Model.Program
import Formalization26KanellopoulosSoda.Meta.ModelClosure
import Formalization26KanellopoulosSoda.Interface.Encoding
import Formalization26KanellopoulosSoda.Interface.Pseudocode
import Formalization26KanellopoulosSoda.Interface.ProgramModel

/-!
# Correctness of the distinct-deadline Two-Visits algorithm

Proves `Analysis.distinct_linear_correct_proof`, the correctness half of Theorem
`thrm:distinct_linear` (main.tex:771): the run answers `some` exactly when a feasible
Def. `def:2V` schedule exists, and every returned schedule is feasible.

The program is transported to `Pseudocode.answer` by `distinctTwoVisits_val_eq_answer`
(Interface/ProgramModel.lean).  Everything below is about the pseudocode, with `m` the
stripped prefix length:

* **Bridge** (`correct_pass_iff`): `AllClustersPass d m ↔ ∀ j < m, g_j ≤ 2 d_j`.
* **Soundness** (`correct_schedule_feasible`): `position` is a bijection from the `2n` visits
  onto `[1, 2n]`, so `Pseudocode.schedule d` is well formed with `pos = position`; prefix
  nodes meet their deadlines through `g_j ≤ 2 d_j`, stripped nodes through `d_j > 2(j+1)`.
* **Completeness** (`correct_gap_le_of_feasible`): a slot-counting argument on `[1, 2d_j]`.
  This departs from the paper's route (normal form by swapping, clusters, Position
  Matching reduction, main.tex:592-732), which is not formalized here; for distinct
  deadlines the counting argument yields the same necessary condition directly.

`hprior` is not used: nothing in this proof is borrowed from prior work.
-/


set_option autoImplicit false

namespace Formalization26KanellopoulosSoda.Analysis

open Pseudocode

variable {n : ℕ}

/-- INTERNAL: the strip loop never lengthens the prefix (`m ≤ n`). TEXLINE: main.tex:551 -/
theorem correct_prefixLength_le (d : Fin n → ℕ) : prefixLength d ≤ n := by
  classical
  unfold prefixLength
  exact Nat.findGreatest_le n

/-- INTERNAL: the strip loop exits at a prefix satisfying its stop test. TEXLINE: main.tex:551 -/
theorem correct_stripStops (d : Fin n → ℕ) : StripStops d (prefixLength d) := by
  classical
  unfold prefixLength
  exact Nat.findGreatest_spec (m := 0) (Nat.zero_le n) (Or.inl rfl)

/-- INTERNAL: `seqA` reads the input deadline in range. -/
theorem correct_seqA_of_lt (d : Fin n → ℕ) (j : ℕ) (hj : j < n) : seqA d j = d ⟨j, hj⟩ := by
  simp [seqA, hj]

/-- INTERNAL: every deadline of the stripped prefix lies within the horizon `2m` (the main.tex:551 standing assumption, discharged from the loop exit). TEXLINE: main.tex:551 -/
theorem correct_prefix_le (d : Fin n → ℕ) (hmono : StrictMono d) :
    ∀ j < prefixLength d, seqA d j ≤ 2 * prefixLength d := by
  intro j hj
  have hmn := correct_prefixLength_le d
  rcases correct_stripStops d with h0 | h
  · omega
  · have h1 : prefixLength d - 1 < n := by omega
    rw [correct_seqA_of_lt d j (by omega)]
    rw [correct_seqA_of_lt d _ h1] at h
    exact le_trans (hmono.monotone (Fin.mk_le_mk.2 (by omega))) h

/-- INTERNAL: every stripped (0-based) node `j ≥ m` has `d_j > 2(j+1)`, so its visits fit at positions `2j+1, 2j+2`. TEXLINE: main.tex:551 -/
theorem correct_stripped_gt (d : Fin n → ℕ) (j : ℕ) (hj : j < n) (hjm : prefixLength d ≤ j) :
    2 * (j + 1) < d ⟨j, hj⟩ := by
  classical
  have h := Nat.findGreatest_is_greatest (P := StripStops d) (n := n) (k := j + 1)
    (by unfold prefixLength at hjm; omega) (by omega)
  unfold StripStops at h
  simp only [Nat.add_sub_cancel] at h
  rw [correct_seqA_of_lt d j hj] at h
  omega

/-- INTERNAL: in `[1, U]`, the positions that are no prefix deadline plus the prefix deadlines `≤ U` cover all `U` positions (additive form). -/
theorem correct_count_bound (d : Fin n → ℕ) (m U : ℕ) (hmn : m ≤ n) :
    U ≤ ((Finset.Icc 1 U).filter (fun t => ∀ j < m, seqA d j ≠ t)).card +
      (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m ∧ d i ≤ U)).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 U)
    (fun t => ∀ j < m, seqA d j ≠ t)
  rw [Nat.card_Icc] at h1
  have h2 : (Finset.Icc 1 U).filter (fun t => ¬ ∀ j < m, seqA d j ≠ t) ⊆
      (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m ∧ d i ≤ U)).image d := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc, not_forall, not_not] at ht
    obtain ⟨⟨_, htU⟩, j, hj, hjt⟩ := ht
    refine Finset.mem_image.2 ⟨⟨j, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [correct_seqA_of_lt d j (by omega)] at hjt
      exact ⟨hj, hjt ▸ htU⟩
    · rw [correct_seqA_of_lt d j (by omega)] at hjt
      exact hjt
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  omega

/-- INTERNAL: at most `m` nodes have index `< m`. -/
theorem correct_card_lt_le (d : Fin n → ℕ) (m U : ℕ) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m ∧ d i ≤ U)).card ≤ m := by
  classical
  have := Finset.card_le_card_of_injOn (t := Finset.range m) (fun i : Fin n => (i : ℕ))
    (by intro i hi
        have hi' : i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m ∧ d i ≤ U) := hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        simpa using hi'.1)
    (by intro a _ b _ h; exact Fin.ext h)
  simpa using this

/-- INTERNAL: the prefix has at least `m` gaps in `[1, 2m]`. TEXLINE: main.tex:554-560 -/
theorem correct_le_card_gapSet (d : Fin n → ℕ) (m : ℕ) (hmn : m ≤ n) :
    m ≤ (gapSet d m).card := by
  classical
  have h1 := correct_count_bound d m (2 * m) hmn
  have h2 := correct_card_lt_le d m (2 * m)
  have h3 : ((Finset.Icc 1 (2 * m)).filter (fun t => ∀ j < m, seqA d j ≠ t)) ⊆ gapSet d m := by
    intro t ht
    unfold gapSet
    simp only [Finset.mem_filter] at ht ⊢
    exact ht
  have := Finset.card_le_card h3
  omega

/-- INTERNAL: a gap lies in `[1, 2m]` and is no prefix deadline. TEXLINE: main.tex:554-556 -/
theorem correct_gapSet_bounds (d : Fin n → ℕ) (m t : ℕ) (ht : t ∈ gapSet d m) :
    1 ≤ t ∧ t ≤ 2 * m ∧ ∀ j < m, seqA d j ≠ t := by
  unfold gapSet at ht
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

/-- INTERNAL: the `j`-th gap (`j < m`) is a gap. TEXLINE: main.tex:554-560 -/
theorem correct_gap_mem (d : Fin n → ℕ) (m : ℕ) (hmn : m ≤ n) (j : ℕ) (hj : j < m) :
    gap d m j ∈ gapSet d m := by
  have hf : (Set.ofPred (· ∈ gapSet d m)).Finite := (gapSet d m).finite_toSet
  have hc : (hf.toFinset).card = (gapSet d m).card := by
    rw [Finset.finite_toSet_toFinset]
  exact Nat.nth_mem_of_lt_card hf (by rw [hc]; exact lt_of_lt_of_le hj (correct_le_card_gapSet d m hmn))

/-- INTERNAL: distinct indices `< m` give distinct gaps. -/
theorem correct_gap_inj (d : Fin n → ℕ) (m : ℕ) (hmn : m ≤ n) (i j : ℕ) (hi : i < m) (hj : j < m)
    (h : gap d m i = gap d m j) : i = j := by
  have hf : (Set.ofPred (· ∈ gapSet d m)).Finite := (gapSet d m).finite_toSet
  have hc : (hf.toFinset).card = (gapSet d m).card := by
    rw [Finset.finite_toSet_toFinset]
  have hle := correct_le_card_gapSet d m hmn
  exact Nat.nth_injOn hf (show i < _ by rw [hc]; omega) (show j < _ by rw [hc]; omega) h

/-- INTERNAL: every visit is in `allVisits`. -/
theorem correct_mem_allVisits (e : Fin n × VisitKind) : e ∈ allVisits n := by
  rcases e with ⟨i, k⟩
  cases k <;> simp [allVisits]

/-- INTERNAL: there are exactly `2n` visits. -/
theorem correct_card_allVisits : (allVisits n).card = 2 * n := by
  unfold allVisits
  rw [Finset.card_product]
  simp
  omega

/-- INTERNAL: a well-formed schedule contains every visit (length `2n`, no repeats). -/
theorem correct_mem_of_wellFormed (s : Schedule n) (hs : s.IsWellFormed)
    (e : Fin n × VisitKind) : e ∈ s := by
  classical
  have h : s.toFinset = allVisits n :=
    Finset.eq_of_subset_of_card_le (fun x _ => correct_mem_allVisits x)
      (by rw [correct_card_allVisits, List.toFinset_card_of_nodup hs.2, hs.1])
  have he := correct_mem_allVisits e
  rw [← h] at he
  exact List.mem_toFinset.1 he

/-- INTERNAL: `Schedule.pos` is injective on the members of a list. -/
theorem correct_pos_inj (s : Schedule n) (a b : Fin n × VisitKind) (ha : a ∈ s) (hb : b ∈ s)
    (h : s.pos a = s.pos b) : a = b := by
  unfold Schedule.pos at h
  have h' : List.idxOf a s = List.idxOf b s := by omega
  have ha' : List.idxOf a s < s.length := List.idxOf_lt_length_iff.2 ha
  have hb' : List.idxOf b s < s.length := List.idxOf_lt_length_iff.2 hb
  have e1 := List.getElem_idxOf ha'
  have e2 := List.getElem_idxOf hb'
  rw [← e1, ← e2]
  simp only [h']

/-- INTERNAL: pigeonhole — in a well-formed schedule at most `T` visits sit at positions `≤ T`. -/
theorem correct_card_le_of_pos_le (s : Schedule n) (hs : s.IsWellFormed)
    (V : Finset (Fin n × VisitKind)) (T : ℕ) (hV : ∀ v ∈ V, s.pos v ≤ T) : V.card ≤ T := by
  have := Finset.card_le_card_of_injOn (t := Finset.Icc 1 T) s.pos
    (by
      intro v hv
      have := hV v hv
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨by unfold Schedule.pos; omega, this⟩)
    (by
      intro a _ b _ h
      exact correct_pos_inj s a b (correct_mem_of_wellFormed s hs a)
        (correct_mem_of_wellFormed s hs b) h)
  simpa using this

/-- INTERNAL: completeness by slot counting — a feasible schedule forces `g_j ≤ 2 d_j` for every prefix index `j`.
In `[1, 2d_j]` lie the secondaries of nodes `0..j` and the primaries of all nodes with deadline `≤ 2d_j`;
so at least `j + 1` positions of `[1, 2d_j]` (or of `[1, 2m]`) are gaps.  This replaces the paper's
normal-form / swap route (lemma:gaps, theorem:second_visits, lemma:clusters,
lemma:secondary_sorted_by_cluster, theorem:reduction) for the necessity direction on distinct
deadlines; it is not the paper's argument. TEXLINE: main.tex:592-625, 718-732 -/
theorem correct_gap_le_of_feasible (d : Fin n → ℕ) (hmono : StrictMono d) (s : Schedule n)
    (hs : IsFeasibleSchedule d s) (j : ℕ) (hj : j < prefixLength d) :
    gap d (prefixLength d) j ≤ 2 * seqA d j := by
  classical
  have hmn := correct_prefixLength_le d
  have hjn : j < n := by omega
  rw [correct_seqA_of_lt d j hjn]
  set m := prefixLength d with hm
  set T := 2 * d ⟨j, hjn⟩ with hT
  suffices hc : j < Nat.count (· ∈ gapSet d m) (T + 1) by
    have := Nat.nth_lt_of_lt_count hc
    unfold gap
    omega
  rw [Nat.count_eq_card_filter_range]
  by_cases hTm : 2 * m ≤ T
  · have hsub : gapSet d m ⊆ (Finset.range (T + 1)).filter (· ∈ gapSet d m) := by
      intro t ht
      have := correct_gapSet_bounds d m t ht
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ht⟩
    have := Finset.card_le_card hsub
    have := correct_le_card_gapSet d m hmn
    omega
  · rw [not_le] at hTm
    have hsub : (Finset.Icc 1 T).filter (fun t => ∀ j < m, seqA d j ≠ t) ⊆
        (Finset.range (T + 1)).filter (· ∈ gapSet d m) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
      refine ⟨by omega, ?_⟩
      unfold gapSet
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ht.1.1, by omega⟩, ht.2⟩
    have hcnt := correct_count_bound d m T hmn
    have hfil : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m ∧ d i ≤ T)).card ≤
        (Finset.univ.filter (fun i : Fin n => d i ≤ T)).card := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    let A := (Finset.univ.filter (fun i : Fin n => d i ≤ T)).image
      (fun i => (i, VisitKind.primary))
    let B := (Finset.univ : Finset (Fin (j + 1))).image
      (fun k => (Fin.castLE hjn k, VisitKind.secondary))
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_image] at hxA hxB
      obtain ⟨i, _, rfl⟩ := hxA
      obtain ⟨k, _, hk⟩ := hxB
      cases congrArg Prod.snd hk
    have hcardA : A.card = (Finset.univ.filter (fun i : Fin n => d i ≤ T)).card :=
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
    have hcardB : B.card = j + 1 := by
      rw [Finset.card_image_of_injective _
        (fun a b h => Fin.castLE_injective hjn (congrArg Prod.fst h))]
      simp
    have hV : ∀ v ∈ A ∪ B, s.pos v ≤ T := by
      intro v hv
      rcases Finset.mem_union.1 hv with hvA | hvB
      · simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
        obtain ⟨i, hi, rfl⟩ := hvA
        exact le_trans (hs.2 i).1 hi
      · simp only [B, Finset.mem_image, Finset.mem_univ, true_and] at hvB
        obtain ⟨k, rfl⟩ := hvB
        have hk : d (Fin.castLE hjn k) ≤ d ⟨j, hjn⟩ :=
          hmono.monotone (Fin.mk_le_mk.2 (by have := k.2; simp; omega))
        have h1 := (hs.2 (Fin.castLE hjn k)).1
        have h2 := (hs.2 (Fin.castLE hjn k)).2
        omega
    have hcard := correct_card_le_of_pos_le s hs.1 (A ∪ B) T hV
    rw [Finset.card_union_of_disjoint hAB, hcardA, hcardB] at hcard
    have := Finset.card_le_card hsub
    omega

/-- INTERNAL: the per-cluster identity-matching checks (each cluster `(p, q)` against gaps `g_p..g_q`)
hold for all clusters iff `g_j ≤ 2 d_j` for every prefix index `j`: the clusters cover `[0, m)`.
TEXLINE: main.tex:634-636, 723-727, 762 -/
theorem correct_pass_iff (d : Fin n → ℕ) (m : ℕ) :
    AllClustersPass d m ↔ ∀ j < m, gap d m j ≤ 2 * seqA d j := by
  classical
  constructor
  · intro h j hj
    -- the cluster containing `j`
    have hS0 : StartsCluster d m 0 := Or.inl rfl
    let p := Nat.findGreatest (StartsCluster d m) j
    have hpj : p ≤ j := Nat.findGreatest_le j
    have hp : StartsCluster d m p := Nat.findGreatest_spec (Nat.zero_le j) hS0
    have hex : ∃ q, j ≤ q ∧ EndsCluster d m q :=
      ⟨m - 1, by omega, by omega, fun h' => by omega⟩
    let q := Nat.find hex
    have hq : j ≤ q ∧ EndsCluster d m q := Nat.find_spec hex
    have hmem : (p, q) ∈ clusters d m := by
      unfold clusters
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, hq.2.1⟩, by omega, hp, hq.2, ?_⟩
      intro k hpk hkq hk
      by_cases hjk : j ≤ k
      · exact Nat.find_min hex hkq ⟨hjk, hk⟩
      · have hS : StartsCluster d m (k + 1) := Or.inr (by simpa using hk)
        exact Nat.findGreatest_is_greatest (P := StartsCluster d m) (n := j) (k := k + 1)
          (by omega) (by omega) hS
    have := h (p, q) hmem ⟨j - p, by unfold clusterSize; simp; omega⟩
    simp only [clusterTargets, clusterDeadlines] at this
    have hpj' : p + (j - p) = j := by omega
    rw [hpj'] at this
    omega
  · intro h c hc i
    unfold clusters at hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc
    have hi := i.2
    unfold clusterSize at hi
    simp only [clusterTargets, clusterDeadlines]
    have := h (c.1 + i) (by omega)
    omega

/-- INTERNAL: `seqA` at a `Fin n` index is the deadline. -/
theorem correct_seqA_fin (d : Fin n → ℕ) (i : Fin n) : seqA d i = d i := by
  simp [seqA]

/-- INTERNAL: `position` maps every visit into `[1, 2n]` injectively (prefix primaries at `d_j`, prefix secondaries at the gaps, stripped nodes at `2j+1, 2j+2`). TEXLINE: main.tex:551, 768 -/
theorem correct_position_facts (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) :
    (∀ e, 1 ≤ position d e ∧ position d e ≤ 2 * n) ∧ Function.Injective (position d) := by
  have hmn := correct_prefixLength_le d
  set m := prefixLength d with hm
  have hA : ∀ j < m, 1 ≤ seqA d j ∧ seqA d j ≤ 2 * m := by
    intro j hj
    refine ⟨?_, correct_prefix_le d hmono j hj⟩
    rw [correct_seqA_of_lt d j (by omega)]
    exact hpos _
  have hG : ∀ j < m, 1 ≤ gap d m j ∧ gap d m j ≤ 2 * m ∧ ∀ k < m, seqA d k ≠ gap d m j :=
    fun j hj => correct_gapSet_bounds d m _ (correct_gap_mem d m hmn j hj)
  constructor
  · rintro ⟨i, k⟩
    have hi := i.2
    cases k <;> simp only [position, ← hm] <;> split_ifs with h1
    · have := hA i h1; omega
    · omega
    · have := hG i h1; omega
    · omega
  · rintro ⟨i, ki⟩ ⟨j, kj⟩ h
    have hi := i.2
    have hj := j.2
    have hAi := hA i
    have hAj := hA j
    have hGi := fun h => (hG i h).1
    have hGi' := fun h => (hG i h).2.1
    have hGj := fun h => (hG j h).1
    have hGj' := fun h => (hG j h).2.1
    cases ki <;> cases kj <;> simp only [position, ← hm] at h <;>
      by_cases h1 : (i : ℕ) < m <;> by_cases h2 : (j : ℕ) < m <;>
      simp only [h1, h2, ite_true, ite_false] at h <;>
      simp only [Prod.mk.injEq, and_true, reduceCtorEq, and_false, Fin.ext_iff]
    all_goals try first
      | omega
      | (have := hAi h1; have := hAj h2; omega)
      | (have := hAi h1; omega)
      | (have := hAj h2; omega)
      | (have := hGi h1; have := hGi' h1; omega)
      | (have := hGj h2; have := hGj' h2; omega)
    · rw [correct_seqA_fin, correct_seqA_fin] at h
      exact congrArg Fin.val (hmono.injective h)
    · exact (hG j h2).2.2 i h1 h
    · exact (hG i h1).2.2 j h2 h.symm
    · exact correct_gap_inj d m hmn i j h1 h2 h

/-- INTERNAL: each position `t ∈ [1, 2n]` receives exactly one visit. -/
theorem correct_placedAt_singleton (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) :
    ∃ e, placedAt d t = {e} ∧ position d e = t := by
  classical
  obtain ⟨hb, hinj⟩ := correct_position_facts d hmono hpos
  have himg : (allVisits n).image (position d) = Finset.Icc 1 (2 * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
      simpa using hb e
    · rw [Finset.card_image_of_injective _ hinj, correct_card_allVisits, Nat.card_Icc]
      omega
  have ht : t ∈ (allVisits n).image (position d) := by
    rw [himg]; simp; omega
  obtain ⟨e, _, he⟩ := Finset.mem_image.1 ht
  refine ⟨e, ?_, he⟩
  ext x
  unfold placedAt
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hx⟩
    exact hinj (hx.trans he.symm)
  · rintro rfl
    exact ⟨correct_mem_allVisits _, he⟩

/-- INTERNAL: the constructed schedule is well formed and its `pos` agrees with `position`. TEXLINE: main.tex:768 -/
theorem correct_schedule_props (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) :
    (schedule d).IsWellFormed ∧ ∀ e, (schedule d).pos e = position d e := by
  classical
  obtain ⟨hb, hinj⟩ := correct_position_facts d hmono hpos
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨?_, fun e => e.1.elim0⟩
    unfold schedule
    simp [Schedule.IsWellFormed]
  · let e0 : Fin n × VisitKind := (⟨0, hn⟩, VisitKind.primary)
    let f : ℕ → Fin n × VisitKind := fun r => (placedAt d (r + 1)).toList.headD e0
    have hf : ∀ r < 2 * n, (placedAt d (r + 1)).toList = [f r] ∧ position d (f r) = r + 1 := by
      intro r hr
      obtain ⟨e, he, hpe⟩ := correct_placedAt_singleton d hmono hpos (r + 1) (by omega) (by omega)
      simp only [f, he, Finset.toList_singleton, List.headD_cons]
      exact ⟨trivial, hpe⟩
    have hL : schedule d = (List.range (2 * n)).map f := by
      unfold schedule
      rw [List.flatMap_congr (g := fun r => [f r])
        (fun r hr => (hf r (List.mem_range.1 hr)).1)]
      rw [← List.flatMap_pure_eq_map]
      rfl
    have hnodup : ((List.range (2 * n)).map f).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      have h1 := (hf x (List.mem_range.1 hx)).2
      have h2 := (hf y (List.mem_range.1 hy)).2
      rw [hxy] at h1
      omega
    rw [hL]
    refine ⟨⟨by simp, hnodup⟩, ?_⟩
    intro e
    have hbe := hb e
    have hk : position d e - 1 < 2 * n := by omega
    have hfk : f (position d e - 1) = e := hinj (by rw [(hf _ hk).2]; omega)
    have hlen : position d e - 1 < ((List.range (2 * n)).map f).length := by simpa using hk
    have hidx := List.Nodup.idxOf_getElem hnodup (position d e - 1) hlen
    simp only [List.getElem_map, List.getElem_range, hfk] at hidx
    unfold Schedule.pos
    rw [hidx]
    omega

/-- INTERNAL: soundness — if `g_j ≤ 2 d_j` on the prefix, the constructed schedule is feasible. TEXLINE: main.tex:551, 762, 768 -/
theorem correct_schedule_feasible (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i)
    (h : ∀ j < prefixLength d, gap d (prefixLength d) j ≤ 2 * seqA d j) :
    IsFeasibleSchedule d (schedule d) := by
  obtain ⟨hwf, hp⟩ := correct_schedule_props d hmono hpos
  refine ⟨hwf, fun i => ?_⟩
  rw [hp, hp]
  simp only [position]
  have hs := correct_seqA_fin d i
  split_ifs with hi
  · have := h i hi
    exact ⟨by omega, Or.inr (by omega)⟩
  · have h1 := correct_stripped_gt d i i.2 (by omega)
    have h2 := hpos i
    simp only [Fin.eta] at h1
    exact ⟨by omega, Or.inr (by omega)⟩

end Formalization26KanellopoulosSoda.Analysis

/-- Proof-side owner for `Formalization26KanellopoulosSoda.distinct_linear_correct`; its statement is fixed by the proof charter.
PAPER: main.tex:771 (Theorem thrm:distinct_linear, correctness half). -/
theorem Formalization26KanellopoulosSoda.Analysis.distinct_linear_correct_proof (hprior : Formalization26KanellopoulosSoda.Prior) {n : ℕ} (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) : ((Formalization26KanellopoulosSoda.Program.distinctTwoVisits d).val.isSome ↔ Formalization26KanellopoulosSoda.TwoVisitsFeasible d) ∧ ∀ s : Formalization26KanellopoulosSoda.Schedule n, (Formalization26KanellopoulosSoda.Program.distinctTwoVisits d).val = some s → Formalization26KanellopoulosSoda.IsFeasibleSchedule d s := by
  rw [Formalization26KanellopoulosSoda.distinctTwoVisits_val_eq_answer d hmono hpos]
  unfold Formalization26KanellopoulosSoda.Pseudocode.answer
  have hiff := Formalization26KanellopoulosSoda.Analysis.correct_pass_iff d
    (Formalization26KanellopoulosSoda.Pseudocode.prefixLength d)
  constructor
  · split_ifs with h
    · simp only [Option.isSome_some, true_iff]
      exact ⟨_, Formalization26KanellopoulosSoda.Analysis.correct_schedule_feasible d hmono hpos
        (hiff.1 h)⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨s, hs⟩
      exact h (hiff.2 fun j hj =>
        Formalization26KanellopoulosSoda.Analysis.correct_gap_le_of_feasible d hmono s hs j hj)
  · intro s hs
    split_ifs at hs with h
    cases hs
    exact Formalization26KanellopoulosSoda.Analysis.correct_schedule_feasible d hmono hpos
      (hiff.1 h)

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `distinct_linear_correct_proof` closed via slot counting (completeness), position bijection (soundness), cluster cover (bridge); rests on `distinctTwoVisits_val_eq_answer`
-/
