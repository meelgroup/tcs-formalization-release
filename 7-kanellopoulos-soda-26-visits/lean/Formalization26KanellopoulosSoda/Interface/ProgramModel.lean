import Formalization26KanellopoulosSoda.Model.Program
import Formalization26KanellopoulosSoda.Interface.Pseudocode
import Formalization26KanellopoulosSoda.Interface.Encoding
import Formalization26KanellopoulosSoda.Model.Prior
import Formalization26KanellopoulosSoda.Model.Prelude
import Formalization26KanellopoulosSoda.Model.Operations
import Arlib.Computation.Charged

/-!
# The program and the model are the same algorithm

`Formalization26KanellopoulosSoda.Model.Program` is what the paper's claims are about: a charged
computation whose state is sealed and whose cost is an operator applied to it.
`Formalization26KanellopoulosSoda.Interface.Pseudocode` is the same algorithm as mathematics for the
answer/output object the correctness theorem measures. Time and space stay over
`Formalization26KanellopoulosSoda.Model.Program`; this file is only the transport for correctness.

It is a ladder. Each theorem below is proved from the ones above it, and
`distinctTwoVisits_val_eq_answer` is the top: it is the one lemma the analysis rewrites
through, and the only one anything outside this file should need.

Every rung is proved.  `stripLarge_val` (S2) goes through the `StripBridge` section; the
other rungs go through the `BuildBridge` section: `gapScan_val` (S4, `gap_phase`),
`clusterSplit_val` (S5, `split_phase`), `pmDistinct_val` and `clusterCheck_val` (S6, `pm_fold`,
`check_fold`), `buildSchedule_val` (S7, `build_phase1`, `build_phase2` and the counting lemma
`schedule_eq_of_entries`).  `checkOf_iff` is assembled from S2–S6.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda

/-! ## Proof of `stripLarge_val`

INTERNAL support for the S2 bridge: the strip loop is a `foldlWhile` over `List.range n`
whose step ignores the round index; each continuing round is one `Nat.findGreatest_succ`
step. -/

namespace StripBridge

open Pseudocode
open Arlib.Computation (Charged)
open Formalization26KanellopoulosSoda.Model.Operations (Op Cell)

variable {n : ℕ}

/-- INTERNAL: one round of a charged `foldlWhile` (arlib has no `val` lemma for it; `Charged` fields are private, so the match is split). -/
theorem val_foldlWhile_cons {β ι : Type} (f : β → ι → Charged Op Cell (Option β)) (a : ι)
    (l : List ι) (b : β) :
    (Charged.foldlWhile f (a :: l) b).val =
      match (f b a).val with
      | none => b
      | some b' => (Charged.foldlWhile f l b').val := by
  simp only [Charged.foldlWhile, Charged.val]
  split
  next _ h => rw [h]
  next _ b' h => rw [h]

/-- INTERNAL: the strip loop stops on the empty prefix. -/
theorem stripStep_zero (d : Fin n → ℕ) (r : ℕ) : (Interface.stripStep d r 0).val = none := by
  simp [Interface.stripStep]

/-- INTERNAL: the strip loop continues from prefix `m + 1` exactly when `d_{m+1} > 2(m+1)` (paper indexing). TEXLINE: main.tex:551 -/
theorem stripStep_succ (d : Fin n → ℕ) (r m : ℕ) :
    (Interface.stripStep d r (m + 1)).val =
      if 2 * (m + 1) < seqA d m then some m else none := by
  simp [Interface.stripStep, seqA]
  split_ifs <;> rfl

open Classical in
/-- INTERNAL: with enough rounds, the strip loop from prefix length `m` stops at `Nat.findGreatest (StripStops d) m`. TEXLINE: main.tex:551 -/
theorem strip_fold (d : Fin n → ℕ) :
    ∀ (l : List ℕ) (m : ℕ), m ≤ l.length →
      (Charged.foldlWhile (fun b r => Interface.stripStep d r b) l m).val =
        Nat.findGreatest (StripStops d) m := by
  classical
  intro l
  induction l with
  | nil =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this
    simp
  | cons a l ih =>
    intro m hm
    rw [val_foldlWhile_cons]
    cases m with
    | zero => simp [stripStep_zero]
    | succ m =>
      rw [stripStep_succ, Nat.findGreatest_succ]
      by_cases h : 2 * (m + 1) < seqA d m
      · have hns : ¬ StripStops d (m + 1) := by
          unfold StripStops; simp only [Nat.add_sub_cancel]; omega
        simp only [h, ite_true, hns, ite_false]
        exact ih m (by simp at hm; omega)
      · have hs : StripStops d (m + 1) := by
          unfold StripStops; simp only [Nat.add_sub_cancel]; omega
        simp only [h, ite_false, hs, ite_true]

/-- INTERNAL: proof of `stripLarge_val`. -/
theorem stripLarge_val_aux (d : Fin n → ℕ) :
    (Program.stripLarge d).val = prefixLength d := by
  rw [Interface.stripLarge_eq]
  unfold Charged.repeatWhile prefixLength
  exact strip_fold d (List.range n) n (by simp)

end StripBridge

/-! ## Proof of `buildSchedule_val`

INTERNAL support for the S7 bridge.  The program half (`build_phase1`, `build_phase2`)
shows that the build stage writes `2n` entries, the `q`-th at `Pseudocode.position`
`q + 1`; the pseudocode half (`schedule_eq_of_entries`) shows by counting that such a
list is `Pseudocode.schedule d`. -/

namespace BuildBridge

open Pseudocode

/-- INTERNAL: a list is the concatenation, over its indices, of singletons of its entries (no `Inhabited` default needed). -/
theorem flatMap_range_eq_self {α : Type} (L : List α) (F : ℕ → List α)
    (hF : ∀ q (h : q < L.length), F q = [L[q]]) :
    (List.range L.length).flatMap F = L := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rw [hF 0 (by simp)]
    have := ih (fun q => F (Nat.succ q)) (fun q hq => by
      have h := hF (q + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at h
      exact h)
    simp only [List.getElem_cons_zero, List.cons_append, List.nil_append]
    rw [this]

variable {n : ℕ}

/-- INTERNAL: every visit is in `allVisits`. -/
theorem mem_allVisits (e : Fin n × VisitKind) : e ∈ allVisits n := by
  rcases e with ⟨i, k⟩
  cases k <;> simp [allVisits]

/-- INTERNAL: there are exactly `2n` visits. -/
theorem card_allVisits : (allVisits n).card = 2 * n := by
  unfold allVisits
  rw [Finset.card_product]
  simp
  omega

/-- INTERNAL: any list of length `2n` whose `q`-th entry has `position` `q + 1` is `Pseudocode.schedule d`; counting (`Nodup`, `card = 2n`) makes each `placedAt d (q+1)` a singleton. TEXLINE: main.tex:768 -/
theorem schedule_eq_of_entries (d : Fin n → ℕ) (L : List (Fin n × VisitKind))
    (hlen : L.length = 2 * n)
    (hp : ∀ q (h : q < L.length), position d L[q] = q + 1) :
    schedule d = L := by
  classical
  have hnd : L.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hab
    have ha := hp a a.2
    have hb := hp b b.2
    simp only [List.get_eq_getElem] at hab
    rw [hab] at ha
    exact Fin.ext (by omega)
  have hfs : L.toFinset = allVisits n :=
    Finset.eq_of_subset_of_card_le (fun x _ => mem_allVisits x)
      (by rw [card_allVisits, List.toFinset_card_of_nodup hnd, hlen])
  unfold schedule
  rw [← hlen]
  apply flatMap_range_eq_self
  intro q hq
  have hsing : placedAt d (q + 1) = {L[q]} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · unfold placedAt
      rw [Finset.mem_filter]
      exact ⟨mem_allVisits _, hp q hq⟩
    · intro x hx
      unfold placedAt at hx
      rw [Finset.mem_filter] at hx
      have hxL : x ∈ L := by
        rw [← List.mem_toFinset, hfs]; exact hx.1
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hxL
      have := hp a ha
      have hq' : a = q := by omega
      subst hq'
      rfl
  rw [hsing, Finset.toList_singleton]


open Arlib.Computation (Charged)
open Formalization26KanellopoulosSoda.Model.Operations (Op Cell)

/-- INTERNAL: the value of a charged fold is the plain fold of the step values. -/
theorem val_foldl {β ι : Type} (f : β → ι → Charged Op Cell β) (l : List ι) (b : β) :
    (Charged.foldl f l b).val = l.foldl (fun b a => (f b a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [Charged.val_foldl_cons, List.foldl_cons, ih]

/-- INTERNAL: `seqA` reads the input deadline in range. -/
theorem seqA_of_lt (d : Fin n → ℕ) (j : ℕ) (hj : j < n) : seqA d j = d ⟨j, hj⟩ := by
  simp [seqA, hj]

/-- INTERNAL: `seqA` is strictly increasing on `[0, n)` for strictly increasing input. -/
theorem seqA_lt (d : Fin n → ℕ) (hmono : StrictMono d) {i j : ℕ} (hij : i < j) (hj : j < n) :
    seqA d i < seqA d j := by
  rw [seqA_of_lt d i (by omega), seqA_of_lt d j hj]
  exact hmono (Fin.mk_lt_mk.2 hij)

/-- INTERNAL: the stripped prefix is no longer than the input. TEXLINE: main.tex:551 -/
theorem prefixLength_le (d : Fin n → ℕ) : prefixLength d ≤ n := by
  classical
  unfold prefixLength
  exact Nat.findGreatest_le n

/-- INTERNAL: every deadline of the stripped prefix lies within the horizon `2m`. TEXLINE: main.tex:551 -/
theorem prefix_le (d : Fin n → ℕ) (hmono : StrictMono d) :
    ∀ j < prefixLength d, seqA d j ≤ 2 * prefixLength d := by
  classical
  intro j hj
  have hmn := prefixLength_le d
  have hs : StripStops d (prefixLength d) := by
    unfold prefixLength
    exact Nat.findGreatest_spec (m := 0) (Nat.zero_le n) (Or.inl rfl)
  rcases hs with h0 | h
  · omega
  · rcases Nat.lt_or_ge j (prefixLength d - 1) with hlt | hge
    · exact le_trans (seqA_lt d hmono hlt (by omega)).le h
    · have : j = prefixLength d - 1 := by omega
      subst this; exact h

/-- INTERNAL: a prefix of `m` strictly increasing deadlines in `[1, 2m]` leaves exactly `m` gaps. TEXLINE: main.tex:554-560 -/
theorem card_gapSet (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) (m : ℕ)
    (hmn : m ≤ n) (hb : ∀ j < m, seqA d j ≤ 2 * m) : (gapSet d m).card = m := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (2 * m))
    (fun t => ∀ j < m, seqA d j ≠ t)
  rw [Nat.card_Icc] at h1
  have h2 : (Finset.Icc 1 (2 * m)).filter (fun t => ¬ ∀ j < m, seqA d j ≠ t) =
      (Finset.range m).image (seqA d) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, not_forall, not_not, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨_, j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨?_, hb j hj⟩, j, hj, rfl⟩
      rw [seqA_of_lt d j (by omega)]; exact hpos _
  have h3 : ((Finset.range m).image (seqA d)).card = m := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb' hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact absurd hab (seqA_lt d hmono h (by omega)).ne
      · exact absurd hab (seqA_lt d hmono h (by omega)).ne'
  rw [h2, h3] at h1
  unfold gapSet
  omega


/-- INTERNAL: one merge-scan round that hits the next prefix deadline emits its primary visit. -/
theorem buildStep_hit (d : Fin n → ℕ) (m : ℕ) (i k : ℕ) (s : Array (Fin n × VisitKind)) (r : ℕ)
    (him : i < m) (hin : i < n) (hd : seqA d i = r + 1) :
    (Interface.buildStep d m (i, k, s) r).val = (i + 1, k, s.push (⟨i, hin⟩, .primary)) := by
  rw [seqA_of_lt d i hin] at hd
  simp [Interface.buildStep, him, hin, hd]

/-- INTERNAL: one merge-scan round that misses emits the next secondary visit. -/
theorem buildStep_miss (d : Fin n → ℕ) (m : ℕ) (i k : ℕ) (s : Array (Fin n × VisitKind)) (r : ℕ)
    (hd : i < m → seqA d i ≠ r + 1) (hkn : k < n) :
    (Interface.buildStep d m (i, k, s) r).val = (i, k + 1, s.push (⟨k, hkn⟩, .secondary)) := by
  by_cases him : i < m
  · have hd' := hd him
    unfold seqA at hd'
    simp [Interface.buildStep, him, hkn, hd']
  · simp [Interface.buildStep, him, hkn]

/-- INTERNAL: one append round writes the primary then the secondary visit of stripped node `m + r`. -/
theorem appendStep_val (m : ℕ) (s : Array (Fin n × VisitKind)) (r : ℕ) (h : m + r < n) :
    (Interface.appendStep m s r).val =
      (s.push (⟨m + r, h⟩, .primary)).push (⟨m + r, h⟩, .secondary) := by
  simp [Interface.appendStep, h]


/-- INTERNAL: counting gaps below `t` never exceeds the number of gaps. -/
theorem count_le_card_gapSet (d : Fin n → ℕ) (m t : ℕ) :
    Nat.count (· ∈ gapSet d m) t ≤ (gapSet d m).card := by
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro x hx
  exact (Finset.mem_filter.1 hx).2

/-- INTERNAL: merge-scan invariant of the first build loop after `r ≤ 2m` rounds: the primary pointer `i` has passed exactly the prefix deadlines `≤ r`, the secondary pointer `k` counts the gaps `≤ r`, and entry `q` sits at `position` `q + 1`. TEXLINE: main.tex:768 -/
theorem build_phase1 (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) :
    ∀ r, r ≤ 2 * prefixLength d → ∃ i k s,
      (List.range r).foldl (fun b a => (Interface.buildStep d (prefixLength d) b a).val)
        (0, 0, #[]) = (i, k, s) ∧
      i ≤ prefixLength d ∧ (∀ j < i, seqA d j ≤ r) ∧
      (i < prefixLength d → r < seqA d i) ∧
      k = Nat.count (· ∈ gapSet d (prefixLength d)) (r + 1) ∧
      s.size = r ∧ ∀ q (h : q < s.size), position d s[q] = q + 1 := by
  classical
  have hmn := prefixLength_le d
  have hb := prefix_le d hmono
  have hcard := card_gapSet d hmono hpos (prefixLength d) hmn hb
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨0, 0, #[], rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_,
      rfl, fun q h => absurd h (Nat.not_lt_zero _)⟩
    · intro h0
      rw [seqA_of_lt d 0 (by omega)]; exact hpos _
    · rw [Nat.count_succ, Nat.count_zero]
      have : (0 : ℕ) ∉ gapSet d (prefixLength d) := by
        unfold gapSet; simp
      simp [this]
  | succ r ih =>
    intro hr
    obtain ⟨i, k, s, hst, hi, hlo, hhi, hk, hsz, hps⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, hst, List.foldl_cons, List.foldl_nil]
    by_cases hit : i < prefixLength d ∧ seqA d i = r + 1
    · obtain ⟨him, hd⟩ := hit
      have hin : i < n := by omega
      rw [buildStep_hit d _ i k s r him hin hd]
      refine ⟨_, _, _, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_or_ge j i with h | h
        · have := hlo j h; omega
        · have : j = i := by omega
          subst this; omega
      · intro h1
        have := seqA_lt d hmono (i := i) (j := i + 1) (by omega) (by omega)
        omega
      · rw [Nat.count_succ]
        have : r + 1 ∉ gapSet d (prefixLength d) := by
          unfold gapSet
          simp only [Finset.mem_filter, not_and, not_forall, not_not]
          exact fun _ => ⟨i, him, hd⟩
        simp [this, hk]
      · simp [hsz]
      · intro q hq
        rw [Array.getElem_push]
        split_ifs with h
        · exact hps q h
        · have : q = r := by simp at hq; omega
          subst this
          simp [position, him, hd]
    · have hgap : r + 1 ∈ gapSet d (prefixLength d) := by
        unfold gapSet
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro j hj heq
        rcases Nat.lt_or_ge j i with h | h
        · have := hlo j h; omega
        · rcases Nat.lt_or_ge i j with h' | h'
          · have h1 := seqA_lt d hmono h' (by omega)
            have h2 := hhi (by omega)
            have h3 : seqA d i ≠ r + 1 := fun e => hit ⟨by omega, e⟩
            omega
          · have : j = i := by omega
            subst this
            exact hit ⟨hj, heq⟩
      have hkm : k < prefixLength d := by
        have h1 := count_le_card_gapSet d (prefixLength d) (r + 2)
        rw [Nat.count_succ] at h1
        simp only [hgap, ite_true] at h1
        omega
      have hkn : k < n := by omega
      rw [buildStep_miss d _ i k s r (fun h e => hit ⟨h, e⟩) hkn]
      refine ⟨_, _, _, rfl, hi, fun j hj => by have := hlo j hj; omega, ?_, ?_, ?_, ?_⟩
      · intro h1
        have := hhi h1
        have h3 : seqA d i ≠ r + 1 := fun e => hit ⟨h1, e⟩
        omega
      · rw [Nat.count_succ]
        simp [hgap, hk]
      · simp [hsz]
      · intro q hq
        rw [Array.getElem_push]
        split_ifs with h
        · exact hps q h
        · have : q = r := by simp at hq; omega
          subst this
          simp only [position, hkm, ite_true, gap]
          rw [hk, Nat.nth_count hgap]


/-- INTERNAL: invariant of the append loop for stripped nodes (positions `2j+1`, `2j+2`). TEXLINE: main.tex:551 -/
theorem build_phase2 (d : Fin n → ℕ) (s0 : Array (Fin n × VisitKind))
    (hsz0 : s0.size = 2 * prefixLength d)
    (hps0 : ∀ q (h : q < s0.size), position d s0[q] = q + 1) :
    ∀ r, r ≤ n - prefixLength d → ∃ s,
      (List.range r).foldl
        (fun b a => (Interface.appendStep (prefixLength d) b a).val) s0 = s ∧
      s.size = 2 * prefixLength d + 2 * r ∧ ∀ q (h : q < s.size), position d s[q] = q + 1 := by
  intro r
  induction r with
  | zero => intro _; exact ⟨s0, rfl, by simpa using hsz0, hps0⟩
  | succ r ih =>
    intro hr
    obtain ⟨S, hS, hsz, hps⟩ := ih (by omega)
    have hlt : prefixLength d + r < n := by omega
    rw [List.range_succ, List.foldl_append, hS, List.foldl_cons, List.foldl_nil,
      appendStep_val _ _ r hlt]
    have hnot : ¬ (prefixLength d + r < prefixLength d) := by omega
    refine ⟨_, rfl, by simp [hsz]; omega, ?_⟩
    intro q hq
    rw [Array.getElem_push]
    split_ifs with h1
    · rw [Array.getElem_push]
      split_ifs with h2
      · exact hps q h2
      · have : q = 2 * prefixLength d + 2 * r := by simp at h1; omega
        subst this
        simp only [position, hnot, ite_false]
        omega
    · have : q = 2 * prefixLength d + 2 * r + 1 := by simp at h1 hq; omega
      subst this
      simp only [position, hnot, ite_false]
      omega

/-- INTERNAL: the build stage writes `2n` entries, the `q`-th at `position` `q + 1`. -/
theorem buildSchedule_entries (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) :
    (Program.buildSchedule d (prefixLength d)).val.toList.length = 2 * n ∧
      ∀ q (h : q < (Program.buildSchedule d (prefixLength d)).val.toList.length),
        position d ((Program.buildSchedule d (prefixLength d)).val.toList[q]) = q + 1 := by
  have hmn := prefixLength_le d
  obtain ⟨i, k, s, hst, -, -, -, -, hsz, hps⟩ :=
    build_phase1 d hmono hpos (2 * prefixLength d) le_rfl
  obtain ⟨s2, hs2, hsz2, hps2⟩ := build_phase2 d s hsz hps (n - prefixLength d) le_rfl
  have hval : (Program.buildSchedule d (prefixLength d)).val = s2 := by
    rw [Interface.buildSchedule_eq]
    simp only [Charged.val_bind, Interface.val_double, Interface.val_sub, val_foldl, hst]
    exact hs2
  rw [hval]
  refine ⟨?_, ?_⟩
  · rw [Array.length_toList, hsz2]; omega
  · intro q hq
    rw [Array.getElem_toList]
    exact hps2 q (by simpa using hq)

/-- INTERNAL: the build stage equals the pseudocode schedule (proof of `buildSchedule_val`). -/
theorem buildSchedule_val_aux (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) :
    (Program.buildSchedule d (prefixLength d)).val.toList = schedule d := by
  obtain ⟨hlen, hp⟩ := buildSchedule_entries d hmono hpos
  exact (schedule_eq_of_entries d _ hlen hp).symm

/-- INTERNAL: a gap-scan round that hits the next prefix deadline advances the pointer. -/
theorem gapStep_hit (d : Fin n → ℕ) (m i : ℕ) (g : Array ℕ) (r : ℕ)
    (him : i < m) (hd : seqA d i = r + 1) :
    (Interface.gapStep d m (i, g) r).val = (i + 1, g) := by
  unfold seqA at hd
  simp [Interface.gapStep, him, hd]

/-- INTERNAL: a gap-scan round that misses records the position as a gap. -/
theorem gapStep_miss (d : Fin n → ℕ) (m i : ℕ) (g : Array ℕ) (r : ℕ)
    (hd : i < m → seqA d i ≠ r + 1) :
    (Interface.gapStep d m (i, g) r).val = (i, g.push (r + 1)) := by
  by_cases him : i < m
  · have hd' := hd him
    unfold seqA at hd'
    simp [Interface.gapStep, him, hd']
  · simp [Interface.gapStep, him]

/-- INTERNAL: gap-scan invariant after `r ≤ 2m` rounds: the array lists the first `count (· ∈ gapSet) (r+1)` gaps in order. TEXLINE: main.tex:554-560 -/
theorem gap_phase (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) (m : ℕ)
    (hmn : m ≤ n) :
    ∀ r, r ≤ 2 * m → ∃ i g,
      (List.range r).foldl (fun b a => (Interface.gapStep d m b a).val) (0, #[]) = (i, g) ∧
      i ≤ m ∧ (∀ j < i, seqA d j ≤ r) ∧ (i < m → r < seqA d i) ∧
      g.toList = (List.range (Nat.count (· ∈ gapSet d m) (r + 1))).map (gap d m) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨0, #[], rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩
    · intro h0
      rw [seqA_of_lt d 0 (by omega)]; exact hpos _
    · rw [Nat.count_succ, Nat.count_zero]
      have : (0 : ℕ) ∉ gapSet d m := by
        unfold gapSet; simp
      simp [this]
  | succ r ih =>
    intro hr
    obtain ⟨i, g, hst, hi, hlo, hhi, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, hst, List.foldl_cons, List.foldl_nil]
    by_cases hit : i < m ∧ seqA d i = r + 1
    · obtain ⟨him, hd⟩ := hit
      rw [gapStep_hit d m i g r him hd]
      refine ⟨_, _, rfl, by omega, ?_, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_or_ge j i with h | h
        · have := hlo j h; omega
        · have : j = i := by omega
          subst this; omega
      · intro h1
        have := seqA_lt d hmono (i := i) (j := i + 1) (by omega) (by omega)
        omega
      · rw [Nat.count_succ _ (r + 1)]
        have : r + 1 ∉ gapSet d m := by
          unfold gapSet
          simp only [Finset.mem_filter, not_and, not_forall, not_not]
          exact fun _ => ⟨i, him, hd⟩
        simp [this, hg]
    · have hgap : r + 1 ∈ gapSet d m := by
        unfold gapSet
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro j hj heq
        rcases Nat.lt_or_ge j i with h | h
        · have := hlo j h; omega
        · rcases Nat.lt_or_ge i j with h' | h'
          · have h1 := seqA_lt d hmono h' (by omega)
            have h2 := hhi (by omega)
            have h3 : seqA d i ≠ r + 1 := fun e => hit ⟨by omega, e⟩
            omega
          · have : j = i := by omega
            subst this
            exact hit ⟨hj, heq⟩
      rw [gapStep_miss d m i g r (fun h e => hit ⟨h, e⟩)]
      refine ⟨_, _, rfl, hi, fun j hj => by have := hlo j hj; omega, ?_, ?_⟩
      · intro h1
        have := hhi h1
        have h3 : seqA d i ≠ r + 1 := fun e => hit ⟨h1, e⟩
        omega
      · rw [Nat.count_succ _ (r + 1)]
        simp only [hgap, ite_true, Array.toList_push, hg, List.range_succ, List.map_append,
          List.map_cons, List.map_nil]
        congr 2
        exact (Nat.nth_count hgap).symm

/-- INTERNAL: all gaps lie below `2m + 1`. -/
theorem count_gapSet_eq (d : Fin n → ℕ) (m : ℕ) :
    Nat.count (· ∈ gapSet d m) (2 * m + 1) = (gapSet d m).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ht
  unfold gapSet at ht
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  omega

/-- INTERNAL: proof of `gapScan_val`. -/
theorem gapScan_val_aux (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) (m : ℕ)
    (hmn : m ≤ n) (hm : ∀ j < m, seqA d j ≤ 2 * m) :
    (Program.gapScan d m).val.toList = (List.range m).map (gap d m) := by
  obtain ⟨i, g, hst, -, -, -, hg⟩ := gap_phase d hmono hpos m hmn (2 * m) le_rfl
  have hval : (Program.gapScan d m).val = g := by
    rw [Interface.gapScan_eq]
    simp only [Charged.val_bind, Interface.val_double, val_foldl, hst, Charged.val_pure]
  rw [hval, hg, count_gapSet_eq, card_gapSet d hmono hpos m hmn hm]

/-- INTERNAL: one Position Matching round conjoins one target comparison `g_{next+k} ≤ d_{p+k} + a_{p+k}`. TEXLINE: main.tex:762 -/
theorem pmStep_val (d : Fin n → ℕ) (g : Array ℕ) (p next : ℕ) (ok : Bool) (k : ℕ) :
    (Interface.pmStep d g p next ok k).val =
      (ok && decide (g.getD (next + k) 0 ≤ seqA d (p + k) + seqA d (p + k))) := by
  cases ok
  · rfl
  · simp [Interface.pmStep, seqA]

/-- INTERNAL: `N` Position Matching rounds compute the conjunction of the first `N` comparisons. -/
theorem pm_fold (d : Fin n → ℕ) (g : Array ℕ) (p next : ℕ) :
    ∀ N, (List.range N).foldl (fun b a => (Interface.pmStep d g p next b a).val) true =
      decide (∀ k < N, g.getD (next + k) 0 ≤ seqA d (p + k) + seqA d (p + k)) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, pmStep_val]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h1 k h
      · subst h; exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h N (by omega)⟩

/-- INTERNAL: proof of `pmDistinct_val`. -/
theorem pmDistinct_val_aux (d : Fin n → ℕ) (g : Array ℕ) (p q next : ℕ) :
    (Program.pmDistinct d g p q next).val =
      decide (∀ k < q - p + 1, g.getD (next + k) 0 ≤ seqA d (p + k) + seqA d (p + k)) := by
  rw [Interface.pmDistinct_eq]
  simp only [Charged.val_bind, Interface.val_sub, Interface.val_add, val_foldl]
  exact pm_fold d g p next (q - p + 1)


/-- INTERNAL: once a cluster fails, the cluster loop leaves its state unchanged. -/
theorem check_fold_false (d : Fin n → ℕ) (g : Array ℕ) :
    ∀ (l : List (ℕ × ℕ)) (x : ℕ),
      l.foldl (fun b a => (Interface.checkStep d g b a).val) (false, x) = (false, x) := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons c l ih => intro x; exact ih x

/-- INTERNAL: index alignment — on a contiguous cluster chain whose head starts at the gap pointer, the pointer equals each cluster start, so the loop conjoins every cluster's check against its own gaps. TEXLINE: main.tex:723-727 -/
theorem check_fold (d : Fin n → ℕ) (g : Array ℕ) :
    ∀ (l : List (ℕ × ℕ)) (nxt : ℕ),
      (∀ c ∈ l.head?, c.1 = nxt) →
      (∀ i, i + 1 < l.length → (l.getD (i + 1) (0, 0)).1 = (l.getD i (0, 0)).2 + 1) →
      (∀ c ∈ l, c.1 ≤ c.2) →
      (l.foldl (fun b a => (Interface.checkStep d g b a).val) (true, nxt)).1 =
        decide (∀ c ∈ l, ∀ k < clusterSize c,
          g.getD (c.1 + k) 0 ≤ seqA d (c.1 + k) + seqA d (c.1 + k)) := by
  intro l
  induction l with
  | nil => intro _ _ _ _; simp
  | cons c l ih =>
    intro nxt hhead hchain hle
    have hc1 : c.1 = nxt := hhead c (by simp)
    have hstep : (Interface.checkStep d g (true, nxt) c).val =
        ((Program.pmDistinct d g c.1 c.2 nxt).val, nxt + (c.2 - c.1 + 1)) := by
      simp [Interface.checkStep]
    rw [List.foldl_cons, hstep, pmDistinct_val_aux, ← hc1]
    have hhead' : ∀ c' ∈ l.head?, c'.1 = c.1 + (c.2 - c.1 + 1) := by
      intro c' hc'
      cases l with
      | nil => simp at hc'
      | cons c'' l'' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
        subst hc'
        have := hchain 0 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero] at this
        have := hle c (by simp)
        omega
    have hchain' : ∀ i, i + 1 < l.length →
        (l.getD (i + 1) (0, 0)).1 = (l.getD i (0, 0)).2 + 1 := by
      intro i hi
      have := hchain (i + 1) (by simp; omega)
      simpa only [List.getD_cons_succ] using this
    have hle' : ∀ c' ∈ l, c'.1 ≤ c'.2 := fun c' hc' => hle c' (by simp [hc'])
    by_cases hok : ∀ k < c.2 - c.1 + 1,
        g.getD (c.1 + k) 0 ≤ seqA d (c.1 + k) + seqA d (c.1 + k)
    · rw [decide_eq_true hok, ih _ hhead' hchain' hle']
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      unfold clusterSize
      exact ⟨fun h => ⟨hok, h⟩, fun h => h.2⟩
    · rw [decide_eq_false hok, check_fold_false]
      symm
      apply decide_eq_false
      intro h
      exact hok (h c (by simp))

/-- INTERNAL: proof of `clusterCheck_val`. -/
theorem clusterCheck_val_aux (d : Fin n → ℕ) (g : Array ℕ) (cs : Array (ℕ × ℕ))
    (hhead : ∀ c ∈ cs.toList.head?, c.1 = 0)
    (hchain : ∀ i, i + 1 < cs.toList.length →
      (cs.toList.getD (i + 1) (0, 0)).1 = (cs.toList.getD i (0, 0)).2 + 1)
    (hle : ∀ c ∈ cs.toList, c.1 ≤ c.2) :
    (Program.clusterCheck d g cs).val = decide (∀ c ∈ cs.toList, ∀ k < clusterSize c,
      g.getD (c.1 + k) 0 ≤ seqA d (c.1 + k) + seqA d (c.1 + k)) := by
  rw [Interface.clusterCheck_eq]
  simp only [Charged.val_bind, val_foldl, Charged.val_pure]
  exact check_fold d g cs.toList 0 hhead hchain hle

/-- INTERNAL: unfolded membership in `Pseudocode.clusters`. -/
theorem mem_clusters (d : Fin n → ℕ) (m : ℕ) (c : ℕ × ℕ) :
    c ∈ clusters d m ↔ c.1 < m ∧ c.2 < m ∧ c.1 ≤ c.2 ∧ StartsCluster d m c.1 ∧
      EndsCluster d m c.2 ∧ ∀ j, c.1 ≤ j → j < c.2 → ¬ EndsCluster d m j := by
  unfold clusters
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

/-- INTERNAL: a boundary-scan round at a cluster end closes the open cluster `(s, j)`. TEXLINE: main.tex:634-636 -/
theorem clusterStep_end (d : Fin n → ℕ) (m s j : ℕ) (A : Array (ℕ × ℕ))
    (h : EndsCluster d m j) :
    (Interface.clusterStep d m (s, A) j).val = (j + 1, A.push (s, j)) := by
  obtain ⟨hj, hne⟩ := h
  by_cases h1 : j + 1 < m
  · have := hne h1
    unfold seqA at this
    simp [Interface.clusterStep, h1, this]
  · simp [Interface.clusterStep, h1]

/-- INTERNAL: a boundary-scan round inside a cluster leaves the state unchanged. -/
theorem clusterStep_cont (d : Fin n → ℕ) (m s j : ℕ) (A : Array (ℕ × ℕ)) (hj : j < m)
    (h : ¬ EndsCluster d m j) :
    (Interface.clusterStep d m (s, A) j).val = (s, A) := by
  unfold EndsCluster at h
  simp only [hj, true_and, not_imp, not_not] at h
  obtain ⟨h1, h2⟩ := h
  unfold seqA at h2
  simp [Interface.clusterStep, h1, h2]


/-- INTERNAL: boundary-scan invariant after `j ≤ m` rounds: the closed clusters are exactly those of `Pseudocode.clusters` ending before `j`, form a contiguous chain from 0, and the open start `s` is one past the last closed end. TEXLINE: main.tex:634-636 -/
theorem split_phase (d : Fin n → ℕ) (m : ℕ) :
    ∀ j, j ≤ m → ∃ s A,
      (List.range j).foldl (fun b a => (Interface.clusterStep d m b a).val) (0, #[]) = (s, A) ∧
      s ≤ j ∧ StartsCluster d m s ∧ (∀ t, s ≤ t → t < j → ¬ EndsCluster d m t) ∧
      A.toList.toFinset = (clusters d m).filter (fun c => c.2 < j) ∧
      (∀ c ∈ A.toList.head?, c.1 = 0) ∧
      (∀ i, i + 1 < A.toList.length →
        (A.toList.getD (i + 1) (0, 0)).1 = (A.toList.getD i (0, 0)).2 + 1) ∧
      (∀ c ∈ A.toList, c.1 ≤ c.2) ∧
      (A.toList = [] → s = 0) ∧ (∀ h : A.toList ≠ [], s = (A.toList.getLast h).2 + 1) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, #[], rfl, le_rfl, Or.inl rfl, fun t h1 h2 => by omega, ?_, by simp, by simp,
      by simp, fun _ => rfl, fun h => absurd rfl h⟩
    ext c; simp
  | succ j ih =>
    intro hj
    obtain ⟨s, A, hst, hs, hstart, hno, hfin, hhead, hchain, hle, hemp, hlast⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, hst, List.foldl_cons, List.foldl_nil]
    by_cases he : EndsCluster d m j
    · rw [clusterStep_end d m s j A he]
      have hsc : (s, j) ∈ clusters d m := by
        rw [mem_clusters]
        exact ⟨by omega, by omega, hs, hstart, he, fun t h1 h2 => hno t h1 h2⟩
      refine ⟨_, _, rfl, le_rfl, Or.inr (by simpa using he), fun t h1 h2 => by omega, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · ext c
        simp only [Array.toList_push, List.toFinset_append, Finset.mem_union, hfin,
          Finset.mem_filter, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, by omega⟩
          · exact ⟨hsc, by simp⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge c.2 j with h3 | h3
          · exact Or.inl ⟨h1, h3⟩
          · right
            have hc2 : c.2 = j := by omega
            rw [mem_clusters] at h1
            obtain ⟨_, _, h12, hcs, _, hcno⟩ := h1
            have hc1 : c.1 = s := by
              rcases Nat.lt_trichotomy c.1 s with h | h | h
              · rcases hstart with h0 | h0
                · omega
                · exact absurd h0 (hcno (s - 1) (by omega) (by omega))
              · exact h
              · rcases hcs with h0 | h0
                · omega
                · exact absurd h0 (hno (c.1 - 1) (by omega) (by omega))
            exact Prod.ext hc1 hc2
      · intro c hc
        rw [Array.toList_push] at hc
        by_cases hA : A.toList = []
        · rw [hA] at hc
          simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc; exact hemp hA
        · rw [List.head?_append_of_ne_nil _ hA] at hc
          exact hhead c hc
      · intro i hi
        rw [Array.toList_push] at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge (i + 1) A.toList.length with h | h
        · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (by omega)]
          exact hchain i h
        · have hi' : i + 1 = A.toList.length := by omega
          have hA : A.toList ≠ [] := by
            intro h0; rw [h0] at hi'; simp at hi'
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
            hi', Nat.sub_self, List.getD_cons_zero, hlast hA, List.getLast_eq_getElem,
            List.getD_eq_getElem _ _ (by omega)]
          simp only [show A.toList.length - 1 = i by omega]
      · intro c hc
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hle c hc
        · exact hs
      · intro h; simp at h
      · intro h
        simp only [Array.toList_push, List.getLast_append_singleton]
    · have hjm : j < m := by omega
      rw [clusterStep_cont d m s j A hjm he]
      refine ⟨_, _, rfl, by omega, hstart, ?_, ?_, hhead, hchain, hle, hemp, hlast⟩
      · intro t h1 h2
        rcases Nat.lt_or_ge t j with h | h
        · exact hno t h1 h
        · have : t = j := by omega
          subst this; exact he
      · rw [hfin]
        ext c
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases Nat.lt_or_ge c.2 j with h3 | h3
          · exact h3
          · have hc2 : c.2 = j := by omega
            rw [mem_clusters] at h1
            exact absurd (hc2 ▸ h1.2.2.2.2.1) he

/-- INTERNAL: proof of `clusterSplit_val`. -/
theorem clusterSplit_val_aux (d : Fin n → ℕ) (m : ℕ) :
    let L := (Program.clusterSplit d m).val.toList
    L.toFinset = clusters d m ∧ (∀ c ∈ L.head?, c.1 = 0) ∧
      (∀ i, i + 1 < L.length → (L.getD (i + 1) (0, 0)).1 = (L.getD i (0, 0)).2 + 1) ∧
      ∀ c ∈ L, c.1 ≤ c.2 := by
  classical
  obtain ⟨s, A, hst, -, -, -, hfin, hhead, hchain, hle, -, -⟩ := split_phase d m m le_rfl
  have hval : (Program.clusterSplit d m).val = A := by
    rw [Interface.clusterSplit_eq]
    simp only [Charged.val_bind, val_foldl, hst, Charged.val_pure]
  dsimp only
  rw [hval]
  refine ⟨?_, hhead, hchain, hle⟩
  rw [hfin]
  apply Finset.filter_true_of_mem
  intro c hc
  exact ((mem_clusters d m c).1 hc).2.1

end BuildBridge

/-- The S2 strip loop stops at `Nat.findGreatest (StripStops d) n`, for every input. Proof: rewrite with `Interface.stripLarge_eq`. In a one-sided Analysis lemma, show that `(Interface.stripStep d k m).val` is `none` exactly when `StripStops d m` holds and `some (m - 1)` otherwise. Then induct on the `repeatWhile` fuel, counting down from `n`. -/
theorem stripLarge_val {n : ℕ} (d : Fin n → ℕ) : (Formalization26KanellopoulosSoda.Program.stripLarge d).val = Formalization26KanellopoulosSoda.Pseudocode.prefixLength d := by
  exact StripBridge.stripLarge_val_aux d

/-- On strictly increasing positive deadlines that all lie within the horizon, the S4 merge-scan lists exactly the gaps `Nat.nth (· ∈ gapSet d m) k` for k < m, in increasing order. Proof: an Analysis fold invariant over `Interface.gapStep` holds after r rounds: the pointer equals the number of deadlines ≤ r, and the array holds the filtered positions `1..r` that lie in `gapSet`. Then use that `gapSet` has exactly m elements. -/
theorem gapScan_val {n : ℕ} (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) (m : ℕ) (hmn : m ≤ n) (hm : ∀ j < m, Formalization26KanellopoulosSoda.Pseudocode.seqA d j ≤ 2 * m) : (Formalization26KanellopoulosSoda.Program.gapScan d m).val.toList = (List.range m).map (Formalization26KanellopoulosSoda.Pseudocode.gap d m) := by
  exact BuildBridge.gapScan_val_aux d hmono hpos m hmn hm

/-- The S5 boundary scan records exactly the maximal consecutive runs of `Pseudocode.clusters` as a contiguous, ordered chain that starts at index 0. Proof: an Analysis fold invariant over `Interface.clusterStep` holds after j rounds: the closed clusters are those with `c.2 < j`, and the open start is one past the last closed end. -/
theorem clusterSplit_val {n : ℕ} (d : Fin n → ℕ) (m : ℕ) : let L := (Formalization26KanellopoulosSoda.Program.clusterSplit d m).val.toList; L.toFinset = Formalization26KanellopoulosSoda.Pseudocode.clusters d m ∧ (∀ c ∈ L.head?, c.1 = 0) ∧ (∀ i, i + 1 < L.length → (L.getD (i + 1) (0, 0)).1 = (L.getD i (0, 0)).2 + 1) ∧ ∀ c ∈ L, c.1 ≤ c.2 := by
  exact BuildBridge.clusterSplit_val_aux d m

/-- The S6 per-cluster loop returns true exactly when every induced deadline `d_j + a_j` (with a_j read as d_j) covers its target, taken in order. Proof: rewrite with `Interface.pmDistinct_eq`. Then prove a one-sided Analysis fold lemma over `Interface.pmStep`: one step returns `ok && decide (…)`, and a run of r steps returns the conjunction over k < r. -/
theorem pmDistinct_val {n : ℕ} (d : Fin n → ℕ) (g : Array ℕ) (p q next : ℕ) : (Formalization26KanellopoulosSoda.Program.pmDistinct d g p q next).val = decide (∀ k < q - p + 1, g.getD (next + k) 0 ≤ Formalization26KanellopoulosSoda.Pseudocode.seqA d (p + k) + Formalization26KanellopoulosSoda.Pseudocode.seqA d (p + k)) := by
  exact BuildBridge.pmDistinct_val_aux d g p q next

/-- Index alignment: on a contiguous ordered cluster chain starting at 0, the gap pointer `next` equals each cluster's start p. So the cluster loop hands cluster (p, q) the targets g_p..g_q, and the loop passes exactly when every cluster passes. Proof: rewrite with `Interface.clusterCheck_eq`. Then use an Analysis fold lemma over `Interface.checkStep`, generalised to a chain whose head starts at `next`. -/
theorem clusterCheck_val {n : ℕ} (d : Fin n → ℕ) (g : Array ℕ) (cs : Array (ℕ × ℕ)) (hhead : ∀ c ∈ cs.toList.head?, c.1 = 0) (hchain : ∀ i, i + 1 < cs.toList.length → (cs.toList.getD (i + 1) (0, 0)).1 = (cs.toList.getD i (0, 0)).2 + 1) (hle : ∀ c ∈ cs.toList, c.1 ≤ c.2) : (Formalization26KanellopoulosSoda.Program.clusterCheck d g cs).val = decide (∀ c ∈ cs.toList, ∀ k < Formalization26KanellopoulosSoda.Pseudocode.clusterSize c, g.getD (c.1 + k) 0 ≤ Formalization26KanellopoulosSoda.Pseudocode.seqA d (c.1 + k) + Formalization26KanellopoulosSoda.Pseudocode.seqA d (c.1 + k)) := by
  exact BuildBridge.clusterCheck_val_aux d g cs hhead hchain hle

/-- Stages S2–S6 of the program decide `AllClustersPass` on the stripped prefix. Proof: rewrite m with `stripLarge_val`, the clusters with `clusterSplit_val`, and the check with `clusterCheck_val`. Read the gap array with `gapScan_val`. Its side conditions `m ≤ n` and `∀ j < m, d_j ≤ 2m` come from an Analysis lemma on the strip-loop exit (d_j ≤ d_{m-1} ≤ 2m by StrictMono). -/
theorem checkOf_iff {n : ℕ} (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) : (Formalization26KanellopoulosSoda.Program.clusterCheck d (Formalization26KanellopoulosSoda.Program.gapScan d (Formalization26KanellopoulosSoda.Program.stripLarge d).val).val (Formalization26KanellopoulosSoda.Program.clusterSplit d (Formalization26KanellopoulosSoda.Program.stripLarge d).val).val).val = true ↔ Formalization26KanellopoulosSoda.Pseudocode.AllClustersPass d (Formalization26KanellopoulosSoda.Pseudocode.prefixLength d) := by
  classical
  rw [stripLarge_val d]
  obtain ⟨hfin, hhead, hchain, hle⟩ := clusterSplit_val d (Pseudocode.prefixLength d)
  rw [clusterCheck_val d _ _ hhead hchain hle, decide_eq_true_iff]
  have hg := gapScan_val d hmono hpos (Pseudocode.prefixLength d)
    (BuildBridge.prefixLength_le d) (BuildBridge.prefix_le d hmono)
  have hget : ∀ j < Pseudocode.prefixLength d,
      (Program.gapScan d (Pseudocode.prefixLength d)).val.getD j 0 =
        Pseudocode.gap d (Pseudocode.prefixLength d) j := by
    intro j hj
    simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hg]
    simp [hj]
  have hmemc : ∀ c, c ∈ (Program.clusterSplit d (Pseudocode.prefixLength d)).val.toList ↔
      c ∈ Pseudocode.clusters d (Pseudocode.prefixLength d) := by
    intro c; rw [← hfin, List.mem_toFinset]
  have hbound : ∀ c ∈ Pseudocode.clusters d (Pseudocode.prefixLength d),
      ∀ k < Pseudocode.clusterSize c, c.1 + k < Pseudocode.prefixLength d := by
    intro c hc k hk
    unfold Pseudocode.clusters at hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc
    unfold Pseudocode.clusterSize at hk
    omega
  unfold Pseudocode.AllClustersPass Pseudocode.ClusterPasses Pseudocode.IdentityMatchingSatisfies
    Pseudocode.clusterDeadlines Pseudocode.clusterTargets
  constructor
  · intro h c hc i
    have h1 := h c ((hmemc c).2 hc) i i.2
    rwa [hget _ (hbound c hc i i.2)] at h1
  · intro h c hc k hk
    have hc' := (hmemc c).1 hc
    have h1 := h c hc' ⟨k, hk⟩
    rw [hget _ (hbound c hc' k hk)]
    exact h1

/-- The S7 merge-scan plus the stripped-node appends write, position by position, exactly the visits `Pseudocode.placedAt d t` for t = 1..2n. Proof (`BuildBridge` above): fold invariants over `Interface.buildStep` (the primary pointer has passed the prefix deadlines ≤ r, the secondary pointer is `Nat.count` of the gaps ≤ r, entry q has `position` q + 1) and over `Interface.appendStep`; then `schedule_eq_of_entries` turns "length 2n, entry q at position q + 1" into the list equality by counting. -/
theorem buildSchedule_val {n : ℕ} (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) : (Formalization26KanellopoulosSoda.Program.buildSchedule d (Formalization26KanellopoulosSoda.Pseudocode.prefixLength d)).val.toList = Formalization26KanellopoulosSoda.Pseudocode.schedule d := by
  exact BuildBridge.buildSchedule_val_aux d hmono hpos

/-- The program's answer equals the pseudocode answer. Proof: apply `Interface.answer_eq` and `val_build_some`, then split on the check. Known gap, not fixed in this pass: the rung keeps the theorem's own input hypotheses because `Pseudocode.gapSet`/`gap`/`schedule` describe the merge-scans only on strictly increasing positive d (counterexample <2,1>: the scan emits 3 gaps, gapSet has 2). Removing the hypotheses requires changing `Interface/Pseudocode.lean` so that it follows the scans for every d. -/
theorem distinctTwoVisits_val_eq_answer {n : ℕ} (d : Fin n → ℕ) (hmono : StrictMono d) (hpos : ∀ i, 0 < d i) : (Formalization26KanellopoulosSoda.Program.distinctTwoVisits d).val = Formalization26KanellopoulosSoda.Pseudocode.answer d := by
  have hpl : Interface.prefixLen d = Pseudocode.prefixLength d := stripLarge_val d
  have hiff : Interface.checkOf d = true ↔ Pseudocode.AllClustersPass d (Pseudocode.prefixLength d) :=
    checkOf_iff d hmono hpos
  have hsched : Interface.scheduleOf d = Pseudocode.schedule d := by
    unfold Interface.scheduleOf
    rw [hpl]
    exact buildSchedule_val d hmono hpos
  rw [Interface.answer_def, Interface.answer_eq]
  unfold Pseudocode.answer
  cases hc : Interface.checkOf d
  · have hn : ¬ Pseudocode.AllClustersPass d (Pseudocode.prefixLength d) := by
      intro h; rw [hiff.mpr h] at hc; exact Bool.noConfusion hc
    rw [if_neg hn]
    rfl
  · rw [if_pos (hiff.mp hc)]
    show (Program.buildSchedule d (Interface.prefixLen d) >>= fun s =>
        (pure (some s.toList) : Arlib.Computation.Charged _ _ (Option (Schedule n)))).val = _
    rw [Interface.val_build_some, hsched]

end Formalization26KanellopoulosSoda

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · `clusterSplit_val` via `BuildBridge.split_phase`; every rung of the file is now closed
* r2 · proved · `pmDistinct_val`, `clusterCheck_val` via `BuildBridge.pm_fold`, `BuildBridge.check_fold`
* r2 · proved · `gapScan_val` via `BuildBridge.gap_phase` (merge-scan invariant with `Nat.count`/`Nat.nth_count`)
* r2 · proved · `checkOf_iff` assembled from `stripLarge_val`, `clusterSplit_val`, `clusterCheck_val`, `gapScan_val` (last three still sorried)
* r2 · proved · `stripLarge_val` via `StripBridge.strip_fold` (foldlWhile induction against `Nat.findGreatest_succ`)
* r2 · proved · `buildSchedule_val` via `BuildBridge` fold invariants + counting lemma `schedule_eq_of_entries`
* r1 · proved · `distinctTwoVisits_val_eq_answer` assembled from `stripLarge_val`, `checkOf_iff`, `buildSchedule_val` (still sorried siblings)
-/
