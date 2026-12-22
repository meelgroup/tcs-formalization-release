import Formalization51AvniCav26Planning.Model.Prelude
import Formalization51AvniCav26Planning.Model.Prior
import Formalization51AvniCav26Planning.Meta.ModelClosure
import Mathlib.Tactic.DeriveFintype

/-!
# A finite range of start times for each Büchi attempt

The same five-vertex graph and the same singleton targets work for every
scheduler. Only the waiting times depend on its law. The excursion invariant
puts the start of attempt `n` in `[0, H L n]`, where the bound depends only
on delays chosen before attempt `n`.

For joint success there must be a visit to the first target followed by
one to the second. Thus the first successful block must eventually end.
For each bounded range of starts, the events of such blocks shrink to the
empty set as the required length grows. Continuity of measure lets us keep
their accumulated probability at most one half. This treats both lock cases
in appendix1.tex:84-111 together and avoids substituting a random start
into the fixed-time estimate in appendix1.tex:161-178.
-/

namespace Formalization51AvniCav26Planning.Analysis.FiniteStarts

open MeasureTheory Filter
open scoped ENNReal

/-- PAPER: appendix1.tex:112-147
The central vertex and the two pairs of arm vertices in the figure. -/
inductive Vertex where
  | v
  | a (i : I)
  | b (i : I)
  deriving Fintype, DecidableEq

open Vertex

/-- PAPER: appendix1.tex:112-147
Both arms in the diagram have exits. The list at line 74 omits the exits
from the second arm, which would leave its target unreachable. -/
def edge : Vertex → Vertex → Prop
  | v, a _ => True
  | a i, a j | a i, b j => i = j
  | a _, v | b _, v => True
  | _, _ => False

/-- PAPER: appendix1.tex:74-76
Identify the initial vertex with the center of the symmetric drawing. -/
def graph : InitializedDigraph := ⟨Vertex, inferInstance, ⟨edge⟩, v⟩

/-- INTERNAL: The tour alternates between the two targets every three edges.
TEXLINE: appendix1.tex:112-147 -/
def tour (t : ℕ) : Vertex :=
  match t % 6 with
  | 1 => a 0
  | 2 => b 0
  | 4 => a 1
  | 5 => b 1
  | _ => v

/-- INTERNAL: The six residues certify legality and give arbitrarily late visits. -/
theorem commonTour : (Φ graph {b 0} ∩ Φ graph {b 1}).Nonempty := by
  have hv : Valid graph tour := by
    refine ⟨rfl, fun t => ?_⟩
    change edge (tour t) (tour (t + 1))
    have h : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
    rcases h with h | h | h | h | h | h <;>
      simp [tour, Nat.add_mod t 1 6, h, edge]
  refine ⟨tour, ⟨hv, frequently_atTop.mpr fun n => ⟨6*n+2, by omega, ?_⟩⟩,
    ⟨hv, frequently_atTop.mpr fun n => ⟨6*n+5, by omega, ?_⟩⟩⟩
  · change tour (6*n+2) = b 0
    simp [tour, show (6*n+2) % 6 = 2 by omega]
  · change tour (6*n+5) = b 1
    simp [tour, show (6*n+5) % 6 = 5 by omega]

/-- INTERNAL: Latest possible start of zero-based attempt n, also its solo start.
TEXLINE: appendix1.tex:91-101 -/
def H (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => H L n + L n + 3

/-- INTERNAL: A long block from a bounded start that eventually changes.
The last conjunct excludes a lock starting at u. A later lock is possible.
TEXLINE: appendix1.tex:84-111 -/
def bad (m l : ℕ) : Set Schedule :=
  {s | ∃ u ≤ m, (∀ d ≤ l+1, s (u+d) = s u) ∧ ∃ r ≥ u, s r ≠ s u}

/-- INTERNAL: Only countable operations on coordinate comparisons are needed. -/
theorem badMeasurable (m l : ℕ) : MeasurableSet (bad m l) := by
  simp only [bad, Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
  refine .iUnion fun u => (MeasurableSet.const _).inter (.inter ?_ ?_)
  · exact .iInter fun d => .iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply (u+d)) (measurable_pi_apply u)
  · exact .iUnion fun r => (MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_pi_apply r) (measurable_pi_apply u)).compl

/-- INTERNAL: For finitely many possible starts, one would have to witness
arbitrarily long blocks from the same start, contradicting the later change.
TEXLINE: appendix1.tex:161-178 -/
theorem badInter (m : ℕ) : (⋂ l, bad m l) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro s hs
  have hf : ∃ᶠ l in atTop, ∃ u ∈ Set.Iic m,
      (∀ d ≤ l+1, s (u+d) = s u) ∧ ∃ r ≥ u, s r ≠ s u :=
    (Eventually.of_forall (Set.mem_iInter.mp hs)).frequently
  obtain ⟨u, _, hu⟩ := (frequently_exists_finite (Set.finite_Iic m)).mp hf
  obtain ⟨_, _, _, r, hr, hne⟩ := frequently_atTop.mp hu 0
  obtain ⟨l, hl, hblock, _⟩ := frequently_atTop.mp hu r
  exact hne (by simpa [Nat.add_sub_of_le hr] using hblock (r-u) (by omega))

/-- INTERNAL: Continuity from above lets the accumulated event grow while
keeping its measure strictly below the budget. A delay at least m also
ensures growth as the bound on the next start advances.
TEXLINE: appendix1.tex:161-178 -/
theorem nextDelay (μ : Measure Schedule) [IsFiniteMeasure μ] (m : ℕ)
    (U : Set Schedule) (hU : MeasurableSet U) (hμ : μ U < 1 / 2) :
    ∃ l ≥ m, μ (bad m l ∪ U) < 1 / 2 := by
  have anti : Antitone (fun l => bad m l ∪ U) := by
    intro l k hlk
    apply Set.union_subset_union_left
    rintro s ⟨u, hu, hb, hr⟩
    exact ⟨u, hu, fun d hd => hb d (by omega), hr⟩
  have hinf : (⨅ l, μ (bad m l ∪ U)) < 1 / 2 := by
    rw [← anti.measure_iInter (μ := μ)
      (fun l => ((badMeasurable m l).union hU).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩,
      ← Set.iInter_union, badInter, Set.empty_union]
    exact hμ
  obtain ⟨l, hl⟩ := iInf_lt_iff.mp hinf
  exact ⟨max l m, le_max_right _ _, lt_of_le_of_lt (measure_mono (anti (le_max_left l m))) hl⟩

/-- INTERNAL: Choose delays using only earlier bounds and accumulated events.
This replaces the fixed-time substitution at a random attempt start. Uniform
decay over all clock times would fail for the deterministic stream with
alternating runs of lengths 1,1,2,2,3,3,... even though neither index locks.
TEXLINE: appendix1.tex:149-178 -/
theorem existsFiniteStartDelays (μ : Measure Schedule) [IsFiniteMeasure μ] :
    ∃ L : ℕ → ℕ, μ (⋃ n, bad (H L n) (L n)) ≤ 1 / 2 := by
  let X := {p : ℕ × Set Schedule // MeasurableSet p.2 ∧ μ p.2 < 1 / 2}
  have small (x : X) := nextDelay μ x.val.1 x.val.2 x.property.1 x.property.2
  let delay (x : X) := (small x).choose
  let advance (x : X) : X :=
    ⟨(x.val.1 + delay x + 3, bad x.val.1 (delay x) ∪ x.val.2),
      (badMeasurable _ _).union x.property.1, (small x).choose_spec.2⟩
  let start : X := ⟨(0, ∅), MeasurableSet.empty, by
    change μ ∅ < 1 / 2
    rw [measure_empty]
    exact ENNReal.div_pos one_ne_zero (by simp)⟩
  let state : ℕ → X := Nat.rec start (fun _ x => advance x)
  let L (n : ℕ) := delay (state n)
  let U (n : ℕ) := (state n).val.2
  have clock (n : ℕ) : H L n = (state n).val.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [H, ih]
  have inc : Monotone U := monotone_nat_of_le_succ fun n =>
    show U n ⊆ bad (state n).val.1 (L n) ∪ U n from Set.subset_union_right
  refine ⟨L, le_trans (measure_mono (t := ⋃ n, U n) ?_) ?_⟩
  · apply Set.iUnion_subset
    intro n
    rw [clock]
    exact fun s hs => Set.mem_iUnion.mpr ⟨n+1, Or.inl hs⟩
  · rw [inc.measure_iUnion]
    exact iSup_le fun n => (state n).property.2.le

/-- INTERNAL: Count center visits and trailing arm vertices in the earlier
history. Folding right processes the newest-first list chronologically. -/
def countStep : Vertex → ℕ × ℕ → ℕ × ℕ
  | v, (c, _) => (c+1, 0)
  | a _, (c, k) => (c, k+1)
  | b _, (c, _) => (c, 0)

/-- INTERNAL: The state visible to a path policy, including the current vertex. -/
def view (h : Hist graph) : Vertex × ℕ × ℕ :=
  (h.current, h.earlier.foldr countStep (0, 0))

/-- PAPER: appendix1.tex:79-80,149
At an arm, the latest center has already been counted. Exit also on
overlong histories. Interruption resets the attempt. -/
def proposal (L : ℕ → ℕ) (i : I) : Vertex × ℕ × ℕ → Vertex
  | (v, _, _) => a i
  | (a j, c, k) => if j = i then (if k < L (c-1) then a i else b i) else v
  | (b _, _, _) => v

/-- INTERNAL: The proposed vertex is adjacent for every counter value. -/
theorem proposalLegal (L : ℕ → ℕ) (i : I) (x : Vertex × ℕ × ℕ) :
    edge x.1 (proposal L i x) := by
  rcases x with ⟨_ | j | j, c, k⟩
  · exact True.intro
  · by_cases h : j = i
    · subst j
      by_cases hk : k < L (c-1) <;> simp [proposal, hk, edge]
    · simp [proposal, h, edge]
  · exact True.intro

/-- PAPER: appendix1.tex:79-80,149
Each deterministic policy uses the shared vertex history alone. -/
def policy (L : ℕ → ℕ) (i : I) : DetPolicy graph i :=
  .path fun h => ⟨proposal L i (view h), proposalLegal L i (view h)⟩

/-- INTERNAL: A selected proposal updates both counters from the old vertex. -/
def step (L : ℕ → ℕ) (i : I) (x : Vertex × ℕ × ℕ) : Vertex × ℕ × ℕ :=
  (proposal L i x, countStep x.1 x.2)

/-- INTERNAL: Solo execution realizes the agent's transition at every draw. -/
theorem soloStep (L : ℕ → ℕ) (i : I) (t : ℕ) :
    view (soloPlay (policy L i) (t+1)).1 = step L i (view (soloPlay (policy L i) t).1) := by
  rw [soloPlay]
  rfl

/-- INTERNAL: In solo play every attempt lasts its full duration. At the
target the counter still includes the final arm vertex, until the return.
TEXLINE: appendix1.tex:79-80,149 -/
theorem soloAttempt (L : ℕ → ℕ) (i : I) (n : ℕ) :
    view (soloPlay (policy L i) (H L n)).1 = (v, n, 0) ∧
    view (soloPlay (policy L i) (H L n + L n + 2)).1 = (b i, n+1, L n+1) := by
  have hit (m : ℕ) (start : view (soloPlay (policy L i) (H L m)).1 = (v, m, 0)) :
      view (soloPlay (policy L i) (H L m + L m + 2)).1 = (b i, m+1, L m+1) := by
    have arm (k : ℕ) (hk : k ≤ L m) :
        view (soloPlay (policy L i) (H L m + 1 + k)).1 = (a i, m+1, k) := by
      induction k with
      | zero => rw [Nat.add_zero, soloStep, start]; rfl
      | succ k ih =>
        rw [← Nat.add_assoc, soloStep, ih (by omega)]
        simp [step, proposal, countStep, show k < L m by omega]
    rw [show H L m + L m + 2 = H L m + 1 + L m + 1 by omega, soloStep,
      arm (L m) le_rfl]
    simp [step, proposal, countStep]
  induction n with
  | zero => exact ⟨rfl, hit 0 rfl⟩
  | succ n ih =>
    have start : view (soloPlay (policy L i) (H L (n+1))).1 = (v, n+1, 0) := by
      rw [H, show H L n + L n + 3 = H L n + L n + 2 + 1 by rfl, soloStep, ih.2]
      rfl
    exact ⟨start, hit _ start⟩

/-- PAPER: Schedulers_non_existence.tex:9
The policies of the appendix visit their own targets alone. Following the
introductory instruction toward the opposite target instead could repeat
v, a₂, b₂ forever for agent 1, missing b₁ (main.tex:262). -/
theorem soloBuchi (L : ℕ → ℕ) (i : I) : solo (policy L i) ∈ Φ graph {b i} := by
  refine ⟨⟨rfl, fun t => ?_⟩, frequently_atTop.mpr fun n => ?_⟩
  · change edge (view (soloPlay (policy L i) t).1).1
      (view (soloPlay (policy L i) (t+1)).1).1
    rw [soloStep]
    exact proposalLegal L i _
  · have late : n ≤ H L n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => rw [H]; omega
    exact ⟨H L n + L n + 2, by omega, congrArg Prod.fst (soloAttempt L i n).2⟩

/-- INTERNAL: Both proposals are computed before selection. Only the selected
one updates the shared vertex and counters.
TEXLINE: Schedulers.tex:117-135 -/
theorem playStep (L : ℕ → ℕ) (s : Schedule) (t : ℕ) :
    view (play (policy L 0) (policy L 1) s (t+1)).hist =
      step L (s t) (view (play (policy L 0) (policy L 1) s t).hist) := by
  rw [play]
  have h : s t = 0 ∨ s t = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) (s t)
  rcases h with h | h <;> rw [h] <;> rfl

/-- INTERNAL: At the center the clock is bounded by the next attempt's
deadline. On an arm or target we retain its actual start and all selections
since then. The final return from a target can use either agent.
TEXLINE: appendix1.tex:91-101,149 -/
def Tracks (L : ℕ → ℕ) (s : Schedule) (t : ℕ) : Vertex × ℕ × ℕ → Prop
  | (v, c, _) => t ≤ H L c
  | (a j, c, k) => ∃ n u, c = n+1 ∧ u ≤ H L n ∧ k ≤ L n ∧
      t = u+1+k ∧ ∀ d ≤ k, s (u+d) = j
  | (b j, c, _) => ∃ n u, c = n+1 ∧ u ≤ H L n ∧
      t = u+L n+2 ∧ ∀ d ≤ L n+1, s (u+d) = j

/-- INTERNAL: A reset respects the next deadline. A matching selection
extends the block through the loop or through the target transition. -/
theorem tracksStep (L : ℕ → ℕ) (s : Schedule) (t : ℕ) (x : Vertex × ℕ × ℕ)
    (h : Tracks L s t x) : Tracks L s (t+1) (step L (s t) x) := by
  rcases x with ⟨_ | j | j, c, k⟩
  · refine ⟨c, t, rfl, h, Nat.zero_le _, rfl, ?_⟩
    intro d hd
    rw [show d = 0 by omega, Nat.add_zero]
  · obtain ⟨n, u, rfl, hu, hk, ht, hb⟩ := h
    by_cases hj : j = s t
    · have longer (d : ℕ) (hd : d ≤ k+1) : s (u+d) = j := by
        by_cases hdk : d ≤ k
        · exact hb d hdk
        · rw [show u+d = t by omega, hj]
      rw [← hj]
      by_cases hloop : k < L n
      · simp only [step, proposal, countStep, Nat.add_sub_cancel, if_pos hloop]
        exact ⟨n, u, rfl, hu, hloop, by omega, longer⟩
      · have he : k = L n := by omega
        simp only [step, proposal, countStep, Nat.add_sub_cancel, if_neg hloop]
        exact ⟨n, u, rfl, hu, by omega, fun d hd => longer d (by omega)⟩
    · simp only [step, proposal, countStep, if_neg hj, Tracks, H]
      omega
  · obtain ⟨n, u, rfl, hu, ht, _⟩ := h
    change t+1 ≤ H L (n+1)
    rw [H]
    omega

/-- INTERNAL: A hit requires the departure, all self-loops and entry to the
target to be selected consecutively, starting at a bounded time.
TEXLINE: appendix1.tex:149 -/
theorem hitRequiresBlock (L : ℕ → ℕ) (s : Schedule) (t : ℕ) (j : I)
    (hhit : run (policy L 0) (policy L 1) s t = b j) :
    ∃ n u, u ≤ H L n ∧ t = u + L n + 2 ∧ ∀ d ≤ L n+1, s (u+d) = j := by
  have inv (r : ℕ) :
      Tracks L s r (view (play (policy L 0) (policy L 1) s r).hist) := by
    induction r with
    | zero => exact Nat.zero_le (H L 0)
    | succ r ih =>
      rw [playStep]
      exact tracksStep L s r _ ih
  have h := inv t
  unfold view at h
  unfold run at hhit
  rw [hhit] at h
  obtain ⟨n, u, _, hu, ht, hb⟩ := h
  exact ⟨n, u, hu, ht, hb⟩

/-- INTERNAL: The later hit witnesses a change. This implication needs
no hypothesis on lock probabilities or conditional law at a random start.
TEXLINE: appendix1.tex:84-111,149-150 -/
theorem jointSubset (L : ℕ → ℕ) :
    run (policy L 0) (policy L 1) ⁻¹' (Φ graph {b 0} ∩ Φ graph {b 1}) ⊆
      ⋃ n, bad (H L n) (L n) := by
  intro s hs
  obtain ⟨t, _, ht⟩ := frequently_atTop.mp hs.1.2 0
  obtain ⟨r, hr, hrhit⟩ := frequently_atTop.mp hs.2.2 (t+1)
  obtain ⟨n, u, hu, htime, hb⟩ := hitRequiresBlock L s t 0 ht
  obtain ⟨m, w, _, htime', hb'⟩ := hitRequiresBlock L s r 1 hrhit
  have hz : s u = 0 := hb 0 (Nat.zero_le _)
  refine Set.mem_iUnion.mpr ⟨n, u, hu, fun d hd => (hb d hd).trans hz.symm,
    w + (L m+1), by omega, ?_⟩
  rw [hb' _ le_rfl, hz]
  decide

/-- INTERNAL: Each output coordinate factors through a finite word. This
works for any of the three policy views, since the entire play state agrees
whenever the previous draws agree.
TEXLINE: Schedulers.tex:117-135 -/
theorem measurableRun {G : InitializedDigraph} (π₁ : DetPolicy G 0) (π₂ : DetPolicy G 1) :
    Measurable (run π₁ π₂) := by
  have same (s s' : Schedule) (n : ℕ) (h : ∀ k < n, s k = s' k) :
      play π₁ π₂ s n = play π₁ π₂ s' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [play, play, ih (fun k hk => h k (by omega)), h n (by omega)]
  apply measurable_pi_lambda
  intro t
  let take (s : Schedule) (k : Fin t) := s k.val
  let extend (w : Fin t → I) (k : ℕ) := if hk : k < t then w ⟨k, hk⟩ else (0 : I)
  have eq : (fun s => run π₁ π₂ s t) = (fun w => run π₁ π₂ (extend w) t) ∘ take := by
    funext s
    change run π₁ π₂ s t = run π₁ π₂ (extend (take s)) t
    unfold run
    rw [same s (extend (take s)) t (by intro k hk; simp [extend, take, hk])]
  rw [eq]
  exact (measurable_of_countable _).comp
    (measurable_pi_lambda fun k => measurable_pi_apply k.val)

/-- INTERNAL: Initiality, each legal edge and arbitrarily late visits are
countable combinations of measurable coordinate conditions.
TEXLINE: 2prelims.tex:7-9,14-20 -/
theorem measurableBuchi (G : InitializedDigraph) (B : Set G.V) :
    MeasurableSet (Φ G B) := by
  have allSets (A : Set G.V) : MeasurableSet A := MeasurableSpace.measurableSet_top
  have : DiscreteMeasurableSpace G.V := ⟨allSets⟩
  have arcs : MeasurableSet {p : G.V × G.V | G.D.Adj p.1 p.2} := .of_discrete
  simp only [Φ, Valid, frequently_atTop, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine .inter (.inter ?_ ?_) ?_
  · exact (allSets {G.init}).preimage (measurable_pi_apply 0)
  · exact .iInter fun t => arcs.preimage
      (f := fun x : ℕ → G.V => (x t, x (t+1)))
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t+1)))
  · exact .iInter fun n => .iUnion fun t =>
      (MeasurableSet.const _).inter ((allSets B).preimage (measurable_pi_apply t))

/-- INTERNAL: Quantitative form on the fixed strongly connected graph.
The bound applies directly to the conjunction under the composed path law.
TEXLINE: Schedulers_non_existence.tex:3-10, appendix1.tex:149-178 -/
theorem connectedWitness :
    (∀ x y : graph.V, Relation.ReflTransGen graph.D.Adj x y) ∧
    (Φ graph {b 0} ∩ Φ graph {b 1}).Nonempty ∧
    ∀ σ : Scheduler, ∃ L : ℕ → ℕ,
      solo (policy L 0) ∈ Φ graph {b 0} ∧ solo (policy L 1) ∈ Φ graph {b 1} ∧
      composedMeasure σ (policy L 0) (policy L 1) (Φ graph {b 0} ∩ Φ graph {b 1}) ≤ 1 / 2 := by
  refine ⟨?_, commonTour, fun σ => ?_⟩
  · change ∀ x y : Vertex, Relation.ReflTransGen edge x y
    intro x y
    apply Relation.ReflTransGen.trans (b := v)
    · cases x with
      | v => exact .refl
      | a _ | b _ => exact .single True.intro
    · cases y with
      | v => exact .refl
      | a _ => exact .single True.intro
      | b j => exact .trans (b := a j) (.single True.intro) (.single rfl)
  · have : IsProbabilityMeasure (scheduleMeasure σ) := by
      unfold scheduleMeasure
      infer_instance
    obtain ⟨L, hL⟩ := existsFiniteStartDelays (scheduleMeasure σ)
    refine ⟨L, soloBuchi L 0, soloBuchi L 1, ?_⟩
    rw [composedMeasure, Measure.map_apply (measurableRun _ _)
      ((measurableBuchi graph _).inter (measurableBuchi graph _))]
    exact (measure_mono (jointSubset L)).trans hL

end Formalization51AvniCav26Planning.Analysis.FiniteStarts

open Formalization51AvniCav26Planning.Analysis.FiniteStarts
open Formalization51AvniCav26Planning.Analysis.FiniteStarts.Vertex

/-- PAPER: Schedulers_non_existence.tex:7-10
Proof-side owner for `Formalization51AvniCav26Planning.no_universal_buchi_scheduler`. -/
theorem Formalization51AvniCav26Planning.Analysis.noUniversalBuchiViaFiniteStarts (hprior : Prior) :
    ∃ G : InitializedDigraph, ∀ σ : Scheduler, ∃ B₁ B₂ : Set G.V,
      (Φ G B₁ ∩ Φ G B₂).Nonempty ∧
      ∃ π₁ : DetPolicy G 0, ∃ π₂ : DetPolicy G 1,
        solo π₁ ∈ Φ G B₁ ∧
        solo π₂ ∈ Φ G B₂ ∧
        ¬ AS σ π₁ π₂ (Φ G B₁ ∩ Φ G B₂) := by
  cases hprior
  obtain ⟨_, common, defeats⟩ := connectedWitness
  refine ⟨graph, fun σ => ⟨{b 0}, {b 1}, common, ?_⟩⟩
  obtain ⟨L, h₀, h₁, bound⟩ := defeats σ
  exact ⟨policy L 0, policy L 1, h₀, h₁,
    (lt_of_le_of_lt bound (ENNReal.half_lt_self one_ne_zero (by simp))).ne⟩

#print axioms Formalization51AvniCav26Planning.Analysis.noUniversalBuchiViaFiniteStarts

/-! ### Run record
Newest first.

* r1 · Proved the connected witness and the stated impossibility via the finite range of starts.
* r1 · `arcs.preimage` could not infer the pair of consecutive coordinates. Supplied it explicitly.
* r1 · `omega` saw no constraints for `s t = 0 ∨ s t = 1`. Used finite enumeration on `Fin 2`.
* r1 · The clock induction closed by `rw [H, ih]` alone. A following `rfl` found no goals.
-/
