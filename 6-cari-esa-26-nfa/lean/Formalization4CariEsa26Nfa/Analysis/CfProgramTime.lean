import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Meta.ModelClosure
import Formalization4CariEsa26Nfa.Analysis.FrameworkAccepts
import Formalization4CariEsa26Nfa.Analysis.RestrictReachable
import Formalization4CariEsa26Nfa.Model.Program
import Formalization4CariEsa26Nfa.Interface.Encoding
import Formalization4CariEsa26Nfa.Interface.Pseudocode
import Formalization4CariEsa26Nfa.Interface.ProgramModel

/-!
# Running time of `cfProgram` (part (3) of `theo:UFA-disambiguation`, time)

Paper: sections/disambiguationConditions-new.tex:45 ("`CF_𝒜` can be computed in time
`O(|𝒜|²)`"), proof at sections/app-disambiguationConditions.tex:186-187 with :11-13.

`cfProgram_time_proof` proves `steps unitRate (cfProgram A L) ≤ 24·|𝒜|² + 24` for every
finite NFA `A` and every listing `L`, with `|𝒜| = |σ| + |Δ|`:

* S2 (`buildAdjacency`) costs at most `5|Δ|²` (one fold step of cost `≤ 5` per ordered pair);
* S3 (`seed`) costs at most `3|F|² ≤ 3|σ|²`;
* S4 (`drain`) is bounded by an amortized potential, not by its fuel: with
  `deg x` the length of the adjacency list of `x`, the potential
  `Σ_{x ∈ Work} (1 + deg x) + Σ_{y ∉ Visited} (1 + deg y)` pays four steps per unit for every
  pop and scan, and pushing a newly visited pair moves its weight from the second sum to the
  first. At the seeded state it is at most `2|σ|² + 2|Δ|²`, since the adjacency lists hold at
  most `|Δ|²` entries in total (`degSum_builtAdj_le`).

The bound holds for every fuel value, so it does not rely on fuel sufficiency.
-/

namespace Formalization4CariEsa26Nfa.Analysis.CfProgramTime

open Arlib.Computation Formalization4CariEsa26Nfa Formalization4CariEsa26Nfa.Program
open Formalization4CariEsa26Nfa.Model.Operations Formalization4CariEsa26Nfa.Interface

/-- INTERNAL: the amortization potential of the S4 search: weight `w` summed over the `Work`
queue plus over the not-yet-visited part of a universe `U` of enqueueable pairs.
TEXLINE: sections/app-disambiguationConditions.tex:186-187 -/
noncomputable def potential {σ : Type} [DecidableEq σ] (w : σ × σ → ℕ) (U : Finset (σ × σ))
    (st : SearchState σ) : ℕ :=
  ((workOf st).map w).sum + ∑ y ∈ U \ visitedOf st, w y

/-- INTERNAL: a `Queue.dequeue` costs one step under `unitRate`. -/
theorem steps_dequeue_le {ι : Type} (q : Queue ι) :
    Charged.steps unitRate (Queue.dequeue q : CFComp (Option ι × Queue ι)) = 1 := by
  simp [Charged.steps]

/-- INTERNAL: a `Dict.find` costs one step under `unitRate`. -/
theorem steps_find_le {ι β : Type} [DecidableEq ι] (k : ι) (d : Dict ι β) :
    Charged.steps unitRate (Dict.find k d : CFComp (Option β)) = 1 := by
  simp [Charged.steps]

/-- INTERNAL: one S4 visit step costs at most three steps. -/
theorem steps_visitSucc_le {σ : Type} [DecidableEq σ] (st : SearchState σ) (y : σ × σ) :
    Charged.steps unitRate (visitSucc st y) ≤ 3 := by
  unfold visitSucc
  simp only [Charged.steps_bind]
  split <;> simp [Charged.steps]

/-- INTERNAL: visiting a target in `U` does not raise the potential (a newly pushed pair moves
from the unvisited part of `U` into `Work`). -/
theorem potential_visitSucc_le {σ : Type} [DecidableEq σ] (w : σ × σ → ℕ) (U : Finset (σ × σ))
    (st : SearchState σ) (y : σ × σ) (hy : y ∈ U) :
    potential w U (visitSucc st y).val ≤ potential w U st := by
  obtain ⟨hv, hw⟩ := ProgramModel.visitSucc_val st y
  unfold potential
  rw [hv, hw]
  split_ifs with h
  · rw [Finset.insert_eq_of_mem h]
  · rw [Finset.sdiff_insert, List.map_append, List.sum_append]
    have := Finset.add_sum_erase (U \ visitedOf st) w (Finset.mem_sdiff.2 ⟨hy, h⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- INTERNAL: scanning an adjacency list costs at most `4·length + 1` steps, whatever the fuel,
and does not raise the potential when every target lies in `U`. -/
theorem scanOutEdges_spec {σ : Type} [DecidableEq σ] (w : σ × σ → ℕ) (U : Finset (σ × σ))
    (n : ℕ) : ∀ (ys : Queue (σ × σ)) (st : SearchState σ), (∀ y ∈ ys.toList, y ∈ U) →
    Charged.steps unitRate (scanOutEdges n ys st) ≤ 4 * ys.toList.length + 1 ∧
    potential w U (scanOutEdges n ys st).val ≤ potential w U st := by
  induction n with
  | zero => intro ys st _; simp [scanOutEdges]
  | succ n ih =>
    intro ys st hU
    rcases hys : ys.toList with _ | ⟨y, l⟩
    · simp [scanOutEdges, hys, Charged.steps]
    · rw [hys] at hU
      obtain ⟨h1, h2⟩ := ih (Queue.ofList l) (visitSucc st y).val
        (fun z hz => hU z (List.mem_cons_of_mem _ (by simpa using hz)))
      have h3 := steps_visitSucc_le st y
      have h4 := potential_visitSucc_le w U st y (hU y List.mem_cons_self)
      have hs : Charged.steps unitRate (scanOutEdges (n + 1) ys st)
          = 1 + Charged.steps unitRate (visitSucc st y)
            + Charged.steps unitRate (scanOutEdges n (Queue.ofList l) (visitSucc st y).val) := by
        simp [scanOutEdges, hys, steps_dequeue_le]
        omega
      have hv : (scanOutEdges (n + 1) ys st).val
          = (scanOutEdges n (Queue.ofList l) (visitSucc st y).val).val := by
        simp [scanOutEdges, hys]
      simp only [Queue.toList_ofList] at h1
      rw [hs, hv]
      simp only [List.length_cons]
      constructor <;> omega

/-- INTERNAL: the amortized cost of the S4 worklist loop: for any fuel, at most four times the
potential with weight `1 + deg` plus one, provided all adjacency targets lie in `U`.
TEXLINE: sections/app-disambiguationConditions.tex:186-187 -/
theorem drain_steps_le {σ : Type} [DecidableEq σ] (adj : Adjacency σ) (eF : ℕ)
    (U : Finset (σ × σ)) (hU : ∀ x y, y ∈ adjTargets adj x → y ∈ U) (k : ℕ) :
    ∀ st : SearchState σ, Charged.steps unitRate (drain adj eF k st)
      ≤ 4 * potential (fun x => 1 + (adjTargets adj x).length) U st + 1 := by
  induction k with
  | zero => intro st; simp [drain]
  | succ k ih =>
    intro st
    rcases hw : st.2.toList with _ | ⟨x, rest⟩
    · simp [drain, hw, steps_dequeue_le]
    · have hpot : potential (fun x => 1 + (adjTargets adj x).length) U st
          = (1 + (adjTargets adj x).length)
            + potential (fun x => 1 + (adjTargets adj x).length) U (st.1, Queue.ofList rest) := by
        simp only [potential, workOf_def, visitedOf_def, hw, Queue.toList_ofList, List.map_cons,
          List.sum_cons]
        omega
      rcases hl : adj.lookup x with _ | ys
      · have hs : Charged.steps unitRate (drain adj eF (k + 1) st)
            = 2 + Charged.steps unitRate (drain adj eF k (st.1, Queue.ofList rest)) := by
          simp [drain, hw, hl, steps_dequeue_le, steps_find_le]
          omega
        have := ih (st.1, Queue.ofList rest)
        rw [hs, hpot]
        omega
      · have hys : ys.toList = adjTargets adj x := by simp [hl]
        obtain ⟨h1, h2⟩ := scanOutEdges_spec (fun x => 1 + (adjTargets adj x).length) U eF ys
          (st.1, Queue.ofList rest) (fun y hy => hU x y (hys ▸ hy))
        have hs : Charged.steps unitRate (drain adj eF (k + 1) st)
            = 2 + Charged.steps unitRate (scanOutEdges eF ys (st.1, Queue.ofList rest))
              + Charged.steps unitRate
                  (drain adj eF k (scanOutEdges eF ys (st.1, Queue.ofList rest)).val) := by
          simp [drain, hw, hl, steps_dequeue_le, steps_find_le]
          omega
        have := ih (scanOutEdges eF ys (st.1, Queue.ofList rest)).val
        rw [hys] at h1
        rw [hs, hpot]
        omega

/-- INTERNAL: one S2 pair costs at most five steps. -/
theorem steps_scanTransPair_le {α σ : Type} [DecidableEq α] [DecidableEq σ] (adj : Adjacency σ)
    (t₁ t₂ : σ × α × σ) : Charged.steps unitRate (scanTransPair adj t₁ t₂) ≤ 5 := by
  unfold scanTransPair addEdge
  by_cases h : t₁.2.1 = t₂.2.1 <;> simp [Charged.steps, inspectTransPair, letterEq, h]

/-- INTERNAL: phase S2 costs at most `5·|ts|²` steps.
TEXLINE: sections/app-disambiguationConditions.tex:11-13 -/
theorem steps_buildAdjacency_le {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (ts : List (σ × α × σ)) :
    Charged.steps unitRate (buildAdjacency ts) ≤ ts.length * (ts.length * 5) := by
  unfold buildAdjacency
  exact Charged.steps_foldl_le unitRate
    (fun adj t₁ => Charged.steps_foldl_le unitRate
      (fun adj t₂ => steps_scanTransPair_le adj t₁ t₂) ts adj) ts Dict.empty

/-- INTERNAL: one S3 seed pair costs at most three steps. -/
theorem steps_seedPair_le {σ : Type} [DecidableEq σ] (st : SearchState σ) (f g : σ) :
    Charged.steps unitRate (seedPair st f g) ≤ 3 := by
  simp [seedPair, Charged.steps, inspectFinalPair]

/-- INTERNAL: phase S3 costs at most `3·|fs|²` steps.
TEXLINE: sections/app-disambiguationConditions.tex:186 -/
theorem steps_seed_le {σ : Type} [DecidableEq σ] (fs : List σ) :
    Charged.steps unitRate (seed fs) ≤ fs.length * (fs.length * 3) := by
  unfold seed
  exact Charged.steps_foldl_le unitRate
    (fun st f => Charged.steps_foldl_le unitRate
      (fun st g => steps_seedPair_le st f g) fs st) fs (Roster.empty, Queue.empty)

/-- INTERNAL: one S2 pair adds at most one adjacency entry in total, over any set of keys. -/
theorem degSum_scanTransPair_le {α σ : Type} [DecidableEq α] [DecidableEq σ] (adj : Adjacency σ)
    (t₁ t₂ : σ × α × σ) (s : Finset (σ × σ)) :
    ∑ x ∈ s, (adjTargets (scanTransPair adj t₁ t₂).val x).length
      ≤ ∑ x ∈ s, (adjTargets adj x).length + 1 := by
  calc ∑ x ∈ s, (adjTargets (scanTransPair adj t₁ t₂).val x).length
      ≤ ∑ x ∈ s, ((adjTargets adj x).length + if x = (t₁.2.2, t₂.2.2) then 1 else 0) := by
        apply Finset.sum_le_sum
        intro x _
        rw [ProgramModel.scanTransPair_targets]
        split_ifs with h1 h2 h2 <;> simp_all
    _ ≤ ∑ x ∈ s, (adjTargets adj x).length + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        split_ifs <;> omega

/-- INTERNAL: the S2 double loop adds at most `|ts₁|·|ts₂|` adjacency entries in total. -/
theorem degSum_buildAdjacency_le {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (ts₁ ts₂ : List (σ × α × σ)) (adj : Adjacency σ) (s : Finset (σ × σ)) :
    ∑ x ∈ s, (adjTargets (Charged.foldl (fun adj t₁ =>
        Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts₂ adj) ts₁ adj).val x).length
      ≤ ∑ x ∈ s, (adjTargets adj x).length + ts₁.length * ts₂.length := by
  have inner : ∀ (t₁ : σ × α × σ) (ts : List (σ × α × σ)) (adj : Adjacency σ),
      ∑ x ∈ s, (adjTargets (Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts adj).val
        x).length ≤ ∑ x ∈ s, (adjTargets adj x).length + ts.length := by
    intro t₁ ts
    induction ts with
    | nil => intro adj; simp
    | cons t₂ ts ih =>
      intro adj
      rw [Charged.val_foldl_cons]
      have h1 := ih (scanTransPair adj t₁ t₂).val
      have h2 := degSum_scanTransPair_le adj t₁ t₂ s
      simp only [List.length_cons]
      omega
  induction ts₁ generalizing adj with
  | nil => simp
  | cons t₁ ts₁ ih =>
    rw [Charged.val_foldl_cons]
    have h1 := ih (Charged.foldl (fun adj t₂ => scanTransPair adj t₁ t₂) ts₂ adj).val
    have h2 := inner t₁ ts₂ adj
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- INTERNAL: the built adjacency has at most `|Δ|²` entries in total, over any set of keys. -/
theorem degSum_builtAdj_le {α σ : Type} [DecidableEq α] [DecidableEq σ] {A : FinNFA α σ}
    (L : Listing A) (s : Finset (σ × σ)) :
    ∑ x ∈ s, (adjTargets (builtAdj L) x).length ≤ L.trans.length * L.trans.length := by
  have h := degSum_buildAdjacency_le L.trans L.trans (Dict.empty : Adjacency σ) s
  have h0 : ∀ x, adjTargets (Dict.empty : Adjacency σ) x = [] := by intro x; simp
  simp only [h0, List.length_nil, Finset.sum_const_zero, zero_add] at h
  exact h

/-- INTERNAL: the listing of the final states has length `|F|`. -/
theorem listing_final_length {α σ : Type} {A : FinNFA α σ} (L : Listing A) :
    L.final.length = A.final.card := by
  rw [← Multiset.coe_card, L.final_eq]; rfl

/-- INTERNAL: the potential of the seeded search state (universe all of `σ × σ`) is at most
`2|σ|² + 2|Δ|²`. -/
theorem potential_seeded_le {α σ : Type} [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {A : FinNFA α σ} (L : Listing A) :
    potential (fun x => 1 + (adjTargets (builtAdj L) x).length) Finset.univ (seededState L)
      ≤ 2 * (Fintype.card σ * Fintype.card σ) + 2 * (L.trans.length * L.trans.length) := by
  set d : σ × σ → ℕ := fun x => (adjTargets (builtAdj L) x).length with hd
  have hnd := (seededState_work A L).1
  have hwork : ((workOf (seededState L)).map (fun x => 1 + d x)).sum
      = (workOf (seededState L)).toFinset.card + ∑ x ∈ (workOf (seededState L)).toFinset, d x := by
    rw [← List.sum_toFinset _ hnd, Finset.sum_add_distrib]
    simp
  have hcard : ∀ s : Finset (σ × σ), s.card ≤ Fintype.card σ * Fintype.card σ := by
    intro s
    have := Finset.card_le_univ s
    rwa [Fintype.card_prod] at this
  have hrest : ∑ y ∈ Finset.univ \ visitedOf (seededState L), (1 + d y)
      ≤ ∑ y ∈ (Finset.univ : Finset (σ × σ)), (1 + d y) :=
    Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have huniv : ∑ y ∈ (Finset.univ : Finset (σ × σ)), (1 + d y)
      = (Finset.univ : Finset (σ × σ)).card + ∑ y ∈ (Finset.univ : Finset (σ × σ)), d y := by
    rw [Finset.sum_add_distrib]; simp
  have e1 : ∑ x ∈ (workOf (seededState L)).toFinset, d x ≤ L.trans.length * L.trans.length :=
    degSum_builtAdj_le L _
  have e2 : ∑ x ∈ (Finset.univ : Finset (σ × σ)), d x ≤ L.trans.length * L.trans.length :=
    degSum_builtAdj_le L _
  have c1 := hcard (workOf (seededState L)).toFinset
  have c2 := hcard (Finset.univ : Finset (σ × σ))
  unfold potential
  change ((workOf (seededState L)).map (fun x => 1 + d x)).sum
      + ∑ y ∈ Finset.univ \ visitedOf (seededState L), (1 + d y) ≤ _
  rw [hwork]
  omega

/-- INTERNAL: the running-time bound of `cfProgram`, with `C = 24`: S2 costs `5|Δ|²`, S3 costs
`3|F|²`, and the S4 loop costs at most `4·(2|σ|² + 2|Δ|²) + 1` by the potential argument.
TEXLINE: sections/disambiguationConditions-new.tex:45 -/
theorem cfProgram_time_main : ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (A : FinNFA α σ) (L : Listing A),
    Charged.steps unitRate (cfProgram A L) ≤ C * A.size ^ 2 + C := by
  refine ⟨24, ?_⟩
  intro α σ _ _ _ A L
  rw [Interface.cfProgram_eq]
  simp only [Charged.steps_bind]
  have hb := steps_buildAdjacency_le (α := α) L.trans
  have hs := steps_seed_le (σ := σ) L.final
  have hd := drain_steps_le (builtAdj L) (edgeFuel L) Finset.univ
    (fun _ _ _ => Finset.mem_univ _) (popFuel L) (seededState L)
  have hp := potential_seeded_le L
  have hT : L.trans.length = A.trans.card := ProgramModel.listing_trans_length L
  have hF : L.final.length ≤ Fintype.card σ := by
    rw [listing_final_length]; exact Finset.card_le_univ _
  change Charged.steps unitRate (buildAdjacency L.trans)
      + (Charged.steps unitRate (seed L.final)
        + Charged.steps unitRate (drain (builtAdj L) (edgeFuel L) (popFuel L) (seededState L)))
      ≤ 24 * A.size ^ 2 + 24
  have hsize : A.size = Fintype.card σ + A.trans.card := rfl
  rw [hsize]
  rw [hT] at hb hp
  set n := Fintype.card σ
  set T := A.trans.card
  set F := L.final.length
  have hFF : F * F ≤ n * n := Nat.mul_le_mul hF hF
  nlinarith

end Formalization4CariEsa26Nfa.Analysis.CfProgramTime

/-- Proof-side owner for `Formalization4CariEsa26Nfa.cfProgram_time`; its statement is fixed by the proof charter. -/
theorem Formalization4CariEsa26Nfa.Analysis.cfProgram_time_proof (hprior : Formalization4CariEsa26Nfa.Prior) : ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A), Arlib.Computation.Charged.steps Formalization4CariEsa26Nfa.Model.Operations.unitRate (Formalization4CariEsa26Nfa.Program.cfProgram A L) ≤ C * A.size ^ 2 + C := by
  exact Formalization4CariEsa26Nfa.Analysis.CfProgramTime.cfProgram_time_main

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `cfProgram_time_proof` with `C = 24` via an amortized potential for `drain`
-/
