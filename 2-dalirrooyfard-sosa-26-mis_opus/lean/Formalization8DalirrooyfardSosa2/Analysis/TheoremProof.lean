import Formalization8DalirrooyfardSosa2.Meta.ModelClosure
import Formalization8DalirrooyfardSosa2.Model.Run
import Formalization8DalirrooyfardSosa2.Model.Prior
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem `thm:main-edge-query` (main.tex:80-85)

`main_edge_query_proof` proves `2 · ∑_π totalDirectCalls G π b a ≤ n!` for every ordered
adjacent pair `(a, b)`, i.e. the expected number of direct calls `RGMIS(b,π) → RGMIS(a,π)`
over all top-level runs is at most `1/2`. It follows the potential-function argument of
main.tex:290-501. Nothing is assumed: `hprior` is unused, and the axioms are the three ambient ones.

Route, in order of the sections below:

* **Scan / Rgmis.** Value and cost of `earlyBreakScan`. `inI_iff`: `RGMIS(v,π) = true` iff
  no lower neighbour returns `true`. `inI_agree`: membership of a vertex of rank `< t` depends
  only on the ranks `< t` (Remark `rem:def:query-path`, main.tex:159-169).
* **Paths.** Query paths (`IsQ`, Def. `def:query-path`) and dangerous paths (`IsD`,
  Def. `def:dangerous`) beginning with `(a, b)` at time `t`, as finite sets `QS`, `DS` of
  call stacks `[u_k, …, b, a]`. `Psi t π = 2·|QS| + |DS| = 2 Φ_t(a, b)`.
* **Step / StepSum.** Claim `claim:query-dangerous-properties` plus the case analysis of
  main.tex:358-501, giving `step_sum`.
* **Telescope.** `Ψ_0 = 1`, `DS_n = ∅`, and the uniform prefix-completion average
  (`sum_nextRanking`), giving `∑_π Ψ_{t+1} ≤ ∑_π Ψ_t`.
* **Bridge.** `totalDirectCalls = |QS_n|`, proved from the program's tally by strong
  induction on the rank of the root (main.tex:96-134, 324).

Departures from the paper's text (the argument is the same):

* Ranks are 0-based; "time `t`" means the ranks `0, …, t-1` are revealed.
* `I_t` is the program's own Boolean `inI` restricted to revealed vertices. By `inI_agree`
  this is the same as the sequential algorithm's `I_t`.
* A dangerous path is defined by its combinatorial characterization (adjacency, both end ranks
  unrevealed, no revealed neighbour of `z` in `I`; Claim `claim:vertex-rank-properties`) rather than
  by a conditional probability in `(0,1)`. This only fixes which sets are counted. The
  values `Φ_0 = 1/2` and `Φ_n = #query paths` and the one-step inequality are all proved for
  this definition, so the paper's probabilistic reading is never needed.
* Conditioning on `𝓕_t` is the sum over the next revealed vertex `x`, realised by the
  ranking `nextRanking π T x` (swap of ranks `t` and `π x`). The tower property is a plain
  reindexing of finite sums.
* The two exclusions the paper's case analysis uses without stating them follow from the rank
  conditions in the definitions: no neighbour of `z` outside `A_R` enters `I` at `t+1`, and
  an extension never revisits `u_k` or an earlier path vertex.
* The supermartingale step is proved as an inequality between sums (`step_sum`), with
  `Ψ = 2Φ` to stay in `ℕ`.
-/

set_option linter.unusedSectionVars false

namespace Formalization8DalirrooyfardSosa2.Analysis

open Formalization8DalirrooyfardSosa2.Program Formalization8DalirrooyfardSosa2.Model.Operations
open Arlib.Computation (Charged)

section Scan
variable {n : ℕ} {ι : Type*}

/-- INTERNAL: helper `val_ebs_cons` for the potential-function proof of main.tex:290-501. -/
theorem val_ebs_cons (child : ι → Charged (Op n) Cell Bool) (w : ι) (ws : List ι) :
    (earlyBreakScan child (w :: ws)).val =
      if (child w).val then false else (earlyBreakScan child ws).val := by
  rw [earlyBreakScan]; simp only [Charged.val_bind]; split <;> simp

/-- INTERNAL: helper `cost_ebs_cons` for the potential-function proof of main.tex:290-501. -/
theorem cost_ebs_cons (child : ι → Charged (Op n) Cell Bool) (w : ι) (ws : List ι) :
    (earlyBreakScan child (w :: ws)).cost =
      (child w).cost + if (child w).val then 0 else (earlyBreakScan child ws).cost := by
  rw [earlyBreakScan]; simp only [Charged.cost_bind]; split <;> simp

/-- INTERNAL: helper `val_ebs_eq_true` for the potential-function proof of main.tex:290-501. -/
theorem val_ebs_eq_true (child : ι → Charged (Op n) Cell Bool) (L : List ι) :
    (earlyBreakScan child L).val = true ↔ ∀ w ∈ L, (child w).val = false := by
  induction L with
  | nil => simp [earlyBreakScan]
  | cons w ws ih => rw [val_ebs_cons]; cases h : (child w).val <;> simp [h, ih]

/-- INTERNAL: helper `ebs_map` for the potential-function proof of main.tex:290-501. -/
theorem ebs_map {κ : Type*} (child : ι → Charged (Op n) Cell Bool) (f : κ → ι) (L : List κ) :
    earlyBreakScan child (L.map f) = earlyBreakScan (child ∘ f) L := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons]; rw [earlyBreakScan, earlyBreakScan, ih]; rfl

/-- INTERNAL: helper `cost_ebs_sorted` for the potential-function proof of main.tex:290-501. -/
theorem cost_ebs_sorted [DecidableEq ι] (child : ι → Charged (Op n) Cell Bool) (f : ι → ℕ)
    (L : List ι) (hL : L.Pairwise (fun x y => f x < f y)) (o : Op n) :
    (earlyBreakScan child L).cost o =
      ∑ w ∈ L.toFinset with (∀ w' ∈ L, f w' < f w → (child w').val = false), (child w).cost o := by
  induction L with
  | nil => simp [earlyBreakScan]
  | cons w ws ih =>
    rw [List.pairwise_cons] at hL
    rw [cost_ebs_cons, List.toFinset_cons, Finset.filter_insert]
    have hw : ∀ w' ∈ w :: ws, f w' < f w → (child w').val = false := by
      intro w' hw' hlt
      rcases List.mem_cons.1 hw' with rfl | h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hL.1 w' h) (by omega)
    rw [if_pos hw, Finset.sum_insert]
    swap
    · simp only [Finset.mem_filter, List.mem_toFinset]
      intro h; exact absurd (hL.1 w h.1) (lt_irrefl _)
    rw [Pi.add_apply]
    congr 1
    cases hv : (child w).val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih hL.2]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, forall_eq_or_imp, hv,
        implies_true, true_and]
    · simp only [↓reduceIte, Pi.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_filter, List.mem_toFinset] at hy
      have := hy.2 w (List.mem_cons_self) (hL.1 y hy.1)
      rw [hv] at this; exact absurd this (by simp)

end Scan

section Rgmis
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- INTERNAL: membership of `v` in the greedy MIS for `π`, read off the program's Boolean.
TEXLINE: main.tex:100 -/
noncomputable def inI (π : Ranking V) (v : V) : Bool := (rgmisRun G π v).val

/-- INTERNAL: helper `mem_lowerNbrs` for the potential-function proof of main.tex:290-501. -/
theorem mem_lowerNbrs {π : Ranking V} {v w : V} :
    w ∈ lowerNbrs G π v ↔ G.Adj v w ∧ π w < π v := by
  simp only [lowerNbrs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, by simpa using h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨π w, ⟨h2, by simpa using h1⟩, by simp⟩

/-- INTERNAL: helper `lowerNbrs_sorted` for the potential-function proof of main.tex:290-501. -/
theorem lowerNbrs_sorted (π : Ranking V) (v : V) :
    (lowerNbrs G π v).Pairwise (fun x y => ((π x : ℕ)) < π y) := by
  unfold lowerNbrs
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  refine (List.pairwise_lt_finRange _).imp ?_
  intro i j h; simpa using h

/-- INTERNAL: helper `rgmisRun_eq` for the potential-function proof of main.tex:290-501. -/
theorem rgmisRun_eq (π : Ranking V) (v : V) :
    rgmisRun G π v =
      earlyBreakScan (fun w => invoke π v w >>= fun _ => rgmisRun G π w) (lowerNbrs G π v) := by
  rw [rgmisRun]
  conv_rhs => rw [← List.attach_map_subtype_val (lowerNbrs G π v)]
  rw [ebs_map]; rfl

/-- INTERNAL: helper `inI_iff` for the potential-function proof of main.tex:290-501. -/
theorem inI_iff (π : Ranking V) (v : V) :
    inI G π v = true ↔ ∀ w, G.Adj v w → π w < π v → inI G π w = false := by
  unfold inI
  rw [rgmisRun_eq, val_ebs_eq_true]
  simp only [mem_lowerNbrs, Charged.val_bind, and_imp]

/-- INTERNAL: two rankings agree on every vertex of rank below `t` (same revealed prefix). -/
def Agree (π π' : Ranking V) (t : ℕ) : Prop := ∀ w, (π w : ℕ) < t → π' w = π w

/-- INTERNAL: helper `Agree.symm` for the potential-function proof of main.tex:290-501. -/
theorem Agree.symm {π π' : Ranking V} {t : ℕ} (h : Agree π π' t) : Agree π' π t := by
  intro w hw
  set w' := π.symm (π' w) with hw'
  have h1 : π w' = π' w := by simp [hw']
  have h2 : π' w' = π w' := h w' (by rw [h1]; exact hw)
  have : w' = w := π'.injective (by rw [h2, h1])
  calc π w = π w' := by rw [this]
    _ = π' w := h1

/-- INTERNAL: helper `Agree.lt_iff` for the potential-function proof of main.tex:290-501. -/
theorem Agree.lt_iff {π π' : Ranking V} {t : ℕ} (h : Agree π π' t) (w : V) :
    (π w : ℕ) < t ↔ (π' w : ℕ) < t := by
  constructor
  · intro hw; rw [h w hw]; exact hw
  · intro hw; rw [h.symm w hw]; exact hw

/-- INTERNAL: helper `inI_agree` for the potential-function proof of main.tex:290-501. -/
theorem inI_agree {π π' : Ranking V} {t : ℕ} (h : Agree π π' t) :
    ∀ v, (π v : ℕ) < t → inI G π v = inI G π' v := by
  suffices H : ∀ k, ∀ v, (π v : ℕ) = k → (π v : ℕ) < t → inI G π v = inI G π' v from
    fun v => H _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk hv
  have hvv : π' v = π v := h v hv
  rw [Bool.eq_iff_iff, inI_iff, inI_iff]
  apply forall_congr'; intro w
  apply imp_congr_right; intro _
  have key : π w < π v ↔ π' w < π' v := by
    rw [hvv]
    constructor
    · intro hl
      have : (π w : ℕ) < t := lt_trans (Fin.lt_def.1 hl) hv
      rw [h w this]; exact hl
    · intro hl
      have : (π' w : ℕ) < t := lt_trans (Fin.lt_def.1 hl) hv
      rw [h.symm w this]; exact hl
  rw [← key]
  constructor
  · intro H hl
    have hwt : (π w : ℕ) < t := lt_trans (Fin.lt_def.1 hl) hv
    rw [← ih (π w) (by rw [← hk]; exact Fin.lt_def.1 hl) w rfl hwt]; exact H hl
  · intro H hl
    have hwt : (π w : ℕ) < t := lt_trans (Fin.lt_def.1 hl) hv
    rw [ih (π w) (by rw [← hk]; exact Fin.lt_def.1 hl) w rfl hwt]; exact H hl

end Rgmis

section Paths
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- INTERNAL: all lists of length at most `m` (a finite carrier for path sets). -/
def allLists : ℕ → Finset (List V)
  | 0 => {[]}
  | m + 1 => insert [] ((Finset.univ ×ˢ allLists m).image (fun p => p.1 :: p.2))

/-- INTERNAL: helper `mem_allLists` for the potential-function proof of main.tex:290-501. -/
theorem mem_allLists : ∀ (m : ℕ) (l : List V), l ∈ allLists m ↔ l.length ≤ m
  | 0, l => by cases l <;> simp [allLists]
  | m + 1, [] => by simp [allLists]
  | m + 1, x :: l => by
    simp only [allLists, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.exists, List.cons.injEq, false_or, List.length_cons,
      Nat.add_le_add_iff_right]
    constructor
    · rintro ⟨y, l', h, rfl, rfl⟩; exact (mem_allLists m _).1 h
    · intro h; exact ⟨x, l, (mem_allLists m _).2 h, rfl, rfl⟩

/-- INTERNAL: at time `t` (ranks `< t` revealed), the caller `c` is known to directly invoke
the callee `d`: the query edge `(d, c)` of main.tex:94-97 and Def. `def:query-path`
(main.tex:150-157), with `I` read off the program's own Booleans. -/
def CallE (t : ℕ) (π : Ranking V) (c d : V) : Prop :=
  G.Adj c d ∧ (π d : ℕ) < t ∧ π d < π c ∧ ∀ w, G.Adj c w → π w < π d → inI G π w = false

/-- INTERNAL: the last step of a dangerous path (Def. `def:dangerous`, main.tex:204-214), in
the combinatorial form of Claim `claim:vertex-rank-properties` (main.tex:276-288): `z` may
still invoke `u`. -/
def Dg (t : ℕ) (π : Ranking V) (z u : V) : Prop :=
  G.Adj z u ∧ t ≤ (π u : ℕ) ∧ t ≤ (π z : ℕ) ∧
    ∀ v, G.Adj z v → (π v : ℕ) < t → inI G π v = false

/-- INTERNAL: the list ends with `[b, a]`. -/
def EndsBA (b a : V) : List V → Prop
  | [] => False
  | [_] => False
  | [x, y] => x = b ∧ y = a
  | _ :: y :: z :: rest => EndsBA b a (y :: z :: rest)

/-- INTERNAL: a query path beginning with `(a, b)` at time `t`, written as the call stack
`[u_k, …, u_2 = b, u_1 = a]` (callers first). -/
def IsQ (t : ℕ) (π : Ranking V) (b a : V) (l : List V) : Prop :=
  l.IsChain (CallE G t π) ∧ EndsBA b a l

/-- INTERNAL: a dangerous path beginning with `(a, b)` at time `t`, written `z :: u_k :: …`. -/
def IsD (t : ℕ) (π : Ranking V) (b a : V) : List V → Prop
  | z :: u :: rest => Dg G t π z u ∧ ((rest = [] ∧ u = a ∧ z = b) ∨ IsQ G t π b a (u :: rest))
  | _ => False

open Classical in
/-- INTERNAL: `𝒬_t(a, b)` (main.tex:328). -/
noncomputable def QS (t : ℕ) (π : Ranking V) (b a : V) : Finset (List V) :=
  (allLists (Fintype.card V)).filter (IsQ G t π b a)

open Classical in
/-- INTERNAL: `𝒟_t(a, b)` (main.tex:328). -/
noncomputable def DS (t : ℕ) (π : Ranking V) (b a : V) : Finset (List V) :=
  (allLists (Fintype.card V + 1)).filter (IsD G t π b a)

/-- INTERNAL: twice the potential `Φ_t(a, b)` of main.tex:292-296. -/
noncomputable def Psi (t : ℕ) (π : Ranking V) (b a : V) : ℕ :=
  2 * (QS G t π b a).card + (DS G t π b a).card

variable {G}

/-- INTERNAL: helper `CallE.rank_lt` for the potential-function proof of main.tex:290-501. -/
theorem CallE.rank_lt {t : ℕ} {π : Ranking V} {c d : V} (h : CallE G t π c d) :
    (π d : ℕ) < π c := h.2.2.1

/-- INTERNAL: helper `IsChain_callE_nodup` for the potential-function proof of main.tex:290-501. -/
theorem IsChain_callE_nodup {t : ℕ} {π : Ranking V} {l : List V}
    (h : l.IsChain (CallE G t π)) : l.Nodup := by
  have h2 : (l.map (fun v => (π v : ℕ))).IsChain (fun x y => y < x) := by
    rw [List.isChain_map]; exact h.imp (fun _ _ hc => hc.rank_lt)
  have h3 := h2.pairwise
  apply List.Nodup.of_map (fun v => (π v : ℕ))
  exact h3.imp (fun h => ne_of_gt h)

/-- INTERNAL: helper `length_le_of_isQ` for the potential-function proof of main.tex:290-501. -/
theorem length_le_of_isQ {t : ℕ} {π : Ranking V} {b a : V} {l : List V}
    (h : IsQ G t π b a l) : l.length ≤ Fintype.card V :=
  (IsChain_callE_nodup h.1).length_le_card

open Classical in
/-- INTERNAL: helper `mem_QS` for the potential-function proof of main.tex:290-501. -/
theorem mem_QS {t : ℕ} {π : Ranking V} {b a : V} {l : List V} :
    l ∈ QS G t π b a ↔ IsQ G t π b a l := by
  unfold QS
  rw [Finset.mem_filter, mem_allLists]
  exact ⟨fun h => h.2, fun h => ⟨length_le_of_isQ h, h⟩⟩

open Classical in
/-- INTERNAL: helper `mem_DS` for the potential-function proof of main.tex:290-501. -/
theorem mem_DS {t : ℕ} {π : Ranking V} {b a : V} {l : List V} :
    l ∈ DS G t π b a ↔ IsD G t π b a l := by
  unfold DS
  rw [Finset.mem_filter, mem_allLists]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  match l, h with
  | z :: u :: rest, ⟨_, h2⟩ =>
    rcases h2 with ⟨rfl, -, -⟩ | hq
    · have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
      simp; omega
    · have := length_le_of_isQ hq
      simp only [List.length_cons] at this ⊢; omega

/-- INTERNAL: helper `endsBA_cons` for the potential-function proof of main.tex:290-501. -/
theorem endsBA_cons {b a c : V} {l : List V} (hl : EndsBA b a l) : EndsBA b a (c :: l) := by
  match l, hl with
  | [x, y], h => exact h
  | _ :: _ :: _ :: _, h => exact h

/-- INTERNAL: helper `endsBA_cons_iff` for the potential-function proof of main.tex:290-501. -/
theorem endsBA_cons_iff {b a c d e : V} {l : List V} :
    EndsBA b a (c :: d :: e :: l) ↔ EndsBA b a (d :: e :: l) := Iff.rfl

/-- INTERNAL: helper `CallE.mono` for the potential-function proof of main.tex:290-501. -/
theorem CallE.mono {t t' : ℕ} {π : Ranking V} {c d : V} (h : CallE G t π c d) (ht : t ≤ t') :
    CallE G t' π c d := ⟨h.1, lt_of_lt_of_le h.2.1 ht, h.2.2⟩

/-- INTERNAL: helper `callE_agree` for the potential-function proof of main.tex:290-501. -/
theorem callE_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) {c d : V} :
    CallE G t π c d ↔ CallE G t π' c d := by
  have key : ∀ {π π' : Ranking V}, Agree π π' t → CallE G t π c d → CallE G t π' c d := by
    intro π π' hA ⟨h1, h2, h3, h4⟩
    have hd : π' d = π d := hA d h2
    refine ⟨h1, by rw [hd]; exact h2, ?_, ?_⟩
    · by_cases hc : (π c : ℕ) < t
      · rw [hd, hA c hc]; exact h3
      · have : ¬ (π' c : ℕ) < t := by rwa [← hA.lt_iff]
        rw [Fin.lt_def, hd]; omega
    · intro w hw hlt
      have hw' : (π' w : ℕ) < t := lt_trans (Fin.lt_def.1 hlt) (by rw [hd]; exact h2)
      have hww : π w = π' w := hA.symm w hw'
      rw [← inI_agree G hA w (by rw [hww]; exact hw')]
      apply h4 w hw
      rw [hww, ← hd]; exact hlt
  exact ⟨key hA, key hA.symm⟩

/-- INTERNAL: helper `dg_agree` for the potential-function proof of main.tex:290-501. -/
theorem dg_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) {z u : V} :
    Dg G t π z u ↔ Dg G t π' z u := by
  have key : ∀ {π π' : Ranking V}, Agree π π' t → Dg G t π z u → Dg G t π' z u := by
    intro π π' hA ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · have := (hA.lt_iff u).not.1 (by omega); omega
    · have := (hA.lt_iff z).not.1 (by omega); omega
    · intro v hv hlt
      have hvv : (π v : ℕ) < t := (hA.lt_iff v).2 hlt
      rw [← inI_agree G hA v hvv]; exact h4 v hv hvv
  exact ⟨key hA, key hA.symm⟩

/-- INTERNAL: helper `isQ_agree` for the potential-function proof of main.tex:290-501. -/
theorem isQ_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) {b a : V} {l : List V} :
    IsQ G t π b a l ↔ IsQ G t π' b a l := by
  unfold IsQ
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.imp (fun _ _ h => (callE_agree hA).1 h), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.imp (fun _ _ h => (callE_agree hA).2 h), h2⟩

/-- INTERNAL: helper `isD_agree` for the potential-function proof of main.tex:290-501. -/
theorem isD_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) {b a : V} :
    ∀ {l : List V}, IsD G t π b a l ↔ IsD G t π' b a l
  | z :: u :: rest => by
    simp only [IsD]; rw [dg_agree hA, isQ_agree hA]
  | [] => Iff.rfl
  | [_] => Iff.rfl

/-- INTERNAL: helper `QS_agree` for the potential-function proof of main.tex:290-501. -/
theorem QS_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) (b a : V) :
    QS G t π b a = QS G t π' b a := by
  ext l; rw [mem_QS, mem_QS, isQ_agree hA]

/-- INTERNAL: helper `DS_agree` for the potential-function proof of main.tex:290-501. -/
theorem DS_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) (b a : V) :
    DS G t π b a = DS G t π' b a := by
  ext l; rw [mem_DS, mem_DS, isD_agree hA]

/-- INTERNAL: helper `Psi_agree` for the potential-function proof of main.tex:290-501. -/
theorem Psi_agree {t : ℕ} {π π' : Ranking V} (hA : Agree π π' t) (b a : V) :
    Psi G t π b a = Psi G t π' b a := by
  unfold Psi; rw [QS_agree hA, DS_agree hA]

end Paths

section Step
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- INTERNAL: helper `chain_tail_lower` for the potential-function proof of main.tex:290-501. -/
theorem chain_tail_lower {t : ℕ} {σ : Ranking V} :
    ∀ {c : V} {l : List V}, (c :: l).IsChain (CallE G (t + 1) σ) → l.IsChain (CallE G t σ)
  | _, [], _ => List.isChain_nil
  | _, [_], _ => List.isChain_singleton _
  | _, d :: e :: l, h => by
    rw [List.isChain_cons_cons] at h
    have h' := h.2
    rw [List.isChain_cons_cons] at h'
    refine List.isChain_cons_cons.2 ⟨?_, chain_tail_lower h.2⟩
    have h1 := h.1.2.1
    have h2 := h'.1
    have h3 := h2.rank_lt
    exact ⟨h2.1, by omega, h2.2.2⟩

variable {π σ : Ranking V} {t : ℕ} {x : V}

/-- INTERNAL: helper `sigma_eq_t_iff` for the potential-function proof of main.tex:290-501. -/
theorem sigma_eq_t_iff (hx : (σ x : ℕ) = t) {w : V} : (σ w : ℕ) = t ↔ w = x := by
  constructor
  · intro h; exact σ.injective (Fin.ext (by rw [h, hx]))
  · rintro rfl; exact hx

/-- INTERNAL: helper `le_pi_x` for the potential-function proof of main.tex:290-501. -/
theorem le_pi_x (hA : Agree π σ t) (hx : (σ x : ℕ) = t) : t ≤ (π x : ℕ) := by
  have := (hA.lt_iff x).not.2 (by omega); omega

open Classical in
/-- INTERNAL: helper `mem_QS_succ` for the potential-function proof of main.tex:290-501. -/
theorem mem_QS_succ (hA : Agree π σ t) (hx : (σ x : ℕ) = t) {b a : V} {l : List V} :
    l ∈ QS G (t + 1) σ b a ↔
      l ∈ QS G t π b a ∨ (l ∈ DS G t π b a ∧ l.tail.headD b = x) := by
  rw [mem_QS, mem_QS, mem_DS]
  constructor
  · rintro ⟨hc, he⟩
    match l, hc, he with
    | c :: d :: rest, hc, he =>
      have htail := chain_tail_lower hc
      rw [List.isChain_cons_cons] at hc
      have hcd := hc.1
      by_cases hd : (σ d : ℕ) < t
      · left
        rw [isQ_agree hA]
        exact ⟨List.isChain_cons_cons.2 ⟨⟨hcd.1, hd, hcd.2.2⟩, htail⟩, he⟩
      · right
        have hdx : d = x := (sigma_eq_t_iff hx).1 (by have := hcd.2.1; omega)
        subst hdx
        refine ⟨⟨⟨hcd.1, le_pi_x hA hx, ?_, ?_⟩, ?_⟩, rfl⟩
        · have h1 := hcd.rank_lt
          have := (hA.lt_iff c).not.2 (by omega); omega
        · intro v hv hlt
          rw [inI_agree G hA v hlt]
          apply hcd.2.2.2 v hv
          rw [Fin.lt_def, hA v hlt, hx]; exact hlt
        · match rest, he, htail with
          | [], he, _ => exact Or.inl ⟨rfl, he.2, he.1⟩
          | e :: rest', he, htail =>
            right; rw [isQ_agree hA]; exact ⟨htail, he⟩
    | [], _, he => exact he.elim
    | [_], _, he => exact he.elim
  · rintro (h | ⟨h, hx'⟩)
    · rw [isQ_agree hA] at h
      exact ⟨h.1.imp (fun _ _ hc => hc.mono (Nat.le_succ t)), h.2⟩
    · match l, h, hx' with
      | z :: u :: rest, ⟨hdg, hor⟩, hx' =>
        simp only [List.tail_cons, List.headD_cons] at hx'
        subst hx'
        have hzx : z ≠ u := G.ne_of_adj hdg.1
        have hσz : t < (σ z : ℕ) := by
          have h1 := (hA.lt_iff z).not.1 (by have := hdg.2.2.1; omega)
          have h2 := (sigma_eq_t_iff hx (w := z)).not.2 hzx
          omega
        have hcall : CallE G (t + 1) σ z u := by
          refine ⟨hdg.1, by omega, by rw [Fin.lt_def]; omega, ?_⟩
          intro w hw hlt
          have hwt : (σ w : ℕ) < t := by rw [Fin.lt_def, hx] at hlt; exact hlt
          have hwt' : (π w : ℕ) < t := (hA.lt_iff w).2 hwt
          rw [← inI_agree G hA w hwt']
          exact hdg.2.2.2 w hw hwt'
        rcases hor with ⟨rfl, rfl, rfl⟩ | hq
        · exact ⟨List.isChain_cons_cons.2 ⟨hcall, List.isChain_singleton _⟩, ⟨rfl, rfl⟩⟩
        · rw [isQ_agree hA] at hq
          exact ⟨List.isChain_cons_cons.2 ⟨hcall, hq.1.imp (fun _ _ hc => hc.mono (Nat.le_succ t))⟩,
            endsBA_cons hq.2⟩

/-- INTERNAL: helper `not_QS_and_DS` for the potential-function proof of main.tex:290-501. -/
theorem not_QS_and_DS {b a : V} {l : List V} (hq : l ∈ QS G t π b a) (hd : l ∈ DS G t π b a) :
    False := by
  rw [mem_QS] at hq; rw [mem_DS] at hd
  match l, hq, hd with
  | z :: u :: rest, hq, hd =>
    have h1 := (List.isChain_cons_cons.1 hq.1).1.2.1
    have h2 := hd.1.2.1
    omega

open Classical in
/-- INTERNAL: helper `card_QS_succ` for the potential-function proof of main.tex:290-501. -/
theorem card_QS_succ (hA : Agree π σ t) (hx : (σ x : ℕ) = t) (b a : V) :
    (QS G (t + 1) σ b a).card =
      (QS G t π b a).card + ((DS G t π b a).filter (fun l => l.tail.headD b = x)).card := by
  have : QS G (t + 1) σ b a = QS G t π b a ∪ (DS G t π b a).filter (fun l => l.tail.headD b = x) := by
    ext l; rw [mem_QS_succ hA hx, Finset.mem_union, Finset.mem_filter]
  rw [this, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro l h1 h2
  exact not_QS_and_DS h1 (Finset.mem_filter.1 h2).1

/-- INTERNAL: a dangerous path `l` survives (as itself) when `x` is revealed next. -/
def Surv (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Ranking V) (b x : V) (l : List V) : Prop :=
  l.headD b ≠ x ∧ l.tail.headD b ≠ x ∧ ¬ (G.Adj (l.headD b) x ∧ inI G σ x = true)

open Classical in
/-- INTERNAL: the set `A_R` of main.tex:418-420 for the dangerous path `R = l`. -/
noncomputable def AR (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (π : Ranking V) (b : V)
    (l : List V) : Finset V :=
  Finset.univ.filter (fun w => G.Adj (l.headD b) w ∧ t ≤ (π w : ℕ) ∧ w ≠ l.tail.headD b ∧
    ∀ v, G.Adj w v → (π v : ℕ) < t → inI G π v = false)

open Classical in
/-- INTERNAL: helper `mem_AR` for the potential-function proof of main.tex:290-501. -/
theorem mem_AR {b : V} {l : List V} {w : V} :
    w ∈ AR G t π b l ↔ G.Adj (l.headD b) w ∧ t ≤ (π w : ℕ) ∧ w ≠ l.tail.headD b ∧
      ∀ v, G.Adj w v → (π v : ℕ) < t → inI G π v = false := by
  unfold AR; rw [Finset.mem_filter]; simp

open Classical in
/-- INTERNAL: helper `DS_succ_subset` for the potential-function proof of main.tex:290-501. -/
theorem DS_succ_subset (hA : Agree π σ t) (hx : (σ x : ℕ) = t) (b a : V) :
    DS G (t + 1) σ b a ⊆ (DS G t π b a).filter (Surv G σ b x) ∪
      ((DS G t π b a).filter (fun l => l.tail.headD b = x)).biUnion
        (fun l => (AR G t π b l).image (fun w => w :: l)) := by
  intro l hl
  rw [mem_DS] at hl
  match l, hl with
  | z :: u :: rest, ⟨⟨hzu, hu, hz, hv⟩, hor⟩ =>
    have hu' : t ≤ (π u : ℕ) := by have := (hA.lt_iff u).not.2 (by omega); omega
    have hz' : t ≤ (π z : ℕ) := by have := (hA.lt_iff z).not.2 (by omega); omega
    have hux : u ≠ x := fun h => by rw [h] at hu; omega
    have hzx : z ≠ x := fun h => by rw [h] at hz; omega
    have hvπ : ∀ v, G.Adj z v → (π v : ℕ) < t → inI G π v = false := by
      intro v hzv hlt
      rw [inI_agree G hA v hlt]
      exact hv v hzv (by rw [hA v hlt]; omega)
    by_cases hq : (rest = [] ∧ u = a ∧ z = b) ∨ IsQ G t π b a (u :: rest)
    · apply Finset.mem_union_left
      rw [Finset.mem_filter, mem_DS]
      refine ⟨⟨⟨hzu, hu', hz', hvπ⟩, hq⟩, hzx, hux, ?_⟩
      rintro ⟨hzx', hin⟩
      have := hv x hzx' (by omega)
      rw [this] at hin; exact absurd hin (by simp)
    · have hq' : IsQ G (t + 1) σ b a (u :: rest) := by
        rcases hor with h | h
        · exact absurd (Or.inl h) hq
        · exact h
      rcases (mem_QS_succ hA hx).1 (mem_QS.2 hq') with h | ⟨hD, hsnd⟩
      · exact absurd (Or.inr (mem_QS.1 h)) hq
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨u :: rest, Finset.mem_filter.2 ⟨hD, hsnd⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨z, ?_, rfl⟩
        rw [mem_AR]
        refine ⟨hzu.symm, hz', ?_, ?_⟩
        · rw [hsnd]; exact hzx
        · intro v hzv hlt; exact hvπ v hzv hlt

open Classical in
/-- INTERNAL: helper `card_DS_succ_le` for the potential-function proof of main.tex:290-501. -/
theorem card_DS_succ_le (hA : Agree π σ t) (hx : (σ x : ℕ) = t) (b a : V) :
    (DS G (t + 1) σ b a).card ≤ ((DS G t π b a).filter (Surv G σ b x)).card +
      ∑ l ∈ (DS G t π b a).filter (fun l => l.tail.headD b = x), (AR G t π b l).card := by
  refine le_trans (Finset.card_le_card (DS_succ_subset hA hx b a)) ?_
  refine le_trans (Finset.card_union_le _ _) ?_
  refine Nat.add_le_add_left ?_ _
  refine le_trans Finset.card_biUnion_le ?_
  exact Finset.sum_le_sum (fun l _ => Finset.card_image_le)

end Step

section StepSum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- INTERNAL: helper `per_path_bound` for the potential-function proof of main.tex:290-501. -/
theorem per_path_bound {π : Ranking V} {t : ℕ} (σ : V → Ranking V)
    (hA : ∀ x, t ≤ (π x : ℕ) → Agree π (σ x) t) (hx : ∀ x, t ≤ (π x : ℕ) → ((σ x) x : ℕ) = t)
    {b a : V} {l : List V} (hl : l ∈ DS G t π b a) :
    ((Finset.univ.filter (fun x => t ≤ (π x : ℕ))).filter (fun x => Surv G (σ x) b x l)).card
      + (AR G t π b l).card + 2 ≤ (Finset.univ.filter (fun x => t ≤ (π x : ℕ))).card := by
  rw [mem_DS] at hl
  match l, hl with
  | z :: u :: rest, ⟨⟨hzu, hu, hz, _⟩, _⟩ =>
    set U := Finset.univ.filter (fun x => t ≤ (π x : ℕ)) with hU
    set S := U.filter (fun x => Surv G (σ x) b x (z :: u :: rest)) with hS
    set A := AR G t π b (z :: u :: rest) with hA'
    have hSA : Disjoint S A := by
      rw [Finset.disjoint_left]
      intro x hxS hxA
      rw [hS, Finset.mem_filter] at hxS
      rw [hA', mem_AR] at hxA
      obtain ⟨hzx, _, -, hxv⟩ := hxA
      have hxU : t ≤ (π x : ℕ) := (Finset.mem_filter.1 hxS.1).2
      obtain ⟨-, -, hns⟩ := hxS.2
      apply hns
      refine ⟨hzx, ?_⟩
      rw [inI_iff]
      intro w hxw hlt
      have hwt : ((σ x) w : ℕ) < t := by rw [Fin.lt_def, hx x hxU] at hlt; exact hlt
      have hwt' : (π w : ℕ) < t := ((hA x hxU).lt_iff w).2 hwt
      rw [← inI_agree G (hA x hxU) w hwt']
      exact hxv w hxw hwt'
    have hu_notin : u ∉ S ∪ A := by
      rw [Finset.mem_union, not_or]; constructor
      · intro h
        rw [hS, Finset.mem_filter] at h
        obtain ⟨-, h2, -⟩ := h.2
        exact h2 rfl
      · intro h
        rw [hA', mem_AR] at h
        exact h.2.2.1 rfl
    have hz_notin : z ∉ S ∪ A ∪ {u} := by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, not_or, not_or]
      refine ⟨⟨?_, ?_⟩, G.ne_of_adj hzu⟩
      · intro h
        rw [hS, Finset.mem_filter] at h
        obtain ⟨h1, -, -⟩ := h.2
        exact h1 rfl
      · intro h
        rw [hA', mem_AR] at h
        exact G.ne_of_adj h.1 rfl
    have hsub : S ∪ A ∪ {u} ∪ {z} ⊆ U := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_singleton] at hw
      rw [hU, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases hw with ((h | h) | rfl) | rfl
      · rw [hS, Finset.mem_filter, hU, Finset.mem_filter] at h; exact h.1.2
      · rw [hA', mem_AR] at h; exact h.2.1
      · exact hu
      · exact hz
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hz_notin),
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hu_notin),
      Finset.card_union_of_disjoint hSA] at this
    simp only [Finset.card_singleton] at this
    omega

open Classical in
/-- PAPER: main.tex:318-319 (Theorem `thm:supermartingale`), proved as in main.tex:328-501, stated
for the doubled potential `Ψ_t = 2 Φ_t(a, b)` and with `𝔼[· | 𝓕_t]` written as the sum over the
`|U| = n - t` equally likely next vertices `x` (`σ x` is any ranking extending the prefix of `π`
by `x`). -/
theorem step_sum (π : Ranking V) (t : ℕ) (σ : V → Ranking V)
    (hA : ∀ x, t ≤ (π x : ℕ) → Agree π (σ x) t) (hx : ∀ x, t ≤ (π x : ℕ) → ((σ x) x : ℕ) = t)
    (b a : V) :
    ∑ x ∈ Finset.univ.filter (fun x => t ≤ (π x : ℕ)), Psi G (t + 1) (σ x) b a ≤
      (Finset.univ.filter (fun x => t ≤ (π x : ℕ))).card * Psi G t π b a := by
  set U := Finset.univ.filter (fun x => t ≤ (π x : ℕ)) with hU
  set D := DS G t π b a with hD
  set Q := QS G t π b a with hQ
  have hmaps : ∀ l ∈ D, l.tail.headD b ∈ U := by
    intro l hl
    rw [hD, mem_DS] at hl
    match l, hl with
    | z :: u :: rest, ⟨⟨_, hu, _, _⟩, _⟩ => simpa [hU] using hu
  set f : V → ℕ := fun x => (D.filter (fun l => l.tail.headD b = x)).card with hf
  set S : V → ℕ := fun x => (D.filter (Surv G (σ x) b x)).card with hSdef
  set As : V → ℕ := fun x => ∑ l ∈ D.filter (fun l => l.tail.headD b = x), (AR G t π b l).card
    with hAs
  have h1 : ∀ x ∈ U, Psi G (t + 1) (σ x) b a ≤ 2 * Q.card + 2 * f x + (S x + As x) := by
    intro x hxU
    have hxU' : t ≤ (π x : ℕ) := (Finset.mem_filter.1 hxU).2
    unfold Psi
    rw [card_QS_succ (hA x hxU') (hx x hxU') b a]
    have := card_DS_succ_le (G := G) (hA x hxU') (hx x hxU') b a
    simp only [hf, hSdef, hAs, hD, hQ] at this ⊢
    omega
  have h2 : ∑ x ∈ U, f x = D.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have h3 : ∑ x ∈ U, As x = ∑ l ∈ D, (AR G t π b l).card :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have h4 : ∑ x ∈ U, S x = ∑ l ∈ D, (U.filter (fun x => Surv G (σ x) b x l)).card := by
    simp only [hSdef, Finset.card_filter]
    exact Finset.sum_comm
  have h5 : ∑ l ∈ D, ((U.filter (fun x => Surv G (σ x) b x l)).card + (AR G t π b l).card + 2)
      ≤ ∑ l ∈ D, U.card :=
    Finset.sum_le_sum (fun l hl => per_path_bound σ hA hx hl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at h5
  have h6 : ∑ x ∈ U, Psi G (t + 1) (σ x) b a ≤ ∑ x ∈ U, (2 * Q.card + 2 * f x + (S x + As x)) :=
    Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, ← Finset.mul_sum, h2, h3, h4] at h6
  generalize ∑ x ∈ U, Psi G (t + 1) (σ x) b a = P at h6 ⊢
  unfold Psi
  rw [← hD, ← hQ]
  generalize ∑ l ∈ D, (U.filter (fun x => Surv G (σ x) b x l)).card = s at h5 h6
  generalize ∑ l ∈ D, (AR G t π b l).card = s' at h5 h6
  generalize U.card = k at h5 h6 ⊢
  generalize D.card = d at h5 h6 ⊢
  generalize Q.card = q at h5 h6 ⊢
  nlinarith

end StepSum

section Telescope
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- PAPER: main.tex:306-308 (Observation `obs:Phi_0`), for the doubled potential: `2 Φ_0(a, b) = 1`. -/
theorem Psi_zero (π : Ranking V) {a b : V} (hab : G.Adj a b) : Psi G 0 π b a = 1 := by
  have hQ : QS G 0 π b a = ∅ := by
    ext l
    simp only [Finset.notMem_empty, iff_false]
    intro hl
    rw [mem_QS] at hl
    match l, hl with
    | c :: d :: _, hl =>
      have := (List.isChain_cons_cons.1 hl.1).1.2.1
      omega
  have hD : DS G 0 π b a = {[b, a]} := by
    ext l
    rw [mem_DS, Finset.mem_singleton]
    constructor
    · intro hl
      match l, hl with
      | z :: u :: rest, ⟨_, hor⟩ =>
        rcases hor with ⟨rfl, rfl, rfl⟩ | hq
        · rfl
        · match rest, hq with
          | [], hq => exact hq.2.elim
          | e :: _, hq =>
            have := (List.isChain_cons_cons.1 hq.1).1.2.1
            omega
    · rintro rfl
      exact ⟨⟨hab.symm, Nat.zero_le _, Nat.zero_le _, fun v _ h => absurd h (Nat.not_lt_zero _)⟩,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
  unfold Psi; rw [hQ, hD]; rfl

/-- PAPER: main.tex:310-317 (Observation `obs:Phi_n`): there are no dangerous paths at time `n`. -/
theorem DS_card_eq_empty (π : Ranking V) (b a : V) : DS G (Fintype.card V) π b a = ∅ := by
  ext l
  simp only [Finset.notMem_empty, iff_false]
  intro hl
  rw [mem_DS] at hl
  match l, hl with
  | z :: u :: rest, ⟨hdg, _⟩ =>
    have h1 := hdg.2.1
    have h2 := (π u).isLt
    omega

/-- INTERNAL: the ranking with the vertex `x` moved to rank `t` (and the previous holder of
rank `t` moved to `π x`): one possible `𝓕_{t+1}` extending the prefix `𝓕_t` of `π`. -/
def nextRanking (π : Ranking V) (T : Fin (Fintype.card V)) (x : V) : Ranking V :=
  π.trans (Equiv.swap T (π x))

/-- INTERNAL: helper `nextRanking_agree` for the potential-function proof of main.tex:290-501. -/
theorem nextRanking_agree (π : Ranking V) (T : Fin (Fintype.card V)) (x : V)
    (hx : (T : ℕ) ≤ π x) : Agree π (nextRanking π T x) T := by
  intro w hw
  simp only [nextRanking, Equiv.trans_apply]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; rw [h] at hw; exact lt_irrefl _ hw
  · intro h; rw [h] at hw; omega

/-- INTERNAL: helper `nextRanking_self` for the potential-function proof of main.tex:290-501. -/
theorem nextRanking_self (π : Ranking V) (T : Fin (Fintype.card V)) (x : V) :
    nextRanking π T x x = T := by
  simp [nextRanking]

/-- INTERNAL: helper `card_U` for the potential-function proof of main.tex:290-501. -/
theorem card_U (π : Ranking V) (T : Fin (Fintype.card V)) :
    (Finset.univ.filter (fun x => (T : ℕ) ≤ (π x : ℕ))).card = Fintype.card V - T := by
  rw [← Fin.card_Ici T]
  apply Finset.card_nbij' (fun x => π x) (fun r => π.symm r)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_Ici]; exact Fin.le_def.2 hx.2
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_Ici] at hr
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.apply_symm_apply]; exact Fin.le_def.1 hr
  · intro x _; simp
  · intro r _; simp

/-- INTERNAL: the uniform prefix-completion average (main.tex:358-362): summing over all
rankings and over the `n - t` possible next vertices visits every ranking `n - t` times. -/
theorem sum_nextRanking (T : Fin (Fintype.card V)) (F : Ranking V → ℕ) :
    ∑ π : Ranking V, ∑ x ∈ Finset.univ.filter (fun x => (T : ℕ) ≤ (π x : ℕ)),
        F (nextRanking π T x) = (Fintype.card V - T) * ∑ σ : Ranking V, F σ := by
  have h1 : ∀ π : Ranking V, ∑ x ∈ Finset.univ.filter (fun x => (T : ℕ) ≤ (π x : ℕ)),
      F (nextRanking π T x) = ∑ r ∈ Finset.Ici T, F (π.trans (Equiv.swap T r)) := by
    intro π
    apply Finset.sum_nbij' (fun x => π x) (fun r => π.symm r)
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Ici]; exact Fin.le_def.2 hx.2
    · intro r hr
      rw [Finset.mem_Ici] at hr
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.apply_symm_apply]; exact Fin.le_def.1 hr
    · intro x _; simp
    · intro r _; simp
    · intro x _; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ r : Fin (Fintype.card V),
      ∑ π : Ranking V, F (π.trans (Equiv.swap T r)) = ∑ σ : Ranking V, F σ := by
    intro r
    let e : Ranking V ≃ Ranking V :=
      { toFun := fun π => π.trans (Equiv.swap T r)
        invFun := fun π => π.trans (Equiv.swap T r).symm
        left_inv := fun π => by simp [Equiv.trans_assoc]
        right_inv := fun π => by simp [Equiv.trans_assoc] }
    exact Fintype.sum_equiv e _ _ (fun π => rfl)
  simp_rw [h2]
  rw [Finset.sum_const, Fin.card_Ici, smul_eq_mul]

/-- INTERNAL: helper `sum_Psi_succ_le` for the potential-function proof of main.tex:290-501. -/
theorem sum_Psi_succ_le (b a : V) (t : ℕ) (ht : t < Fintype.card V) :
    ∑ σ : Ranking V, Psi G (t + 1) σ b a ≤ ∑ π : Ranking V, Psi G t π b a := by
  set T : Fin (Fintype.card V) := ⟨t, ht⟩
  have key := sum_nextRanking T (fun σ => Psi G (t + 1) σ b a)
  have hstep : ∀ π : Ranking V,
      ∑ x ∈ Finset.univ.filter (fun x => (T : ℕ) ≤ (π x : ℕ)), Psi G (t + 1) (nextRanking π T x) b a
        ≤ (Fintype.card V - t) * Psi G t π b a := by
    intro π
    have := step_sum (G := G) π t (fun x => nextRanking π T x)
      (fun x hx => nextRanking_agree π T x hx)
      (fun x _ => by rw [nextRanking_self]) b a
    rw [card_U π T] at this
    exact this
  have h3 := Finset.sum_le_sum (fun π (_ : π ∈ Finset.univ) => hstep π)
  rw [key, ← Finset.mul_sum] at h3
  exact Nat.le_of_mul_le_mul_left h3 (by simp only [T]; omega)

/-- INTERNAL: helper `sum_Psi_le` for the potential-function proof of main.tex:290-501. -/
theorem sum_Psi_le (b a : V) : ∀ t, t ≤ Fintype.card V →
    ∑ σ : Ranking V, Psi G t σ b a ≤ ∑ π : Ranking V, Psi G 0 π b a
  | 0, _ => le_refl _
  | t + 1, ht => le_trans (sum_Psi_succ_le b a t ht) (sum_Psi_le b a t (by omega))

end Telescope

section Bridge
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- INTERNAL: the recursion for the number of direct calls `b → a` in the run from `u`. -/
theorem directCalls_rec (π : Ranking V) (u b a : V) :
    directCalls G π u b a = ∑ w ∈ Finset.univ.filter (CallE G (Fintype.card V) π u),
      ((if b = u ∧ a = w then 1 else 0) + directCalls G π w b a) := by
  unfold directCalls
  rw [rgmisRun_eq, cost_ebs_sorted _ (fun w => (π w : ℕ)) _ (lowerNbrs_sorted G π u)]
  apply Finset.sum_congr
  · ext w
    simp only [Finset.mem_filter, List.mem_toFinset, mem_lowerNbrs, Charged.val_bind,
      Finset.mem_univ, true_and, CallE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, (π w).isLt, h2, fun w' hw' hlt => h3 w' ⟨hw', lt_trans hlt h2⟩ hlt⟩
    · rintro ⟨h1, -, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun w' hw' hlt => h3 w' hw'.1 hlt⟩
  · intro w _
    simp only [Charged.cost_bind, invoke, Charged.cost_op, Arlib.Computation.CostVec.add_apply]
    congr 1
    by_cases h : b = u ∧ a = w
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [if_neg h, Arlib.Computation.CostVec.one_apply_of_ne]
      intro heq
      apply h
      simp only [Op.call.injEq] at heq
      exact ⟨π.injective heq.1, π.injective heq.2⟩

/-- INTERNAL: query paths at time `n` beginning with `(a, b)` whose root is `u`. -/
noncomputable def CQ (G : SimpleGraph V) [DecidableRel G.Adj] (π : Ranking V) (b a u : V) :
    Finset (List V) :=
  (QS G (Fintype.card V) π b a).filter (fun l => l.headD b = u)

/-- INTERNAL: helper `mem_CQ` for the potential-function proof of main.tex:290-501. -/
theorem mem_CQ {π : Ranking V} {b a u : V} {l : List V} :
    l ∈ CQ G π b a u ↔ ∃ w, CallE G (Fintype.card V) π u w ∧
      ((b = u ∧ a = w ∧ l = [u, w]) ∨ ∃ l' ∈ CQ G π b a w, l = u :: l') := by
  unfold CQ
  simp only [Finset.mem_filter, mem_QS]
  constructor
  · rintro ⟨⟨hc, he⟩, hh⟩
    match l, hc, he, hh with
    | c :: d :: rest, hc, he, hh =>
      simp only [List.headD_cons] at hh
      subst hh
      rw [List.isChain_cons_cons] at hc
      refine ⟨d, hc.1, ?_⟩
      match rest, he, hc with
      | [], he, _ => exact Or.inl ⟨he.1.symm, he.2.symm, rfl⟩
      | e :: r, he, hc => exact Or.inr ⟨d :: e :: r, ⟨⟨hc.2, he⟩, rfl⟩, rfl⟩
  · rintro ⟨w, hw, (⟨rfl, rfl, rfl⟩ | ⟨l', ⟨⟨hc, he⟩, hh⟩, rfl⟩)⟩
    · exact ⟨⟨List.isChain_cons_cons.2 ⟨hw, List.isChain_singleton _⟩, ⟨rfl, rfl⟩⟩, rfl⟩
    · match l', hc, he, hh with
      | c :: d :: rest, hc, he, hh =>
        simp only [List.headD_cons] at hh
        subst hh
        exact ⟨⟨List.isChain_cons_cons.2 ⟨hw, hc⟩, endsBA_cons he⟩, rfl⟩

/-- INTERNAL: helper `CQ_length` for the potential-function proof of main.tex:290-501. -/
theorem CQ_length {π : Ranking V} {b a u : V} {l : List V} (h : l ∈ CQ G π b a u) :
    2 ≤ l.length := by
  unfold CQ at h
  rw [Finset.mem_filter, mem_QS] at h
  match l, h with
  | _ :: _ :: _, _ => simp

open Classical in
/-- INTERNAL: helper `card_CQ_rec` for the potential-function proof of main.tex:290-501. -/
theorem card_CQ_rec (π : Ranking V) (b a u : V) :
    (CQ G π b a u).card = ∑ w ∈ Finset.univ.filter (CallE G (Fintype.card V) π u),
      ((if b = u ∧ a = w then 1 else 0) + (CQ G π b a w).card) := by
  have hset : CQ G π b a u = (Finset.univ.filter (CallE G (Fintype.card V) π u)).biUnion
      (fun w => (if b = u ∧ a = w then {[u, w]} else ∅) ∪ (CQ G π b a w).image (List.cons u)) := by
    ext l
    rw [mem_CQ, Finset.mem_biUnion]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    apply exists_congr; intro w
    apply and_congr_right; intro _
    apply or_congr
    · by_cases h : b = u ∧ a = w
      · rw [if_pos h, Finset.mem_singleton]; simp [h]
      · rw [if_neg h]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩
    · constructor
      · rintro ⟨l', hl', rfl⟩; exact ⟨l', hl', rfl⟩
      · rintro ⟨l', hl', rfl⟩; exact ⟨l', hl', rfl⟩
  rw [hset, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro w _
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective]
    · congr 1
      split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro l h1 h2
      split_ifs at h1 with h
      · rw [Finset.mem_singleton] at h1
        subst h1
        rw [Finset.mem_image] at h2
        obtain ⟨l', hl', heq⟩ := h2
        have := CQ_length hl'
        rw [List.cons.injEq] at heq
        rw [heq.2] at this
        simp at this
      · simp at h1
  · intro w _ w' _ hww'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    have key : ∀ {w : V} {l : List V},
        l ∈ (if b = u ∧ a = w then {[u, w]} else ∅) ∪ (CQ G π b a w).image (List.cons u) →
          l.tail.headD b = w := by
      intro w l h
      rw [Finset.mem_union] at h
      rcases h with h | h
      · split_ifs at h
        · rw [Finset.mem_singleton] at h; subst h; rfl
        · simp at h
      · rw [Finset.mem_image] at h
        obtain ⟨l', hl', rfl⟩ := h
        unfold CQ at hl'
        rw [Finset.mem_filter] at hl'
        simpa using hl'.2
    exact hww' ((key h1).symm.trans (key h2))

open Classical in
/-- INTERNAL: helper `directCalls_eq_card_CQ` for the potential-function proof of main.tex:290-501. -/
theorem directCalls_eq_card_CQ (π : Ranking V) (b a : V) :
    ∀ u, directCalls G π u b a = (CQ G π b a u).card := by
  suffices H : ∀ k, ∀ u, (π u : ℕ) = k → directCalls G π u b a = (CQ G π b a u).card from
    fun u => H _ u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hu
  rw [directCalls_rec, card_CQ_rec]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.mem_filter] at hw
  rw [ih (π w) (by rw [← hu]; exact hw.2.rank_lt) w rfl]

/-- PAPER: main.tex:324 (with main.tex:96-97, 134): the number of direct invocations
`RGMIS(b, π) → RGMIS(a, π)` over all top-level runs, read off the program's tally, equals the
number of query paths at time `n` beginning with `(a, b)`. -/
theorem totalDirectCalls_eq_card_QS (π : Ranking V) (b a : V) :
    totalDirectCalls G π b a = (QS G (Fintype.card V) π b a).card := by
  unfold totalDirectCalls
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.headD b) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro u _
  rw [directCalls_eq_card_CQ]
  rfl

end Bridge

section Final
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- INTERNAL: the ℕ form of Theorem `thm:main-edge-query`: `𝔼[Φ_n] ≤ 𝔼[Φ_0] = 1/2`
(main.tex:321-324), multiplied by `2 · n!`. -/
theorem sum_totalDirectCalls_two_mul_le {a b : V} (hab : G.Adj a b) :
    2 * ∑ π : Ranking V, totalDirectCalls G π b a ≤ Fintype.card (Ranking V) := by
  have h := sum_Psi_le (G := G) b a (Fintype.card V) le_rfl
  have hn : ∀ π : Ranking V, Psi G (Fintype.card V) π b a = 2 * totalDirectCalls G π b a := by
    intro π
    unfold Psi
    rw [DS_card_eq_empty, Finset.card_empty, add_zero, totalDirectCalls_eq_card_QS]
  have h0 : ∀ π : Ranking V, Psi G 0 π b a = 1 := fun π => Psi_zero π hab
  simp only [hn, h0, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [Finset.mul_sum]; exact h

end Final

end Formalization8DalirrooyfardSosa2.Analysis

/-- Proof-side owner for `Formalization8DalirrooyfardSosa2.main_edge_query`; its statement is fixed by the proof charter.
PAPER: main.tex:80-85 -/
theorem Formalization8DalirrooyfardSosa2.Analysis.main_edge_query_proof (hprior : Prior) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) : (Fintype.card (Ranking V) : ℝ)⁻¹ * ∑ π : Ranking V, (totalDirectCalls G π b a : ℝ) ≤ 1 / 2 := by
  have h := Formalization8DalirrooyfardSosa2.Analysis.sum_totalDirectCalls_two_mul_le hab
  have hpos : (0 : ℝ) < Fintype.card (Ranking V) := by
    have : Nonempty (Ranking V) := ⟨Fintype.equivFin V⟩
    exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hpos]
  have h' : (2 : ℝ) * ∑ π : Ranking V, (totalDirectCalls G π b a : ℝ) ≤ Fintype.card (Ranking V) := by
    exact_mod_cast h
  linarith

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `main_edge_query_proof` closed via the paper's potential `Φ_t` (doubled), the
  combinatorial dangerous-path definition, swap-averaging for `𝓕_t`, and the trace bridge
-/

namespace Formalization8DalirrooyfardSosa2.Analysis

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Membership after t rounds of the paper's sequential greedy algorithm,
using zero-based ranks. There is exactly one vertex of each rank below n. -/
def sequential (π : Ranking V) : ℕ → V → Prop
  | 0, _ => False
  | t+1, v => sequential π t v ∨
      ((π v).val = t ∧ ∀ w, G.Adj v w → ¬ sequential π t w)

/-- The Boolean reply of the recursive query matches the sequential process
at every processed vertex, with the same permutation throughout. -/
theorem sequential_iff (π : Ranking V) (t : ℕ) (v : V) :
    sequential G π t v ↔ (π v).val < t ∧ inI G π v = true := by
  induction t generalizing v with
  | zero => simp [sequential]
  | succ t ih =>
    rw [sequential]
    constructor
    · rintro (old | ⟨hv,free⟩)
      · exact ⟨Nat.lt_succ_of_lt ((ih v).mp old).1, ((ih v).mp old).2⟩
      · refine ⟨by omega, (inI_iff G π v).mpr ?_⟩
        intro w adj lt
        have rank : (π w).val < t := hv ▸ (show (π w).val < (π v).val from lt)
        cases hw : inI G π w with
        | false => rfl
        | true => exact (free w adj ((ih w).mpr ⟨rank, hw⟩)).elim
    · rintro ⟨hv,yes⟩
      by_cases prev : (π v).val < t
      · exact Or.inl ((ih v).mpr ⟨prev,yes⟩)
      have now : (π v).val = t := by omega
      refine Or.inr ⟨now, ?_⟩
      intro w adj old
      obtain ⟨lt, hw⟩ := (ih w).mp old
      have lower : π w < π v := by change (π w).val < (π v).val; omega
      rw [(inI_iff G π v).mp yes w adj lower] at hw
      cases hw

theorem sequential_result (π : Ranking V) (v : V) :
    sequential G π (Fintype.card V) v ↔ (Program.rgmisRun G π v).val = true := by
  rw [sequential_iff, and_iff_right (π v).isLt]
  rfl

end Formalization8DalirrooyfardSosa2.Analysis
