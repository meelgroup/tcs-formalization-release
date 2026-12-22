import Formalization77LiuSoda26Gray.Model.Prelude
import Formalization77LiuSoda26Gray.Model.Prior
import Formalization77LiuSoda26Gray.Model.Program
import Formalization77LiuSoda26Gray.Meta.ModelClosure

/-!
# Every spanning tree of `K_n` is printed by GenS (thm:GrayKN, completeness half)

PAPER: main.tex:503-507 (proof of thm:GrayKN, "each spanning tree appears"),
main.tex:331-344 (lem:exhaust).

The paper argues by contradiction down the levels. Here the same argument runs forwards
as an induction on the fuel of `Program.gensAux`:

* `tree_parentMap`: a tree is the graph of a parent map `β` rooted at `0` with a rank
  that decreases along parents (the level encoding of main.tex:284-300).
* `Good π P C`: every vertex of `C` hangs below `P` under `π`. `gensAux_frame` shows a
  recursive call never changes a placed vertex and keeps `Good`; this is the frame
  condition the paper's proof uses implicitly.
* `bu_single` / `bu_swap`: one loop step (`branchUpdate`, cases (a)-(c) and (d) of
  lem:diff) keeps placed vertices, keeps `Good`, and re-encodes to the new word.
  `bu_swap` analyses `lift` (`liftAux_spec`) and shows its fuel suffices.
* `gensAux_complete`: if placed vertices already agree with `β`, the call prints `β`.
  At each level the target word is reached because GenK lists every nonzero word.
* `genK_contract`: GenK (the concrete `genKListing`) starts at its start word, lists only
  valid nonzero words, lists every one of them, and consecutive words have the change
  shape `Shape` (one position, or in base 2 a swap of weight-one words). Proved in three
  passes over `genKVisit`: structure, coverage, and shape; for `k ≥ 3` the shape pass uses
  that no leaf sweep starts or ends at `0^j` (`genKVisit_Z`).

Nothing here uses `Prior`; the owner theorem ignores `hprior`.
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray.Analysis.GensCompleteProof

open Formalization77LiuSoda26Gray Formalization77LiuSoda26Gray.Program SimpleGraph SimpleGraph.Walk

variable {n : ℕ}

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_cons_cons (v : Fin n) (V : List (Fin n)) (a : ℕ) (t : List ℕ) :
    splitP (v :: V) (a :: t) = if 0 < a then v :: splitP V t else splitP V t := by
  by_cases h : 0 < a <;> simp [splitP, h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitC_cons_cons (v : Fin n) (V : List (Fin n)) (a : ℕ) (t : List ℕ) :
    splitC (v :: V) (a :: t) = if a = 0 then v :: splitC V t else splitC V t := by
  by_cases h : a = 0 <;> simp [splitC, h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_sub {V : List (Fin n)} {t : List ℕ} {x : Fin n} (h : x ∈ splitP V t) : x ∈ V := by
  induction V generalizing t with
  | nil => simp [splitP] at h
  | cons v V ih =>
    cases t with
    | nil => simp [splitP] at h
    | cons a t =>
      rw [splitP_cons_cons] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · simp [h]
        · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_of_mem _ (ih h)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitC_sub {V : List (Fin n)} {t : List ℕ} {x : Fin n} (h : x ∈ splitC V t) : x ∈ V := by
  induction V generalizing t with
  | nil => simp [splitC] at h
  | cons v V ih =>
    cases t with
    | nil => simp [splitC] at h
    | cons a t =>
      rw [splitC_cons_cons] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · simp [h]
        · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_of_mem _ (ih h)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_nodup {V : List (Fin n)} (t : List ℕ) (hV : V.Nodup) : (splitP V t).Nodup := by
  induction V generalizing t with
  | nil => simp [splitP]
  | cons v V ih =>
    cases t with
    | nil => simp [splitP]
    | cons a t =>
      rw [splitP_cons_cons]
      have hv := (List.nodup_cons.mp hV)
      split_ifs
      · exact List.nodup_cons.mpr ⟨fun h => hv.1 (splitP_sub h), ih t hv.2⟩
      · exact ih t hv.2

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitC_nodup {V : List (Fin n)} (t : List ℕ) (hV : V.Nodup) : (splitC V t).Nodup := by
  induction V generalizing t with
  | nil => simp [splitC]
  | cons v V ih =>
    cases t with
    | nil => simp [splitC]
    | cons a t =>
      rw [splitC_cons_cons]
      have hv := (List.nodup_cons.mp hV)
      split_ifs
      · exact List.nodup_cons.mpr ⟨fun h => hv.1 (splitC_sub h), ih t hv.2⟩
      · exact ih t hv.2

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_splitC_disjoint {V : List (Fin n)} (t : List ℕ) (hV : V.Nodup) {x : Fin n}
    (hP : x ∈ splitP V t) (hC : x ∈ splitC V t) : False := by
  induction V generalizing t with
  | nil => simp [splitP] at hP
  | cons v V ih =>
    cases t with
    | nil => simp [splitP] at hP
    | cons a t =>
      rw [splitP_cons_cons] at hP
      rw [splitC_cons_cons] at hC
      have hv := (List.nodup_cons.mp hV)
      by_cases ha : a = 0
      · have : ¬ 0 < a := by omega
        rw [if_neg this] at hP
        rw [if_pos ha] at hC
        rcases List.mem_cons.mp hC with h | h
        · subst h; exact hv.1 (splitP_sub hP)
        · exact ih t hv.2 hP h
      · have : 0 < a := by omega
        rw [if_pos this] at hP
        rw [if_neg ha] at hC
        rcases List.mem_cons.mp hP with h | h
        · subst h; exact hv.1 (splitC_sub hC)
        · exact ih t hv.2 h hC

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_length_add {V : List (Fin n)} {t : List ℕ} (ht : t.length = V.length) :
    (splitP V t).length + (splitC V t).length = V.length := by
  induction V generalizing t with
  | nil => simp [splitP, splitC]
  | cons v V ih =>
    cases t with
    | nil => simp at ht
    | cons a t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ht
      rw [splitP_cons_cons, splitC_cons_cons]
      have := ih ht
      by_cases ha : a = 0
      · have : ¬ 0 < a := by omega
        simp [ha]; omega
      · have : 0 < a := by omega
        simp [ha, this]; omega

/-! ## Reachability invariant -/

/-- INTERNAL: reachability of `P` from a vertex through `C` along parent pointers, with step count.
 `ReachN π P C c d`: following `π` from `c`, staying in `C`, reaches `P` after `d` steps. -/
inductive ReachN (π : ParentMap n) (P C : List (Fin n)) : Fin n → ℕ → Prop
  | base {p : Fin n} : p ∈ P → ReachN π P C p 0
  | step {c p : Fin n} {d : ℕ} : c ∈ C → π c = some p → ReachN π P C p d → ReachN π P C c (d + 1)

/-- INTERNAL: invariant "every vertex of `C` hangs below `P`" used for the frame condition. TEXLINE: main.tex:456-469
 Every vertex of `C` hangs below `P` under `π` (parents in `P ∪ C`, no cycle in `C`). -/
def Good (π : ParentMap n) (P C : List (Fin n)) : Prop := ∀ c ∈ C, ∃ d, ReachN π P C c d

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem ReachN.mem {π : ParentMap n} {P C : List (Fin n)} {x : Fin n} {d : ℕ}
    (h : ReachN π P C x d) : x ∈ P ∨ x ∈ C := by
  cases h with
  | base hp => exact Or.inl hp
  | step hc _ _ => exact Or.inr hc

/-- INTERNAL: helper for the GenS completeness proof.
 A nonempty `C` has a vertex attached to `P`. -/
theorem good_exists_att {π : ParentMap n} {P C : List (Fin n)}
    (hdis : ∀ x, x ∈ P → x ∉ C) (hG : Good π P C) {c : Fin n} (hc : c ∈ C) :
    ∃ c' ∈ C, ∃ p ∈ P, π c' = some p := by
  obtain ⟨d, hd⟩ := hG c hc
  induction hd with
  | base hp => exact absurd hc (hdis _ hp)
  | @step x p d hx hpx hr ih =>
    rcases hr.mem with hp | hp
    · exact ⟨x, hx, p, hp, hpx⟩
    · exact ih hp

/-- INTERNAL: helper for the GenS completeness proof.
 Ranks from `Good`. -/
theorem good_rank {π : ParentMap n} {P C : List (Fin n)}
    (hdis : ∀ x, x ∈ P → x ∉ C) (hG : Good π P C) :
    ∃ h : Fin n → ℕ, ∀ c ∈ C, ∀ p, π c = some p → p ∈ C → h p < h c := by
  classical
  let h : Fin n → ℕ := fun c => if hc : ∃ d, ReachN π P C c d then Nat.find hc else 0
  refine ⟨h, fun c hc p hp hpC => ?_⟩
  have hex : ∃ d, ReachN π P C c d := hG c hc
  have hspec := Nat.find_spec hex
  have hcv : h c = Nat.find hex := dif_pos hex
  generalize hm : Nat.find hex = m at hspec hcv
  cases hspec with
  | base hcP => exact absurd hc (hdis _ hcP)
  | @step _ p' d _ hp' hr =>
    rw [hp] at hp'
    cases hp'
    have hexp : ∃ d, ReachN π P C p d := ⟨d, hr⟩
    have : h p = Nat.find hexp := dif_pos hexp
    rw [this, hcv]
    have := Nat.find_min' hexp hr
    omega

/-- INTERNAL: helper for the GenS completeness proof.
 The `levelWord` entry of a single vertex. -/
theorem splitP_map (V : List (Fin n)) (f : Fin n → ℕ) :
    splitP V (V.map f) = V.filter (fun v => 0 < f v) := by
  induction V with
  | nil => simp [splitP]
  | cons v V ih =>
    rw [List.map_cons, splitP_cons_cons, ih]
    by_cases h : 0 < f v <;> simp [List.filter_cons, h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitC_map (V : List (Fin n)) (f : Fin n → ℕ) :
    splitC V (V.map f) = V.filter (fun v => f v = 0) := by
  induction V with
  | nil => simp [splitC]
  | cons v V ih =>
    rw [List.map_cons, splitC_cons_cons, ih]
    by_cases h : f v = 0 <;> simp [List.filter_cons, h]

/-- INTERNAL: helper for the GenS completeness proof. -/
def lwEntry (P : List (Fin n)) (π : ParentMap n) (c : Fin n) : ℕ :=
  match π c with
  | some p => if p ∈ P then P.idxOf p + 1 else 0
  | none => 0

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem levelWord_eq_map (P C : List (Fin n)) (π : ParentMap n) :
    levelWord P C π = C.map (lwEntry P π) := rfl

/-- INTERNAL: helper for the GenS completeness proof.
 A vertex is attached to `P` under `π`. -/
def Att (P : List (Fin n)) (π : ParentMap n) (c : Fin n) : Prop := ∃ p ∈ P, π c = some p

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_pos_iff (P : List (Fin n)) (π : ParentMap n) (c : Fin n) :
    0 < lwEntry P π c ↔ Att P π c := by
  unfold lwEntry Att
  rcases h : π c with _ | p
  · simp
  · by_cases hp : p ∈ P <;> simp [hp]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_eq_zero_iff (P : List (Fin n)) (π : ParentMap n) (c : Fin n) :
    lwEntry P π c = 0 ↔ ¬ Att P π c := by
  rw [← lwEntry_pos_iff]; omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_lt (P : List (Fin n)) (π : ParentMap n) (c : Fin n) :
    lwEntry P π c < P.length + 1 := by
  unfold lwEntry
  rcases π c with _ | p
  · simp
  · by_cases hp : p ∈ P
    · simp [hp, List.idxOf_lt_length_iff.mpr hp]
    · simp [hp]

/-- INTERNAL: helper for the GenS completeness proof.
 A positive entry determines the parent. -/
theorem lwEntry_pos_parent (P : List (Fin n)) (π : ParentMap n) (c : Fin n)
    (h : 0 < lwEntry P π c) :
    ∃ hb : lwEntry P π c - 1 < P.length, π c = some (P[lwEntry P π c - 1]) := by
  unfold lwEntry at *
  rcases hc : π c with _ | p
  · simp [hc] at h
  · by_cases hp : p ∈ P
    · simp only [hc, hp, if_true, Nat.add_sub_cancel]
      exact ⟨List.idxOf_lt_length_iff.mpr hp, by simp [List.getElem_idxOf]⟩
    · simp [hc, hp] at h

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem mem_splitP_levelWord (P C : List (Fin n)) (π : ParentMap n) (c : Fin n) :
    c ∈ splitP C (levelWord P C π) ↔ c ∈ C ∧ Att P π c := by
  rw [levelWord_eq_map, splitP_map, List.mem_filter, decide_eq_true_iff, lwEntry_pos_iff]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem mem_splitC_levelWord (P C : List (Fin n)) (π : ParentMap n) (c : Fin n) :
    c ∈ splitC C (levelWord P C π) ↔ c ∈ C ∧ ¬ Att P π c := by
  rw [levelWord_eq_map, splitC_map, List.mem_filter, decide_eq_true_iff, lwEntry_eq_zero_iff]



/-! ## Inner calls -/

/-- INTERNAL: the invariant passes to the recursive call on `C` with the current level word. TEXLINE: main.tex:456-469 -/
theorem good_inner {π : ParentMap n} {P C : List (Fin n)}
    (hdis : ∀ x, x ∈ P → x ∉ C) (hG : Good π P C) :
    Good π (splitP C (levelWord P C π)) (splitC C (levelWord P C π)) := by
  have key : ∀ x d, ReachN π P C x d → x ∈ C →
      ∃ d', ReachN π (splitP C (levelWord P C π)) (splitC C (levelWord P C π)) x d' := by
    intro x d h
    induction h with
    | base hp => intro hc; exact absurd hc (hdis _ hp)
    | @step x p d hx hpx hr ih =>
      intro _
      by_cases ha : Att P π x
      · exact ⟨0, .base ((mem_splitP_levelWord P C π x).mpr ⟨hx, ha⟩)⟩
      · have hpP : p ∉ P := fun hp => ha ⟨p, hp, hpx⟩
        have hpC : p ∈ C := hr.mem.resolve_left hpP
        obtain ⟨d', hd'⟩ := ih hpC
        exact ⟨d' + 1, .step ((mem_splitC_levelWord P C π x).mpr ⟨hx, ha⟩) hpx hd'⟩
  intro c hc
  have hcC : c ∈ C := ((mem_splitC_levelWord P C π c).mp hc).1
  obtain ⟨d, hd⟩ := hG c hcC
  exact key c d hd hcC

/-- INTERNAL: after a recursive call the level word and the invariant at the caller are unchanged (frame condition). TEXLINE: main.tex:456-469 -/
theorem after_inner {π σ : ParentMap n} {P C : List (Fin n)}
    (hdis : ∀ x, x ∈ P → x ∉ C) (hG : Good π P C)
    (hfr : ∀ v, v ∉ splitC C (levelWord P C π) → σ v = π v)
    (hG' : Good σ (splitP C (levelWord P C π)) (splitC C (levelWord P C π))) :
    Good σ P C ∧ levelWord P C σ = levelWord P C π := by
  have hP' : ∀ x, x ∈ splitP C (levelWord P C π) → x ∈ C ∧ Att P π x :=
    fun x hx => (mem_splitP_levelWord P C π x).mp hx
  have hC' : ∀ x, x ∈ splitC C (levelWord P C π) → x ∈ C ∧ ¬ Att P π x :=
    fun x hx => (mem_splitC_levelWord P C π x).mp hx
  have hPC' : ∀ x, x ∈ splitP C (levelWord P C π) → σ x = π x := by
    intro x hx
    apply hfr
    intro hx'
    exact (hC' x hx').2 (hP' x hx).2
  -- reach conversion
  have conv : ∀ x d, ReachN σ (splitP C (levelWord P C π)) (splitC C (levelWord P C π)) x d →
      ∃ d', ReachN σ P C x d' := by
    intro x d h
    induction h with
    | @base x hx =>
      obtain ⟨hxC, p, hp, hpx⟩ := hP' x hx
      exact ⟨1, .step hxC (by rw [hPC' x hx]; exact hpx) (.base hp)⟩
    | @step x p d hx hpx _ ih =>
      obtain ⟨d', hd'⟩ := ih
      exact ⟨d' + 1, .step (hC' x hx).1 hpx hd'⟩
  constructor
  · intro c hc
    by_cases ha : Att P π c
    · have hcP : c ∈ splitP C (levelWord P C π) := (mem_splitP_levelWord P C π c).mpr ⟨hc, ha⟩
      obtain ⟨p, hp, hpx⟩ := ha
      exact ⟨1, .step hc (by rw [hPC' c hcP]; exact hpx) (.base hp)⟩
    · have hcC : c ∈ splitC C (levelWord P C π) := (mem_splitC_levelWord P C π c).mpr ⟨hc, ha⟩
      obtain ⟨d, hd⟩ := hG' c hcC
      exact conv c d hd
  · rw [levelWord_eq_map, levelWord_eq_map]
    apply List.map_congr_left
    intro c hc
    by_cases ha : Att P π c
    · have hcP : c ∈ splitP C (levelWord P C π) := (mem_splitP_levelWord P C π c).mpr ⟨hc, ha⟩
      unfold lwEntry; rw [hPC' c hcP]
    · have hcC : c ∈ splitC C (levelWord P C π) := (mem_splitC_levelWord P C π c).mpr ⟨hc, ha⟩
      rw [(lwEntry_eq_zero_iff P π c).mpr ha, lwEntry_eq_zero_iff]
      rintro ⟨p, hp, hpx⟩
      obtain ⟨d, hd⟩ := hG' c hcC
      cases hd with
      | base hb => exact (hC' c hcC).2 (hP' c hb).2
      | @step _ q _ _ hq hr =>
        rw [hpx] at hq; cases hq
        rcases hr.mem with h | h
        · exact hdis p hp (hP' p h).1
        · exact hdis p hp (hC' p h).1


/-! ## Word shapes and the single-position update -/

/-- INTERNAL: the change between consecutive GenK words, as stated in lem:genk_gc. TEXLINE: main.tex:595-605
 The change between consecutive GenK words: one position (`δ = [i]`), or a swap of
two weight-one words carrying the same symbol (`δ = [i₀, i₁]`). -/
def Shape (j : ℕ) (w w' δ : List ℕ) : Prop :=
  (∃ i, i < j ∧ δ = [i] ∧ ∀ m, m ≠ i → w.getD m 0 = w'.getD m 0) ∨
  (∃ i0 i1 r, i0 ≠ i1 ∧ i0 < j ∧ i1 < j ∧ δ = [i0, i1] ∧ 0 < r ∧
     (∀ m, w.getD m 0 = if m = i0 then r else 0) ∧ (∀ m, w'.getD m 0 = if m = i1 then r else 0))

/-- INTERNAL: helper for the GenS completeness proof.
 A nonzero `k`-ary word of length `j`. -/
def WordOK (k j : ℕ) (w : List ℕ) : Prop :=
  w.length = j ∧ (∀ m, w.getD m 0 < k) ∧ ∃ m, 0 < w.getD m 0

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem list_ext_getD {l l' : List ℕ} (hl : l.length = l'.length)
    (h : ∀ m, l.getD m 0 = l'.getD m 0) : l = l' := by
  apply List.ext_getElem hl
  intro m h1 h2
  have := h m
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem levelWord_getD (P C : List (Fin n)) (σ : ParentMap n) {m : ℕ} (hm : m < C.length) :
    (levelWord P C σ).getD m 0 = lwEntry P σ C[m] := by
  simp [levelWord_eq_map, List.getD_eq_getElem?_getD, hm]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem levelWord_length (P C : List (Fin n)) (σ : ParentMap n) :
    (levelWord P C σ).length = C.length := by simp [levelWord]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem getD_pos_lt {w : List ℕ} {m : ℕ} (h : 0 < w.getD m 0) : m < w.length := by
  by_contra hc
  simp [List.getD_eq_getElem?_getD, show w.length ≤ m by omega] at h

/-- INTERNAL: helper for the GenS completeness proof.
 Changing one pointer to a vertex that already reaches `P` keeps `Good`. -/
theorem reach_transfer {σ σ' : ParentMap n} {P C : List (Fin n)} (c0 : Fin n)
    (h0 : ∃ d, ReachN σ' P C c0 d) (hσ : ∀ x, x ≠ c0 → σ' x = σ x) :
    ∀ x d, ReachN σ P C x d → ∃ d', ReachN σ' P C x d' := by
  intro x d h
  induction h with
  | base hp => exact ⟨0, .base hp⟩
  | @step x p d hx hpx _ ih =>
    by_cases hx0 : x = c0
    · subst hx0; exact h0
    · obtain ⟨d', hd'⟩ := ih
      exact ⟨d' + 1, .step hx (by rw [hσ x hx0]; exact hpx) hd'⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_some_of_mem {P : List (Fin n)} (hP : P.Nodup) {π : ParentMap n} {c : Fin n}
    {b : ℕ} (hb : b - 1 < P.length) (hb0 : 0 < b) (h : π c = some P[b - 1]) :
    lwEntry P π c = b := by
  unfold lwEntry
  rw [h]
  simp only [List.getElem_mem, if_true]
  rw [hP.idxOf_getElem]
  omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_some_not_mem {P : List (Fin n)} {π : ParentMap n} {c q : Fin n}
    (hq : q ∉ P) (h : π c = some q) : lwEntry P π c = 0 := by
  unfold lwEntry; rw [h]; simp [hq]

/-- INTERNAL: one loop step with a single changed position (Algorithm 1 lines 16-19, lem:diff cases (a)-(c)) keeps placed vertices, keeps `Good`, and re-encodes to the new word. TEXLINE: main.tex:350-384 -/
theorem bu_single (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel)
    {P C : List (Fin n)} (hPnd : P.Nodup) (hCnd : C.Nodup) (hdis : ∀ x, x ∈ P → x ∉ C)
    {σ : ParentMap n} (hG : Good σ P C) {u u' : List ℕ} (hlw : levelWord P C σ = u)
    {i : ℕ} (hi : i < C.length) (hagree : ∀ m, m ≠ i → u.getD m 0 = u'.getD m 0)
    (hok : WordOK (P.length + 1) C.length u') :
    (∀ v, v ∉ C → branchUpdate sel P C σ u' [i] v = σ v) ∧
      Good (branchUpdate sel P C σ u' [i]) P C ∧
      levelWord P C (branchUpdate sel P C σ u' [i]) = u' := by
  obtain ⟨hlen, hlt, hnz⟩ := hok
  set c0 := C[i] with hc0
  -- the result is `update σ c0 (some q)` with a described `q`
  have hshape : ∃ q, branchUpdate sel P C σ u' [i] = Function.update σ c0 (some q) ∧
      ((0 < u'.getD i 0 ∧ ∃ hb : u'.getD i 0 - 1 < P.length, q = P[u'.getD i 0 - 1]) ∨
       (u'.getD i 0 = 0 ∧ ∃ j, ∃ hj : j < C.length, 0 < u'.getD j 0 ∧ q = C[j])) := by
    have hCi : C[i]? = some c0 := by simp [hc0, hi]
    by_cases hb : 0 < u'.getD i 0
    · have hb1 : u'.getD i 0 - 1 < P.length := by have := hlt i; omega
      have hPb : P[u'.getD i 0 - 1]? = some P[u'.getD i 0 - 1] := by simp [hb1]
      refine ⟨P[u'.getD i 0 - 1], ?_, Or.inl ⟨hb, hb1, rfl⟩⟩
      simp only [branchUpdate, List.length_singleton, lt_self_iff_false, if_false,
        List.getD_cons_zero, hCi, hb, if_true, hPb]
    · have hb0 : u'.getD i 0 = 0 := by omega
      have hj := hsel σ C u' hnz
      have hjl : sel σ C u' < C.length := by have := getD_pos_lt hj; omega
      have hCj : C[sel σ C u']? = some C[sel σ C u'] := by simp [hjl]
      refine ⟨C[sel σ C u'], ?_, Or.inr ⟨hb0, sel σ C u', hjl, hj, rfl⟩⟩
      simp only [branchUpdate, List.length_singleton, lt_self_iff_false, if_false,
        List.getD_cons_zero, hCi, hb, if_false, hCj]
  obtain ⟨q, hres, hq⟩ := hshape
  rw [hres]
  have hc0C : c0 ∈ C := List.getElem_mem hi
  have hne : ∀ m (hm : m < C.length), m ≠ i → C[m] ≠ c0 := by
    intro m hm hmi h
    exact hmi ((hCnd.getElem_inj_iff).mp h)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have : v ≠ c0 := fun h => hv (h ▸ hc0C)
    simp [Function.update, this]
  · -- Good
    have hσ' : ∀ x, x ≠ c0 → Function.update σ c0 (some q) x = σ x := by
      intro x hx; simp [Function.update, hx]
    have h0 : ∃ d, ReachN (Function.update σ c0 (some q)) P C c0 d := by
      rcases hq with ⟨_, hb, rfl⟩ | ⟨hb0, j, hj, hjpos, rfl⟩
      · exact ⟨1, .step hc0C (Function.update_self _ _ _) (.base (List.getElem_mem hb))⟩
      · have hji : j ≠ i := by intro h; subst h; omega
        have hujpos : 0 < u.getD j 0 := by rw [hagree j hji]; exact hjpos
        rw [← hlw, levelWord_getD P C σ hj] at hujpos
        obtain ⟨hb, hpar⟩ := lwEntry_pos_parent P σ C[j] hujpos
        have hCj : C[j] ≠ c0 := hne j hj hji
        exact ⟨2, .step hc0C (by simp) (.step (List.getElem_mem hj)
          (by rw [hσ' _ hCj]; exact hpar) (.base (List.getElem_mem _)))⟩
    intro c hc
    obtain ⟨d, hd⟩ := hG c hc
    exact reach_transfer c0 h0 hσ' c d hd
  · apply list_ext_getD (by rw [levelWord_length, hlen])
    intro m
    by_cases hm : m < C.length
    · rw [levelWord_getD P C _ hm]
      by_cases hmi : m = i
      · subst hmi
        have : C[m] = c0 := rfl
        rw [this]
        rcases hq with ⟨hb, hb1, rfl⟩ | ⟨hb0, j, hj, _, rfl⟩
        · exact lwEntry_some_of_mem hPnd hb1 hb (by simp)
        · rw [hb0]
          exact lwEntry_some_not_mem (fun h => hdis _ h (List.getElem_mem hj)) (by simp)
      · have hCm : C[m] ≠ c0 := hne m hm hmi
        have : lwEntry P (Function.update σ c0 (some q)) C[m] = lwEntry P σ C[m] := by
          unfold lwEntry; simp [Function.update, hCm]
        rw [this, ← levelWord_getD P C σ hm, hlw, hagree m hmi]
    · have h1 : (levelWord P C (Function.update σ c0 (some q))).getD m 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, levelWord_length, show C.length ≤ m by omega]
      have h2 : u'.getD m 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hlen, show C.length ≤ m by omega]
      rw [h1, h2]


/-! ## Lift -/

/-- INTERNAL: helper for the GenS completeness proof.
 One parent step of `π`. -/
def PStep (π : ParentMap n) (a b : Fin n) : Prop := π a = some b

/-- INTERNAL: `liftAux` reverses exactly the parent pointers on the ancestor path and terminates within the fuel when a rank decreases along parents. TEXLINE: main.tex:486-488 -/
theorem liftAux_spec (π : ParentMap n) (R : Fin n → Prop) [DecidablePred R] (h : Fin n → ℕ)
    (hstep : ∀ x q, R x → π x = some q → R q ∧ h q < h x) :
    ∀ fuel v, R v → (Finset.univ.filter (fun x => R x ∧ h x < h v)).card < fuel →
      ∃ π', liftAux fuel π v = some π' ∧
        (∀ y, ¬ Relation.TransGen (PStep π) v y → π' y = π y) ∧
        (∀ y, Relation.TransGen (PStep π) v y →
          ∃ x, π' y = some x ∧ π x = some y ∧ (x = v ∨ Relation.TransGen (PStep π) v x)) := by
  intro fuel
  induction fuel with
  | zero => intro v _ hc; omega
  | succ f ih =>
    intro v hv hc
    rcases hpv : π v with _ | p
    · refine ⟨π, by simp [liftAux, hpv], fun _ _ => rfl, ?_⟩
      intro y hy
      obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.mp hy
      simp [PStep, hpv] at hb
    · obtain ⟨hRp, hhp⟩ := hstep v p hv hpv
      have hcard : (Finset.univ.filter (fun x => R x ∧ h x < h p)).card <
          (Finset.univ.filter (fun x => R x ∧ h x < h v)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp [hRp, hhp], by simp⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, by omega⟩
      obtain ⟨π'', hl, hfr, hrev⟩ := ih p hRp (by omega)
      refine ⟨Function.update π'' p (some v), by simp [liftAux, hpv, hl], ?_, ?_⟩
      · intro y hy
        have hyp : y ≠ p := fun e => hy (e ▸ Relation.TransGen.single hpv)
        rw [Function.update_of_ne hyp]
        apply hfr
        intro hpy
        exact hy (Relation.TransGen.head hpv hpy)
      · intro y hy
        by_cases hyp : y = p
        · subst hyp
          exact ⟨v, Function.update_self _ _ _, hpv, Or.inl rfl⟩
        · rw [Function.update_of_ne hyp]
          obtain ⟨b, hb, hby⟩ := Relation.TransGen.head'_iff.mp hy
          have hbp : b = p := by simp only [PStep, hpv, Option.some.injEq] at hb; exact hb.symm
          subst hbp
          have hpy : Relation.TransGen (PStep π) b y := by
            rcases Relation.ReflTransGen.cases_head hby with h | ⟨c, hc1, hc2⟩
            · exact absurd h.symm hyp
            · exact Relation.TransGen.head' hc1 hc2
          obtain ⟨x, hx1, hx2, hx3⟩ := hrev y hpy
          refine ⟨x, hx1, hx2, Or.inr ?_⟩
          rcases hx3 with rfl | hx3
          · exact Relation.TransGen.single hpv
          · exact Relation.TransGen.head hpv hx3


/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_eq_parent {P : List (Fin n)} {π : ParentMap n} {c : Fin n} {b : ℕ}
    (he : lwEntry P π c = b) (hb : 0 < b) : ∃ hb' : b - 1 < P.length, π c = some P[b - 1] := by
  subst he; exact lwEntry_pos_parent P π c hb

/-- INTERNAL: one loop step with a swap (Algorithm 1 lines 14-15 with Lift, lem:diff case (d)) keeps placed vertices, keeps `Good`, and re-encodes to the new word; Lift never runs out of fuel here. TEXLINE: main.tex:350-384 -/
theorem bu_swap (sel : SiblingSelector n)
    {P C : List (Fin n)} (hPnd : P.Nodup) (hCnd : C.Nodup) (hdis : ∀ x, x ∈ P → x ∉ C)
    {σ : ParentMap n} (hG : Good σ P C) {u u' : List ℕ} (hlw : levelWord P C σ = u)
    {i0 i1 r : ℕ} (hne : i0 ≠ i1) (hi0 : i0 < C.length) (hi1 : i1 < C.length) (hr : 0 < r)
    (hu : ∀ m, u.getD m 0 = if m = i0 then r else 0)
    (hu' : ∀ m, u'.getD m 0 = if m = i1 then r else 0) (hu'len : u'.length = C.length) :
    (∀ v, v ∉ C → branchUpdate sel P C σ u' [i0, i1] v = σ v) ∧
      Good (branchUpdate sel P C σ u' [i0, i1]) P C ∧
      levelWord P C (branchUpdate sel P C σ u' [i0, i1]) = u' := by
  classical
  set c0 := C[i0] with hc0
  set c1 := C[i1] with hc1
  have hc0C : c0 ∈ C := List.getElem_mem hi0
  have hc1C : c1 ∈ C := List.getElem_mem hi1
  have hc01 : c1 ≠ c0 := fun h => hne ((hCnd.getElem_inj_iff).mp h).symm
  -- the parent of `c0`
  have hent0 : lwEntry P σ c0 = r := by
    rw [← levelWord_getD P C σ hi0, hlw, hu]; simp
  obtain ⟨hrP, hp0⟩ := lwEntry_eq_parent hent0 hr
  set p0 := P[r - 1] with hp0def
  -- every other vertex of `C` is unattached
  have hunatt : ∀ c ∈ C, c ≠ c0 → ¬ Att P σ c := by
    intro c hc hcc0
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
    have hmi : m ≠ i0 := fun e => hcc0 (by subst e; rfl)
    rw [← lwEntry_eq_zero_iff, ← levelWord_getD P C σ hm, hlw, hu]; simp [hmi]
  have hparC : ∀ c ∈ C, c ≠ c0 → ∃ q, σ c = some q ∧ q ∈ C := by
    intro c hc hcc0
    obtain ⟨d, hd⟩ := hG c hc
    cases hd with
    | base hb => exact absurd hc (hdis _ hb)
    | @step _ q _ _ hq hrq =>
      refine ⟨q, hq, hrq.mem.resolve_left fun hqP => hunatt c hc hcc0 ⟨q, hqP, hq⟩⟩
  obtain ⟨h, hh⟩ := good_rank hdis hG
  set σ1 := Function.update σ c0 none with hσ1
  have hσ1c0 : σ1 c0 = none := Function.update_self _ _ _
  have hσ1ne : ∀ x, x ≠ c0 → σ1 x = σ x := fun x hx => Function.update_of_ne hx _ _
  have hstep : ∀ x q, x ∈ C → σ1 x = some q → q ∈ C ∧ h q < h x := by
    intro x q hx hxq
    have hx0 : x ≠ c0 := by intro e; rw [e, hσ1c0] at hxq; cases hxq
    rw [hσ1ne x hx0] at hxq
    obtain ⟨q', hq', hq'C⟩ := hparC x hx hx0
    rw [hxq] at hq'; cases hq'
    exact ⟨hq'C, hh x hx q hxq hq'C⟩
  have hfuel : (Finset.univ.filter (fun x => x ∈ C ∧ h x < h c1)).card < n := by
    have : (Finset.univ.filter (fun x => x ∈ C ∧ h x < h c1)) ⊂ (Finset.univ : Finset (Fin n)) := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨c1, Finset.mem_univ _, by simp⟩
    simpa using Finset.card_lt_card this
  obtain ⟨π', hl, hfr, hrev⟩ :=
    liftAux_spec σ1 (· ∈ C) h hstep n c1 hc1C hfuel
  have hlift : lift σ1 c1 = π' := by simp [lift, hl]
  -- the result
  have hres : branchUpdate sel P C σ u' [i0, i1] = Function.update π' c1 (some p0) := by
    have hC0 : C[i0]? = some c0 := by simp [hc0, hi0]
    have hC1 : C[i1]? = some c1 := by simp [hc1, hi1]
    simp only [branchUpdate, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ, hC0, hC1]
    simp only [show 1 < 0 + 1 + 1 from by omega, if_true]
    rw [← hσ1, hlift, hp0]
  rw [hres]
  -- ancestors of `c1` lie in `C` and have smaller rank
  have hanc : ∀ y, Relation.TransGen (PStep σ1) c1 y → y ∈ C ∧ h y < h c1 := by
    intro y hy
    induction hy with
    | single hb => exact hstep _ _ hc1C hb
    | tail _ hb ih =>
      obtain ⟨h1, h2⟩ := hstep _ _ ih.1 hb
      exact ⟨h1, by omega⟩
  have hreach0 : ∀ x, x ∈ C → x ≠ c0 → Relation.TransGen (PStep σ1) x c0 := by
    intro x
    induction hx : h x using Nat.strong_induction_on generalizing x with
    | _ N ihN =>
      intro hxC hx0
      obtain ⟨q, hq, hqC⟩ := hparC x hxC hx0
      have hq1 : σ1 x = some q := by rw [hσ1ne x hx0]; exact hq
      by_cases hq0 : q = c0
      · subst hq0; exact Relation.TransGen.single hq1
      · have := hh x hxC q hq hqC
        exact Relation.TransGen.head hq1 (ihN (h q) (by omega) q rfl hqC hq0)
  have hc0anc : Relation.TransGen (PStep σ1) c1 c0 := hreach0 c1 hc1C hc01
  have hres_ne : ∀ x, x ≠ c1 → Function.update π' c1 (some p0) x = π' x :=
    fun x hx => Function.update_of_ne hx _ _
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv1 : v ≠ c1 := fun e => hv (e ▸ hc1C)
    have hv0 : v ≠ c0 := fun e => hv (e ▸ hc0C)
    rw [hres_ne v hv1, hfr v (fun hy => hv (hanc v hy).1), hσ1ne v hv0]
  · -- Good: first the walk, then everything
    have hwalk : ∀ y, (y = c1 ∨ Relation.TransGen (PStep σ1) c1 y) →
        ∃ d, ReachN (Function.update π' c1 (some p0)) P C y d := by
      intro y
      induction hy : h c1 - h y using Nat.strong_induction_on generalizing y with
      | _ N ihN =>
        intro hyW
        rcases hyW with rfl | hyA
        · exact ⟨1, .step hc1C (Function.update_self _ _ _) (.base (List.getElem_mem hrP))⟩
        · obtain ⟨hyC, hylt⟩ := hanc y hyA
          have hy1 : y ≠ c1 := by intro e; subst e; omega
          obtain ⟨x, hx1, hx2, hx3⟩ := hrev y hyA
          have hxC : x ∈ C ∧ h y < h x := by
            have hxC : x ∈ C := by rcases hx3 with rfl | hx3; exact hc1C; exact (hanc x hx3).1
            exact ⟨hxC, (hstep x y hxC hx2).2⟩
          have hxle : h x ≤ h c1 := by
            rcases hx3 with rfl | hx3
            · exact le_refl _
            · exact le_of_lt (hanc x hx3).2
          obtain ⟨d, hd⟩ := ihN (h c1 - h x) (by omega) x rfl hx3
          exact ⟨d + 1, .step hyC (by rw [hres_ne y hy1]; exact hx1) hd⟩
    intro c hc
    induction hcr : h c using Nat.strong_induction_on generalizing c with
    | _ N ihN =>
      by_cases hW : c = c1 ∨ Relation.TransGen (PStep σ1) c1 c
      · exact hwalk c hW
      · have hcc1 : c ≠ c1 := fun e => hW (Or.inl e)
        have hcanc : ¬ Relation.TransGen (PStep σ1) c1 c := fun e => hW (Or.inr e)
        have hcc0 : c ≠ c0 := fun e => hcanc (e ▸ hc0anc)
        obtain ⟨q, hq, hqC⟩ := hparC c hc hcc0
        have hval : Function.update π' c1 (some p0) c = some q := by
          rw [hres_ne c hcc1, hfr c hcanc, hσ1ne c hcc0, hq]
        obtain ⟨d, hd⟩ := ihN (h q) (by rw [← hcr]; exact hh c hc q hq hqC) q hqC rfl
        exact ⟨d + 1, .step hc hval hd⟩
  · apply list_ext_getD (by rw [levelWord_length, hu'len])
    intro m
    by_cases hm : m < C.length
    · rw [levelWord_getD P C _ hm, hu']
      by_cases hmi : m = i1
      · subst hmi
        rw [if_pos rfl]
        exact lwEntry_some_of_mem hPnd hrP hr (Function.update_self _ _ _)
      · rw [if_neg hmi]
        have hCm : C[m] ≠ c1 := fun e => hmi ((hCnd.getElem_inj_iff).mp e)
        rw [lwEntry_eq_zero_iff]
        rintro ⟨p, hpP, hpv⟩
        rw [hres_ne _ hCm] at hpv
        by_cases hA : Relation.TransGen (PStep σ1) c1 C[m]
        · obtain ⟨x, hx1, _, hx3⟩ := hrev _ hA
          rw [hx1] at hpv; cases hpv
          have hxC : p ∈ C := by rcases hx3 with rfl | hx3; exact hc1C; exact (hanc p hx3).1
          exact hdis p hpP hxC
        · rw [hfr _ hA] at hpv
          have hm0 : C[m] ≠ c0 := fun e => hA (e ▸ hc0anc)
          rw [hσ1ne _ hm0] at hpv
          exact hunatt _ (List.getElem_mem hm) hm0 ⟨p, hpP, hpv⟩
    · have h1 : (levelWord P C (Function.update π' c1 (some p0))).getD m 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, levelWord_length, show C.length ≤ m by omega]
      have h2 : u'.getD m 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hu'len, show C.length ≤ m by omega]
      rw [h1, h2]


/-! ## GenK (Algorithm 2): the contract GenS needs -/

/-! ## GenK: basic facts -/

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem foldl_range_inv {σ : Type} (f : σ → ℕ → σ) (I : ℕ → σ → Prop) (k : ℕ) (s0 : σ)
    (h0 : I 0 s0) (hstep : ∀ r, r < k → ∀ s, I r s → I (r + 1) (f s r)) :
    I k ((List.range k).foldl f s0) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hstep k (by omega) _ (ih (fun r hr s hs => hstep r (by omega) s hs))

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem getD_set_ne (l : List ℕ) {i m : ℕ} (a : ℕ) (h : m ≠ i) :
    (l.set i a).getD m 0 = l.getD m 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem getD_set_eq (l : List ℕ) {i : ℕ} (a : ℕ) (h : i < l.length) :
    (l.set i a).getD i 0 = a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem getDz_set_ne (l : List ℤ) {i m : ℕ} (a : ℤ) (h : m ≠ i) :
    (l.set i a).getD m 1 = l.getD m 1 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem getDz_set_eq (l : List ℤ) {i : ℕ} (a : ℤ) (h : i < l.length) :
    (l.set i a).getD i 1 = a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem sum_set_add (l : List ℕ) {i : ℕ} (a : ℕ) (h : i < l.length) :
    (l.set i a).sum + l.getD i 0 = l.sum + a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
      have := ih (i := i) (by simpa using h)
      omega

/-- INTERNAL: helper for the GenS completeness proof.
 Well-formedness of a GenK state over words of length `j` in base `k`. -/
def KWF (k j : ℕ) (st : GenKState) : Prop :=
  st.alpha.length = j ∧ (∀ m, st.alpha.getD m 0 < k) ∧ st.d.length = j ∧
  (∀ m, st.d.getD m 1 = 1 ∨ st.d.getD m 1 = -1) ∧ st.s = ((st.alpha.sum : ℕ) : ℤ)

/-- INTERNAL: helper for the GenS completeness proof.
 The digit after one advance. -/
def nextDigit (k : ℕ) (a : ℕ) (dd : ℤ) : ℕ := (((a : ℤ) + dd + (k : ℤ)) % (k : ℤ)).toNat

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem nextDigit_lt {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (dd : ℤ) : nextDigit k a dd < k := by
  unfold nextDigit
  have h1 : 0 ≤ ((a : ℤ) + dd + (k : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (by omega)
  have h2 : ((a : ℤ) + dd + (k : ℤ)) % (k : ℤ) < k := Int.emod_lt_of_pos _ (by omega)
  omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKAdvance_alpha (k i : ℕ) (st : GenKState) :
    (genKAdvance k i st).alpha = st.alpha.set i (nextDigit k (st.alpha.getD i 0) (st.d.getD i 1)) :=
  rfl

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKAdvance_d (k i : ℕ) (st : GenKState) : (genKAdvance k i st).d = st.d := rfl
/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKAdvance_out (k i : ℕ) (st : GenKState) : (genKAdvance k i st).out = st.out := rfl
/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKAdvance_idx (k i : ℕ) (st : GenKState) :
    (genKAdvance k i st).idx = st.idx ++ [i] := rfl

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKAdvance_KWF {k j i : ℕ} (hk : 1 ≤ k) {st : GenKState} (h : KWF k j st) (hi : i < j) :
    KWF k j (genKAdvance k i st) := by
  obtain ⟨hl, hlt, hdl, hd, hs⟩ := h
  have hil : i < st.alpha.length := by omega
  refine ⟨by simp [genKAdvance_alpha, hl], fun m => ?_, hdl, hd, ?_⟩
  · rw [genKAdvance_alpha]
    by_cases hm : m = i
    · subst hm; rw [getD_set_eq _ _ hil]; exact nextDigit_lt hk _ _
    · rw [getD_set_ne _ _ hm]; exact hlt m
  · have := sum_set_add st.alpha (nextDigit k (st.alpha.getD i 0) (st.d.getD i 1)) hil
    show st.s + ((nextDigit k (st.alpha.getD i 0) (st.d.getD i 1) : ℕ) : ℤ) - ((st.alpha.getD i 0 : ℕ) : ℤ) = _
    rw [genKAdvance_alpha, hs]
    omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKEmit_alpha (st : GenKState) : (genKEmit st).alpha = st.alpha := rfl
/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKEmit_d (st : GenKState) : (genKEmit st).d = st.d := rfl
/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKEmit_s (st : GenKState) : (genKEmit st).s = st.s := rfl
/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKEmit_idx (st : GenKState) : (genKEmit st).idx = [] := rfl
/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKEmit_out (st : GenKState) :
    (genKEmit st).out = st.out ++
      [(st.alpha, if 1 < st.idx.length ∧ st.idx[0]? = st.idx[1]? then st.idx.dropLast else st.idx)] :=
  rfl

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKEmit_KWF {k j : ℕ} {st : GenKState} (h : KWF k j st) : KWF k j (genKEmit st) := h

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem KWF_wordOK {k j : ℕ} {st : GenKState} (h : KWF k j st) (hs : st.s ≠ 0) :
    WordOK k j st.alpha := by
  obtain ⟨hl, hlt, _, _, hsum⟩ := h
  refine ⟨hl, hlt, ?_⟩
  by_contra hcon
  push_neg at hcon
  apply hs
  rw [hsum]
  have : st.alpha.sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    have := hcon m
    simp [List.getD_eq_getElem?_getD, hm] at this
    omega
  simp [this]

/-- INTERNAL: helper for the GenS completeness proof.
 The reset of `d_{i+1}` after a child sweep. -/
def resetD (k i : ℕ) (st : GenKState) : GenKState :=
  let dNext : ℤ := if st.alpha.getD (i + 1) 0 = k - 1 then 1 else -(st.d.getD (i + 1) 1)
  { st with d := st.d.set (i + 1) dNext }

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem resetD_KWF {k j i : ℕ} {st : GenKState} (h : KWF k j st) : KWF k j (resetD k i st) := by
  obtain ⟨hl, hlt, hdl, hd, hs⟩ := h
  refine ⟨hl, hlt, by simp [resetD]; exact hdl, fun m => ?_, hs⟩
  simp only [resetD]
  by_cases hm : m = i + 1
  · subst hm
    by_cases hlen : i + 1 < st.d.length
    · rw [getDz_set_eq _ _ hlen]
      split_ifs
      · left; rfl
      · rcases hd (i + 1) with h | h <;> rw [h] <;> simp
    · rw [List.set_eq_of_length_le (by omega)]; exact hd _
  · rw [getDz_set_ne _ _ hm]; exact hd m

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKVisit_zero (k i : ℕ) (st : GenKState) :
    genKVisit k i 0 st = (List.range k).foldl
      (fun st r =>
        let st := if st.s ≠ 0 then genKEmit st else st
        if r < k - 1 then genKAdvance k i st else st) st := by
  rw [genKVisit]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKVisit_succ (k i rem : ℕ) (st : GenKState) :
    genKVisit k i (rem + 1) st = (List.range k).foldl
      (fun st r =>
        let st := resetD k i (genKVisit k (i + 1) rem st)
        if r < k - 1 then genKAdvance k i st else st) st := by
  rw [genKVisit]; rfl


/-! ## Pass 1: structure -/

/-- INTERNAL: helper for the GenS completeness proof.
 What a GenK visit at level `i` preserves. -/
def VisitOK (k j i : ℕ) (st st' : GenKState) : Prop :=
  KWF k j st' ∧ (∀ m, m < i → st'.alpha.getD m 0 = st.alpha.getD m 0) ∧
  (∀ m, m ≤ i → st'.d.getD m 1 = st.d.getD m 1) ∧
  (∃ X, st'.out = st.out ++ X ∧ ∀ x ∈ X, WordOK k j x.1)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem VisitOK.refl {k j i : ℕ} {st : GenKState} (h : KWF k j st) : VisitOK k j i st st :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl, [], by simp, by simp⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem VisitOK.trans {k j i : ℕ} {st st' st'' : GenKState} (h1 : VisitOK k j i st st')
    (h2 : VisitOK k j i st' st'') : VisitOK k j i st st'' := by
  obtain ⟨_, a1, d1, X1, o1, w1⟩ := h1
  obtain ⟨k2, a2, d2, X2, o2, w2⟩ := h2
  refine ⟨k2, fun m hm => (a2 m hm).trans (a1 m hm), fun m hm => (d2 m hm).trans (d1 m hm),
    X1 ++ X2, by rw [o2, o1, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact w1 x hx
  · exact w2 x hx

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem VisitOK.weaken {k j i : ℕ} {st st' : GenKState} (h : VisitOK k j (i + 1) st st') :
    VisitOK k j i st st' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, fun m hm => h2 m (by omega), fun m hm => h3 m (by omega), h4⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem VisitOK.emitIf {k j i : ℕ} {st : GenKState} (h : KWF k j st) :
    VisitOK k j i st (if st.s ≠ 0 then genKEmit st else st) := by
  split_ifs with hs
  · refine ⟨genKEmit_KWF h, fun _ _ => rfl, fun _ _ => rfl, _, genKEmit_out st, ?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact KWF_wordOK h hs
  · exact VisitOK.refl h

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem VisitOK.advance {k j i : ℕ} (hk : 1 ≤ k) {st : GenKState} (h : KWF k j st) (hi : i < j) :
    VisitOK k j i st (genKAdvance k i st) := by
  refine ⟨genKAdvance_KWF hk h hi, fun m hm => ?_, fun _ _ => rfl, [], by simp [genKAdvance_out], by simp⟩
  rw [genKAdvance_alpha, getD_set_ne _ _ (by omega)]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem VisitOK.reset {k j i : ℕ} {st : GenKState} (h : KWF k j st) :
    VisitOK k j i st (resetD k i st) := by
  refine ⟨resetD_KWF h, fun _ _ => rfl, fun m hm => ?_, [], by simp [resetD], by simp⟩
  simp only [resetD]
  rw [getDz_set_ne _ _ (by omega)]

/-- INTERNAL: pass 1 of the GenK proof: well-formedness, untouched prefix, valid emitted words. -/
theorem genKVisit_struct {k j : ℕ} (hk : 1 ≤ k) :
    ∀ rem i (st : GenKState), i + rem + 1 = j → KWF k j st →
      VisitOK k j i st (genKVisit k i rem st) := by
  intro rem
  induction rem with
  | zero =>
    intro i st hij hst
    rw [genKVisit_zero]
    apply foldl_range_inv _ (fun _ s => VisitOK k j i st s) k st (VisitOK.refl hst)
    intro r _ s hs
    have h1 := hs.trans (VisitOK.emitIf hs.1)
    simp only
    generalize (if s.s ≠ 0 then genKEmit s else s) = X at h1 ⊢
    split_ifs with hr
    · exact h1.trans (VisitOK.advance hk h1.1 (by omega))
    · exact h1
  | succ rem ih =>
    intro i st hij hst
    rw [genKVisit_succ]
    apply foldl_range_inv _ (fun _ s => VisitOK k j i st s) k st (VisitOK.refl hst)
    intro r _ s hs
    have h1 := hs.trans (ih (i + 1) s (by omega) hs.1).weaken
    have h2 := h1.trans (VisitOK.reset h1.1)
    simp only
    split_ifs with hr
    · exact h2.trans (VisitOK.advance hk h2.1 (by omega))
    · exact h2



/-! ## Pass 2: every valid nonzero word is emitted -/

/-- INTERNAL: helper for the GenS completeness proof.
 The digit at the sweeping position after `r` advances from `a` in direction `dd`. -/
def dig (k a : ℕ) (dd : ℤ) (r : ℕ) : ℕ := (((a : ℤ) + (r : ℤ) * dd) % (k : ℤ)).toNat

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem dig_cast {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (dd : ℤ) (r : ℕ) :
    ((dig k a dd r : ℕ) : ℤ) = ((a : ℤ) + (r : ℤ) * dd) % (k : ℤ) := by
  unfold dig
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem nextDigit_dig {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (dd : ℤ) (r : ℕ) :
    nextDigit k (dig k a dd r) dd = dig k a dd (r + 1) := by
  unfold nextDigit
  rw [dig_cast hk]
  unfold dig
  congr 1
  rw [Int.add_assoc, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
  rw [show (a : ℤ) + (r : ℤ) * dd + (dd + (k : ℤ)) = ((a : ℤ) + ((r + 1 : ℕ) : ℤ) * dd) + k by
    push_cast; ring, Int.add_emod_right]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem dig_zero {k a : ℕ} (ha : a < k) (dd : ℤ) : dig k a dd 0 = a := by
  unfold dig; simp [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ a) (by omega : (a:ℤ) < k)]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem dig_surj {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {dd : ℤ} (hdd : dd = 1 ∨ dd = -1) {v : ℕ}
    (hv : v < k) : ∃ r, r < k ∧ dig k a dd r = v := by
  have hk' : (0 : ℤ) < k := by omega
  rcases hdd with rfl | rfl
  · refine ⟨(((v : ℤ) - a) % k).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos ((v : ℤ) - a) hk'; have := Int.emod_nonneg ((v : ℤ) - a) hk'.ne'; omega
    · unfold dig
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne'), mul_one, Int.add_emod,
        Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
      simp [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ v) (by omega : (v:ℤ) < k)]
  · refine ⟨(((a : ℤ) - v) % k).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos ((a : ℤ) - v) hk'; have := Int.emod_nonneg ((a : ℤ) - v) hk'.ne'; omega
    · unfold dig
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne'), mul_neg_one, ← Int.sub_eq_add_neg,
        Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]
      simp [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ v) (by omega : (v:ℤ) < k)]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem sum_ne_zero_of_wordOK {k j : ℕ} {w : List ℕ} (h : WordOK k j w) : ((w.sum : ℕ) : ℤ) ≠ 0 := by
  obtain ⟨_, _, m, hm⟩ := h
  have hml := getD_pos_lt hm
  have hle : w.getD m 0 ≤ w.sum := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml]
    exact List.le_sum_of_mem (List.getElem_mem hml)
  omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem mem_fst_append {out X : List (List ℕ × List ℕ)} {w : List ℕ}
    (h : w ∈ out.map Prod.fst) : w ∈ (out ++ X).map Prod.fst := by
  rw [List.map_append]; exact List.mem_append_left _ h

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem word_eq_set {j i : ℕ} {w base : List ℕ} (hw : w.length = j) (hb : base.length = j)
    (hi : i + 1 = j) (hpre : ∀ m, m < i → w.getD m 0 = base.getD m 0) :
    w = base.set i (w.getD i 0) := by
  apply list_ext_getD (by simp [hw, hb])
  intro m
  by_cases hm : m < i
  · rw [getD_set_ne _ _ (by omega), hpre m hm]
  · by_cases hmi : m = i
    · subst hmi; rw [getD_set_eq _ _ (by omega)]
    · have h1 : w.getD m 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hw, show j ≤ m by omega]
      have h2 : (base.set i (w.getD i 0)).getD m 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hb, show j ≤ m by omega]
      rw [h1, h2]

/-- INTERNAL: pass 2 of the GenK proof: a visit at level `i` emits every valid nonzero word with the current prefix. TEXLINE: main.tex:532-534 -/
theorem genKVisit_cover {k j : ℕ} (hk : 1 ≤ k) :
    ∀ rem i (st : GenKState), i + rem + 1 = j → KWF k j st →
      ∀ w, WordOK k j w → (∀ m, m < i → w.getD m 0 = st.alpha.getD m 0) →
        w ∈ (genKVisit k i rem st).out.map Prod.fst := by
  intro rem
  induction rem with
  | zero =>
    intro i st hij hst w hw hpre
    set a := st.alpha.getD i 0
    set dd := st.d.getD i 1
    have hil : i < st.alpha.length := by rw [hst.1]; omega
    rw [genKVisit_zero]
    have key := foldl_range_inv
      (fun st r =>
        let st := if st.s ≠ 0 then genKEmit st else st
        if r < k - 1 then genKAdvance k i st else st)
      (fun r s => KWF k j s ∧ (r < k → s.alpha = st.alpha.set i (dig k a dd r)) ∧ s.d = st.d ∧
        ∀ r', r' < r → ∀ w, WordOK k j w → w = st.alpha.set i (dig k a dd r') →
          w ∈ s.out.map Prod.fst) k st
      ⟨hst, fun _ => by
        rw [dig_zero (hst.2.1 i)]
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some,
          List.set_getElem_self], rfl, fun _ h => absurd h (by omega)⟩
      (by
        intro r hr s ⟨hs, halpha, hd, hmem⟩
        have halr := halpha hr
        -- after the emission check
        have hemit : ∀ w, WordOK k j w → w = st.alpha.set i (dig k a dd r) →
            w ∈ (if s.s ≠ 0 then genKEmit s else s).out.map Prod.fst := by
          intro w hw hwe
          have hsne : s.s ≠ 0 := by rw [hs.2.2.2.2, halr, ← hwe]; exact sum_ne_zero_of_wordOK hw
          rw [if_pos hsne, genKEmit_out, List.map_append]
          apply List.mem_append_right
          simp [halr, hwe]
        have hgrow : ∀ w, w ∈ s.out.map Prod.fst →
            w ∈ (if s.s ≠ 0 then genKEmit s else s).out.map Prod.fst := by
          intro w hw
          split_ifs
          · rw [genKEmit_out]; exact mem_fst_append hw
          · exact hw
        have hs1 : KWF k j (if s.s ≠ 0 then genKEmit s else s) := by
          split_ifs; exact genKEmit_KWF hs; exact hs
        have ha1 : (if s.s ≠ 0 then genKEmit s else s).alpha = s.alpha := by split_ifs <;> rfl
        have hd1 : (if s.s ≠ 0 then genKEmit s else s).d = s.d := by split_ifs <;> rfl
        simp only
        generalize (if s.s ≠ 0 then genKEmit s else s) = X at hemit hgrow hs1 ha1 hd1
        have hmemX : ∀ r', r' < r + 1 → ∀ w, WordOK k j w → w = st.alpha.set i (dig k a dd r') →
            w ∈ X.out.map Prod.fst := by
          intro r' hr' w hw hwe
          by_cases hrr : r' = r
          · subst hrr; exact hemit w hw hwe
          · exact hgrow w (hmem r' (by omega) w hw hwe)
        split_ifs with hrk
        · refine ⟨genKAdvance_KWF hk hs1 (by omega), fun _ => ?_, by rw [genKAdvance_d, hd1, hd],
            fun r' hr' w hw hwe => by rw [genKAdvance_out]; exact hmemX r' hr' w hw hwe⟩
          rw [genKAdvance_alpha, ha1, halr, getD_set_eq _ _ (by simpa using hil), hd1, hd,
            List.set_set, nextDigit_dig hk]
        · exact ⟨hs1, fun h => absurd h (by omega), by rw [hd1, hd], hmemX⟩)
    obtain ⟨_, _, _, hmemk⟩ := key
    have hwl : w.getD i 0 < k := hw.2.1 i
    obtain ⟨r, hr, hrv⟩ := dig_surj hk a (hst.2.2.2.1 i) hwl
    apply hmemk r hr w hw
    rw [hrv]
    exact word_eq_set hw.1 hst.1 (by omega) hpre
  | succ rem ih =>
    intro i st hij hst w hw hpre
    set a := st.alpha.getD i 0
    set dd := st.d.getD i 1
    have hil : i < st.alpha.length := by rw [hst.1]; omega
    rw [genKVisit_succ]
    have key := foldl_range_inv
      (fun st r =>
        let st := resetD k i (genKVisit k (i + 1) rem st)
        if r < k - 1 then genKAdvance k i st else st)
      (fun r s => KWF k j s ∧ (∃ X, s.out = st.out ++ X) ∧
        (∀ m, m < i → s.alpha.getD m 0 = st.alpha.getD m 0) ∧
        (r < k → s.alpha.getD i 0 = dig k a dd r) ∧ s.d.getD i 1 = dd ∧
        ∀ w, WordOK k j w → (∀ m, m < i → w.getD m 0 = st.alpha.getD m 0) →
          (∃ r', r' < r ∧ w.getD i 0 = dig k a dd r') → w ∈ s.out.map Prod.fst) k st
      ⟨hst, ⟨[], by simp⟩, fun _ _ => rfl, fun _ => by rw [dig_zero (hst.2.1 i)],
        rfl, fun _ _ _ ⟨r', hr', _⟩ => absurd hr' (by omega)⟩
      (by
        intro r hr s ⟨hs, ⟨X0, hX0⟩, hpre_s, hai, hdi, hmem⟩
        have hai := hai hr
        obtain ⟨hs2, hpre2, hd2, X2, hX2, _⟩ := genKVisit_struct hk rem (i + 1) s (by omega) hs
        have hcov := ih (i + 1) s (by omega) hs
        set s2 := genKVisit k (i + 1) rem s
        set s3 := resetD k i s2
        have hs3 : KWF k j s3 := resetD_KWF hs2
        have hout3 : s3.out = s2.out := rfl
        have halpha3 : s3.alpha = s2.alpha := rfl
        have hd3 : s3.d.getD i 1 = s2.d.getD i 1 := by
          simp only [s3, resetD]; rw [getDz_set_ne _ _ (by omega)]
        have hmem3 : ∀ w, WordOK k j w → (∀ m, m < i → w.getD m 0 = st.alpha.getD m 0) →
            (∃ r', r' < r + 1 ∧ w.getD i 0 = dig k a dd r') → w ∈ s3.out.map Prod.fst := by
          intro w hw hwp ⟨r', hr', hwr⟩
          rw [hout3]
          by_cases hrr : r' = r
          · subst hrr
            apply hcov w hw
            intro m hm
            by_cases hmi : m < i
            · rw [hwp m hmi, hpre_s m hmi]
            · have : m = i := by omega
              subst this; rw [hwr, hai]
          · rw [hX2]; exact mem_fst_append (hmem w hw hwp ⟨r', by omega, hwr⟩)
        have hpre3 : ∀ m, m < i → s3.alpha.getD m 0 = st.alpha.getD m 0 := by
          intro m hm; rw [halpha3, hpre2 m (by omega), hpre_s m hm]
        have hai3 : s3.alpha.getD i 0 = dig k a dd r := by rw [halpha3, hpre2 i (by omega), hai]
        have hdi3 : s3.d.getD i 1 = dd := by rw [hd3, hd2 i (by omega), hdi]
        have hX3 : ∃ X, s3.out = st.out ++ X := ⟨X0 ++ X2, by rw [hout3, hX2, hX0, List.append_assoc]⟩
        simp only
        split_ifs with hrk
        · refine ⟨genKAdvance_KWF hk hs3 (by omega), by simpa [genKAdvance_out] using hX3,
            fun m hm => ?_, fun _ => ?_, by rw [genKAdvance_d]; exact hdi3,
            fun w hw hwp hex => by rw [genKAdvance_out]; exact hmem3 w hw hwp hex⟩
          · rw [genKAdvance_alpha, getD_set_ne _ _ (by omega)]; exact hpre3 m hm
          · rw [genKAdvance_alpha, getD_set_eq _ _ (by rw [hs3.1]; omega), hai3, hdi3,
              nextDigit_dig hk]
        · exact ⟨hs3, hX3, hpre3, fun h => absurd h (by omega), hdi3, hmem3⟩)
    obtain ⟨_, _, _, _, _, hmemk⟩ := key
    obtain ⟨r, hr, hrv⟩ := dig_surj hk a (hst.2.2.2.1 i) (hw.2.1 i)
    exact hmemk w hw hpre ⟨r, hr, hrv.symm⟩


/-! ## Pass 3a: for `k ≥ 3`, the zero word is never at the end of a leaf sweep -/

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem dig_eq_of {k a : ℕ} {dd : ℤ} {r : ℕ} (hk : 1 ≤ k) {v : ℕ} (hvk : v < k) (c : ℤ)
    (h : (a : ℤ) + (r : ℤ) * dd = (v : ℤ) + (k : ℤ) * c) : dig k a dd r = v := by
  have := dig_cast hk a dd r
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at this
  exact_mod_cast this

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem dig_lt {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (dd : ℤ) (r : ℕ) : dig k a dd r < k := by
  have h := dig_cast hk a dd r
  have := Int.emod_lt_of_pos ((a : ℤ) + (r : ℤ) * dd) (by omega : (0 : ℤ) < k)
  omega

/-- INTERNAL: helper for the GenS completeness proof.
 `dig` composed: the representative congruence. -/
theorem dig_repr {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (dd : ℤ) (r : ℕ) :
    ∃ c : ℤ, (a : ℤ) + (r : ℤ) * dd = (dig k a dd r : ℤ) + (k : ℤ) * c := by
  refine ⟨((a : ℤ) + (r : ℤ) * dd) / k, ?_⟩
  rw [dig_cast hk]
  have := Int.mul_ediv_add_emod ((a : ℤ) + (r : ℤ) * dd) k
  linarith

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKVisit_leaf {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (st : GenKState) (hi : i < st.alpha.length)
    (hlt : st.alpha.getD i 0 < k) :
    (genKVisit k i 0 st).alpha =
        st.alpha.set i (dig k (st.alpha.getD i 0) (st.d.getD i 1) (k - 1)) ∧
      (genKVisit k i 0 st).d = st.d := by
  set a := st.alpha.getD i 0
  set dd := st.d.getD i 1
  rw [genKVisit_zero]
  have key := foldl_range_inv
    (fun st r =>
      let st := if st.s ≠ 0 then genKEmit st else st
      if r < k - 1 then genKAdvance k i st else st)
    (fun r s => s.d = st.d ∧ s.alpha = st.alpha.set i (dig k a dd (if r < k then r else k - 1))) k st
    ⟨rfl, by
      rw [if_pos (by omega), dig_zero hlt]
      simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.set_getElem_self]⟩
    (by
      intro r hr s ⟨hd, ha⟩
      have hd1 : (if s.s ≠ 0 then genKEmit s else s).d = s.d := by split_ifs <;> rfl
      have ha1 : (if s.s ≠ 0 then genKEmit s else s).alpha = s.alpha := by split_ifs <;> rfl
      simp only
      generalize (if s.s ≠ 0 then genKEmit s else s) = X at hd1 ha1
      rw [if_pos hr] at ha
      by_cases hrk : r < k - 1
      · rw [if_pos hrk]
        refine ⟨by rw [genKAdvance_d, hd1, hd], ?_⟩
        rw [genKAdvance_alpha, ha1, ha, getD_set_eq _ _ (by simpa using hi), hd1, hd,
          List.set_set, nextDigit_dig hk, if_pos (show r + 1 < k by omega)]
      · rw [if_neg hrk]
        refine ⟨by rw [hd1, hd], ?_⟩
        rw [ha1, ha, if_neg (show ¬ r + 1 < k by omega)]
        congr 2; omega)
  rw [if_neg (lt_irrefl k)] at key
  exact ⟨key.2, key.1⟩


/-- INTERNAL: helper for the GenS completeness proof. -/
def lastA (J : ℕ) (st : GenKState) : ℕ := st.alpha.getD J 0
/-- INTERNAL: helper for the GenS completeness proof. -/
def lastD (J : ℕ) (st : GenKState) : ℤ := st.d.getD J 1

/-- INTERNAL: helper for the GenS completeness proof.
 At the entry of a leaf sweep: the sweep does not end at digit `0`, and it starts at `0`
only in the first sweep, whose word is the nonzero start word. -/
def ZEntry (k J : ℕ) (st : GenKState) : Prop :=
  dig k (lastA J st) (lastD J st) (k - 1) ≠ 0 ∧
    (lastA J st = 0 → lastD J st = 1 ∧ ∃ m, m < J ∧ 0 < st.alpha.getD m 0)

/-- INTERNAL: helper for the GenS completeness proof.
 Between leaf sweeps (after the reset): neither end of the next sweep is `0`. -/
def ZMid (k J : ℕ) (st : GenKState) : Prop :=
  lastA J st ≠ 0 ∧ dig k (lastA J st) (lastD J st) (k - 1) ≠ 0

/-- INTERNAL: helper for the GenS completeness proof.
 Right after a leaf sweep, before the reset. -/
def ZPost (k J : ℕ) (st : GenKState) : Prop :=
  lastA J st ≠ 0 ∧ (lastA J st ≠ k - 1 → dig k (lastA J st) (lastD J st) 1 ≠ 0)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem ZMid.entry {k J : ℕ} {st : GenKState} (h : ZMid k J st) : ZEntry k J st :=
  ⟨h.2, fun h0 => absurd h0 h.1⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem ZPost_leaf {k J : ℕ} (hk3 : 3 ≤ k) {st : GenKState} (hst : KWF k (J + 1) st)
    (hz : ZEntry k J st) : ZPost k J (genKVisit k J 0 st) := by
  have hk : 1 ≤ k := by omega
  have hJ : J < st.alpha.length := by rw [hst.1]; omega
  obtain ⟨ha, hd⟩ := genKVisit_leaf hk J st hJ (hst.2.1 J)
  have hA : lastA J (genKVisit k J 0 st) = dig k (lastA J st) (lastD J st) (k - 1) := by
    unfold lastA; rw [ha, getD_set_eq _ _ hJ]; rfl
  have hD : lastD J (genKVisit k J 0 st) = lastD J st := by unfold lastD; rw [hd]
  rw [ZPost, hA, hD]
  set a := lastA J st
  set dd := lastD J st
  set e := dig k a dd (k - 1)
  refine ⟨hz.1, fun he => ?_⟩
  obtain ⟨c, hc⟩ := dig_repr hk a dd (k - 1)
  have hak : a < k := hst.2.1 J
  have he1 : dig k e dd 1 = a := by
    apply dig_eq_of hk hak (dd - c)
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk1] at hc
    have hce : (e : ℤ) = (dig k a dd (k - 1) : ℕ) := rfl
    push_cast
    linarith
  rw [he1]
  intro ha0
  obtain ⟨hdd, _⟩ := hz.2 ha0
  have hdd' : dd = 1 := hdd
  apply he
  apply dig_eq_of hk (by omega) 0
  rw [ha0, hdd']
  push_cast
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1]; ring

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem ZMid_reset {k J i : ℕ} (hk3 : 3 ≤ k) {st : GenKState} (hst : KWF k (J + 1) st)
    (hiJ : i + 1 = J) (hz : ZPost k J st) : ZMid k J (resetD k i st) := by
  have hk : 1 ≤ k := by omega
  have hJd : J < st.d.length := by rw [hst.2.2.1]; omega
  have hA : lastA J (resetD k i st) = lastA J st := rfl
  have hD : lastD J (resetD k i st) =
      if lastA J st = k - 1 then 1 else -(lastD J st) := by
    unfold lastD lastA; simp only [resetD]; rw [← hiJ] at hJd ⊢; rw [getDz_set_eq _ _ hJd]
  rw [ZMid, hA, hD]
  refine ⟨hz.1, ?_⟩
  set e := lastA J st
  set dd := lastD J st
  split_ifs with he
  · rw [he]
    have : dig k (k - 1) 1 (k - 1) = k - 2 := by
      apply dig_eq_of hk (by omega) 1
      have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [this, h2]; ring
    rw [this]; omega
  · have h1 := hz.2 he
    obtain ⟨c, hc⟩ := dig_repr hk e dd 1
    have : dig k e (-dd) (k - 1) = dig k e dd 1 := by
      apply dig_eq_of hk (dig_lt hk _ _ _) (c - dd)
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hk1]
      push_cast at hc
      linarith
    rw [this]; exact h1

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem last_advance {k J i : ℕ} (hiJ : i ≠ J) (st : GenKState) :
    lastA J (genKAdvance k i st) = lastA J st ∧ lastD J (genKAdvance k i st) = lastD J st := by
  refine ⟨?_, ?_⟩
  · unfold lastA; rw [genKAdvance_alpha, getD_set_ne _ _ (Ne.symm hiJ)]
  · unfold lastD; rw [genKAdvance_d]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem last_reset {k J i : ℕ} (hiJ : i + 1 ≠ J) (st : GenKState) :
    lastA J (resetD k i st) = lastA J st ∧ lastD J (resetD k i st) = lastD J st := by
  refine ⟨rfl, ?_⟩
  unfold lastD
  simp only [resetD]
  rw [getDz_set_ne _ _ (Ne.symm hiJ)]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem ZMid_congr {k J : ℕ} {st st' : GenKState} (hA : lastA J st' = lastA J st)
    (hD : lastD J st' = lastD J st) (h : ZMid k J st) : ZMid k J st' := by
  unfold ZMid; rw [hA, hD]; exact h

/-- INTERNAL: for `k ≥ 3` no leaf sweep of GenK starts or ends at the zero word, so a skipped `0^j` sits strictly inside a sweep. TEXLINE: main.tex:579-582 -/
theorem genKVisit_Z {k J : ℕ} (hk3 : 3 ≤ k) :
    ∀ rem i (st : GenKState), i + rem = J → KWF k (J + 1) st → ZEntry k J st →
      (rem = 0 → ZPost k J (genKVisit k i rem st)) ∧ (0 < rem → ZMid k J (genKVisit k i rem st)) := by
  have hk : 1 ≤ k := by omega
  intro rem
  induction rem with
  | zero =>
    intro i st hiJ hst hz
    have : i = J := by omega
    subst this
    exact ⟨fun _ => ZPost_leaf hk3 hst hz, fun h => absurd h (lt_irrefl 0)⟩
  | succ rem ih =>
    intro i st hiJ hst hz
    refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => ?_⟩
    rw [genKVisit_succ]
    have key := foldl_range_inv
      (fun st r =>
        let st := resetD k i (genKVisit k (i + 1) rem st)
        if r < k - 1 then genKAdvance k i st else st)
      (fun r s => KWF k (J + 1) s ∧ (r = 0 → ZEntry k J s) ∧ (0 < r → ZMid k J s)) k st
      ⟨hst, fun _ => hz, fun h => absurd h (lt_irrefl 0)⟩
      (by
        intro r _ s ⟨hs, hz0, hzm⟩
        have hze : ZEntry k J s := by
          rcases Nat.eq_zero_or_pos r with h | h
          · exact hz0 h
          · exact (hzm h).entry
        obtain ⟨ihA, ihB⟩ := ih (i + 1) s (by omega) hs hze
        have hs2 := (genKVisit_struct hk rem (i + 1) s (by omega) hs).1
        have hs3 : KWF k (J + 1) (resetD k i (genKVisit k (i + 1) rem s)) := resetD_KWF hs2
        have hz3 : ZMid k J (resetD k i (genKVisit k (i + 1) rem s)) := by
          rcases Nat.eq_zero_or_pos rem with h0 | h0
          · exact ZMid_reset hk3 hs2 (by omega) (ihA h0)
          · obtain ⟨hA, hD⟩ := last_reset (k := k) (J := J) (i := i) (by omega)
              (genKVisit k (i + 1) rem s)
            exact ZMid_congr hA hD (ihB h0)
        simp only
        generalize resetD k i (genKVisit k (i + 1) rem s) = X at hs3 hz3
        split_ifs with hrk
        · obtain ⟨hA, hD⟩ := last_advance (k := k) (J := J) (i := i) (by omega) X
          exact ⟨genKAdvance_KWF hk hs3 (by omega), fun h => by simp at h,
            fun _ => ZMid_congr hA hD hz3⟩
        · exact ⟨hs3, fun h => by simp at h, fun _ => hz3⟩)
    exact key.2.2 (by omega)



/-! ## Pass 3b: consecutive emitted words have the change shape -/

/-- INTERNAL: helper for the GenS completeness proof. -/
def ShR (j : ℕ) (a b : List ℕ × List ℕ) : Prop := Shape j a.1 b.1 b.2

/-- INTERNAL: helper for the GenS completeness proof. -/
def zeroOff (w : List ℕ) (p : ℕ) : Prop := ∀ m, m ≠ p → w.getD m 0 = 0

/-- INTERNAL: helper for the GenS completeness proof.
 Just before a leaf: nothing emitted yet, or one pending change since the last emitted
word, or two pending changes around a skipped zero word. -/
def Fresh (k j : ℕ) (α0 : List ℕ) (st : GenKState) : Prop :=
  KWF k j st ∧ st.out.IsChain (ShR j) ∧
  ((st.out = [] ∧ st.idx = [] ∧ st.alpha = α0 ∧ ∃ m, 0 < α0.getD m 0) ∨
   (st.out.head? = some (α0, []) ∧ ∃ lw lδ, st.out.getLast? = some (lw, lδ) ∧
      (∃ m, 0 < lw.getD m 0) ∧ (∀ m, lw.getD m 0 < k) ∧
      ((∃ p, p < j ∧ st.idx = [p] ∧ ∀ m, m ≠ p → st.alpha.getD m 0 = lw.getD m 0) ∨
       (∃ p q, p < j ∧ q < j ∧ st.idx = [p, q] ∧ zeroOff lw p ∧ zeroOff st.alpha q ∧
          0 < st.alpha.getD q 0 ∧ (k = 2 ∨ p = q)))))

/-- INTERNAL: helper for the GenS completeness proof.
 Just after a leaf: it was emitted, or it was the skipped zero word (allowed at `p`). -/
def PostP (k j : ℕ) (α0 : List ℕ) (allow : ℕ → Prop) (st : GenKState) : Prop :=
  KWF k j st ∧ st.out.IsChain (ShR j) ∧ st.out.head? = some (α0, []) ∧
  ∃ lw lδ, st.out.getLast? = some (lw, lδ) ∧ (∃ m, 0 < lw.getD m 0) ∧ (∀ m, lw.getD m 0 < k) ∧
    ((st.idx = [] ∧ st.alpha = lw) ∨
     (∃ p, allow p ∧ p < j ∧ st.idx = [p] ∧ (∀ m, st.alpha.getD m 0 = 0) ∧ zeroOff lw p))

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem PostP.mono {k j : ℕ} {α0 : List ℕ} {allow allow' : ℕ → Prop} {st : GenKState}
    (h : PostP k j α0 allow st) (hm : ∀ p, allow p → allow' p) : PostP k j α0 allow' st := by
  obtain ⟨h1, h2, h3, lw, lδ, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, lw, lδ, h4, h5, h6, ?_⟩
  rcases h7 with h7 | ⟨p, hp, h8⟩
  · exact Or.inl h7
  · exact Or.inr ⟨p, hm p hp, h8⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem isChain_snoc {j : ℕ} {l : List (List ℕ × List ℕ)} {b : List ℕ × List ℕ}
    (hl : l.IsChain (ShR j)) (hb : ∀ a ∈ l.getLast?, ShR j a b) : (l ++ [b]).IsChain (ShR j) :=
  List.IsChain.append hl (List.isChain_singleton b) (by simpa using hb)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem head_snoc {l : List (List ℕ × List ℕ)} {x b : List ℕ × List ℕ}
    (h : l.head? = some x) : (l ++ [b]).head? = some x := by
  cases l with
  | nil => simp at h
  | cons y l => simpa using h

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem pos_of_zeroOff {w : List ℕ} {p : ℕ} (hz : zeroOff w p) (hpos : ∃ m, 0 < w.getD m 0) :
    0 < w.getD p 0 := by
  obtain ⟨m, hm⟩ := hpos
  by_cases hmp : m = p
  · subst hmp; exact hm
  · rw [hz m hmp] at hm; omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem single_shape_of_zeroOff {w w' : List ℕ} {p r : ℕ} (hz : zeroOff w p) (hp : w.getD p 0 = r) :
    ∀ m, w.getD m 0 = if m = p then r else 0 := by
  intro m
  split_ifs with hm
  · subst hm; exact hp
  · exact hz m hm

/-- INTERNAL: helper for the GenS completeness proof.
 Emitting a nonzero leaf from a `Fresh` state. -/
theorem fresh_emit {k j : ℕ} {α0 : List ℕ} (allow : ℕ → Prop) {st : GenKState}
    (h : Fresh k j α0 st) (hnz : ∃ m, 0 < st.alpha.getD m 0) :
    PostP k j α0 allow (genKEmit st) := by
  obtain ⟨hK, hch, hcase⟩ := h
  have hpost : ∀ δ, st.out.IsChain (ShR j) → (∀ a ∈ st.out.getLast?, ShR j a (st.alpha, δ)) →
      (st.out ++ [(st.alpha, δ)]).head? = some (α0, []) →
      PostP k j α0 allow { st with out := st.out ++ [(st.alpha, δ)], idx := [] } := by
    intro δ hc hl hh
    exact ⟨hK, isChain_snoc hc hl, hh, st.alpha, δ, by simp, hnz, hK.2.1, Or.inl ⟨rfl, rfl⟩⟩
  show PostP k j α0 allow { st with out := _, idx := [] }
  rcases hcase with ⟨hout, hidx, halpha, _⟩ | ⟨hhead, lw, lδ, hlast, hlwnz, hlwk, hsub⟩
  · rw [hidx]
    simp only [List.length_nil, Nat.not_lt_zero, false_and, if_false]
    apply hpost [] hch (by simp [hout])
    simp [hout, halpha]
  · have hlast' : ∀ a ∈ st.out.getLast?, a = (lw, lδ) := by
      intro a ha; rw [hlast] at ha; simpa using ha.symm
    rcases hsub with ⟨p, hp, hidx, hag⟩ | ⟨p, q, hp, hq, hidx, hzl, hza, hqpos, hkpq⟩
    · rw [hidx]
      simp only [List.length_singleton, lt_irrefl, false_and, if_false]
      refine hpost [p] hch (fun a ha => ?_) (head_snoc hhead)
      rw [hlast' a ha]
      exact Or.inl ⟨p, hp, rfl, fun m hm => (hag m hm).symm⟩
    · rw [hidx]
      by_cases hpq : p = q
      · subst hpq
        simp only [List.length_cons, List.length_nil, List.getElem?_cons_zero,
          List.getElem?_cons_succ, show 1 < 0 + 1 + 1 from by omega, true_and, if_true,
          List.dropLast_cons₂, List.dropLast_singleton]
        refine hpost [p] hch (fun a ha => ?_) (head_snoc hhead)
        rw [hlast' a ha]
        refine Or.inl ⟨p, hp, rfl, fun m hm => ?_⟩
        show lw.getD m 0 = st.alpha.getD m 0
        rw [hzl m hm, hza m hm]
      · have hk2 : k = 2 := hkpq.resolve_right hpq
        have hne : ¬ (some p = some q) := fun e => hpq (Option.some.inj e)
        simp only [List.length_cons, List.length_nil, List.getElem?_cons_zero,
          List.getElem?_cons_succ, hne, and_false, if_false]
        refine hpost [p, q] hch (fun a ha => ?_) (head_snoc hhead)
        rw [hlast' a ha]
        have hlp : lw.getD p 0 = 1 := by
          have := pos_of_zeroOff hzl hlwnz; have := hlwk p; omega
        have haq : st.alpha.getD q 0 = 1 := by have := hK.2.1 q; omega
        exact Or.inr ⟨p, q, 1, hpq, hp, hq, rfl, Nat.one_pos,
          single_shape_of_zeroOff (w' := lw) hzl hlp, single_shape_of_zeroOff (w' := lw) hza haq⟩

/-- INTERNAL: helper for the GenS completeness proof.
 Skipping the zero leaf from a `Fresh` state. -/
theorem fresh_skip {k j : ℕ} {α0 : List ℕ} {st : GenKState}
    (h : Fresh k j α0 st) (hz : ∀ m, st.alpha.getD m 0 = 0) :
    ∃ p, st.idx = [p] ∧ ∀ allow : ℕ → Prop, allow p → PostP k j α0 allow st := by
  obtain ⟨hK, hch, hcase⟩ := h
  rcases hcase with ⟨_, _, halpha, m, hm⟩ | ⟨hhead, lw, lδ, hlast, hlwnz, hlwk, hsub⟩
  · rw [← halpha, hz m] at hm; omega
  · rcases hsub with ⟨p, hp, hidx, hag⟩ | ⟨p, q, _, _, _, _, _, hqpos, _⟩
    · refine ⟨p, hidx, fun allow hal => ⟨hK, hch, hhead, lw, lδ, hlast, hlwnz, hlwk,
        Or.inr ⟨p, hal, hp, hidx, hz, fun m hm => ?_⟩⟩⟩
      rw [← hag m hm, hz m]
    · rw [hz q] at hqpos; omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem nextDigit_zero_pos {k : ℕ} (hk : 2 ≤ k) {dd : ℤ} (hdd : dd = 1 ∨ dd = -1) :
    0 < nextDigit k 0 dd := by
  have h1 : nextDigit k 0 dd = dig k 0 dd 1 := by
    have := nextDigit_dig (k := k) (by omega) 0 dd 0
    rwa [dig_zero (by omega)] at this
  rw [h1]
  rcases hdd with rfl | rfl
  · rw [dig_eq_of (v := 1) (by omega) (by omega) 0 (by push_cast; ring)]; omega
  · rw [dig_eq_of (v := k - 1) (by omega) (by omega) (-1)
      (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [this]; push_cast; ring)]
    omega

/-- INTERNAL: helper for the GenS completeness proof.
 An advance after a leaf. -/
theorem post_advance {k j q : ℕ} (hk : 2 ≤ k) {α0 : List ℕ} {allow : ℕ → Prop}
    {st : GenKState} (h : PostP k j α0 allow st) (hq : q < j)
    (hal : ∀ p, allow p → k = 2 ∨ p = q) : Fresh k j α0 (genKAdvance k q st) := by
  obtain ⟨hK, hch, hhead, lw, lδ, hlast, hlwnz, hlwk, hcase⟩ := h
  have hK' := genKAdvance_KWF (by omega) hK hq
  refine ⟨hK', by rw [genKAdvance_out]; exact hch, Or.inr ⟨by rw [genKAdvance_out]; exact hhead,
    lw, lδ, by rw [genKAdvance_out]; exact hlast, hlwnz, hlwk, ?_⟩⟩
  rcases hcase with ⟨hidx, halpha⟩ | ⟨p, hp, hpj, hidx, hz, hzl⟩
  · refine Or.inl ⟨q, hq, by rw [genKAdvance_idx, hidx]; rfl, fun m hm => ?_⟩
    rw [genKAdvance_alpha, getD_set_ne _ _ hm, halpha]
  · have hql : q < st.alpha.length := by rw [hK.1]; exact hq
    refine Or.inr ⟨p, q, hpj, hq, by rw [genKAdvance_idx, hidx]; rfl, hzl, fun m hm => ?_, ?_,
      hal p hp⟩
    · rw [genKAdvance_alpha, getD_set_ne _ _ hm, hz m]
    · rw [genKAdvance_alpha, getD_set_eq _ _ hql, hz q]
      exact nextDigit_zero_pos hk (hK.2.2.2.1 q)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem fresh_reset {k j i : ℕ} {α0 : List ℕ} {st : GenKState} (h : Fresh k j α0 st) :
    Fresh k j α0 (resetD k i st) :=
  ⟨resetD_KWF h.1, h.2.1, h.2.2⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem post_reset {k j i : ℕ} {α0 : List ℕ} {allow : ℕ → Prop} {st : GenKState}
    (h : PostP k j α0 allow st) : PostP k j α0 allow (resetD k i st) :=
  ⟨resetD_KWF h.1, h.2⟩


/-- INTERNAL: helper for the GenS completeness proof. -/
theorem PostP.idx {k j : ℕ} {α0 : List ℕ} {allow : ℕ → Prop} {st : GenKState}
    (h : PostP k j α0 allow st) : st.idx = [] ∨ ∃ p, allow p ∧ st.idx = [p] := by
  obtain ⟨_, _, _, _, _, _, _, _, hcase⟩ := h
  rcases hcase with ⟨hidx, _⟩ | ⟨p, hp, _, hidx, _⟩
  · exact Or.inl hidx
  · exact Or.inr ⟨p, hp, hidx⟩

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem sum_zero_of_zero {w : List ℕ} (h : ∀ m, w.getD m 0 = 0) : w.sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  have := h m
  simpa [List.getD_eq_getElem?_getD, hm] using this

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem sum_ne_zero_of_pos {w : List ℕ} (h : ∃ m, 0 < w.getD m 0) : ((w.sum : ℕ) : ℤ) ≠ 0 := by
  obtain ⟨m, hm⟩ := h
  have hml := getD_pos_lt hm
  have hle : w.getD m 0 ≤ w.sum := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml]
    exact List.le_sum_of_mem (List.getElem_mem hml)
  omega

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem genKVisit_leaf_shape {k j : ℕ} (hk : 2 ≤ k) {α0 : List ℕ} (i : ℕ) (st : GenKState)
    (hij : i + 1 = j) (hF : Fresh k j α0 st) (hZ : 3 ≤ k → ZEntry k i st) :
    PostP k j α0 (fun _ => k = 2) (genKVisit k i 0 st) := by
  have hk1 : 1 ≤ k := by omega
  have hst := hF.1
  have hil : i < st.alpha.length := by rw [hst.1]; omega
  set a := st.alpha.getD i 0
  set dd := st.d.getD i 1
  rw [genKVisit_zero]
  have key := foldl_range_inv
    (fun st r =>
      let st := if st.s ≠ 0 then genKEmit st else st
      if r < k - 1 then genKAdvance k i st else st)
    (fun r s => s.d = st.d ∧
      (r < k → s.alpha = st.alpha.set i (dig k a dd r) ∧ Fresh k j α0 s ∧
        (0 < r → k = 2 ∨ s.idx = [i] ∨ s.idx = [i, i])) ∧
      (r = k → PostP k j α0 (fun _ => k = 2) s)) k st
    ⟨rfl, fun _ => ⟨by
        rw [dig_zero (hst.2.1 i)]
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some,
          List.set_getElem_self], hF, fun h => absurd h (lt_irrefl 0)⟩,
      fun h => absurd h (by omega)⟩
    (by
      intro r hr s ⟨hd, hpre, _⟩
      obtain ⟨halr, hFs, hidxs⟩ := hpre hr
      -- the emission check
      have hX : PostP k j α0 (fun p => k = 2 ∨ (p = i ∧ r < k - 1))
          (if s.s ≠ 0 then genKEmit s else s) := by
        by_cases hnz : ∃ m, 0 < s.alpha.getD m 0
        · have hs0 : s.s ≠ 0 := by rw [hFs.1.2.2.2.2]; exact sum_ne_zero_of_pos hnz
          rw [if_pos hs0]
          exact fresh_emit _ hFs hnz
        · push_neg at hnz
          have hz : ∀ m, s.alpha.getD m 0 = 0 := fun m => by have := hnz m; omega
          have hs0 : s.s = 0 := by rw [hFs.1.2.2.2.2, sum_zero_of_zero hz]; rfl
          rw [if_neg (by simpa using hs0)]
          obtain ⟨p, hidx, hpost⟩ := fresh_skip hFs hz
          apply hpost
          by_cases hk2 : k = 2
          · exact Or.inl hk2
          · right
            have hk3 : 3 ≤ k := by omega
            obtain ⟨hend, hstart⟩ := hZ hk3
            have hdr : dig k a dd r = 0 := by
              have := hz i
              rwa [halr, getD_set_eq _ _ hil] at this
            have hrk : r < k - 1 := by
              by_contra hc
              have : r = k - 1 := by omega
              subst this
              exact hend hdr
            have hr0 : 0 < r := by
              by_contra hc
              have : r = 0 := by omega
              subst this
              rw [dig_zero (hst.2.1 i)] at hdr
              obtain ⟨_, m, hmi, hm⟩ := hstart hdr
              have := hz m
              rw [halr, getD_set_ne _ _ (by omega)] at this
              unfold lastA at *
              omega
            refine ⟨?_, hrk⟩
            rcases hidxs hr0 with h2 | h2 | h2
            · exact absurd h2 hk2
            · rw [hidx] at h2; simpa using h2
            · rw [hidx] at h2; simp at h2
      have hd1 : (if s.s ≠ 0 then genKEmit s else s).d = s.d := by split_ifs <;> rfl
      have ha1 : (if s.s ≠ 0 then genKEmit s else s).alpha = s.alpha := by split_ifs <;> rfl
      simp only
      generalize (if s.s ≠ 0 then genKEmit s else s) = X at hX hd1 ha1
      by_cases hrk : r < k - 1
      · rw [if_pos hrk]
        refine ⟨by rw [genKAdvance_d, hd1, hd], fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd h (by omega)⟩
        · rw [genKAdvance_alpha, ha1, halr, getD_set_eq _ _ (by simpa using hil), hd1, hd,
            List.set_set, nextDigit_dig hk1]
        · exact post_advance hk hX (by omega) (fun p hp => hp.imp_right fun h => h.1)
        · intro _
          rw [genKAdvance_idx]
          rcases hX.idx with h | ⟨p, hp, h⟩
          · right; left; rw [h]; rfl
          · rw [h]
            rcases hp with hp | ⟨hp, _⟩
            · exact Or.inl hp
            · right; right; rw [hp]; rfl
      · rw [if_neg hrk]
        refine ⟨by rw [hd1, hd], fun h => absurd h (by omega), fun _ => ?_⟩
        exact hX.mono (fun p hp => hp.resolve_right (fun h => hrk h.2)))
  exact key.2.2 rfl

/-- INTERNAL: pass 3 of the GenK proof: consecutive emitted words have `Shape`. TEXLINE: main.tex:595-605 -/
theorem genKVisit_shape {k J : ℕ} (hk : 2 ≤ k) {α0 : List ℕ} :
    ∀ rem i (st : GenKState), i + rem = J → Fresh k (J + 1) α0 st → (3 ≤ k → ZEntry k J st) →
      PostP k (J + 1) α0 (fun _ => k = 2) (genKVisit k i rem st) := by
  have hk1 : 1 ≤ k := by omega
  intro rem
  induction rem with
  | zero =>
    intro i st hiJ hF hZ
    have : i = J := by omega
    subst this
    exact genKVisit_leaf_shape hk i st rfl hF hZ
  | succ rem ih =>
    intro i st hiJ hF hZ
    rw [genKVisit_succ]
    have key := foldl_range_inv
      (fun st r =>
        let st := resetD k i (genKVisit k (i + 1) rem st)
        if r < k - 1 then genKAdvance k i st else st)
      (fun r s => (r < k → Fresh k (J + 1) α0 s) ∧
        (r = k → PostP k (J + 1) α0 (fun _ => k = 2) s) ∧
        (3 ≤ k → (r = 0 → ZEntry k J s) ∧ (0 < r → ZMid k J s))) k st
      ⟨fun _ => hF, fun h => absurd h (by omega), fun h3 => ⟨fun _ => hZ h3,
        fun h => absurd h (lt_irrefl 0)⟩⟩
      (by
        intro r hr s ⟨hFr, _, hZr⟩
        have hFs := hFr hr
        have hZe : 3 ≤ k → ZEntry k J s := by
          intro h3
          rcases Nat.eq_zero_or_pos r with h | h
          · exact (hZr h3).1 h
          · exact ((hZr h3).2 h).entry
        have hP2 := ih (i + 1) s (by omega) hFs hZe
        have hP3 := post_reset (i := i) hP2
        have hZ3 : 3 ≤ k → ZMid k J (resetD k i (genKVisit k (i + 1) rem s)) := by
          intro h3
          obtain ⟨hA, hB⟩ := genKVisit_Z h3 rem (i + 1) s (by omega) hFs.1 (hZe h3)
          rcases Nat.eq_zero_or_pos rem with h0 | h0
          · exact ZMid_reset h3 hP2.1 (by omega) (hA h0)
          · obtain ⟨hA', hD'⟩ := last_reset (k := k) (J := J) (i := i) (by omega)
              (genKVisit k (i + 1) rem s)
            exact ZMid_congr hA' hD' (hB h0)
        simp only
        generalize resetD k i (genKVisit k (i + 1) rem s) = X at hP3 hZ3
        by_cases hrk : r < k - 1
        · rw [if_pos hrk]
          refine ⟨fun _ => post_advance hk hP3 (by omega) (fun p hp => Or.inl hp),
            fun h => absurd h (by omega), fun h3 => ⟨fun h => by simp at h, fun _ => ?_⟩⟩
          obtain ⟨hA, hD⟩ := last_advance (k := k) (J := J) (i := i) (by omega) X
          exact ZMid_congr hA hD (hZ3 h3)
        · rw [if_neg hrk]
          exact ⟨fun h => absurd h (by omega), fun _ => hP3,
            fun h3 => ⟨fun h => by simp at h, fun _ => hZ3 h3⟩⟩)
    exact key.2.1 rfl


/-- PAPER: main.tex:595-605 (lem:genk_gc) and main.tex:532-534 (GenK lists every nonzero k-ary string, from any start). The paper takes exhaustiveness and the 1-Gray property from li2009gray; here they are proved for the concrete `genKListing`. -/
theorem genK_contract {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) {α : List ℕ} (hα : WordOK k j α) :
    (genKListing k j α = (α, []) :: nextKSteps k j α) ∧
    (∀ x ∈ genKListing k j α, WordOK k j x.1) ∧
    (∀ w, WordOK k j w → w ∈ (genKListing k j α).map Prod.fst) ∧
    (genKListing k j α).IsChain (fun a b => Shape j a.1 b.1 b.2) := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hαl, hαk, hαnz⟩ := hα
  set st0 : GenKState :=
    { alpha := α, d := α.map (fun a => if a = 1 then -1 else 1), s := (α.sum : ℤ),
      idx := [], out := [] } with hst0
  have hlist : genKListing k (J + 1) α = (genKVisit k 0 J st0).out := rfl
  have hJl : J < α.length := by omega
  have hdget : ∀ m, st0.d.getD m 1 = if m < α.length then (if α.getD m 0 = 1 then -1 else 1) else 1 := by
    intro m
    by_cases hm : m < α.length
    · simp [st0, List.getD_eq_getElem?_getD, hm]
    · simp [st0, List.getD_eq_getElem?_getD, hm, show α.length ≤ m by omega]
  have hK0 : KWF k (J + 1) st0 := by
    refine ⟨hαl, hαk, by simp [st0, hαl], fun m => ?_, rfl⟩
    rw [hdget m]
    split_ifs <;> simp
  obtain ⟨_, _, _, X, hX, hXok⟩ := genKVisit_struct hk1 J 0 st0 (by omega) hK0
  have hcov := genKVisit_cover hk1 J 0 st0 (by omega) hK0
  have hF0 : Fresh k (J + 1) α st0 := ⟨hK0, List.IsChain.nil, Or.inl ⟨rfl, rfl, rfl, hαnz⟩⟩
  have hZ0 : 3 ≤ k → ZEntry k J st0 := by
    intro hk3
    have hA : lastA J st0 = α.getD J 0 := rfl
    have hD : lastD J st0 = if α.getD J 0 = 1 then -1 else 1 := by
      unfold lastD; rw [hdget J, if_pos hJl]
    rw [ZEntry, hA, hD]
    have hak : α.getD J 0 < k := hαk J
    constructor
    · by_cases ha1 : α.getD J 0 = 1
      · rw [if_pos ha1, ha1, dig_eq_of (v := 2) hk1 (by omega) (-1)
          (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [this]; push_cast; ring)]
        omega
      · rw [if_neg ha1]
        by_cases ha0 : α.getD J 0 = 0
        · rw [ha0, dig_eq_of (v := k - 1) hk1 (by omega) 0
            (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
                rw [this]; push_cast; ring)]
          omega
        · rw [dig_eq_of (v := α.getD J 0 - 1) hk1 (by omega) 1
            (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
                have h2 : ((α.getD J 0 - 1 : ℕ) : ℤ) = ((α.getD J 0 : ℕ) : ℤ) - 1 := by omega
                rw [this, h2]; ring)]
          omega
    · intro ha0
      refine ⟨by rw [if_neg (by omega)], ?_⟩
      obtain ⟨m, hm⟩ := hαnz
      have hml : m < J + 1 := by have := getD_pos_lt hm; omega
      have hmJ : m ≠ J := by intro e; subst e; omega
      exact ⟨m, by omega, hm⟩
  have hP := genKVisit_shape hk J 0 st0 (by omega) hF0 hZ0
  obtain ⟨_, hch, hhead, _⟩ := hP
  rw [hlist]
  refine ⟨?_, ?_, ?_, hch⟩
  · unfold nextKSteps
    rw [hlist]
    generalize (genKVisit k 0 J st0).out = L at hhead ⊢
    cases L with
    | nil => simp at hhead
    | cons x L => simp at hhead; subst hhead; rfl
  · intro x hx
    rw [hX] at hx
    exact hXok x (by simpa [st0] using hx)
  · intro w hw
    exact hcov w hw (fun m hm => absurd hm (Nat.not_lt_zero _))



/-! ## One loop step of GenS -/

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem bu_step (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel)
    {P C : List (Fin n)} (hPnd : P.Nodup) (hCnd : C.Nodup) (hdis : ∀ x, x ∈ P → x ∉ C)
    {σ : ParentMap n} (hG : Good σ P C) {u u' δ : List ℕ} (hlw : levelWord P C σ = u)
    (hsh : Shape C.length u u' δ) (hok : WordOK (P.length + 1) C.length u') :
    (∀ v, v ∉ C → branchUpdate sel P C σ u' δ v = σ v) ∧
      Good (branchUpdate sel P C σ u' δ) P C ∧
      levelWord P C (branchUpdate sel P C σ u' δ) = u' := by
  rcases hsh with ⟨i, hi, rfl, hag⟩ | ⟨i0, i1, r, hne, hi0, hi1, rfl, hr, hu, hu'⟩
  · exact bu_single sel hsel hPnd hCnd hdis hG hlw hi hag hok
  · exact bu_swap sel hPnd hCnd hdis hG hlw hne hi0 hi1 hr hu hu' hok.1

/-- INTERNAL: helper for the GenS completeness proof.
 Loop invariant of GenS at a fixed call: placed vertices untouched, `C` hangs below `P`,
and the current level word encodes the current map. -/
def InvS (π : ParentMap n) (P C : List (Fin n)) (σ : ParentMap n) (u : List ℕ) : Prop :=
  (∀ v, v ∉ C → σ v = π v) ∧ Good σ P C ∧ levelWord P C σ = u

/-- INTERNAL: helper for the GenS completeness proof.
 The `gensAux` loop body, as written in `Program.gensAux`. -/
def loopF (sel : SiblingSelector n) (fuel : ℕ) (P C : List (Fin n))
    (acc : List (ParentMap n) × ParentMap n) (step : List ℕ × List ℕ) :
    List (ParentMap n) × ParentMap n :=
  let π' := branchUpdate sel P C acc.2 step.1 step.2
  let r := gensAux sel fuel C step.1 π'
  (acc.1 ++ r.1, r.2)

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem gensAux_succ (sel : SiblingSelector n) (fuel : ℕ) (V : List (Fin n)) (t : List ℕ)
    (π : ParentMap n) :
    gensAux sel (fuel + 1) V t π =
      if (splitC V t).length = 0 then ([π], π) else
      (nextKSteps ((splitP V t).length + 1) (splitC V t).length
          (levelWord (splitP V t) (splitC V t) π)).foldl
        (loopF sel fuel (splitP V t) (splitC V t))
        (gensAux sel fuel (splitC V t) (levelWord (splitP V t) (splitC V t) π) π) := by
  rfl

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem loop_prefix (sel : SiblingSelector n) (fuel : ℕ) (P C : List (Fin n)) :
    ∀ (steps : List (List ℕ × List ℕ)) acc x, x ∈ acc.1 →
      x ∈ (steps.foldl (loopF sel fuel P C) acc).1 := by
  intro steps
  induction steps with
  | nil => intro acc x hx; exact hx
  | cons s steps ih =>
    intro acc x hx
    rw [List.foldl_cons]
    apply ih
    simp [loopF, hx]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem loop_inv (sel : SiblingSelector n) (fuel : ℕ) (P C : List (Fin n)) (π : ParentMap n)
    (hstep : ∀ σ u (s : List ℕ × List ℕ), InvS π P C σ u → Shape C.length u s.1 s.2 →
      WordOK (P.length + 1) C.length s.1 →
      InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 ∧
      InvS π P C (gensAux sel fuel C s.1 (branchUpdate sel P C σ s.1 s.2)).2 s.1) :
    ∀ (steps : List (List ℕ × List ℕ)) acc u δ, InvS π P C acc.2 u →
      List.IsChain (fun a b => Shape C.length a.1 b.1 b.2) ((u, δ) :: steps) →
      (∀ s ∈ steps, WordOK (P.length + 1) C.length s.1) →
      (∃ u', InvS π P C (steps.foldl (loopF sel fuel P C) acc).2 u') ∧
      (∀ s ∈ steps, ∃ σ', InvS π P C σ' s.1 ∧
        ∀ x ∈ (gensAux sel fuel C s.1 σ').1, x ∈ (steps.foldl (loopF sel fuel P C) acc).1) := by
  intro steps
  induction steps with
  | nil => intro acc u δ hinv _ _; exact ⟨⟨u, hinv⟩, by simp⟩
  | cons s steps ih =>
    intro acc u δ hinv hch hok
    rw [List.isChain_cons_cons] at hch
    obtain ⟨h1, h2⟩ := hstep acc.2 u s hinv hch.1 (hok s (by simp))
    have hinv' : InvS π P C (loopF sel fuel P C acc s).2 s.1 := by simpa [loopF] using h2
    obtain ⟨ihA, ihB⟩ := ih (loopF sel fuel P C acc s) s.1 s.2 hinv' hch.2
      (fun s' hs' => hok s' (by simp [hs']))
    rw [List.foldl_cons]
    refine ⟨ihA, ?_⟩
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | hs'
    · refine ⟨_, h1, fun x hx => loop_prefix sel fuel P C steps _ x ?_⟩
      simp [loopF, hx]
    · exact ihB s' hs'

/-! ## Frame lemma -/

/-- INTERNAL: a GenS call never changes the parent of a vertex outside its `C` and keeps `Good` (the frame condition the paper uses implicitly). TEXLINE: main.tex:456-469 -/
theorem gensAux_frame (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) :
    ∀ fuel (V : List (Fin n)) (t : List ℕ) (π : ParentMap n), V.Nodup →
      Good π (splitP V t) (splitC V t) →
      (∀ v, v ∉ splitC V t → (gensAux sel fuel V t π).2 v = π v) ∧
        Good (gensAux sel fuel V t π).2 (splitP V t) (splitC V t) := by
  intro fuel
  induction fuel with
  | zero => intro V t π _ hG; exact ⟨fun _ _ => rfl, hG⟩
  | succ fuel ih =>
    intro V t π hV hG
    rw [gensAux_succ]
    set P := splitP V t
    set C := splitC V t
    split_ifs with hC0
    · exact ⟨fun _ _ => rfl, hG⟩
    have hPnd : P.Nodup := splitP_nodup t hV
    have hCnd : C.Nodup := splitC_nodup t hV
    have hdis : ∀ x, x ∈ P → x ∉ C := fun x hP hC => splitP_splitC_disjoint t hV hP hC
    -- after any inner call started at a word encoding the current map
    have hinner : ∀ σ u, InvS π P C σ u → InvS π P C (gensAux sel fuel C u σ).2 u := by
      intro σ u ⟨hfr, hGσ, hlw⟩
      subst hlw
      obtain ⟨hfr', hG'⟩ := ih C (levelWord P C σ) σ hCnd (good_inner hdis hGσ)
      obtain ⟨hG'', hlw''⟩ := after_inner hdis hGσ hfr' hG'
      refine ⟨fun v hv => ?_, hG'', hlw''⟩
      rw [hfr' v (fun h => hv (splitC_sub h)), hfr v hv]
    have hstep : ∀ σ u (s : List ℕ × List ℕ), InvS π P C σ u → Shape C.length u s.1 s.2 →
        WordOK (P.length + 1) C.length s.1 →
        InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 ∧
        InvS π P C (gensAux sel fuel C s.1 (branchUpdate sel P C σ s.1 s.2)).2 s.1 := by
      intro σ u s ⟨hfr, hGσ, hlw⟩ hsh hok
      obtain ⟨b1, b2, b3⟩ := bu_step sel hsel hPnd hCnd hdis hGσ hlw hsh hok
      have h1 : InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 :=
        ⟨fun v hv => by rw [b1 v hv, hfr v hv], b2, b3⟩
      exact ⟨h1, hinner _ _ h1⟩
    have hC : C ≠ [] := fun h => hC0 (by simp [h])
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C hC
    obtain ⟨c', hc'C, p, hpP, hcp⟩ := good_exists_att hdis hG hc
    have hPne : 1 ≤ P.length := List.length_pos_of_mem hpP
    have hok0 : WordOK (P.length + 1) C.length (levelWord P C π) := by
      refine ⟨levelWord_length P C π, fun m => ?_, ?_⟩
      · by_cases hm : m < C.length
        · rw [levelWord_getD P C π hm]; exact lwEntry_lt P π _
        · simp [List.getD_eq_getElem?_getD, levelWord_length, show C.length ≤ m by omega]
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc'C
        exact ⟨m, by rw [levelWord_getD P C π hm, lwEntry_pos_iff]; exact ⟨p, hpP, hcp⟩⟩
    obtain ⟨hhead, hwok, _, hchain⟩ :=
      genK_contract (k := P.length + 1) (j := C.length) (by omega)
        (List.length_pos_of_mem hc) hok0
    have hinv0 : InvS π P C (gensAux sel fuel C (levelWord P C π) π).2 (levelWord P C π) :=
      hinner π _ ⟨fun _ _ => rfl, hG, rfl⟩
    rw [hhead] at hchain
    obtain ⟨⟨u', hfin⟩, _⟩ := loop_inv sel fuel P C π hstep _ _ _ [] hinv0 hchain
      (fun s hs => hwok s (by rw [hhead]; exact List.mem_cons_of_mem _ hs))
    exact ⟨hfin.1, hfin.2.1⟩


/-! ## Completeness induction -/

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem lwEntry_congr {P C : List (Fin n)} {σ β : ParentMap n}
    (h : levelWord P C σ = levelWord P C β) {v : Fin n} (hv : v ∈ C) :
    lwEntry P σ v = lwEntry P β v := by
  rw [levelWord_eq_map, levelWord_eq_map] at h
  exact (List.map_inj_left.mp h) v hv

/-- INTERNAL: forward form of the paper's contradiction argument: if placed vertices agree with the target tree, the call prints it. TEXLINE: main.tex:503-507 -/
theorem gensAux_complete (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel)
    {T : SimpleGraph (Fin n)} {β : ParentMap n} (hβT : β.toGraph = T) :
    ∀ fuel (V : List (Fin n)) (t : List ℕ) (π : ParentMap n), V ≠ [] → V.length ≤ fuel →
      V.Nodup → t.length = V.length →
      Good π (splitP V t) (splitC V t) → Good β (splitP V t) (splitC V t) →
      (∀ v, v ∉ splitC V t → π v = β v) →
      ∃ π' ∈ (gensAux sel fuel V t π).1, π'.toGraph = T := by
  intro fuel
  induction fuel with
  | zero =>
    intro V t π hV hlen
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hV
  | succ fuel ih =>
    intro V t π hV hlen hVnd htl hGπ hGβ hagree
    rw [gensAux_succ]
    set P := splitP V t
    set C := splitC V t
    split_ifs with hC0
    · refine ⟨π, List.mem_singleton_self _, ?_⟩
      have hCnil : C = [] := List.eq_nil_of_length_eq_zero hC0
      have : π = β := funext fun v => hagree v (by rw [hCnil]; simp)
      rw [this, hβT]
    have hPnd : P.Nodup := splitP_nodup t hVnd
    have hCnd : C.Nodup := splitC_nodup t hVnd
    have hdis : ∀ x, x ∈ P → x ∉ C := fun x hP hC => splitP_splitC_disjoint t hVnd hP hC
    have hC : C ≠ [] := fun h => hC0 (by simp [h])
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C hC
    -- word validity for any map that is `Good`
    have hokOf : ∀ σ, Good σ P C → WordOK (P.length + 1) C.length (levelWord P C σ) := by
      intro σ hGσ
      obtain ⟨c', hc'C, p, hpP, hcp⟩ := good_exists_att hdis hGσ hc
      refine ⟨levelWord_length P C σ, fun m => ?_, ?_⟩
      · by_cases hm : m < C.length
        · rw [levelWord_getD P C σ hm]; exact lwEntry_lt P σ _
        · simp [List.getD_eq_getElem?_getD, levelWord_length, show C.length ≤ m by omega]
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc'C
        exact ⟨m, by rw [levelWord_getD P C σ hm, lwEntry_pos_iff]; exact ⟨p, hpP, hcp⟩⟩
    obtain ⟨c', hc'C, p, hpP, hcp⟩ := good_exists_att hdis hGπ hc
    have hPne : 1 ≤ P.length := List.length_pos_of_mem hpP
    have hCV : C.length + 1 ≤ V.length := by
      have h2 : P.length + C.length = V.length := splitP_length_add htl
      omega
    -- the frame machinery, as in `gensAux_frame`
    have hinner : ∀ σ u, InvS π P C σ u → InvS π P C (gensAux sel fuel C u σ).2 u := by
      intro σ u ⟨hfr, hGσ, hlw⟩
      subst hlw
      obtain ⟨hfr', hG'⟩ :=
        gensAux_frame sel hsel fuel C (levelWord P C σ) σ hCnd (good_inner hdis hGσ)
      obtain ⟨hG'', hlw''⟩ := after_inner hdis hGσ hfr' hG'
      refine ⟨fun v hv => ?_, hG'', hlw''⟩
      rw [hfr' v (fun h => hv (splitC_sub h)), hfr v hv]
    have hstep : ∀ σ u (s : List ℕ × List ℕ), InvS π P C σ u → Shape C.length u s.1 s.2 →
        WordOK (P.length + 1) C.length s.1 →
        InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 ∧
        InvS π P C (gensAux sel fuel C s.1 (branchUpdate sel P C σ s.1 s.2)).2 s.1 := by
      intro σ u s ⟨hfr, hGσ, hlw⟩ hsh hok
      obtain ⟨b1, b2, b3⟩ := bu_step sel hsel hPnd hCnd hdis hGσ hlw hsh hok
      have h1 : InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 :=
        ⟨fun v hv => by rw [b1 v hv, hfr v hv], b2, b3⟩
      exact ⟨h1, hinner _ _ h1⟩
    -- the target word and the recursive call that realises it
    set tstar := levelWord P C β with htstar
    have hrec : ∀ σ, InvS π P C σ tstar → ∃ π' ∈ (gensAux sel fuel C tstar σ).1, π'.toGraph = T := by
      intro σ ⟨hfr, hGσ, hlw⟩
      apply ih C tstar σ hC (by omega) hCnd (levelWord_length P C β)
      · rw [← hlw]; exact good_inner hdis hGσ
      · exact good_inner hdis hGβ
      · intro v hv
        by_cases hvC : v ∈ C
        · have hatt : Att P β v := by
            by_contra hna
            exact hv ((mem_splitC_levelWord P C β v).mpr ⟨hvC, hna⟩)
          have hpos : 0 < lwEntry P β v := (lwEntry_pos_iff P β v).mpr hatt
          have heq : lwEntry P σ v = lwEntry P β v := lwEntry_congr hlw hvC
          obtain ⟨_, hβv⟩ := lwEntry_pos_parent P β v hpos
          obtain ⟨_, hσv⟩ := lwEntry_eq_parent heq hpos
          rw [hσv, hβv]
        · rw [hfr v hvC, hagree v hvC]
    obtain ⟨hhead, hwok, hcover, hchain⟩ :=
      genK_contract (k := P.length + 1) (j := C.length) (by omega)
        (List.length_pos_of_mem hc) (hokOf π hGπ)
    have hmem := hcover tstar (hokOf β hGβ)
    rw [hhead, List.map_cons, List.mem_cons] at hmem
    have hinv0 : InvS π P C (gensAux sel fuel C (levelWord P C π) π).2 (levelWord P C π) :=
      hinner π _ ⟨fun _ _ => rfl, hGπ, rfl⟩
    rcases hmem with heq | hmem
    · -- the starting word is already the target word
      have heq' : levelWord P C π = tstar := by simpa using heq.symm
      obtain ⟨π', hπ', hT⟩ := hrec π ⟨fun _ _ => rfl, hGπ, heq'⟩
      refine ⟨π', loop_prefix sel fuel P C _ _ π' ?_, hT⟩
      rw [← heq'] at hπ'; exact hπ'
    · rw [hhead] at hchain
      obtain ⟨_, hsteps⟩ := loop_inv sel fuel P C π hstep _ _ _ [] hinv0 hchain
        (fun s hs => hwok s (by rw [hhead]; exact List.mem_cons_of_mem _ hs))
      obtain ⟨s, hs, hs1⟩ := List.mem_map.mp hmem
      obtain ⟨σ', hσ', hsub⟩ := hsteps s hs
      rw [hs1] at hσ' hsub
      obtain ⟨π', hπ', hT⟩ := hrec σ' hσ'
      exact ⟨π', hsub π' hπ', hT⟩

/-- INTERNAL: a spanning tree is the graph of a parent map rooted at vertex `0` with a decreasing rank (the rooted form behind the level encoding). TEXLINE: main.tex:284-300
 Every spanning tree of `K_n` is the graph of a parent map rooted at vertex `0`,
with a rank that strictly decreases along parent pointers. -/
theorem tree_parentMap {n : ℕ} (hn : 1 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    ∃ β : ParentMap n, β.toGraph = T ∧ β ⟨0, hn⟩ = none ∧
      (∀ v, v ≠ ⟨0, hn⟩ → ∃ p, β v = some p) ∧
      ∃ h : Fin n → ℕ, ∀ v p, β v = some p → h p < h v := by
  classical
  set r : Fin n := ⟨0, hn⟩
  choose f hf hf' using (hT.existsUnique_path · r)
  let β : ParentMap n := fun v => if v = r then none else some (f v).snd
  have hnil : ∀ v, v ≠ r → ¬ (f v).Nil := fun v hv => not_nil_of_ne hv
  -- an edge `x - y` with the path of `x` not longer than that of `y` makes `x` the parent of `y`
  have hpar : ∀ x y (h : T.Adj x y), (f x).length ≤ (f y).length → f y = .cons h.symm (f x) := by
    intro x y h h'
    rw [← hf' _ (.cons h.symm (f x)) ((cons_isPath_iff _ _).2 ⟨hf _, fun hy => ?contra⟩)]
    case contra =>
      suffices (f x).takeUntil y hy = .cons h .nil by
        rw [← take_spec _ hy] at h'
        simp [this, hf' _ _ ((hf _).dropUntil hy)] at h'
      refine (hT.existsUnique_path _ _).unique ((hf _).takeUntil _) ?_
      simp [h.ne]
  have hr0 : (f r).length = 0 := by rw [← hf' r Walk.nil IsPath.nil]; rfl
  refine ⟨β, ?_, by simp [β, r], fun v hv => ⟨(f v).snd, by simp [β, hv]⟩,
    fun v => (f v).length, ?_⟩
  · ext x y
    rw [ParentMap.toGraph, fromRel_adj]
    constructor
    · rintro ⟨_, hxy | hyx⟩
      · by_cases hx : x = r
        · simp [β, hx] at hxy
        · simp only [β, hx, if_false, Option.some.injEq] at hxy
          rw [← hxy]; exact adj_snd (hnil x hx)
      · by_cases hy : y = r
        · simp [β, hy] at hyx
        · simp only [β, hy, if_false, Option.some.injEq] at hyx
          rw [← hyx]; exact (adj_snd (hnil y hy)).symm
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases le_total (f x).length (f y).length with h' | h'
      · have hy := hpar x y h h'
        have hyr : y ≠ r := by
          intro e
          have := congrArg Walk.length hy
          rw [length_cons] at this
          have h0 : (f y).length = 0 := e ▸ hr0
          omega
        right
        simp only [β, hyr, if_false]
        rw [hy, snd_cons]
      · have hx := hpar y x h.symm h'
        have hxr : x ≠ r := by
          intro e
          have := congrArg Walk.length hx
          rw [length_cons] at this
          have h0 : (f x).length = 0 := e ▸ hr0
          omega
        left
        simp only [β, hxr, if_false]
        rw [hx, snd_cons]
  · intro v p hvp
    by_cases hv : v = r
    · simp [β, hv] at hvp
    · simp only [β, hv, if_false, Option.some.injEq] at hvp
      subst hvp
      have htail := hf' _ (f v).tail (hf v).tail
      show (f (f v).snd).length < (f v).length
      rw [← htail]
      have := length_tail_add_one (hnil v hv)
      omega


/-! ## The initial call -/

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_replicate_zero (V : List (Fin n)) (m : ℕ) : splitP V (List.replicate m 0) = [] := by
  induction V generalizing m with
  | nil => simp [splitP]
  | cons v V ih =>
    cases m with
    | zero => simp [splitP]
    | succ m => rw [List.replicate_succ, splitP_cons_cons, if_neg (lt_irrefl 0), ih]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitC_replicate_zero (V : List (Fin n)) : splitC V (List.replicate V.length 0) = V := by
  induction V with
  | nil => simp [splitC]
  | cons v V ih => rw [List.length_cons, List.replicate_succ, splitC_cons_cons, if_pos rfl, ih]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitP_initial (m : ℕ) :
    splitP (List.finRange (m + 1)) (initialWord (m + 1)) = [0] := by
  rw [List.finRange_succ, initialWord, splitP_cons_cons, if_pos Nat.one_pos,
    splitP_replicate_zero]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem splitC_initial (m : ℕ) :
    splitC (List.finRange (m + 1)) (initialWord (m + 1)) = (List.finRange m).map Fin.succ := by
  rw [List.finRange_succ, initialWord, splitC_cons_cons, if_neg one_ne_zero,
    show m + 1 - 1 = ((List.finRange m).map Fin.succ).length by simp, splitC_replicate_zero]

/-- INTERNAL: helper for the GenS completeness proof. -/
theorem mem_splitC_initial (m : ℕ) (v : Fin (m + 1)) :
    v ∈ (List.finRange m).map Fin.succ ↔ v ≠ 0 := by
  rw [← Fin.exists_succ_eq]; simp

/-! ## The target theorem -/

/-- PAPER: main.tex:503-507 (proof of thm:GrayKN: every spanning tree of `K_n` appears in the listing). -/
theorem gens_complete_proof (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ∀ T : SimpleGraph (Fin n), T.IsTree → T ∈ (Program.gensListing n sel).map ParentMap.toGraph := by
  intro T hT
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨β, hβT, hβ0, hβne, h, hh⟩ := tree_parentMap hn T hT
  have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
  rw [h0] at hβ0 hβne
  rw [List.mem_map]
  have hP := splitP_initial m
  have hC := splitC_initial m
  apply gensAux_complete sel hsel hβT (m + 1) (List.finRange (m + 1)) (initialWord (m + 1))
    (initialParentMap (m + 1)) (by simp) (by simp) (List.nodup_finRange _)
    (by simp [initialWord])
  · -- the initial path hangs below the root
    rw [hP, hC]
    intro c hc
    rw [mem_splitC_initial] at hc
    induction hcv : c.val generalizing c with
    | zero => exact absurd (Fin.ext hcv) hc
    | succ k ih =>
      have hpar : initialParentMap (m + 1) c = some ⟨k, by omega⟩ := by
        simp [initialParentMap, hcv]
      by_cases hk : k = 0
      · subst hk
        exact ⟨1, .step ((mem_splitC_initial m c).mpr hc) hpar (.base (by simp))⟩
      · have hne : (⟨k, by omega⟩ : Fin (m + 1)) ≠ 0 := fun e => hk (congrArg Fin.val e)
        obtain ⟨d, hd⟩ := ih ⟨k, by omega⟩ hne rfl
        exact ⟨d + 1, .step ((mem_splitC_initial m c).mpr hc) hpar hd⟩
  · -- the tree's parent map hangs below the root
    rw [hP, hC]
    intro c hc
    rw [mem_splitC_initial] at hc
    induction hcr : h c using Nat.strong_induction_on generalizing c with
    | _ N ihN =>
      obtain ⟨p, hp⟩ := hβne c hc
      by_cases hp0 : p = 0
      · subst hp0
        exact ⟨1, .step ((mem_splitC_initial m c).mpr hc) hp (.base (by simp))⟩
      · obtain ⟨d, hd⟩ := ihN (h p) (by rw [← hcr]; exact hh c p hp) p hp0 rfl
        exact ⟨d + 1, .step ((mem_splitC_initial m c).mpr hc) hp hd⟩
  · intro v hv
    rw [hC, mem_splitC_initial, not_not] at hv
    subst hv
    rw [hβ0]
    simp [initialParentMap]

end Formalization77LiuSoda26Gray.Analysis.GensCompleteProof

/-- Proof-side owner for `Formalization77LiuSoda26Gray.gens_complete`; its statement is fixed by the proof charter.
PAPER: main.tex:503-507 -/
theorem Formalization77LiuSoda26Gray.Analysis.gens_complete_owner (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) : ∀ T : SimpleGraph (Fin n), T.IsTree → T ∈ (Program.gensListing n sel).map ParentMap.toGraph := by
  exact Formalization77LiuSoda26Gray.Analysis.GensCompleteProof.gens_complete_proof n hn sel hsel

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `gens_complete_owner` closed outright, no open goals; GenK contract proved for the concrete `genKListing`, axioms propext/Classical.choice/Quot.sound
-/
