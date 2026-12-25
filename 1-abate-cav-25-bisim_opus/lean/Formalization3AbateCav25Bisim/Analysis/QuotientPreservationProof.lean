import Formalization3AbateCav25Bisim.Model.Program
import Formalization3AbateCav25Bisim.Model.Prior
import Formalization3AbateCav25Bisim.Meta.ModelClosure
import Formalization3AbateCav25Bisim.Analysis.StutterBisimProof
import Mathlib.Order.Monotone.Basic

/-!
# Part (B) of `experiment:quotient`: the extracted quotient preserves CTL* without next

This file proves `Analysis.experiment_quotient_preserves_proof`: if verification succeeds and
extraction returns `Q`, the concrete system and `Q` (on the class set `C`) satisfy the same
CTL*-without-next state formulae (target.tex:325, second sentence).

The paper obtains this from the cited Theorem thm:divsens (Browne–Clarke–Grumberg,
text/prelims.tex:329-334), which it does not prove. Here it is proved from scratch:

* `stateSat_iff_of_rel` / `pathSat_iff_of_rel`: an abstract preservation theorem for two
  labelled relations linked by a label-preserving relation `rel` along which paths lift in
  both directions up to block matching (`BlockMatched`). Mutual induction on `StateF`/`PathF`.
* `rel s c := g s = c` with `g = f θhat` satisfies those hypotheses for `M` and the extracted
  quotient: `exists_quot_path` (concrete → quotient; self-loops are justified by
  `selfloop_of_stay`, which uses part (A), `experiment_quotient_bisim_proof`) and
  `exists_conc_path` (quotient → concrete; inter-class edges are realised through part (A),
  self-loops directly by eq:selfloop).

The state-wise correspondence is only claimed for classes in the range of `g`; the
system-level statement follows because initial classes are exactly the classes of initial
states. No surjectivity of `g`, no `0 < k` and nothing from `Prior` is used.
-/

namespace Formalization3AbateCav25Bisim.Analysis.QuotientPreservation

open Formalization3AbateCav25Bisim

/-- INTERNAL: every index lies in some block of a strictly increasing boundary sequence
starting at `0`. TEXLINE: text/prelims.tex:97-100 -/
theorem exists_block {a : ℕ → ℕ} (ha0 : a 0 = 0) (ha : StrictMono a) (m : ℕ) :
    ∃ i, a i ≤ m ∧ m < a (i + 1) := by
  classical
  have hex : ∃ i, m < a (i + 1) := ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (ha.id_le (m + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | j
  · simp [ha0]
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    omega

/-- INTERNAL: the block containing an index is unique. -/
theorem block_unique {a : ℕ → ℕ} (ha : StrictMono a) {i j m : ℕ}
    (hi1 : a i ≤ m) (hi2 : m < a (i + 1)) (hj1 : a j ≤ m) (hj2 : m < a (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := ha.monotone (show i + 1 ≤ j by omega); omega
  · have := ha.monotone (show j + 1 ≤ i by omega); omega

/-- INTERNAL: if `m` lies in block `i` of `π`, then the suffixes `π[m..]` and `ρ[b i..]` are
still block-matched. This is the step the until case of the preservation proof needs.
TEXLINE: text/prelims.tex:52-59, 97-100 -/
theorem bm_suffix {X Y : Type*} {rel : X → Y → Prop} {π : ℕ → X} {ρ : ℕ → Y} {a b : ℕ → ℕ}
    (ha : StrictMono a) (hb : StrictMono b)
    (hrel : ∀ i m n, a i ≤ m → m < a (i + 1) → b i ≤ n → n < b (i + 1) → rel (π m) (ρ n))
    {i m : ℕ} (hm1 : a i ≤ m) (hm2 : m < a (i + 1)) :
    BlockMatched rel (suffix π m) (suffix ρ (b i)) := by
  refine ⟨fun j => max (a (i + j)) m - m, fun j => b (i + j) - b i, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.add_zero]; omega
  · simp
  · intro j1 j2 hj
    have h1 : a (i + j1) < a (i + j2) := ha (by omega)
    have h2 : a (i + 1) ≤ a (i + j2) := ha.monotone (by omega)
    simp only; omega
  · intro j1 j2 hj
    have h1 := hb (show i + j1 < i + j2 by omega)
    have h2 := hb.monotone (show i ≤ i + j1 by omega)
    simp only; omega
  · intro j m' n' h1 h2 h3 h4
    simp only [suffix, ← Nat.add_assoc] at *
    have h5 := hb.monotone (show i ≤ i + j by omega)
    exact hrel (i + j) (m' + m) (n' + b i) (by omega) (by omega) (by omega) (by omega)

/-- INTERNAL: block matching is symmetric (with the relation flipped). -/
theorem bm_flip {X Y : Type*} {rel : X → Y → Prop} {π : ℕ → X} {ρ : ℕ → Y}
    (h : BlockMatched rel π ρ) : BlockMatched (fun y x => rel x y) ρ π := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hrel⟩ := h
  exact ⟨b, a, hb0, ha0, hb, ha, fun i n m h3 h4 h1 h2 => hrel i m n h1 h2 h3 h4⟩

/-- INTERNAL: the first states of block-matched sequences are related. -/
theorem bm_zero {X Y : Type*} {rel : X → Y → Prop} {π : ℕ → X} {ρ : ℕ → Y}
    (h : BlockMatched rel π ρ) : rel (π 0) (ρ 0) := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hrel⟩ := h
  have h1 : a 0 < a (0 + 1) := ha (by norm_num)
  have h2 : b 0 < b (0 + 1) := hb (by norm_num)
  exact hrel 0 0 0 (by omega) (by omega) (by omega) (by omega)

/-- INTERNAL: transfer of an until-formula along block-matched sequences, given transfer of
both operands for every block-matched pair. TEXLINE: text/prelims.tex:56-59 -/
theorem until_transfer {X Y : Type*} {rel : X → Y → Prop}
    {A1 B1 : (ℕ → X) → Prop} {A2 B2 : (ℕ → Y) → Prop}
    (hA : ∀ π ρ, BlockMatched rel π ρ → A1 π → A2 ρ)
    (hB : ∀ π ρ, BlockMatched rel π ρ → B1 π → B2 ρ)
    {π : ℕ → X} {ρ : ℕ → Y} (h : BlockMatched rel π ρ)
    (hu : ∃ k, B1 (suffix π k) ∧ ∀ l < k, A1 (suffix π l)) :
    ∃ k, B2 (suffix ρ k) ∧ ∀ l < k, A2 (suffix ρ l) := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hrel⟩ := h
  obtain ⟨k, hk, hl⟩ := hu
  obtain ⟨i, hi1, hi2⟩ := exists_block ha0 ha k
  refine ⟨b i, hB _ _ (bm_suffix ha hb hrel hi1 hi2) hk, ?_⟩
  intro l' hl'
  obtain ⟨j, hj1, hj2⟩ := exists_block hb0 hb l'
  have hji : j < i := by
    by_contra hc
    have := hb.monotone (show i ≤ j by omega); omega
  have hrel' : ∀ i n m, b i ≤ n → n < b (i + 1) → a i ≤ m → m < a (i + 1) →
      (fun y x => rel x y) (ρ n) (π m) := fun i n m h3 h4 h1 h2 => hrel i m n h1 h2 h3 h4
  have hbm := bm_flip (bm_suffix (rel := fun y x => rel x y) (π := ρ) (ρ := π) hb ha hrel' hj1 hj2)
  exact hA _ _ hbm (hl _ (lt_of_lt_of_le (ha hji) hi1))

section Abstract

variable {X Y Pi : Type*} {R1 : X → X → Prop} {L1 : X → Set Pi} {R2 : Y → Y → Prop}
  {L2 : Y → Set Pi} {rel : X → Y → Prop}

mutual
/-- PAPER: text/prelims.tex:329-334 (Theorem thm:divsens, stated for two labelled relations
related by a divergence-sensitive stutter correspondence `rel`).
BORROWED: Browne, Clarke, Grumberg 1988 (cited in the paper, not proved there); proved here
from scratch by mutual induction on `StateF`/`PathF`. State-formula half. -/
theorem stateSat_iff_of_rel
    (hlab : ∀ x y, rel x y → L1 x = L2 y)
    (hfwd : ∀ x y, rel x y → ∀ π, IsPath R1 π → π 0 = x →
      ∃ ρ, IsPath R2 ρ ∧ ρ 0 = y ∧ BlockMatched rel π ρ)
    (hbwd : ∀ x y, rel x y → ∀ ρ, IsPath R2 ρ → ρ 0 = y →
      ∃ π, IsPath R1 π ∧ π 0 = x ∧ BlockMatched rel π ρ) :
    ∀ (φ : StateF Pi) (x : X) (y : Y), rel x y → (StateF.Sat R1 L1 φ x ↔ StateF.Sat R2 L2 φ y)
  | .tt, x, y, _ => by simp [StateF.Sat]
  | .atom p, x, y, h => by simp [StateF.Sat, hlab x y h]
  | .and φ₁ φ₂, x, y, h => by
      simp only [StateF.Sat]
      rw [stateSat_iff_of_rel hlab hfwd hbwd φ₁ x y h, stateSat_iff_of_rel hlab hfwd hbwd φ₂ x y h]
  | .not φ, x, y, h => by
      simp only [StateF.Sat]
      rw [stateSat_iff_of_rel hlab hfwd hbwd φ x y h]
  | .ex ψ, x, y, h => by
      simp only [StateF.Sat]
      constructor
      · rintro ⟨π, hπ, hπ0, hψ⟩
        obtain ⟨ρ, hρ, hρ0, hbm⟩ := hfwd x y h π hπ hπ0
        exact ⟨ρ, hρ, hρ0, (pathSat_iff_of_rel hlab hfwd hbwd ψ π ρ hbm).1 hψ⟩
      · rintro ⟨ρ, hρ, hρ0, hψ⟩
        obtain ⟨π, hπ, hπ0, hbm⟩ := hbwd x y h ρ hρ hρ0
        exact ⟨π, hπ, hπ0, (pathSat_iff_of_rel hlab hfwd hbwd ψ π ρ hbm).2 hψ⟩

/-- PAPER: text/prelims.tex:329-334 (Theorem thm:divsens), path-formula half: block-matched
sequences satisfy the same path formulae. BORROWED: Browne, Clarke, Grumberg 1988; proved here. -/
theorem pathSat_iff_of_rel
    (hlab : ∀ x y, rel x y → L1 x = L2 y)
    (hfwd : ∀ x y, rel x y → ∀ π, IsPath R1 π → π 0 = x →
      ∃ ρ, IsPath R2 ρ ∧ ρ 0 = y ∧ BlockMatched rel π ρ)
    (hbwd : ∀ x y, rel x y → ∀ ρ, IsPath R2 ρ → ρ 0 = y →
      ∃ π, IsPath R1 π ∧ π 0 = x ∧ BlockMatched rel π ρ) :
    ∀ (ψ : PathF Pi) (π : ℕ → X) (ρ : ℕ → Y), BlockMatched rel π ρ →
      (PathF.Sat R1 L1 ψ π ↔ PathF.Sat R2 L2 ψ ρ)
  | .state φ, π, ρ, h => by
      simp only [PathF.Sat]
      exact stateSat_iff_of_rel hlab hfwd hbwd φ (π 0) (ρ 0) (bm_zero h)
  | .and ψ₁ ψ₂, π, ρ, h => by
      simp only [PathF.Sat]
      rw [pathSat_iff_of_rel hlab hfwd hbwd ψ₁ π ρ h, pathSat_iff_of_rel hlab hfwd hbwd ψ₂ π ρ h]
  | .not ψ, π, ρ, h => by
      simp only [PathF.Sat]
      rw [pathSat_iff_of_rel hlab hfwd hbwd ψ π ρ h]
  | .until ψ₁ ψ₂, π, ρ, h => by
      simp only [PathF.Sat]
      constructor
      · exact until_transfer
          (fun π' ρ' h' => (pathSat_iff_of_rel hlab hfwd hbwd ψ₁ π' ρ' h').1)
          (fun π' ρ' h' => (pathSat_iff_of_rel hlab hfwd hbwd ψ₂ π' ρ' h').1) h
      · exact until_transfer
          (fun ρ' π' h' => (pathSat_iff_of_rel hlab hfwd hbwd ψ₁ π' ρ' (bm_flip h')).2)
          (fun ρ' π' h' => (pathSat_iff_of_rel hlab hfwd hbwd ψ₂ π' ρ' (bm_flip h')).2)
          (bm_flip h)
end

end Abstract

section Concrete

variable {S Pi C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

/-- INTERNAL: with an exact oracle, the extracted edges are exactly eq:transition for `c ≠ d`
and eq:selfloop for `c = d`. TEXLINE: text/ndbl.tex:211-223 -/
theorem mem_extract_edges_iff (O : SatOracle S) (hO : O.Exact) (M : LTS S Pi k) (g : S → C)
    (c d : C) :
    (c, d) ∈ (Program.extract O M g).edges ↔
      (c ≠ d ∧ ∃ s, g s = c ∧ ∃ i, g (M.succ i s) = d) ∨
        (c = d ∧ ¬ ∃ s, g s = c ∧ ∀ i, g (M.succ i s) ≠ c) := by
  have hmem : (c, d) ∈ (Program.extract O M g).edges ↔
      Program.quotientEdge O M.succ g (c, d) = true := by
    show (c, d) ∈ Finset.univ.filter _ ↔ _
    rw [Finset.mem_filter]
    simp
  rw [hmem]
  by_cases h : c = d
  · subst h
    simp only [Program.quotientEdge, ↓reduceIte, Program.selfLoopQuery]
    have hq := hO.1 (fun s => g s = c ∧ ∀ i, g (M.succ i s) ≠ c)
    cases hb : O.sat₁ (fun s => g s = c ∧ ∀ i, g (M.succ i s) ≠ c) <;> simp_all
  · simp only [Program.quotientEdge, h, ↓reduceIte, Program.edgeQuery, hO.1, ne_eq,
      not_false_eq_true, true_and, false_and, or_false]

/-- INTERNAL: with an exact oracle, the extracted initial classes are those meeting `I`.
TEXLINE: text/ndbl.tex:224-226 -/
theorem mem_extract_initial_iff (O : SatOracle S) (hO : O.Exact) (M : LTS S Pi k) (g : S → C)
    (c : C) : c ∈ (Program.extract O M g).initial ↔ ∃ s, g s = c ∧ s ∈ M.init := by
  show c ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]
  simp [Program.initQuery, hO.1]

/-- INTERNAL: under label preservation, the extracted label of `g s` is `L s`.
TEXLINE: text/prelims.tex:86-90 -/
theorem extract_label_eq (O : SatOracle S) (hO : O.Exact) (M : LTS S Pi k) (g : S → C)
    (hLP : ∀ s t, g s = g t → M.label s = M.label t) (s : S) :
    {p : Pi | (Program.extract O M g).label (g s) p = true} = M.label s := by
  ext p
  simp only [Program.extract, Program.labelQuery, Set.mem_setOf_eq, hO.1]
  constructor
  · rintro ⟨t, ht, hp⟩
    rwa [hLP t s ht] at hp
  · intro hp
    exact ⟨s, rfl, hp⟩


/-- INTERNAL: every index of the second sequence is related to some index of the first. -/
theorem bm_cover_right {X Y : Type*} {rel : X → Y → Prop} {π : ℕ → X} {ρ : ℕ → Y}
    (h : BlockMatched rel π ρ) (n : ℕ) : ∃ m, rel (π m) (ρ n) := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hrel⟩ := h
  obtain ⟨j, hj1, hj2⟩ := exists_block hb0 hb n
  exact ⟨a j, hrel j (a j) n le_rfl (ha (Nat.lt_succ_self j)) hj1 hj2⟩

/-- INTERNAL: suffixes of paths are paths. -/
theorem isPath_suffix {X : Type*} {R : X → X → Prop} {π : ℕ → X} (hπ : IsPath R π) (m : ℕ) :
    IsPath R (suffix π m) := by
  intro n
  show R (π (n + m)) (π (n + 1 + m))
  rw [Nat.add_right_comm]
  exact hπ (n + m)

omit [Fintype C] [DecidableEq C] in
/-- INTERNAL: divergence. If a concrete path stays in class `g (π m)` forever from `m`, then
every state of that class has a successor in the class, so the extracted self-loop is
justified. Uses the stutter bisimulation of part (A). TEXLINE: text/prelims.tex:260-262 -/
theorem selfloop_of_stay {M : LTS S Pi k} {g : S → C}
    (hbis : IsStutterBisim M (fun s t => g s = g t)) {π : ℕ → S} (hπ : IsPath M.trans π)
    (m : ℕ) (hstay : ∀ m', m ≤ m' → g (π m') = g (π m)) (s0 : S) (hs0 : g s0 = g (π m)) :
    ∃ i, g (M.succ i s0) = g (π m) := by
  obtain ⟨π', hπ', hπ'0, hbm⟩ :=
    hbis.2.2 (π m) s0 hs0.symm (suffix π m) (isPath_suffix hπ m) (by simp [suffix])
  obtain ⟨m0, hm0⟩ := bm_cover_right hbm 1
  obtain ⟨i, hi⟩ := hπ' 0
  refine ⟨i, ?_⟩
  rw [hπ'0] at hi
  rw [hi, ← hm0]
  exact hstay _ (by omega)

/-- INTERNAL: every concrete path has a block-matched path in the extracted quotient, starting
at its class. TEXLINE: text/ndbl.tex:209-223 -/
theorem exists_quot_path (O : SatOracle S) (hO : O.Exact) {M : LTS S Pi k} {g : S → C}
    (hbis : IsStutterBisim M (fun s t => g s = g t)) (π : ℕ → S) (hπ : IsPath M.trans π) :
    ∃ ρ : ℕ → C, IsPath (fun c d => (c, d) ∈ (Program.extract O M g).edges) ρ ∧
      ρ 0 = g (π 0) ∧ BlockMatched (fun s c => g s = c) π ρ := by
  classical
  let next : ℕ → ℕ := fun m =>
    if h : ∃ m', m < m' ∧ g (π m') ≠ g (π m) then Nat.find h else m + 1
  have hnext : ∀ m, m < next m ∧ (∀ m'', m ≤ m'' → m'' < next m → g (π m'') = g (π m)) ∧
      (g (π m), g (π (next m))) ∈ (Program.extract O M g).edges := by
    intro m
    by_cases h : ∃ m', m < m' ∧ g (π m') ≠ g (π m)
    · have hn : next m = Nat.find h := dif_pos h
      have hspec := Nat.find_spec h
      have hmin : ∀ m'', m'' < Nat.find h → ¬ (m < m'' ∧ g (π m'') ≠ g (π m)) :=
        fun m'' hm'' => Nat.find_min h hm''
      have hstay : ∀ m'', m ≤ m'' → m'' < Nat.find h → g (π m'') = g (π m) := by
        intro m'' h1 h2
        rcases eq_or_lt_of_le h1 with rfl | h1
        · rfl
        · by_contra hc
          exact hmin m'' h2 ⟨h1, hc⟩
      rw [hn]
      refine ⟨hspec.1, hstay, ?_⟩
      rw [mem_extract_edges_iff O hO]
      left
      refine ⟨fun he => hspec.2 he.symm, π (Nat.find h - 1),
        hstay _ (by have := hspec.1; omega) (by have := hspec.1; omega), ?_⟩
      obtain ⟨i, hi⟩ := hπ (Nat.find h - 1)
      have he : Nat.find h - 1 + 1 = Nat.find h := by have := hspec.1; omega
      rw [he] at hi
      exact ⟨i, by rw [hi]⟩
    · have hn : next m = m + 1 := dif_neg h
      push_neg at h
      have hstay : ∀ m', m ≤ m' → g (π m') = g (π m) := by
        intro m' hm'
        rcases eq_or_lt_of_le hm' with rfl | hlt
        · rfl
        · exact h m' hlt
      rw [hn]
      refine ⟨by omega, fun m'' h1 h2 => hstay m'' h1, ?_⟩
      rw [mem_extract_edges_iff O hO, h (m + 1) (by omega)]
      right
      refine ⟨rfl, ?_⟩
      rintro ⟨s0, hs0, hall⟩
      obtain ⟨i, hi⟩ := selfloop_of_stay hbis hπ m hstay s0 hs0
      exact hall i hi
  let a : ℕ → ℕ := fun i => next^[i] 0
  have has : ∀ i, a (i + 1) = next (a i) := fun i => Function.iterate_succ_apply' next i 0
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i => by
    rw [has]; exact (hnext _).1
  refine ⟨fun i => g (π (a i)), ?_, rfl, a, id, rfl, rfl, ha, strictMono_id, ?_⟩
  · intro i
    show (g (π (a i)), g (π (a (i + 1)))) ∈ _
    rw [has]
    exact (hnext _).2.2
  · intro i m n h1 h2 h3 h4
    simp only [id] at h3 h4
    have : n = i := by omega
    subst this
    rw [has] at h2
    exact (hnext _).2.1 m h1 h2

end Concrete

/-- INTERNAL: concatenation of infinitely many non-empty finite path segments into one infinite
path, with the segment boundaries as blocks. -/
theorem concat_segments {X : Type*} (R : X → X → Prop) (P T : ℕ → X → Prop)
    (hseg : ∀ n x, P n x → ∃ len, 0 < len ∧ ∃ σ : ℕ → X, σ 0 = x ∧
      (∀ j < len, R (σ j) (σ (j + 1))) ∧ (∀ j < len, T n (σ j)) ∧ P (n + 1) (σ len))
    (x0 : X) (h0 : P 0 x0) :
    ∃ π : ℕ → X, ∃ a : ℕ → ℕ, π 0 = x0 ∧ a 0 = 0 ∧ StrictMono a ∧ IsPath R π ∧
      ∀ i m, a i ≤ m → m < a (i + 1) → T i (π m) := by
  classical
  have : Nonempty X := ⟨x0⟩
  choose! len hlen σ hσ0 hR hT hP using hseg
  let x : ℕ → X := fun n => Nat.rec (motive := fun _ => X) x0 (fun n xn => σ n xn (len n xn)) n
  have hxs : ∀ n, x (n + 1) = σ n (x n) (len n (x n)) := fun n => rfl
  have hPx : ∀ n, P n (x n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hxs]; exact hP n (x n) ih
  let a : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun n an => an + len n (x n)) n
  have ha0 : a 0 = 0 := rfl
  have has : ∀ n, a (n + 1) = a n + len n (x n) := fun n => rfl
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    rw [has]; have := hlen n (x n) (hPx n); omega
  choose idx hidx using exists_block ha0 ha
  have hidx_eq : ∀ i m, a i ≤ m → m < a (i + 1) → idx m = i := fun i m h1 h2 =>
    block_unique ha (hidx m).1 (hidx m).2 h1 h2
  let π : ℕ → X := fun m => σ (idx m) (x (idx m)) (m - a (idx m))
  have hπ : ∀ i m, a i ≤ m → m < a (i + 1) → π m = σ i (x i) (m - a i) := by
    intro i m h1 h2
    simp only [π, hidx_eq i m h1 h2]
  refine ⟨π, a, ?_, ha0, ha, ?_, ?_⟩
  · have h1 : a 0 < a (0 + 1) := ha (show (0:ℕ) < 0 + 1 by norm_num)
    rw [hπ 0 0 (by rw [ha0]) h1, ha0]
    exact hσ0 0 (x 0) (hPx 0)
  · intro m
    obtain ⟨h1, h2⟩ := hidx m
    generalize idx m = i at h1 h2
    have hl := has i
    by_cases hlt : m + 1 < a (i + 1)
    · rw [hπ i m h1 h2, hπ i (m + 1) (by omega) hlt]
      have : m + 1 - a i = (m - a i) + 1 := by omega
      rw [this]
      exact hR i (x i) (hPx i) _ (by omega)
    · have heq : m + 1 = a (i + 1) := by omega
      have h3 : a (i + 1) < a (i + 1 + 1) := ha (show i + 1 < i + 1 + 1 by omega)
      rw [hπ i m h1 h2, hπ (i + 1) (m + 1) (by omega) (by omega), heq, Nat.sub_self,
        hσ0 _ _ (hPx _), hxs]
      have : m - a i + 1 = len i (x i) := by omega
      have hR' := hR i (x i) (hPx i) (m - a i) (by omega)
      rwa [this] at hR'
  · intro i m h1 h2
    rw [hπ i m h1 h2]
    exact hT i (x i) (hPx i) _ (by have := has i; omega)

section Concrete2

variable {S Pi C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

/-- INTERNAL: every path of the extracted quotient from `g s` has a block-matched concrete
path from `s`. TEXLINE: text/ndbl.tex:209-223 -/
theorem exists_conc_path (O : SatOracle S) (hO : O.Exact) {M : LTS S Pi k} {g : S → C}
    (hbis : IsStutterBisim M (fun s t => g s = g t)) (ρ : ℕ → C)
    (hρ : IsPath (fun c d => (c, d) ∈ (Program.extract O M g).edges) ρ)
    (s : S) (hs : g s = ρ 0) :
    ∃ π : ℕ → S, IsPath M.trans π ∧ π 0 = s ∧ BlockMatched (fun s c => g s = c) π ρ := by
  have hseg : ∀ n x, g x = ρ n → ∃ len, 0 < len ∧ ∃ σ : ℕ → S, σ 0 = x ∧
      (∀ j < len, M.trans (σ j) (σ (j + 1))) ∧ (∀ j < len, g (σ j) = ρ n) ∧
        g (σ len) = ρ (n + 1) := by
    intro n x hx
    have he := (mem_extract_edges_iff O hO M g _ _).1 (hρ n)
    by_cases heq : ρ n = ρ (n + 1)
    · rcases he with ⟨hne, _⟩ | ⟨_, hno⟩
      · exact absurd heq hne
      · have : ∃ i, g (M.succ i x) = ρ n := by
          by_contra hc
          push_neg at hc
          exact hno ⟨x, hx, hc⟩
        obtain ⟨i, hi⟩ := this
        refine ⟨1, Nat.one_pos, fun j => if j = 0 then x else M.succ i x, rfl, ?_, ?_, ?_⟩
        · intro j hj
          have : j = 0 := by omega
          subst this
          exact ⟨i, by simp⟩
        · intro j hj
          have : j = 0 := by omega
          subst this
          simpa using hx
        · simp only [one_ne_zero, ↓reduceIte]
          rw [hi, heq]
    · rcases he with ⟨_, s', hs', i, hi⟩ | ⟨hc, _⟩
      · let π0 : ℕ → S := fun m => (M.succ i)^[m] s'
        have hπ0 : IsPath M.trans π0 := fun m =>
          ⟨i, (Function.iterate_succ_apply' (M.succ i) m s').symm⟩
        obtain ⟨π', hπ', hπ'0, a', b', ha'0, hb'0, ha', hb', hrel⟩ :=
          hbis.2.2 s' x (show g s' = g x by rw [hs', hx]) π0 hπ0 rfl
        have h01 : a' 0 < a' (0 + 1) := ha' (by norm_num)
        have h12 : a' (0 + 1) < a' (1 + 1) := ha' (by norm_num)
        have hb01 : b' 0 < b' (0 + 1) := hb' (by norm_num)
        have hb12 : b' (0 + 1) < b' (1 + 1) := hb' (by norm_num)
        have ha1 : a' (0 + 1) ≤ 1 := by
          by_contra hc
          have e0 := hrel 0 0 0 (by omega) (by omega) (by omega) (by omega)
          have e1 := hrel 0 1 0 (by omega) (by omega) (by omega) (by omega)
          apply heq
          rw [← hs', ← hi]
          exact e0.trans e1.symm
        refine ⟨b' (0 + 1), by omega, π', hπ'0, fun j _ => hπ' j, ?_, ?_⟩
        · intro j hj
          have := hrel 0 0 j (by omega) (by omega) (by omega) hj
          rw [← this]
          exact hs'
        · have := hrel 1 1 (b' (0 + 1)) (by omega) (by omega) le_rfl (by omega)
          rw [← this]
          exact hi
      · exact absurd hc heq
  obtain ⟨π, a, hπ0, ha0, ha, hπ, hT⟩ := concat_segments M.trans (fun n x => g x = ρ n)
    (fun n x => g x = ρ n) hseg s hs
  refine ⟨π, hπ, hπ0, a, id, ha0, rfl, ha, strictMono_id, ?_⟩
  intro i m n h1 h2 h3 h4
  simp only [id] at h3 h4
  have : n = i := by omega
  subst this
  exact hT n m h1 h2

end Concrete2

end Formalization3AbateCav25Bisim.Analysis.QuotientPreservation

/-- PAPER: target.tex:325 (second sentence of `experiment:quotient`); text/ndbl.tex:209-229;
text/prelims.tex:329-334. Proof-side owner for
`Formalization3AbateCav25Bisim.experiment_quotient_preserves`; its statement is fixed by the
proof charter. -/
theorem Formalization3AbateCav25Bisim.Analysis.experiment_quotient_preserves_proof (hprior : Prior)
    {S Pi Θ H C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : LTS S Pi k) (f : Θ → S → C) (r : H → S → S → ℕ) (θhat : Θ) (ηhat : C → H)
    (hLP : ∀ s t : S, f θhat s = f θhat t → M.label s = M.label t)
    (O : SatOracle S) (hO : O.Exact)
    (Q : FiniteQuotient C Pi) (hrun : Program.run O M f r θhat ηhat = some Q) :
    ∀ φ : StateF Pi,
      (SysSat M.trans M.label M.init φ ↔
        SysSat (fun c d : C => (c, d) ∈ Q.edges) (fun c : C => {p : Pi | Q.label c p = true})
          (fun c : C => c ∈ Q.initial) φ) := by
  intro φ
  have hbis := Formalization3AbateCav25Bisim.Analysis.experiment_quotient_bisim_proof hprior M f r θhat ηhat hLP O hO Q hrun
  have hQ : Q = Program.extract O M (f θhat) := by
    unfold Program.run at hrun
    split at hrun
    · exact (Option.some.inj hrun).symm
    · exact absurd hrun (by simp)
  subst hQ
  have hstate := QuotientPreservation.stateSat_iff_of_rel (rel := fun s c => f θhat s = c) (R1 := M.trans)
    (L1 := M.label) (R2 := fun c d => (c, d) ∈ (Program.extract O M (f θhat)).edges)
    (L2 := fun c => {p | (Program.extract O M (f θhat)).label c p = true})
    (by
      intro s c h
      subst h
      exact (QuotientPreservation.extract_label_eq O hO M (f θhat) hLP s).symm)
    (by
      intro s c h π hπ hπ0
      subst h
      obtain ⟨ρ, hρ, hρ0, hbm⟩ := QuotientPreservation.exists_quot_path O hO hbis π hπ
      exact ⟨ρ, hρ, by rw [hρ0, hπ0], hbm⟩)
    (by
      intro s c h ρ hρ hρ0
      exact QuotientPreservation.exists_conc_path O hO hbis ρ hρ s (by rw [h, hρ0]))
    φ
  constructor
  · intro hM c hc
    obtain ⟨s, hs, hsI⟩ := (QuotientPreservation.mem_extract_initial_iff O hO M (f θhat) c).1 hc
    exact (hstate s c hs).1 (hM s hsI)
  · intro hQ s hsI
    exact (hstate s (f θhat s) rfl).2
      (hQ (f θhat s) ((QuotientPreservation.mem_extract_initial_iff O hO M (f θhat) _).2 ⟨s, rfl, hsI⟩))

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `experiment_quotient_preserves_proof` closed from scratch (thm:divsens proved,
  not borrowed); rests on `experiment_quotient_bisim_proof` (part A) for divergence/edges
-/
