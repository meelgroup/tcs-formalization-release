import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel

/-!
# Restoration conjunct of Theorem `thm:calculating F_k`

This file proves that Algorithm 1 restores every one of the `n·(k+1)` catalytic registers
to its initial contents, for every `q` (composite and `q = 0` included), every stream `σ`
and every initial `τ` (`Catalytic-Streaming-Final-Version.tex:123, :142, :241, :253`).

Route. The proof works directly on the charged program `Program.run`, through the
phase-by-phase unfolding `Interface.finalState_eq` and the `rfl` value lemmas of
`Interface/Encoding.lean`. It does not go through `bridge_run`. Every lemma below
describes the catalytic memory `.cat` only, as a function of the input `.cat`:

* `cat_passView` — a forward pass with increment `δ` adds `δ · σ.count i` to slot
  `(i, 0)` and changes no other slot.
* `foldl_cat_pres` — a charged loop whose steps leave `.cat` alone leaves it alone; this
  covers `I_1^i`, `I_3^i` and their item loops (they write only `r_o`).
* `foldl_items_cat` — a sequential item loop over a duplicate-free list, whose body for
  item `i` rewrites only row `i` as a function of that row, rewrites every visited row.
* `foldl_aux_cat` — the register loop shared by `I_2^i` and `U^i`: each slot `(i, j+1)`
  is replaced by `h (old value) r_i (k − (j+1))`; slot `(i, 0)` is never written.
* `cat_itemsView_I2`, `cat_itemsView_U` — the effect of lines 4 and 7b.
* `run_cat_eq` — the composition of the eight phases. The key point (:241, :253) is that
  `U^i` runs right after the 3rd pass (`+1`), so it reads `r_i = τ_i + f_i`, the same value
  `I_2^i` read after the 1st pass.

`hprior` is unused.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Analysis.RestoresProof

open Arlib.Computation
open Formalization70KaplanEsa26Cataly.Model.Operations
open Formalization70KaplanEsa26Cataly.Program
open Formalization70KaplanEsa26Cataly.Interface

variable {n k q : ℕ}

/-- **Scan invariant on the catalytic memory.** A forward pass with increment `δ` adds
`δ · f_i` to every base register `(i, 0)` and changes no other catalytic slot.
PAPER: Catalytic-Streaming-Final-Version.tex:249, :251 (Algorithm 1 lines 3, 5; the effect of a pass is implicit there) -/
theorem cat_passView (δ : ZMod q) (σ : List (Fin n)) (s : State n k q) :
    (passView δ σ s).cat =
      fun p => if p.2 = 0 then s.cat p + δ * (σ.count p.1 : ZMod q) else s.cat p := by
  induction σ generalizing s with
  | nil => funext p; simp
  | cons x σ ih =>
    rw [passView_cons, ih]
    funext p
    obtain ⟨i, j⟩ := p
    simp only [cat_writeCat, Function.update_apply, Prod.mk.injEq, List.count_cons]
    by_cases hj : j = 0
    · subst hj
      by_cases hx : i = x
      · subst hx; simp; ring
      · have : (x == i) = false := by simpa [beq_iff_eq] using Ne.symm hx
        simp [hx, this]
    · simp [hj]

/-- A charged loop whose every step leaves the catalytic memory unchanged leaves it
unchanged.
INTERNAL: frame fact for `I_1^i`, `I_3^i` (which write only `r_o`) and their item loops.
TEXLINE: Catalytic-Streaming-Final-Version.tex:931-955 -/
theorem foldl_cat_pres {ι : Type} (body : State n k q → ι → Prog (State n k q))
    (h : ∀ s i, (body s i).val.cat = s.cat) (l : List ι) (s : State n k q) :
    (Charged.foldl body l s).val.cat = s.cat := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [Charged.val_foldl_cons, ih, h]

/-- Item loop over a duplicate-free list `l`: if `body i` rewrites only item `i`'s row,
by a function `F i` of that row, then the sequential loop rewrites every visited row by
`F`.
INTERNAL: the frame/commutation fact behind "run the Powering Lemma in parallel for each
item" (the paper does not state it), on the catalytic memory only.
TEXLINE: Catalytic-Streaming-Final-Version.tex:233-241 -/
theorem foldl_items_cat (body : Fin n → State n k q → Prog (State n k q))
    (F : Fin n → (Fin (k+1) → ZMod q) → Fin (k+1) → ZMod q)
    (hcat : ∀ i s, (body i s).val.cat =
      fun p => if p.1 = i then F i (fun j => s.cat (i, j)) p.2 else s.cat p)
    (l : List (Fin n)) (hl : l.Nodup) (s : State n k q) :
    (Charged.foldl (fun s i => body i s) l s).val.cat =
      fun p => if p.1 ∈ l then F p.1 (fun j => s.cat (p.1, j)) p.2 else s.cat p := by
  induction l generalizing s with
  | nil => funext p; simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [Charged.val_foldl_cons, ih hl.2 (body a s).val]
    have hrow : ∀ i, i ≠ a → (fun j => (body a s).val.cat (i, j)) = (fun j => s.cat (i, j)) := by
      intro i hi; funext j; rw [hcat]; simp [hi]
    funext p
    by_cases hp : p.1 = a
    · have hpl : p.1 ∉ l := hp ▸ hl.1
      rw [if_neg hpl, if_pos (List.mem_cons.2 (Or.inl hp)), hcat]
      obtain ⟨i, j⟩ := p
      simp only at hp; subst hp
      simp
    · by_cases hpl : p.1 ∈ l
      · rw [if_pos hpl, if_pos (List.mem_cons.2 (Or.inr hpl)), hrow p.1 hp]
      · rw [if_neg hpl, if_neg (by simp [hp, hpl]), hcat]
        simp [hp]

/-- `∀ i ∈ [n], run body i`, on the catalytic memory: the pointwise per-row update.
INTERNAL: the offline-loop decomposition for Algorithm 1 lines 4 and 7b.
TEXLINE: Catalytic-Streaming-Final-Version.tex:233-241, :248-253 -/
theorem itemsView_cat (body : Fin n → State n k q → Prog (State n k q))
    (F : Fin n → (Fin (k+1) → ZMod q) → Fin (k+1) → ZMod q)
    (hcat : ∀ i s, (body i s).val.cat =
      fun p => if p.1 = i then F i (fun j => s.cat (i, j)) p.2 else s.cat p)
    (s : State n k q) :
    (itemsView body s).cat = fun p => F p.1 (fun j => s.cat (p.1, j)) p.2 := by
  show (Charged.foldl (fun s i => body i s) (List.finRange n) s).val.cat = _
  rw [foldl_items_cat body F hcat _ (List.nodup_finRange n) s]
  funext p; simp [List.mem_finRange]

/-- The register loop shared by `I_2^i` and `U^i`, over a duplicate-free list of inner
indices: each visited slot `(i, j+1)` becomes `h (old value) r_i (k-(j+1))`, and `r_i` is
never written.
INTERNAL: induction for `cat_I2` and `cat_U`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:931-955, :253 -/
theorem foldl_aux_cat (i : Fin n) (h : ZMod q → ZMod q → ℕ → ZMod q)
    (body : State n k q → Fin k → Prog (State n k q))
    (hb : ∀ s j, (body s j).val.cat = Function.update s.cat (i, j.succ)
      (h (s.cat (i, j.succ)) (s.cat (i, 0)) (k - (j.val + 1))))
    (l : List (Fin k)) (hl : l.Nodup) (s : State n k q) :
    (Charged.foldl body l s).val.cat =
      fun p => if ∃ j ∈ l, p = (i, j.succ) then h (s.cat p) (s.cat (i, 0)) (k - p.2.val)
        else s.cat p := by
  induction l generalizing s with
  | nil => funext p; simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [Charged.val_foldl_cons, ih hl.2, hb]
    have h0 : Function.update s.cat (i, a.succ)
        (h (s.cat (i, a.succ)) (s.cat (i, 0)) (k - (a.val + 1))) (i, 0) = s.cat (i, 0) := by
      simp [(Fin.succ_ne_zero a).symm]
    rw [h0]
    funext p
    by_cases hp : p = (i, a.succ)
    · subst hp
      have hn : ¬ ∃ j ∈ l, ((i, a.succ) : CatReg n k) = (i, j.succ) := by
        rintro ⟨j, hj, hj'⟩
        simp only [Prod.mk.injEq, Fin.succ_inj, true_and] at hj'
        exact hl.1 (hj' ▸ hj)
      rw [if_neg hn, if_pos ⟨a, List.mem_cons_self, rfl⟩]
      simp
    · have he : (∃ j ∈ a :: l, p = (i, j.succ)) ↔ ∃ j ∈ l, p = (i, j.succ) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases List.mem_cons.1 hj with h | h
          · exact absurd (h ▸ rfl) hp
          · exact ⟨j, h, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
      have hs : Function.update s.cat (i, a.succ)
          (h (s.cat (i, a.succ)) (s.cat (i, 0)) (k - (a.val + 1))) p = s.cat p := by
        simp [hp]
      simp only [he, hs]

/-- The register loop of item `i` over all inner indices `j ∈ [1..k]`, in row form.
INTERNAL: row form of `foldl_aux_cat` over `List.finRange k`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:931-955, :253 -/
theorem forEachAux_cat (i : Fin n) (h : ZMod q → ZMod q → ℕ → ZMod q)
    (body : Fin k → State n k q → Prog (State n k q))
    (hb : ∀ j s, (body j s).val.cat = Function.update s.cat (i, j.succ)
      (h (s.cat (i, j.succ)) (s.cat (i, 0)) (k - (j.val + 1))))
    (s : State n k q) :
    (forEachAux body s).val.cat = fun p => if p.1 = i then
        (if p.2 = 0 then s.cat (i, 0) else h (s.cat (i, p.2)) (s.cat (i, 0)) (k - p.2.val))
        else s.cat p := by
  show (Charged.foldl (fun s j => body j s) (List.finRange k) s).val.cat = _
  rw [foldl_aux_cat i h (fun s j => body j s) (fun s j => hb j s) _ (List.nodup_finRange k)]
  funext ⟨a, b⟩
  by_cases ha : a = i
  · subst ha
    refine Fin.cases ?_ (fun j => ?_) b
    · have : ¬ ∃ j ∈ List.finRange k, ((a, 0) : CatReg n k) = (a, j.succ) := by
        rintro ⟨j, -, hj⟩
        simp only [Prod.mk.injEq, true_and] at hj
        exact Fin.succ_ne_zero j hj.symm
      rw [if_neg this]; simp
    · have : ∃ j' ∈ List.finRange k, ((a, j.succ) : CatReg n k) = (a, j'.succ) :=
        ⟨j, List.mem_finRange j, rfl⟩
      rw [if_pos this]; simp [Fin.succ_ne_zero]
  · have : ¬ ∃ j ∈ List.finRange k, ((a, b) : CatReg n k) = (i, j.succ) := by
      rintro ⟨j, -, hj⟩
      simp only [Prod.mk.injEq] at hj
      exact ha hj.1
    rw [if_neg this]; simp [ha]

/-- Line 2: `∀ i, I_1^i` leaves the catalytic memory unchanged.
PAPER: Catalytic-Streaming-Final-Version.tex:931-955 (Algorithm 2 line 1 writes only r_o), :248 -/
theorem cat_itemsView_I1 (s : State n k q) : (itemsView I1 s).cat = s.cat := by
  show (Charged.foldl (fun s i => I1 i s) (List.finRange n) s).val.cat = _
  refine foldl_cat_pres _ (fun s i => ?_) _ _
  rw [I1_eq]
  exact foldl_cat_pres _ (fun s j => by simp [I1Step]) _ _

/-- Line 6: `∀ i, I_3^i` leaves the catalytic memory unchanged.
PAPER: Catalytic-Streaming-Final-Version.tex:931-955 (Algorithm 2 line 6 writes only r_o), :252 -/
theorem cat_itemsView_I3 (s : State n k q) : (itemsView I3 s).cat = s.cat := by
  show (Charged.foldl (fun s i => I3 i s) (List.finRange n) s).val.cat = _
  refine foldl_cat_pres _ (fun s i => ?_) _ _
  rw [I3_eq]
  exact foldl_cat_pres _ (fun s j => by simp [I3Step]) _ _

/-- Line 4: `∀ i, I_2^i` maps `r_{i,j} ↦ r_{i,j} − r_i^{k−j}` for `j ∈ [1..k]` and leaves
every `r_i` unchanged.
PAPER: Catalytic-Streaming-Final-Version.tex:931-955 (Algorithm 2 line 3), :250 -/
theorem cat_itemsView_I2 (s : State n k q) :
    (itemsView I2 s).cat = fun p => if p.2 = 0 then s.cat p
      else s.cat p - s.cat (p.1, 0) ^ (k - p.2.val) := by
  rw [itemsView_cat I2 (fun _ row j => if j = 0 then row 0 else row j - row 0 ^ (k - j.val))]
  · funext ⟨a, b⟩; by_cases hb : b = 0 <;> simp [hb]
  · intro i s
    rw [I2_val, I2Tail, cat_writeOut,
      forEachAux_cat i (fun x y e => x - y ^ e) (I2Body i) (fun j s => by simp [I2Step])]

/-- Line 7b: `∀ i, U^i` maps `r_{i,j} ↦ r_{i,j} + r_i^{k−j}` for `j ∈ [1..k]` and leaves
every `r_i` unchanged.
PAPER: Catalytic-Streaming-Final-Version.tex:253 (Algorithm 1 line 7, inverse of I_2's register part) -/
theorem cat_itemsView_U (s : State n k q) :
    (itemsView U s).cat = fun p => if p.2 = 0 then s.cat p
      else s.cat p + s.cat (p.1, 0) ^ (k - p.2.val) := by
  rw [itemsView_cat U (fun _ row j => if j = 0 then row 0 else row j + row 0 ^ (k - j.val))]
  · funext ⟨a, b⟩; by_cases hb : b = 0 <;> simp [hb]
  · intro i s
    rw [U_eq, forEachAux_cat i (fun x y e => x + y ^ e) (UBody i) (fun j s => by simp [UStep])]

/-- **Restoration.** For every stream and every initial catalytic content `τ`, Algorithm 1
ends with every catalytic register holding its initial value.
PAPER: Catalytic-Streaming-Final-Version.tex:241, :253 (line 7 restores r_i and r_{i,j}); Definition :142 -/
theorem run_cat_eq (σ : List (Fin n)) (τ : CatMem n k q) :
    (finalState n k q σ τ).cat = τ := by
  rw [finalState_eq]
  simp only [cat_passView, cat_itemsView_U, cat_itemsView_I3, cat_itemsView_I2,
    cat_itemsView_I1, cat_initState]
  funext ⟨i, j⟩
  by_cases hj : j = 0 <;> simp [hj]

end Formalization70KaplanEsa26Cataly.Analysis.RestoresProof

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_restores`; its statement is fixed by the proof charter.
PAPER: Catalytic-Streaming-Final-Version.tex:123, :142, :241, :253 (all catalytic registers restored) -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_restores_owner (hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) : (Program.run n k q σ τ).val.cat = τ := by
  rw [Interface.run_val_cat]
  exact RestoresProof.run_cat_eq σ τ

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · owner closed directly from `Interface/Encoding.lean` (no `bridge_run`); axioms: propext, Classical.choice, Quot.sound
-/
