import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Output conjunct of Theorem `thm:calculating F_k`

This file proves that Algorithm 1 returns `r_o = F_k(σ)` in `ZMod q`, for every `q`
(composite and `q = 0` included), every stream `σ` and every initial catalytic content
`τ` (`Catalytic-Streaming-Final-Version.tex:206-210`, proof :232-242).

Route. `bridge_run` (Interface/ProgramModel.lean) identifies `(cat, out)` of the charged
`Program.run` with the pure `Interface.Pseudocode.run`. Everything below is about the
pseudocode:

* `pass_spec` — a forward pass adds `δ · σ.count i` to slot `(i, 0)` only.
* `forEachItem_local` — the sequential item loop equals the pointwise per-item update, with
  `r_o` increased by a sum over items. This is the frame fact behind the paper's phrase
  "run in parallel for each item", which the paper does not state.
* `powI1_spec`, `powI2_spec`, `powI3_spec`, `uncompute_out` — the per-item programs of
  Algorithm 2, stated from an arbitrary state, with additive effect on `r_o`.
* `binom_neg_shift` — the binomial cancellation of Appendix A (:978-981), over any
  commutative ring. It is proved from Mathlib's `add_pow`, not assumed.
* `pseudo_run_out` — the composition of the eight phases.

Departures from the paper: the per-item programs are stated for arbitrary ring elements
`f = σ.count i` (the Powering Lemma says `f ∈ [n]`, but `f_i ≤ m`), and they add to `r_o`
rather than assign it (the `n` instances share `r_o`). `hprior` is unused.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Analysis.OutputProof

open Formalization70KaplanEsa26Cataly.Interface.Pseudocode
open Finset

variable {n k q : ℕ}

/-- **Scan invariant.** A forward pass with increment `δ` adds `δ · f_i` to every base
register `(i, 0)` and changes no other slot and not `r_o`, from any starting state.
PAPER: Catalytic-Streaming-Final-Version.tex:249, :251 (Algorithm 1 lines 3, 5; the effect of a pass is implicit there) -/
theorem pass_spec (δ : ZMod q) (σ : List (Fin n)) (s : PState n k q) :
    (pass δ σ s).cat = (fun p => if p.2 = 0 then s.cat p + δ * (σ.count p.1 : ZMod q)
      else s.cat p) ∧ (pass δ σ s).out = s.out := by
  induction σ generalizing s with
  | nil => refine ⟨?_, rfl⟩; funext p; simp [pass]
  | cons x σ ih =>
    obtain ⟨h1, h2⟩ := ih (passStep δ x s)
    refine ⟨?_, h2⟩
    show (pass δ σ (passStep δ x s)).cat = _
    rw [h1]
    funext p
    obtain ⟨i, j⟩ := p
    simp only [passStep, setCat, Function.update_apply, Prod.mk.injEq, List.count_cons]
    by_cases hj : j = 0
    · subst hj
      by_cases hx : i = x
      · subst hx; simp; ring
      · have : (x == i) = false := by simpa [beq_iff_eq] using Ne.symm hx
        simp [hx, this]
    · simp [hj]

/-- Item loop over a duplicate-free list `l`: if `body i` rewrites only item `i`'s row,
by a function `F i` of that row, and adds `G i (row)` to `r_o`, then the sequential loop
rewrites every visited row by `F` and adds the sum of the `G`s.
INTERNAL: the frame/commutation fact behind "run the Powering Lemma in parallel for each
item" (the paper does not state it).
TEXLINE: Catalytic-Streaming-Final-Version.tex:233-241 -/
theorem foldl_items_local (body : Fin n → PState n k q → PState n k q)
    (F : Fin n → (Fin (k+1) → ZMod q) → Fin (k+1) → ZMod q)
    (G : Fin n → (Fin (k+1) → ZMod q) → ZMod q)
    (hcat : ∀ i s, (body i s).cat =
      fun p => if p.1 = i then F i (fun j => s.cat (i, j)) p.2 else s.cat p)
    (hout : ∀ i s, (body i s).out = s.out + G i (fun j => s.cat (i, j)))
    (l : List (Fin n)) (hl : l.Nodup) (s : PState n k q) :
    (l.foldl (fun s i => body i s) s).cat =
      (fun p => if p.1 ∈ l then F p.1 (fun j => s.cat (p.1, j)) p.2 else s.cat p) ∧
    (l.foldl (fun s i => body i s) s).out =
      s.out + (l.map (fun i => G i (fun j => s.cat (i, j)))).sum := by
  induction l generalizing s with
  | nil => exact ⟨by funext p; simp, by simp⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨h1, h2⟩ := ih hl.2 (body a s)
    have hrow : ∀ i, i ≠ a → (fun j => (body a s).cat (i, j)) = (fun j => s.cat (i, j)) := by
      intro i hi; funext j; rw [hcat]; simp [hi]
    refine ⟨?_, ?_⟩
    · rw [List.foldl_cons, h1]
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
    · rw [List.foldl_cons, h2, hout, List.map_cons, List.sum_cons, add_assoc]
      congr 2
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      rw [hrow i (fun h => hl.1 (h ▸ hi))]

/-- `∀ i ∈ [n], run body i` (sequential over `List.finRange n`) equals the pointwise
per-item update, with `r_o` incremented by `∑ i, G i (row i)`.
INTERNAL: the offline-loop decomposition lemma for Algorithm 1 lines 2, 4, 6.
TEXLINE: Catalytic-Streaming-Final-Version.tex:233-241, :248-252 -/
theorem forEachItem_local (body : Fin n → PState n k q → PState n k q)
    (F : Fin n → (Fin (k+1) → ZMod q) → Fin (k+1) → ZMod q)
    (G : Fin n → (Fin (k+1) → ZMod q) → ZMod q)
    (hcat : ∀ i s, (body i s).cat =
      fun p => if p.1 = i then F i (fun j => s.cat (i, j)) p.2 else s.cat p)
    (hout : ∀ i s, (body i s).out = s.out + G i (fun j => s.cat (i, j)))
    (s : PState n k q) :
    (forEachItem body s).cat = (fun p => F p.1 (fun j => s.cat (p.1, j)) p.2) ∧
    (forEachItem body s).out = s.out + ∑ i, G i (fun j => s.cat (i, j)) := by
  obtain ⟨h1, h2⟩ := foldl_items_local body F G hcat hout _ (List.nodup_finRange n) s
  refine ⟨?_, ?_⟩
  · rw [forEachItem, h1]; funext p; simp [List.mem_finRange]
  · rw [forEachItem, h2, Fin.sum_univ_def]

/-- An item loop whose bodies do not touch `r_o` does not change `r_o`.
INTERNAL: used for the uncompute phase of line 7, which runs "without changing `r_o`".
TEXLINE: Catalytic-Streaming-Final-Version.tex:253 -/
theorem forEachItem_out_of_out (body : Fin n → PState n k q → PState n k q)
    (hout : ∀ i s, (body i s).out = s.out) (s : PState n k q) :
    (forEachItem body s).out = s.out := by
  unfold forEachItem
  generalize List.finRange n = l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hout]

/-- An inner loop whose steps leave the catalytic memory alone and add `g j cat` to `r_o`.
INTERNAL: shared induction for `I_1^i` and `I_3^i`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:931-955 -/
theorem foldl_aux_out (body : Fin k → PState n k q → PState n k q)
    (g : Fin k → CatMem n k q → ZMod q)
    (hcat : ∀ j s, (body j s).cat = s.cat) (hout : ∀ j s, (body j s).out = s.out + g j s.cat)
    (l : List (Fin k)) (s : PState n k q) :
    (l.foldl (fun s j => body j s) s).cat = s.cat ∧
    (l.foldl (fun s j => body j s) s).out = s.out + (l.map (fun j => g j s.cat)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (body a s)
    rw [List.foldl_cons, h1, h2, hcat, hout, List.map_cons, List.sum_cons, add_assoc]
    exact ⟨rfl, rfl⟩

/-- `I_1^i` leaves the catalytic memory unchanged and adds
`∑_{j=1}^k c_j · r_{i,j} · r_i^j` to `r_o`.
PAPER: Catalytic-Streaming-Final-Version.tex:931-955 (Algorithm 2 line 1), used in :958-986 -/
theorem powI1_spec (i : Fin n) (s : PState n k q) :
    (powI1 i s).cat = s.cat ∧ (powI1 i s).out = s.out +
      ∑ j : Fin k, coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1) := by
  obtain ⟨h1, h2⟩ := foldl_aux_out (n := n) (q := q)
    (fun j s => setOut s (s.out + coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1)))
    (fun j c => coeff q k (j.val + 1) * c (i, j.succ) * c (i, 0) ^ (j.val + 1))
    (fun _ _ => rfl) (fun _ _ => rfl) (List.finRange k) s
  exact ⟨h1, by rw [powI1, forEachAux, h2, Fin.sum_univ_def]⟩

/-- `I_3^i` leaves the catalytic memory unchanged and subtracts
`∑_{j=1}^k c_j · r_{i,j} · r_i^j` from `r_o`.
PAPER: Catalytic-Streaming-Final-Version.tex:931-955 (Algorithm 2 line 6), used in :958-986 -/
theorem powI3_spec (i : Fin n) (s : PState n k q) :
    (powI3 i s).cat = s.cat ∧ (powI3 i s).out = s.out -
      ∑ j : Fin k, coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1) := by
  obtain ⟨h1, h2⟩ := foldl_aux_out (n := n) (q := q)
    (fun j s => setOut s (s.out - coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1)))
    (fun j c => -(coeff q k (j.val + 1) * c (i, j.succ) * c (i, 0) ^ (j.val + 1)))
    (fun _ _ => rfl) (fun _ _ => sub_eq_add_neg _ _) (List.finRange k) s
  refine ⟨h1, ?_⟩
  rw [powI3, forEachAux, h2, sub_eq_add_neg, ← Fin.sum_univ_def, Finset.sum_neg_distrib]

/-- The register loop of `I_2^i` over a duplicate-free list of inner indices: each visited
slot `(i, j+1)` loses `r_i^{k-(j+1)}`; `r_i` is never written, and `r_o` is untouched.
INTERNAL: induction step for `powI2_spec`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:931-955 -/
theorem foldl_I2_aux (i : Fin n) (l : List (Fin k)) (hl : l.Nodup) (s : PState n k q) :
    (l.foldl (fun s j => setCat s (i, j.succ)
        (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) s).cat =
      (fun p => if ∃ j ∈ l, p = (i, j.succ) then s.cat p - s.cat (i, 0) ^ (k - p.2.val)
        else s.cat p) ∧
    (l.foldl (fun s j => setCat s (i, j.succ)
        (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) s).out = s.out := by
  induction l generalizing s with
  | nil => exact ⟨by funext p; simp, rfl⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨h1, h2⟩ := ih hl.2 _
    refine ⟨?_, by rw [List.foldl_cons, h2]; rfl⟩
    rw [List.foldl_cons, h1]
    have h0 : (setCat s (i, a.succ) (s.cat (i, a.succ) - s.cat (i, 0) ^ (k - (a.val + 1)))).cat
        (i, 0) = s.cat (i, 0) := by
      simp [setCat, (Fin.succ_ne_zero a).symm]
    rw [h0]
    funext p
    by_cases hp : p = (i, a.succ)
    · subst hp
      have hn : ¬ ∃ j ∈ l, ((i, a.succ) : CatReg n k) = (i, j.succ) := by
        rintro ⟨j, hj, hj'⟩
        simp only [Prod.mk.injEq, Fin.succ_inj, true_and] at hj'
        exact hl.1 (hj' ▸ hj)
      rw [if_neg hn, if_pos ⟨a, List.mem_cons_self, rfl⟩]
      simp [setCat]
    · have he : (∃ j ∈ a :: l, p = (i, j.succ)) ↔ ∃ j ∈ l, p = (i, j.succ) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases List.mem_cons.1 hj with h | h
          · exact absurd (h ▸ rfl) hp
          · exact ⟨j, h, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_cons_of_mem _ hj, rfl⟩
      have hs : (setCat s (i, a.succ) (s.cat (i, a.succ) - s.cat (i, 0) ^ (k - (a.val + 1)))).cat
          p = s.cat p := by simp [setCat, hp]
      simp only [he, hs]

/-- `I_2^i`: `r_i` is unchanged, `r_{i,j} ↦ r_{i,j} − r_i^{k−j}` for `j ∈ [1..k]`, other
items are untouched, and `r_o` gains `r_i^k`.
PAPER: Catalytic-Streaming-Final-Version.tex:931-955 (Algorithm 2 lines 3-4), used in :958-986 -/
theorem powI2_spec (i : Fin n) (s : PState n k q) :
    (powI2 i s).cat = (fun p => if p.1 = i then
        (if p.2 = 0 then s.cat (i, 0) else s.cat (i, p.2) - s.cat (i, 0) ^ (k - p.2.val))
        else s.cat p) ∧
    (powI2 i s).out = s.out + s.cat (i, 0) ^ k := by
  obtain ⟨h1, h2⟩ := foldl_I2_aux i (List.finRange k) (List.nodup_finRange k) s
  have hc : (forEachAux (fun j s => setCat s (i, j.succ)
      (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) s).cat =
      (fun p => if p.1 = i then
        (if p.2 = 0 then s.cat (i, 0) else s.cat (i, p.2) - s.cat (i, 0) ^ (k - p.2.val))
        else s.cat p) := by
    rw [forEachAux, h1]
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
  have hc0 : (forEachAux (fun j s => setCat s (i, j.succ)
      (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) s).cat (i, 0) = s.cat (i, 0) := by
    rw [hc]; simp
  refine ⟨?_, ?_⟩
  · show (forEachAux _ s).cat = _
    exact hc
  · show (forEachAux _ s).out + (forEachAux _ s).cat (i, 0) ^ k = _
    rw [hc0]
    rw [forEachAux, h2]

/-- `U^i` does not change `r_o`.
PAPER: Catalytic-Streaming-Final-Version.tex:253 (line 7, "without changing r_o") -/
theorem uncompute_out (i : Fin n) (s : PState n k q) : (uncompute i s).out = s.out := by
  unfold uncompute forEachAux
  generalize List.finRange k = l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

/-- **Binomial cancellation of the Powering Lemma**, over any commutative ring:
`a^k + ∑_{j=1}^k (-1)^j C(k,j) a^{k-j} b^j = (a − b)^k`. With `a = τ + f`, `b = τ` this is
`(τ+f)^k + ∑_j c_j τ^j (τ+f)^{k-j} = f^k`.
PAPER: Catalytic-Streaming-Final-Version.tex:978-981 -/
theorem binom_neg_shift {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    a ^ k + ∑ j : Fin k, ((-1 : R) ^ (j.val + 1) * (k.choose (j.val + 1) : R)) *
      a ^ (k - (j.val + 1)) * b ^ (j.val + 1) = (a - b) ^ k := by
  rw [sub_eq_neg_add, add_pow, Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
    (fun j => ((-1 : R) ^ (j + 1) * (k.choose (j + 1) : R)) * a ^ (k - (j + 1)) * b ^ (j + 1))]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [neg_pow]; ring
  · simp

/-- Per-item contribution to `r_o` after line 6: `I_1` contributes `A`, `I_2` contributes
`(b+f)^k`, and `I_3` subtracts `∑_j c_j (t_j − (b+f)^{k−j}) b^j`; the total is `f^k`.
PAPER: Catalytic-Streaming-Final-Version.tex:958-986 (Powering Lemma correctness: r_o = f^k) -/
theorem item_out_algebra (k : ℕ) (A b f : ZMod q) (t : Fin k → ZMod q)
    (hA : A = ∑ j : Fin k, coeff q k (j.val + 1) * t j * b ^ (j.val + 1)) :
    A + (b + f) ^ k + -(∑ j : Fin k, coeff q k (j.val + 1) *
      (t j - (b + f) ^ (k - (j.val + 1))) * b ^ (j.val + 1)) = f ^ k := by
  have hS : (∑ j : Fin k, coeff q k (j.val + 1) *
      (t j - (b + f) ^ (k - (j.val + 1))) * b ^ (j.val + 1)) =
      A - ∑ j : Fin k, ((-1 : ZMod q) ^ (j.val + 1) * (k.choose (j.val + 1) : ZMod q)) *
        (b + f) ^ (k - (j.val + 1)) * b ^ (j.val + 1) := by
    rw [hA, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [coeff]; ring
  have hf : f = (b + f) - b := by ring
  conv_rhs => rw [hf, ← binom_neg_shift k (b + f) b]
  rw [hS]; ring

/-- **Output of Algorithm 1 (pseudocode form).** For every stream and every initial
catalytic content, the returned `r_o` is `F_k(σ)` in `ZMod q`, for every `q`.
PAPER: Catalytic-Streaming-Final-Version.tex:206-210, proof :232-242 -/
theorem pseudo_run_out (σ : List (Fin n)) (τ : CatMem n k q) :
    (run n k q σ τ).out = (Fk k σ : ZMod q) := by
  -- line 2: ∀ i, I_1^i
  obtain ⟨c1, o1⟩ := forEachItem_local (powI1 (k := k) (q := q)) (fun _ row => row)
    (fun i row => ∑ j : Fin k, coeff q k (j.val + 1) * row j.succ * row 0 ^ (j.val + 1))
    (fun i s => by
      rw [(powI1_spec i s).1]; funext ⟨a, b⟩; by_cases h : a = i <;> simp [h])
    (fun i s => (powI1_spec i s).2) (initState τ)
  set s1 := forEachItem powI1 (initState τ) with hs1
  -- line 3: 1st pass
  obtain ⟨c2, o2⟩ := pass_spec (1 : ZMod q) σ s1
  set s2 := pass 1 σ s1 with hs2
  -- line 4: ∀ i, I_2^i
  obtain ⟨c3, o3⟩ := forEachItem_local (powI2 (k := k) (q := q))
    (fun _ row j => if j = 0 then row 0 else row j - row 0 ^ (k - j.val))
    (fun _ row => row 0 ^ k)
    (fun i s => by rw [(powI2_spec i s).1])
    (fun i s => (powI2_spec i s).2) s2
  set s3 := forEachItem powI2 s2 with hs3
  -- line 5: 2nd pass
  obtain ⟨c4, o4⟩ := pass_spec (-1 : ZMod q) σ s3
  set s4 := pass (-1) σ s3 with hs4
  -- line 6: ∀ i, I_3^i
  obtain ⟨-, o5⟩ := forEachItem_local (powI3 (k := k) (q := q)) (fun _ row => row)
    (fun i row => -(∑ j : Fin k, coeff q k (j.val + 1) * row j.succ * row 0 ^ (j.val + 1)))
    (fun i s => by
      rw [(powI3_spec i s).1]; funext ⟨a, b⟩; by_cases h : a = i <;> simp [h])
    (fun i s => by rw [(powI3_spec i s).2, sub_eq_add_neg]) s4
  set s5 := forEachItem powI3 s4 with hs5
  -- line 7: neither pass nor U changes r_o
  have hfin : (run n k q σ τ).out = s5.out := by
    show (pass (-1) σ (forEachItem uncompute (pass 1 σ s5))).out = s5.out
    rw [(pass_spec _ _ _).2, forEachItem_out_of_out _ uncompute_out, (pass_spec _ _ _).2]
  -- register values read by I_3
  have h40 : ∀ i, s4.cat (i, 0) = τ (i, 0) := by
    intro i; rw [c4, c3, c2, c1]; simp [initState]
  have h4j : ∀ (i : Fin n) (j : Fin k), s4.cat (i, j.succ) =
      τ (i, j.succ) - (τ (i, 0) + (σ.count i : ZMod q)) ^ (k - (j.val + 1)) := by
    intro i j; rw [c4, c3, c2, c1]; simp [Fin.succ_ne_zero, initState]
  have h20 : ∀ i, s2.cat (i, 0) = τ (i, 0) + (σ.count i : ZMod q) := by
    intro i; rw [c2, c1]; simp [initState]
  rw [hfin, o5, o4, o3, o2, o1]
  simp only [h40, h4j, h20]
  simp only [initState, zero_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Fk]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  exact item_out_algebra k _ _ _ (fun j => τ (i, j.succ)) rfl

end Formalization70KaplanEsa26Cataly.Analysis.OutputProof

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_output`; its statement is fixed by the proof charter.
PAPER: Catalytic-Streaming-Final-Version.tex:206-210 (output r_o = F_k(σ) over any Z_q), proof :232-242 -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_output_owner (hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) : (Program.run n k q σ τ).val.out = (Fk k σ : ZMod q) := by
  have h := congrArg Interface.Pseudocode.PState.out (bridge_run σ τ)
  exact h.trans (OutputProof.pseudo_run_out σ τ)

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · owner closed via `bridge_run` and the pseudocode lemmas above; no open obligations added
-/
