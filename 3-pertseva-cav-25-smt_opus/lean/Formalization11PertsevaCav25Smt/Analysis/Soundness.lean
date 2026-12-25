import Formalization11PertsevaCav25Smt.Model.Prelude
import Formalization11PertsevaCav25Smt.Model.Prior
import Formalization11PertsevaCav25Smt.Meta.ModelClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Maps

/-!
# Soundness of the refutation calculus (`thm:soundness`)

This file proves that the root of a closed derivation tree is unsatisfiable
(`soundness_of_closed`), following the paper's proof
(apendix_material/soundness_and_termination.tex:6-29): local soundness of each
of the eleven rules (`step_sound`), then induction over the tree.

The local soundness facts the paper attributes to background results are all
proved here, not assumed (`Prior` is unused):

* interval arithmetic (`calcBds_sound`, via sign-aware monotonicity of the
  extended product `XInt.mul`), intersection and the inward-rounded
  `-(1/a)·I` of ConstrBds (`negDivRound_mem`);
* ideals: every element of `I_∞(⟦R⟧)` vanishes at a common zero of `R`, and every
  element of `I_n(⟦R⟧)` vanishes mod `n` at a common zero mod `n` of `R`
  (`inIdeal_none_eval`, `inIdeal_some_eval`);
* `smod`/`simp_n` preserve residues mod `n` (`simpConst_eval_cast`,
  `isSimp_eval_cast`);
* the lifting arithmetic: `n ∣ v` and `|v| ≤ n-1` give `v = 0`; `n ∣ v` and
  `1-2n ≤ v ≤ 2n-1` give `v ∈ {-n, 0, n}`; for prime `n`, `n ∣ s(s-1)` gives
  `n ∣ s` or `n ∣ s-1` (through the field `ZMod n`).
-/

namespace Formalization11PertsevaCav25Smt
namespace Analysis

/-! ### Extended integers -/

namespace XIntAux

/-- INTERNAL: case analysis on an extended integer (`⊥`, `⊤` or finite). -/
@[elab_as_elim]
theorem cases' {P : XInt → Prop} (hb : P ⊥) (ht : P ⊤) (hf : ∀ z : ℤ, P (z : XInt)) :
    ∀ x, P x
  | none => hb
  | some none => ht
  | some (some z) => hf z

/-- INTERNAL: order on finite endpoints is the order of `ℤ`. -/
@[simp] theorem fin_le_fin (x y : ℤ) : (x : XInt) ≤ (y : XInt) ↔ x ≤ y := by simp [XInt.fin]
/-- INTERNAL: strict order on finite endpoints is the order of `ℤ`. -/
@[simp] theorem fin_lt_fin (x y : ℤ) : (x : XInt) < (y : XInt) ↔ x < y := by simp [XInt.fin]
/-- INTERNAL: `+∞` is above every finite endpoint. -/
@[simp] theorem top_not_le_fin (x : ℤ) : ¬ (⊤ : XInt) ≤ (x : XInt) := by simp [XInt.fin]
/-- INTERNAL: `-∞` is below every finite endpoint. -/
@[simp] theorem fin_not_le_bot (x : ℤ) : ¬ (x : XInt) ≤ ⊥ := by simp [XInt.fin]
/-- INTERNAL: `+∞ ≰ -∞`. -/
@[simp] theorem top_not_le_bot : ¬ (⊤ : XInt) ≤ ⊥ := by simp
/-- INTERNAL: a finite endpoint is not `+∞`. -/
@[simp] theorem fin_ne_top (x : ℤ) : (x : XInt) ≠ ⊤ := by simp [XInt.fin]
/-- INTERNAL: a finite endpoint is not `-∞`. -/
@[simp] theorem fin_ne_bot (x : ℤ) : (x : XInt) ≠ ⊥ := by simp [XInt.fin]
/-- INTERNAL: the finite embedding is additive. -/
theorem fin_add (x y : ℤ) : ((x + y : ℤ) : XInt) = (x : XInt) + (y : XInt) := rfl

/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_bb : XInt.mul ⊥ ⊥ = ⊤ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_bt : XInt.mul ⊥ ⊤ = ⊥ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_tb : XInt.mul ⊤ ⊥ = ⊥ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_tt : XInt.mul ⊤ ⊤ = ⊤ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_bf (y : ℤ) : XInt.mul ⊥ (y : XInt) =
    if 0 < y then ⊥ else if y = 0 then ((0 : ℤ) : XInt) else ⊤ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_tf (y : ℤ) : XInt.mul ⊤ (y : XInt) =
    if 0 < y then ⊤ else if y = 0 then ((0 : ℤ) : XInt) else ⊥ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_ft (x : ℤ) : XInt.mul (x : XInt) ⊤ =
    if 0 < x then ⊤ else if x = 0 then ((0 : ℤ) : XInt) else ⊥ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_fb (x : ℤ) : XInt.mul (x : XInt) ⊥ =
    if 0 < x then ⊥ else if x = 0 then ((0 : ℤ) : XInt) else ⊤ := rfl
/-- INTERNAL: equation lemma for `XInt.mul`. -/
@[simp] theorem mul_ff (x y : ℤ) : XInt.mul (x : XInt) (y : XInt) = ((x * y : ℤ) : XInt) := rfl

/-- INTERNAL: equation lemma for `XInt.neg`. -/
@[simp] theorem neg_b : XInt.neg ⊥ = ⊤ := rfl
/-- INTERNAL: equation lemma for `XInt.neg`. -/
@[simp] theorem neg_t : XInt.neg ⊤ = ⊥ := rfl
/-- INTERNAL: equation lemma for `XInt.neg`. -/
@[simp] theorem neg_f (z : ℤ) : XInt.neg (z : XInt) = ((-z : ℤ) : XInt) := rfl

/-- INTERNAL: equation lemma for `XInt.negDiv`. -/
@[simp] theorem negDiv_b (r : ℚ → ℤ) (a : ℤ) : XInt.negDiv r a ⊥ = if 0 < a then ⊤ else ⊥ := rfl
/-- INTERNAL: equation lemma for `XInt.negDiv`. -/
@[simp] theorem negDiv_t (r : ℚ → ℤ) (a : ℤ) : XInt.negDiv r a ⊤ = if 0 < a then ⊥ else ⊤ := rfl
/-- INTERNAL: equation lemma for `XInt.negDiv`. -/
@[simp] theorem negDiv_f (r : ℚ → ℤ) (a v : ℤ) :
    XInt.negDiv r a (v : XInt) = ((r ((-(v : ℚ)) / (a : ℚ)) : ℤ) : XInt) := rfl

/-- INTERNAL: the extended product is commutative. -/
theorem mul_comm (x y : XInt) : XInt.mul x y = XInt.mul y x := by
  induction x using cases' <;> induction y using cases' <;> simp [Int.mul_comm]

/-- INTERNAL: `y ↦ (+∞)·y` is monotone. -/
theorem mono_top (y z : XInt) (h : y ≤ z) : XInt.mul ⊤ y ≤ XInt.mul ⊤ z := by
  induction y using cases' <;> induction z using cases' <;> simp at h ⊢ <;>
    (try split_ifs) <;> simp_all <;> omega

/-- INTERNAL: `y ↦ (-∞)·y` is antitone. -/
theorem anti_bot (y z : XInt) (h : y ≤ z) : XInt.mul ⊥ z ≤ XInt.mul ⊥ y := by
  induction y using cases' <;> induction z using cases' <;> simp at h ⊢ <;>
    (try split_ifs) <;> simp_all <;> omega

/-- INTERNAL: `y ↦ c·y` is monotone for a finite `c ≥ 0`. -/
theorem mono_fin (c : ℤ) (hc : 0 ≤ c) (y z : XInt) (h : y ≤ z) :
    XInt.mul c y ≤ XInt.mul c z := by
  induction y using cases' <;> induction z using cases' <;> simp at h ⊢ <;>
    (try split_ifs) <;> (try simp_all) <;> (try first | omega | nlinarith)

/-- INTERNAL: `y ↦ c·y` is antitone for a finite `c ≤ 0`. -/
theorem anti_fin (c : ℤ) (hc : c ≤ 0) (y z : XInt) (h : y ≤ z) :
    XInt.mul c z ≤ XInt.mul c y := by
  induction y using cases' <;> induction z using cases' <;> simp at h ⊢ <;>
    (try split_ifs) <;> (try simp_all) <;> (try first | omega | nlinarith)

/-- INTERNAL: if `y ≤ m ≤ z` then `x·m` lies between `x·y` and `x·z`, for every
extended `x` (the product is monotone or antitone in its second argument). -/
theorem mul_between (x y m z : XInt) (hym : y ≤ m) (hmz : m ≤ z) :
    min (x.mul y) (x.mul z) ≤ x.mul m ∧ x.mul m ≤ max (x.mul y) (x.mul z) := by
  have key : (x.mul y ≤ x.mul m ∧ x.mul m ≤ x.mul z) ∨
      (x.mul z ≤ x.mul m ∧ x.mul m ≤ x.mul y) := by
    induction x using cases' with
    | hb => exact Or.inr ⟨anti_bot _ _ hmz, anti_bot _ _ hym⟩
    | ht => exact Or.inl ⟨mono_top _ _ hym, mono_top _ _ hmz⟩
    | hf c =>
      rcases le_total 0 c with hc | hc
      · exact Or.inl ⟨mono_fin c hc _ _ hym, mono_fin c hc _ _ hmz⟩
      · exact Or.inr ⟨anti_fin c hc _ _ hmz, anti_fin c hc _ _ hym⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩

end XIntAux

open XIntAux

/-! ### Interval arithmetic -/

/-- INTERNAL: interval sum is sound. TEXLINE: dp.tex:225 -/
theorem bound_add_mem {b c : Bound} {v w : ℤ} (hv : b.Mem v) (hw : c.Mem w) :
    (b.add c).Mem (v + w) := by
  refine ⟨?_, ?_⟩
  · show b.lo + c.lo ≤ ((v + w : ℤ) : XInt)
    rw [fin_add]; exact add_le_add hv.1 hw.1
  · show ((v + w : ℤ) : XInt) ≤ b.hi + c.hi
    rw [fin_add]; exact add_le_add hv.2 hw.2

/-- INTERNAL: `x ≥ w` gives `-x ≤ -w` on extended integers. -/
theorem neg_le_of_le (w : ℤ) (x : XInt) (h : (w : XInt) ≤ x) : x.neg ≤ ((-w : ℤ) : XInt) := by
  induction x using cases' <;> simp_all

/-- INTERNAL: `x ≤ w` gives `-w ≤ -x` on extended integers. -/
theorem le_neg_of_le (w : ℤ) (x : XInt) (h : x ≤ (w : XInt)) : ((-w : ℤ) : XInt) ≤ x.neg := by
  induction x using cases' <;> simp_all

/-- INTERNAL: interval difference is sound. TEXLINE: dp.tex:225 -/
theorem bound_sub_mem {b c : Bound} {v w : ℤ} (hv : b.Mem v) (hw : c.Mem w) :
    (b.sub c).Mem (v - w) := by
  have hsub : ((v - w : ℤ) : XInt) = (v : XInt) + ((-w : ℤ) : XInt) := by
    rw [sub_eq_add_neg, fin_add]
  refine ⟨?_, ?_⟩
  · show b.lo + c.hi.neg ≤ ((v - w : ℤ) : XInt)
    rw [hsub]; exact add_le_add hv.1 (neg_le_of_le w _ hw.2)
  · show ((v - w : ℤ) : XInt) ≤ b.hi + c.lo.neg
    rw [hsub]; exact add_le_add hv.2 (le_neg_of_le w _ hw.1)

/-- INTERNAL: interval product (min/max of the four sign-aware endpoint products)
is sound. TEXLINE: dp.tex:225 -/
theorem bound_mul_mem {b c : Bound} {v w : ℤ} (hv : b.Mem v) (hw : c.Mem w) :
    (b.mul c).Mem (v * w) := by
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have hvw : ((v * w : ℤ) : XInt) = XInt.mul (v : XInt) (w : XInt) := rfl
  have h1 := mul_between (w : XInt) b.lo v b.hi hv1 hv2
  rw [XIntAux.mul_comm (w : XInt) b.lo, XIntAux.mul_comm (w : XInt) (v : XInt),
    XIntAux.mul_comm (w : XInt) b.hi] at h1
  have hP := mul_between b.lo c.lo w c.hi hw1 hw2
  have hQ := mul_between b.hi c.lo w c.hi hw1 hw2
  refine ⟨?_, ?_⟩
  · show min (min (b.lo.mul c.lo) (b.lo.mul c.hi)) (min (b.hi.mul c.lo) (b.hi.mul c.hi)) ≤
      ((v * w : ℤ) : XInt)
    rw [hvw]
    exact le_trans (min_le_min hP.1 hQ.1) h1.1
  · show ((v * w : ℤ) : XInt) ≤
      max (max (b.lo.mul c.lo) (b.lo.mul c.hi)) (max (b.hi.mul c.lo) (b.hi.mul c.hi))
    rw [hvw]
    exact le_trans h1.2 (max_le_max hP.2 hQ.2)

/-- `CalcBds` is sound: at every assignment within the bounds `B`, the value of
`e` lies in `CalcBds(B, e)`.
PAPER: apendix_material/soundness_and_termination.tex:13 (soundness of the
bound rules by interval arithmetic); dp.tex:225 (CalcBds). -/
theorem calcBds_sound {k : ℕ} (B : Fin k → Bound) (a : Fin k → ℤ)
    (hB : ∀ i, (B i).Mem (a i)) (e : Expr k) : (calcBds B e).Mem (e.eval a) := by
  induction e with
  | const c => exact ⟨le_rfl, le_rfl⟩
  | var i => exact hB i
  | add e f he hf => exact bound_add_mem he hf
  | sub e f he hf => exact bound_sub_mem he hf
  | mul e f he hf => exact bound_mul_mem he hf

/-- INTERNAL: interval intersection is sound. TEXLINE: bg.tex:61 -/
theorem bound_inter_mem {b c : Bound} {v : ℤ} (hb : b.Mem v) (hc : c.Mem v) :
    (b.inter c).Mem v :=
  ⟨max_le hb.1 hc.1, le_min hb.2 hc.2⟩

/-- INTERNAL: the inward-rounded interval `-(1/a)·I` contains `x` whenever
`a·x + v = 0` and `v ∈ I` (the ConstrBds bound). TEXLINE: float/calculus/calculus_new.tex:55-61 -/
theorem negDivRound_mem (I : Bound) (a x v : ℤ) (ha : a ≠ 0) (hx : a * x + v = 0)
    (hv : I.Mem v) : (I.negDivRound a).Mem x := by
  obtain ⟨hlo, hhi⟩ := hv
  have hq : (a : ℚ) * x + v = 0 := by exact_mod_cast hx
  unfold Bound.negDivRound
  split_ifs with hpos
  · have haq : (0 : ℚ) < a := by exact_mod_cast hpos
    refine ⟨?_, ?_⟩
    · show I.hi.negDiv Int.ceil a ≤ (x : XInt)
      revert hhi; generalize I.hi = u; intro hhi
      induction u using cases' with
      | hb => simp at hhi
      | ht => simp [hpos]
      | hf u =>
        have hvu : (v : ℚ) ≤ u := by exact_mod_cast (fin_le_fin _ _).mp hhi
        simp only [negDiv_f, fin_le_fin]
        rw [Int.ceil_le, div_le_iff₀ haq]
        nlinarith
    · show (x : XInt) ≤ I.lo.negDiv Int.floor a
      revert hlo; generalize I.lo = l; intro hlo
      induction l using cases' with
      | hb => simp [hpos]
      | ht => simp at hlo
      | hf l =>
        have hlv : (l : ℚ) ≤ v := by exact_mod_cast (fin_le_fin _ _).mp hlo
        simp only [negDiv_f, fin_le_fin]
        rw [Int.le_floor, le_div_iff₀ haq]
        nlinarith
  · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    have haq : (a : ℚ) < 0 := by exact_mod_cast hneg
    refine ⟨?_, ?_⟩
    · show I.lo.negDiv Int.ceil a ≤ (x : XInt)
      revert hlo; generalize I.lo = l; intro hlo
      induction l using cases' with
      | hb => simp [hpos]
      | ht => simp at hlo
      | hf l =>
        have hlv : (l : ℚ) ≤ v := by exact_mod_cast (fin_le_fin _ _).mp hlo
        simp only [negDiv_f, fin_le_fin]
        rw [Int.ceil_le, div_le_iff_of_neg haq]
        nlinarith
    · show (x : XInt) ≤ I.hi.negDiv Int.floor a
      revert hhi; generalize I.hi = u; intro hhi
      induction u using cases' with
      | hb => simp at hhi
      | ht => simp [hpos]
      | hf u =>
        have hvu : (v : ℚ) ≤ u := by exact_mod_cast (fin_le_fin _ _).mp hhi
        simp only [negDiv_f, fin_le_fin]
        rw [Int.le_floor, le_div_iff_of_neg haq]
        nlinarith

/-! ### Polynomials, ideals and residues -/

/-- INTERNAL: `⟦e⟧` evaluates to the value of `e`. TEXLINE: fragment.tex:52 -/
theorem toPoly_eval {k : ℕ} (a : Fin k → ℤ) (e : Expr k) :
    MvPolynomial.eval a e.toPoly = e.eval a := by
  induction e <;> simp [Expr.toPoly, Expr.eval, *]

/-- INTERNAL: the image of `⟦e⟧` in `ℤ_n[X]` evaluates to the residue of `e`. -/
theorem toPoly_eval_map {k : ℕ} (n : ℕ) (a : Fin k → ℤ) (e : Expr k) :
    MvPolynomial.eval (fun i => (a i : ZMod n))
      (MvPolynomial.map (Int.castRingHom (ZMod n)) e.toPoly) = ((e.eval a : ℤ) : ZMod n) := by
  induction e <;> simp [Expr.toPoly, Expr.eval, *]

/-- INTERNAL: residue zero in `ZMod n` is Euclidean remainder zero. -/
theorem zmod_eq_zero_iff (n : ℕ) (v : ℤ) : ((v : ZMod n)) = 0 ↔ v % (n : ℤ) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

/-- Every element of `I_∞(⟦R⟧)` vanishes at a common zero of `R`.
PAPER: apendix_material/soundness_and_termination.tex:8-10 ("`1 ∈ I(f_1,…,f_n)`
implies `f_1,…,f_n` have no common zeros"); bg.tex:146-172.
BORROWED: proved here; the paper cites david1991ideals. -/
theorem inIdeal_none_eval {k : ℕ} {R : Finset (Expr k)} {p : MvPolynomial (Fin k) ℤ}
    (h : InIdeal none R p) (a : Fin k → ℤ) (hR : ∀ e ∈ R, e.eval a = 0) :
    MvPolynomial.eval a p = 0 := by
  have hle : Ideal.span (Expr.toPoly '' (R : Set (Expr k))) ≤ RingHom.ker (MvPolynomial.eval a) := by
    rw [Ideal.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp [RingHom.mem_ker, toPoly_eval, hR e (Finset.mem_coe.mp he)]
  exact (RingHom.mem_ker).mp (hle h)

/-- Every element of `I_n(⟦R⟧)` (`n` finite, multipliers in `ℤ_n[X]`) vanishes in
`ℤ_n` at an assignment that is a common zero mod `n` of `R`.
PAPER: apendix_material/soundness_and_termination.tex:8-10; bg.tex:146-172.
BORROWED: proved here; the paper cites david1991ideals. -/
theorem inIdeal_some_eval {k : ℕ} {n : ℕ} {R : Finset (Expr k)} {p : MvPolynomial (Fin k) ℤ}
    (h : InIdeal (some n) R p) (a : Fin k → ℤ)
    (hR : ∀ e ∈ R, ((e.eval a : ℤ) : ZMod n) = 0) :
    MvPolynomial.eval (fun i => (a i : ZMod n))
      (MvPolynomial.map (Int.castRingHom (ZMod n)) p) = 0 := by
  have hle : Ideal.span ((fun e => MvPolynomial.map (Int.castRingHom (ZMod n)) e.toPoly) ''
      (R : Set (Expr k))) ≤ RingHom.ker (MvPolynomial.eval (fun i => (a i : ZMod n))) := by
    rw [Ideal.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, toPoly_eval_map]
    exact hR e (Finset.mem_coe.mp he)
  exact (RingHom.mem_ker).mp (hle h)

/-- `smod` preserves residues: `(c smod n) ≡ c (mod n)`, hence so does replacing
constants. PAPER: apendix_material/soundness_and_termination.tex:17 ("`smod`
preserves modulus congruence classes"); bg.tex:80-81. -/
theorem simpConst_eval_cast {k : ℕ} (n : ℕ) (a : Fin k → ℤ) (e : Expr k) :
    (((simpConst n e).eval a : ℤ) : ZMod n) = ((e.eval a : ℤ) : ZMod n) := by
  induction e with
  | const c =>
    simp only [simpConst, Expr.eval, smod]
    split_ifs
    · exact ZMod.intCast_mod c n
    · push_cast
      simp
  | var i => rfl
  | add e f he hf => simp only [simpConst, Expr.eval]; push_cast; rw [he, hf]
  | sub e f he hf => simp only [simpConst, Expr.eval]; push_cast; rw [he, hf]
  | mul e f he hf => simp only [simpConst, Expr.eval]; push_cast; rw [he, hf]

/-- INTERNAL: a `simp_n(e)` has the same residue mod `n` as `e`.
TEXLINE: apendix_material/soundness_and_termination.tex:17 -/
theorem isSimp_eval_cast {k : ℕ} {n : ℕ} {e s : Expr k} (hs : IsSimp n e s) (a : Fin k → ℤ) :
    ((s.eval a : ℤ) : ZMod n) = ((e.eval a : ℤ) : ZMod n) := by
  have h := congrArg (MvPolynomial.eval (fun i => (a i : ZMod n))) hs
  rw [toPoly_eval_map, toPoly_eval_map] at h
  rw [h, simpConst_eval_cast]

/-! ### Lifting arithmetic -/

/-- `n ∣ v` and `1-n ≤ v ≤ n-1` give `v = 0`.
PAPER: dp.tex:229-250 (Lemma lem:eq_lift); apendix_material/main_lemmas_proof.tex:4-24. -/
theorem eq_zero_of_dvd_of_small (n : ℕ) (v : ℤ) (hd : (n : ℤ) ∣ v)
    (h1 : 1 - (n : ℤ) ≤ v) (h2 : v ≤ (n : ℤ) - 1) : v = 0 := by
  obtain ⟨q, rfl⟩ := hd
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hq : q = 0 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with h | h
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  simp [hq]

/-- `n ∣ v` and `1-2n ≤ v ≤ 2n-1` give `v ∈ {n, 0, -n}`.
PAPER: apendix_material/soundness_and_termination.tex:21 (RngLift). -/
theorem rng_cases (n : ℕ) (v : ℤ) (hd : (n : ℤ) ∣ v)
    (h1 : 1 - 2 * (n : ℤ) ≤ v) (h2 : v ≤ 2 * (n : ℤ) - 1) :
    v = n ∨ v = 0 ∨ v = -(n : ℤ) := by
  obtain ⟨q, rfl⟩ := hd
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hlo : -1 ≤ q := by
    by_contra h
    have : q ≤ -2 := by omega
    nlinarith
  have hhi : q ≤ 1 := by
    by_contra h
    have : 2 ≤ q := by omega
    nlinarith
  rcases (by omega : q = 1 ∨ q = 0 ∨ q = -1) with rfl | rfl | rfl
  · left; ring
  · right; left; ring
  · right; right; ring

/-! ### Satisfaction of child configurations -/

/-- INTERNAL: adding a satisfied equation to `R^≈_∞` preserves satisfaction. -/
theorem sat_addEq_none {k : ℕ} {C : Config k} {a : Fin k → ℤ} {e : Expr k}
    (h : C.Sat a) (he : e.eval a = 0) : (C.addEq none e).Sat a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, h3, ?_, h5⟩
  · intro f hf
    simp only [Config.addEq, Function.update_self, Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · exact he
    · exact h2 f hf
  · intro n hn f hf
    simp only [Config.addEq] at hf
    rw [Function.update_of_ne (by simp)] at hf
    exact h4 n hn f hf

/-- INTERNAL: adding a satisfied equation to `R^≉_∞` preserves satisfaction. -/
theorem sat_addNeq_none {k : ℕ} {C : Config k} {a : Fin k → ℤ} {e : Expr k}
    (h : C.Sat a) (he : e.eval a ≠ 0) : (C.addNeq none e).Sat a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, h4, ?_⟩
  · intro f hf
    simp only [Config.addNeq, Function.update_self, Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · exact he
    · exact h3 f hf
  · intro n hn f hf
    simp only [Config.addNeq] at hf
    rw [Function.update_of_ne (by simp)] at hf
    exact h5 n hn f hf

/-- INTERNAL: adding a satisfied congruence to `R^≈_n` preserves satisfaction. -/
theorem sat_addEq_some {k : ℕ} {C : Config k} {a : Fin k → ℤ} {e : Expr k} {n : ℕ}
    (h : C.Sat a) (he : e.eval a % (n : ℤ) = 0) : (C.addEq (some n) e).Sat a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, h3, ?_, h5⟩
  · intro f hf
    simp only [Config.addEq] at hf
    rw [Function.update_of_ne (by simp)] at hf
    exact h2 f hf
  · intro m hm f hf
    simp only [Config.addEq] at hf
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self, Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact he
      · exact h4 m hm f hf
    · rw [Function.update_of_ne (by simpa using hmn)] at hf
      exact h4 m hm f hf

/-- INTERNAL: adding a satisfied incongruence to `R^≉_n` preserves satisfaction. -/
theorem sat_addNeq_some {k : ℕ} {C : Config k} {a : Fin k → ℤ} {e : Expr k} {n : ℕ}
    (h : C.Sat a) (he : e.eval a % (n : ℤ) ≠ 0) : (C.addNeq (some n) e).Sat a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, h4, ?_⟩
  · intro f hf
    simp only [Config.addNeq] at hf
    rw [Function.update_of_ne (by simp)] at hf
    exact h3 f hf
  · intro m hm f hf
    simp only [Config.addNeq] at hf
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self, Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact he
      · exact h5 m hm f hf
    · rw [Function.update_of_ne (by simpa using hmn)] at hf
      exact h5 m hm f hf

/-- INTERNAL: tightening one bound to an interval that still contains the
assignment preserves satisfaction. -/
theorem sat_updateB {k : ℕ} {C : Config k} {a : Fin k → ℤ} (i : Fin k) (b : Bound)
    (h : C.Sat a) (hb : b.Mem (a i)) : ({ C with B := Function.update C.B i b }).Sat a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, h2, h3, h4, h5⟩
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hb
  · simpa [Function.update_of_ne hj] using h1 j

/-! ### Local soundness of the rules -/

/-- **Local soundness.** If an assignment satisfies `C` and `Step C L`, then some
node of `L` is satisfiable (for the rules concluding `unsat`, the premise is
contradictory).
PAPER: apendix_material/soundness_and_termination.tex:7-23. -/
theorem step_sound_with {k : ℕ} (bounds : (Fin k → Bound) → Expr k → Bound)
    (encloses : ∀ (B : Fin k → Bound) (a : Fin k → ℤ), (∀ i, (B i).Mem (a i)) →
      ∀ e : Expr k, (bounds B e).Mem (e.eval a))
    {C : Config k} {L : List (Node k)} (hstep : StepWith bounds C L)
    {a : Fin k → ℤ} (ha : C.Sat a) : ∃ N ∈ L, N.Satisfiable := by
  have hB := ha.1
  have hE := ha.2.1
  have hN := ha.2.2.1
  have hEm := ha.2.2.2.1
  have hNm := ha.2.2.2.2
  -- residues of `R^≈_n` vanish
  have hEz : ∀ n ∈ C.mods, ∀ e ∈ C.eqs (some n), ((e.eval a : ℤ) : ZMod n) = 0 :=
    fun n hn e he => (zmod_eq_zero_iff n _).mpr (hEm n hn e he)
  cases hstep with
  | unsatOne n hn h =>
    exfalso
    cases n with
    | none =>
      have := inIdeal_none_eval h a hE
      simp at this
    | some m =>
      have hm := hn m rfl
      have : Fact (1 < m) := ⟨by have := C.mods_ge_two m hm; omega⟩
      have := inIdeal_some_eval h a (hEz m hm)
      simp at this
  | unsatDiseq n hn e he h =>
    exfalso
    cases n with
    | none =>
      have := inIdeal_none_eval h a hE
      rw [toPoly_eval] at this
      exact hN e he this
    | some m =>
      have hm := hn m rfl
      have := inIdeal_some_eval h a (hEz m hm)
      rw [toPoly_eval_map, zmod_eq_zero_iff] at this
      exact hNm m hm e he this
  | unsatBds i h =>
    exfalso
    exact (not_le.mpr h) (le_trans (hB i).1 (hB i).2)
  | constrBds i c hc e' hocc hmem hcons =>
    refine ⟨_, List.mem_singleton_self _, a, ?_⟩
    apply sat_updateB i _ ha
    have h0 := inIdeal_none_eval hmem a hE
    rw [toPoly_eval] at h0
    simp only [Expr.eval] at h0
    exact bound_inter_mem
      (negDivRound_mem _ c (a i) (e'.eval a) hc h0 (encloses C.B a hB e')) (hB i)
  | infEq i c hlo hhi hnew =>
    refine ⟨_, List.mem_singleton_self _, a, sat_addEq_none ha ?_⟩
    have hi := hB i
    unfold Bound.Mem at hi
    rw [hlo, hhi, fin_le_fin, fin_le_fin] at hi
    simp only [Expr.eval]
    omega
  | liftEq n hn e h1 h2 h3 =>
    refine ⟨_, List.mem_singleton_self _, a, sat_addEq_none ha ?_⟩
    have hz := inIdeal_some_eval h1 a (hEz n hn)
    rw [toPoly_eval_map, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨hl, hu⟩ := h2 _ (encloses C.B a hB e)
    exact eq_zero_of_dvd_of_small n _ hz hl hu
  | liftDiseq n hn e h1 h2 =>
    refine ⟨_, List.mem_singleton_self _, a, sat_addNeq_none ha ?_⟩
    intro h0
    apply hNm n hn e h1
    rw [h0, Int.zero_emod]
  | lowerEq n hn e s hs h1 h2 =>
    refine ⟨_, List.mem_singleton_self _, a, sat_addEq_some ha ?_⟩
    have h0 := inIdeal_none_eval h1 a hE
    rw [toPoly_eval] at h0
    rw [← zmod_eq_zero_iff, isSimp_eval_cast hs a, h0, Int.cast_zero]
  | lowerDiseq n hn e s hs h1 h2 h3 =>
    refine ⟨_, List.mem_singleton_self _, a, sat_addNeq_some ha ?_⟩
    intro hs0
    rw [← zmod_eq_zero_iff, isSimp_eval_cast hs a, ZMod.intCast_zmod_eq_zero_iff_dvd] at hs0
    obtain ⟨hl, hu⟩ := h2 _ (encloses C.B a hB e)
    exact hN e h1 (eq_zero_of_dvd_of_small n _ hs0 hl hu)
  | rngLift n hn e h1 h2 h3 h4 h5 h6 =>
    have hz := inIdeal_some_eval h1 a (hEz n hn)
    rw [toPoly_eval_map, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨hl, hu⟩ := h3 _ (encloses C.B a hB e)
    rcases rng_cases n _ hz hl hu with hv | hv | hv
    · refine ⟨.conf (C.addEq none (.sub e (.const (n : ℤ)))), by simp, a,
        sat_addEq_none ha ?_⟩
      simp only [Expr.eval]; rw [hv]; ring
    · exact ⟨.conf (C.addEq none e), by simp, a, sat_addEq_none ha hv⟩
    · refine ⟨.conf (C.addEq none (.add e (.const (n : ℤ)))), by simp, a,
        sat_addEq_none ha ?_⟩
      simp only [Expr.eval]; rw [hv]; ring
  | zeroOrOne n hn hp e s h1 h2 h3 h4 =>
    have : Fact n.Prime := ⟨hp⟩
    have hz := inIdeal_some_eval h1 a (hEz n hn)
    rw [toPoly_eval_map] at hz
    have he : e.eval a = s.eval a ^ 2 - s.eval a := by
      rw [← toPoly_eval, ← toPoly_eval, h2]; simp
    rw [he] at hz
    push_cast at hz
    have hfac : ((s.eval a : ℤ) : ZMod n) * (((s.eval a : ℤ) : ZMod n) - 1) = 0 := by
      rw [← hz]; ring
    rcases mul_eq_zero.mp hfac with h0 | h0
    · refine ⟨.conf (C.addEq (some n) s), by simp, a, sat_addEq_some ha ?_⟩
      rw [← zmod_eq_zero_iff]; exact h0
    · refine ⟨.conf (C.addEq (some n) (.sub s (.const 1))), by simp, a, sat_addEq_some ha ?_⟩
      rw [← zmod_eq_zero_iff]
      simp only [Expr.eval]; push_cast; exact h0

theorem step_sound {k : ℕ} {C : Config k} {L : List (Node k)} (hstep : Step C L)
    {a : Fin k → ℤ} (ha : C.Sat a) : ∃ N ∈ L, N.Satisfiable :=
  step_sound_with calcBds calcBds_sound hstep ha

end Analysis
end Formalization11PertsevaCav25Smt

/-! ### Soundness -/

/-- **Soundness** (`thm:soundness`): the root of a closed derivation tree is
unsatisfiable. The proof is by induction on closedness: an `unsat` leaf is not
satisfiable; at an internal node, a satisfying assignment of the root would, by
local soundness (`step_sound`), satisfy some child, contradicting the induction
hypothesis. `Prior` is not used.
PAPER: correctness.tex:13; apendix_material/soundness_and_termination.tex:3-29. -/
theorem Formalization11PertsevaCav25Smt.Analysis.soundness_of_closed_with {k : ℕ} (bounds : (Fin k → Bound) → Expr k → Bound)
    (encloses : ∀ (B : Fin k → Bound) (a : Fin k → ℤ), (∀ i, (B i).Mem (a i)) →
      ∀ e : Expr k, (bounds B e).Mem (e.eval a))
    (T : DTree k) (hT : DTree.DerivationWith bounds T) (hc : T.IsClosed) : ¬ T.root.Satisfiable := by
  revert hT
  induction hc with
  | leaf => intro _ h; exact h
  | inner l cs hne hcs ih =>
    intro hT
    cases hT with
    | leaf => exact absurd rfl hne
    | step C _ hstep hcs' =>
      rintro ⟨a, ha⟩
      obtain ⟨N, hN, hsat⟩ := step_sound_with bounds encloses hstep ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hN
      exact ih t ht (hcs' t ht) hsat

theorem Formalization11PertsevaCav25Smt.Analysis.soundness_of_closed (hprior : Prior) {k : ℕ} (T : DTree k) (hT : T.IsDerivation) (hc : T.IsClosed) : ¬ T.root.Satisfiable :=
  by
    rcases hT with h | ⟨bounds, hbound, h⟩
    · exact soundness_of_closed_with calcBds calcBds_sound T h hc
    · exact soundness_of_closed_with bounds hbound T h hc

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `soundness_of_closed` closed via `step_sound` (all eleven rules) and induction on `IsClosed`; axioms propext, Classical.choice, Quot.sound; `Prior` unused
-/

namespace Formalization11PertsevaCav25Smt.Analysis.Split

open XIntAux
variable {k : ℕ}

/-- The normalized input literals in Figure Split. The negated inequality
cases use the adjacent integer as in the two bottom rows of the figure. -/
inductive Literal (k : ℕ) where
  | eq (e : Expr k)
  | ne (e : Expr k)
  | modEq (n : ℕ) (e : Expr k)
  | modNe (n : ℕ) (e : Expr k)
  | lower (i : Fin k) (z : ℤ)
  | upper (i : Fin k) (z : ℤ)
  | notLower (i : Fin k) (z : ℤ)
  | notUpper (i : Fin k) (z : ℤ)

def Holds (a : Fin k → ℤ) : Literal k → Prop
  | .eq e => e.eval a = 0
  | .ne e => e.eval a ≠ 0
  | .modEq n e => e.eval a % (n : ℤ) = 0
  | .modNe n e => e.eval a % (n : ℤ) ≠ 0
  | .lower i z => z ≤ a i
  | .upper i z => a i ≤ z
  | .notLower i z => ¬ z ≤ a i
  | .notUpper i z => ¬ a i ≤ z

def tighten (C : Config k) (i : Fin k) (b : Bound) : Config k :=
  { C with B := Function.update C.B i ((C.B i).inter b) }

def add (C : Config k) : Literal k → Config k
  | .eq e => C.addEq none e
  | .ne e => C.addNeq none e
  | .modEq n e => C.addEq (some n) (simpConst n e)
  | .modNe n e => C.addNeq (some n) (simpConst n e)
  | .lower i z => tighten C i ⟨z, ⊤⟩
  | .upper i z => tighten C i ⟨⊥, z⟩
  | .notLower i z => tighten C i ⟨⊥, (z-1 : ℤ)⟩
  | .notUpper i z => tighten C i ⟨(z+1 : ℤ), ⊤⟩

theorem tighten_sat {C : Config k} {a : Fin k → ℤ} (h : C.Sat a)
    (i : Fin k) (b : Bound) (hb : b.Mem (a i)) : (tighten C i b).Sat a := by
  refine ⟨?_, h.2⟩
  intro j
  by_cases hj : j = i
  · subst j
    simpa [tighten] using bound_inter_mem (h.1 i) hb
  · simpa [tighten,hj] using h.1 j

theorem add_sat {C : Config k} {a : Fin k → ℤ} (h : C.Sat a)
    (l : Literal k) (hl : Holds a l) : (add C l).Sat a := by
  have residue (n : ℕ) (e : Expr k) :
      (simpConst n e).eval a % (n : ℤ) = 0 ↔ e.eval a % (n : ℤ) = 0 := by
    rw [← zmod_eq_zero_iff, ← zmod_eq_zero_iff, simpConst_eval_cast]
  cases l with
  | eq e => exact sat_addEq_none h hl
  | ne e => exact sat_addNeq_none h hl
  | modEq n e => exact sat_addEq_some h ((residue n e).mpr hl)
  | modNe n e => exact sat_addNeq_some h (mt (residue n e).mp hl)
  | lower i z => exact tighten_sat h i ⟨z, ⊤⟩ ⟨(fin_le_fin _ _).mpr hl, le_top⟩
  | upper i z => exact tighten_sat h i ⟨⊥, z⟩ ⟨bot_le, (fin_le_fin _ _).mpr hl⟩
  | notLower i z =>
    change ¬ z ≤ a i at hl
    exact tighten_sat h i ⟨⊥, (z-1 : ℤ)⟩ ⟨bot_le, (fin_le_fin _ _).mpr (by omega)⟩
  | notUpper i z =>
    change ¬ a i ≤ z at hl
    exact tighten_sat h i ⟨(z+1 : ℤ), ⊤⟩ ⟨(fin_le_fin _ _).mpr (by omega), le_top⟩

def initial (k : ℕ) (mods : Finset ℕ) (hm : ∀ n ∈ mods, 2 ≤ n) : Config k :=
  ⟨fun _ => ⟨⊥, ⊤⟩, mods, hm, fun _ => ∅, fun _ => ∅⟩

/-- A closed tree rooted at the tuple obtained by Split rules out every
literal solution. Only forward preservation of satisfying assignments is
necessary. This holds even if the chosen active set omits a modulus. -/
theorem literal_soundness (mods : Finset ℕ) (hm : ∀ n ∈ mods, 2 ≤ n)
    (input : List (Literal k)) (T : DTree k) (hd : T.IsDerivation) (hc : T.IsClosed)
    (hr : T.root = .conf (input.foldl add (initial k mods hm))) :
    ¬ ∃ a, ∀ l ∈ input, Holds a l := by
  rintro ⟨a,ha⟩
  have preserve (ls : List (Literal k)) (h : ∀ l ∈ ls, Holds a l)
      (C : Config k) (hs : C.Sat a) : (ls.foldl add C).Sat a := by
    induction ls generalizing C with
    | nil => exact hs
    | cons l ls ih =>
      exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ (add_sat hs l (h l List.mem_cons_self))
  apply soundness_of_closed ⟨⟩ T hd hc
  rw [hr]
  exact ⟨a, preserve input ha _ (by simp [initial,Config.Sat,Bound.Mem])⟩

end Formalization11PertsevaCav25Smt.Analysis.Split
