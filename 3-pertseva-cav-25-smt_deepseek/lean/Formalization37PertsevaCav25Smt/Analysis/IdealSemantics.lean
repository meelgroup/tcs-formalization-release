import Formalization37PertsevaCav25Smt.Analysis.IntervalArithmetic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Field.ZMod

/-!
# Algebraic semantics for evaluation and ideals

INTERNAL: evaluation/ideal bridges and congruence lemmas used in the rule-by-rule
soundness proof of the concrete calculus.  TEXLINE: apendix_material/main_lemmas_proof.tex:1-42.
-/

namespace Formalization37PertsevaCav25Smt.Analysis

open Formalization37PertsevaCav25Smt

lemma evalMod_eq_cast {X : Type} (n : ℕ) (σ : Valuation X) (p : MvPolynomial X ℤ) :
    evalMod n σ p = (MvPolynomial.eval σ p : ZMod n) := by
  rw [evalMod]
  change MvPolynomial.eval₂ (Int.castRingHom (ZMod n)) (fun x => (σ x : ZMod n)) p
    = Int.castRingHom (ZMod n) (MvPolynomial.eval₂ (RingHom.id ℤ) σ p)
  rw [MvPolynomial.eval₂_comp_left (Int.castRingHom (ZMod n)) (RingHom.id ℤ) σ p]
  rfl

lemma evalMod_C {X : Type} (n : ℕ) (σ : Valuation X) (c : ℤ) :
    evalMod n σ (MvPolynomial.C c) = (c : ZMod n) := by
  rw [evalMod_eq_cast, MvPolynomial.eval_C]

lemma evalMod_X {X : Type} (n : ℕ) (σ : Valuation X) (x : X) :
    evalMod n σ (MvPolynomial.X x) = (σ x : ZMod n) := by
  rw [evalMod_eq_cast, MvPolynomial.eval_X]

lemma evalMod_one {X : Type} (n : ℕ) (σ : Valuation X) :
    evalMod n σ (1 : MvPolynomial X ℤ) = (1 : ZMod n) := by
  rw [evalMod_eq_cast]
  simp

lemma evalMod_add {X : Type} (n : ℕ) (σ : Valuation X)
    (p q : MvPolynomial X ℤ) :
    evalMod n σ (p + q) = evalMod n σ p + evalMod n σ q := by
  rw [evalMod_eq_cast, evalMod_eq_cast, evalMod_eq_cast, map_add, Int.cast_add]

lemma evalMod_sub {X : Type} (n : ℕ) (σ : Valuation X)
    (p q : MvPolynomial X ℤ) :
    evalMod n σ (p - q) = evalMod n σ p - evalMod n σ q := by
  rw [evalMod_eq_cast, evalMod_eq_cast, evalMod_eq_cast, map_sub, Int.cast_sub]

lemma evalMod_mul {X : Type} (n : ℕ) (σ : Valuation X)
    (p q : MvPolynomial X ℤ) :
    evalMod n σ (p * q) = evalMod n σ p * evalMod n σ q := by
  rw [evalMod_eq_cast, evalMod_eq_cast, evalMod_eq_cast, map_mul, Int.cast_mul]

lemma evalMod_pow {X : Type} (n : ℕ) (σ : Valuation X)
    (p : MvPolynomial X ℤ) (k : ℕ) :
    evalMod n σ (p ^ k) = (evalMod n σ p) ^ k := by
  rw [evalMod_eq_cast, evalMod_eq_cast, map_pow, Int.cast_pow]

lemma eval_toMod_eq_evalMod {X : Type} (n : ℕ) (σ : Valuation X) (p : MvPolynomial X ℤ) :
    (MvPolynomial.eval (fun x => (σ x : ZMod n))) (toMod n p) = evalMod n σ p := by
  unfold toMod evalMod
  exact MvPolynomial.eval_map (Int.castRingHom (ZMod n)) (fun x => (σ x : ZMod n)) p

lemma eval_eq_zero_of_mem_IInf {X : Type} (σ : Valuation X) {S : Set (MvPolynomial X ℤ)}
    {p : MvPolynomial X ℤ} (hp : p ∈ IInf S)
    (h : ∀ q ∈ S, MvPolynomial.eval σ q = 0) : MvPolynomial.eval σ p = 0 := by
  unfold IInf at hp
  have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval σ) := by
    rw [Ideal.span_le]
    intro q hq
    exact RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hp)

lemma evalMod_eq_zero_of_mem_IMod {X : Type} (n : ℕ) (σ : Valuation X)
    {S : Set (MvPolynomial X ℤ)} {p : MvPolynomial X ℤ}
    (hp : toMod n p ∈ IMod n S) (h : ∀ q ∈ S, evalMod n σ q = 0) :
    evalMod n σ p = 0 := by
  unfold IMod at hp
  let Φ : MvPolynomial X (ZMod n) →+* ZMod n :=
    MvPolynomial.eval (fun x => (σ x : ZMod n))
  have hle : Ideal.span (toMod n '' S) ≤ RingHom.ker Φ := by
    rw [Ideal.span_le]
    rintro x ⟨q, hq, rfl⟩
    apply RingHom.mem_ker.mpr
    change (MvPolynomial.eval (fun x => (σ x : ZMod n))) (toMod n q) = 0
    rw [eval_toMod_eq_evalMod]
    exact h q hq
  have h0 : Φ (toMod n p) = 0 := RingHom.mem_ker.mp (hle hp)
  change (MvPolynomial.eval (fun x => (σ x : ZMod n))) (toMod n p) = 0 at h0
  rw [eval_toMod_eq_evalMod] at h0
  exact h0

lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((1 : ℤ) : ZMod n) = 0 := by exact_mod_cast h
  have hd : (n : ℤ) ∣ (1 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 n).mp h1
  have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd
  omega

lemma smod_cast_eq (n : ℕ) (a : ℤ) :
    ((Int.smod n a : ℤ) : ZMod n) = (a : ZMod n) := by
  unfold Int.smod
  set r := a % (n : ℤ)
  have hrepr : r + (n : ℤ) * (a / (n : ℤ)) = a := Int.emod_add_mul_ediv a (n : ℤ)
  have hdvd : (n : ℤ) ∣ a - r := by
    refine ⟨a / (n : ℤ), ?_⟩
    linarith
  have hsplit : ∀ c : ℤ, ((c : ℤ) : ZMod n) = (r : ZMod n) → (a : ZMod n) = (c : ZMod n) := by
    intro c hc
    have hcast : ((a - r : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a - r) n).mpr hdvd
    have hsub : (a : ZMod n) - (r : ZMod n) = 0 := by
      rw [← Int.cast_sub]
      exact hcast
    have : (a : ZMod n) = (r : ZMod n) := sub_eq_zero.mp hsub
    rw [this, ← hc]
  by_cases hcond : 2 * r ≤ (n : ℤ)
  · simp only [hcond, if_true]
    exact (hsplit r rfl).symm
  · simp only [hcond, if_false]
    have hc : (((r - (n : ℤ) : ℤ)) : ZMod n) = (r : ZMod n) := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    exact (hsplit (r - (n : ℤ)) hc).symm

lemma evalMod_simplify {X : Type} (n : ℕ) (σ : Valuation X) (p : MvPolynomial X ℤ) :
    evalMod n σ (simplify n p) = evalMod n σ p := by
  unfold simplify evalMod
  rw [MvPolynomial.eval₂_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
  have hsm := smod_cast_eq n (p.coeff m)
  change ((Int.smod n (p.coeff m) : ℤ) : ZMod n) * _ =
    ((p.coeff m : ℤ) : ZMod n) * _
  rw [hsm]

lemma closed_contains_iff {lo hi v : ℤ} :
    (Interval.closed lo hi).contains v ↔ lo ≤ v ∧ v ≤ hi := by
  simp [Interval.contains, Interval.closed]

lemma subset_contains {I J : Interval} {v : ℤ}
    (hsub : Interval.subset I J) (hv : I.contains v) : J.contains v := by
  constructor
  · exact le_trans hsub.1 hv.1
  · exact le_trans hv.2 hsub.2

lemma inter_contains_iff {I J : Interval} {v : ℤ} :
    (Interval.inter I J).contains v ↔ I.contains v ∧ J.contains v := by
  unfold Interval.inter Interval.contains
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · constructor
      · exact (max_le_iff.mp hlo).1
      · exact (le_min_iff.mp hhi).1
    · constructor
      · exact (max_le_iff.mp hlo).2
      · exact (le_min_iff.mp hhi).2
  · rintro ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩
    constructor
    · exact max_le_iff.mpr ⟨h1lo, h2lo⟩
    · exact le_min_iff.mpr ⟨h1hi, h2hi⟩

lemma eval_bounds_of_subset {X : Type} {B : X → Interval} {σ : Valuation X}
    {p : MvPolynomial X ℤ} {lo hi : ℤ}
    (hsub : Interval.subset (calcBds B p) (Interval.closed lo hi))
    (hσ : InBounds B σ) :
    lo ≤ MvPolynomial.eval σ p ∧ MvPolynomial.eval σ p ≤ hi := by
  have hc := calcBds_sound B σ p hσ
  exact closed_contains_iff.mp (subset_contains hsub hc)

lemma eval_eq_zero_of_evalMod_eq_zero_abs {X : Type} (n : ℕ) (σ : Valuation X)
    (p : MvPolynomial X ℤ) (hmod : evalMod n σ p = 0)
    (habs : |MvPolynomial.eval σ p| < (n : ℤ)) :
    MvPolynomial.eval σ p = 0 := by
  have hcast : ((MvPolynomial.eval σ p : ℤ) : ZMod n) = 0 := by
    rw [← evalMod_eq_cast]
    exact hmod
  have hdvd : (n : ℤ) ∣ MvPolynomial.eval σ p :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (MvPolynomial.eval σ p) n).mp hcast
  exact Int.eq_zero_of_abs_lt_dvd hdvd habs

lemma abs_lt_of_bounds {n v : ℤ} (hn : 0 < n) (h1 : 1 - n ≤ v) (h2 : v ≤ n - 1) :
    |v| < n := by
  rw [abs_lt]
  constructor <;> omega

lemma prime_square_root_case {n : ℕ} (hprime : Nat.Prime n) {t : ZMod n}
    (h : t ^ 2 - t = 0) : t = 0 ∨ t = 1 := by
  haveI : Fact n.Prime := ⟨hprime⟩
  have hz : t * (t - 1) = 0 := by
    have : t * (t - 1) = t ^ 2 - t := by ring
    rw [this]
    exact h
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl h0
  · right
    exact sub_eq_zero.mp h1

end Formalization37PertsevaCav25Smt.Analysis
