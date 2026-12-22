import Formalization37PertsevaCav25Smt.Model.Prior
import Formalization37PertsevaCav25Smt.Model.Prelude
import Formalization37PertsevaCav25Smt.Meta.ModelClosure
import Formalization37PertsevaCav25Smt.Analysis.IntervalArithmetic
import Formalization37PertsevaCav25Smt.Analysis.IdealSemantics

/-!
# Soundness of the concrete calculus

INTERNAL: helper lemmas for `RuleStep` soundness and validity propagation, and the
top-level semantic induction on `ClosedTree`.
TEXLINE: correctness.tex:13-16; apendix_material/soundness_and_termination.tex:3-29.
-/

namespace Formalization37PertsevaCav25Smt.Analysis

open Formalization37PertsevaCav25Smt

/-! ## `setAt` and satisfiability preservation helpers -/

lemma setAt_self {α β : Type} (f : α → β) (a : α) (b : β) :
    setAt f a b a = b := by
  classical
  unfold setAt
  simp

lemma setAt_of_ne {α β : Type} (f : α → β) (a : α) (b : β) {x : α} (hx : x ≠ a) :
    setAt f a b x = f x := by
  classical
  unfold setAt
  simp [Function.update, hx]

lemma satisfies_setB {X : Type} {C : Config X} {σ : Valuation X} {B' : X → Interval}
    (hσ : Satisfies C σ) (hB : InBounds B' σ) :
    Satisfies { C with B := B' } σ :=
  ⟨hB, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2⟩

lemma satisfies_add_intEq {X : Type} {C : Config X} {σ : Valuation X}
    {p : MvPolynomial X ℤ} (hσ : Satisfies C σ)
    (hp : MvPolynomial.eval σ p = 0) :
    Satisfies { C with intEqs := insert p C.intEqs } σ := by
  refine ⟨hσ.1, ?_, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2⟩
  intro q hq
  rw [Set.mem_insert_iff] at hq
  rcases hq with rfl | hqold
  · exact hp
  · exact hσ.2.1 q hqold

lemma satisfies_add_intNEq {X : Type} {C : Config X} {σ : Valuation X}
    {p : MvPolynomial X ℤ} (hσ : Satisfies C σ)
    (hp : MvPolynomial.eval σ p ≠ 0) :
    Satisfies { C with intNEqs := insert p C.intNEqs } σ := by
  refine ⟨hσ.1, hσ.2.1, ?_, hσ.2.2.2.1, hσ.2.2.2.2⟩
  intro q hq
  rw [Set.mem_insert_iff] at hq
  rcases hq with rfl | hqold
  · exact hp
  · exact hσ.2.2.1 q hqold

lemma satisfies_add_modEq {X : Type} {C : Config X} {σ : Valuation X}
    {n : ℕ} {p : MvPolynomial X ℤ} (hσ : Satisfies C σ)
    (hp : evalMod n σ p = 0) :
    Satisfies { C with eqs := setAt C.eqs n (insert p (C.eqs n)) } σ := by
  refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, ?_, hσ.2.2.2.2⟩
  intro m hm q hq
  by_cases hmn : m = n
  · subst hmn
    change q ∈ setAt C.eqs m (insert p (C.eqs m)) m at hq
    rw [setAt_self] at hq
    rw [Set.mem_insert_iff] at hq
    rcases hq with rfl | hqold
    · exact hp
    · exact hσ.2.2.2.1 m hm q hqold
  · change q ∈ setAt C.eqs n (insert p (C.eqs n)) m at hq
    rw [setAt_of_ne C.eqs n _ hmn] at hq
    exact hσ.2.2.2.1 m hm q hq

lemma satisfies_add_modNEq {X : Type} {C : Config X} {σ : Valuation X}
    {n : ℕ} {p : MvPolynomial X ℤ} (hσ : Satisfies C σ)
    (hp : evalMod n σ p ≠ 0) :
    Satisfies { C with neqs := setAt C.neqs n (insert p (C.neqs n)) } σ := by
  refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, ?_⟩
  intro m hm q hq
  by_cases hmn : m = n
  · subst hmn
    change q ∈ setAt C.neqs m (insert p (C.neqs m)) m at hq
    rw [setAt_self] at hq
    rw [Set.mem_insert_iff] at hq
    rcases hq with rfl | hqold
    · exact hp
    · exact hσ.2.2.2.2 m hm q hqold
  · change q ∈ setAt C.neqs n (insert p (C.neqs n)) m at hq
    rw [setAt_of_ne C.neqs n _ hmn] at hq
    exact hσ.2.2.2.2 m hm q hq

/-! ## Validity propagation -/

def NodeValid {X : Type} : Node X → Prop
  | Node.unsat => True
  | Node.config C => ValidConfig C

lemma validConfig_update_eqs {X : Type} {C : Config X} (hC : ValidConfig C)
    {n : ℕ} (hn : n ∈ C.moduli) (S : Set (MvPolynomial X ℤ)) :
    ValidConfig { C with eqs := setAt C.eqs n S } := by
  constructor
  · exact hC.1
  · intro k hk
    constructor
    · have hkn : k ≠ n := fun h => hk (h ▸ hn)
      change setAt C.eqs n S k = ∅
      rw [setAt_of_ne C.eqs n S hkn]
      exact (hC.2 k hk).1
    · exact (hC.2 k hk).2

lemma validConfig_update_neqs {X : Type} {C : Config X} (hC : ValidConfig C)
    {n : ℕ} (hn : n ∈ C.moduli) (S : Set (MvPolynomial X ℤ)) :
    ValidConfig { C with neqs := setAt C.neqs n S } := by
  constructor
  · exact hC.1
  · intro k hk
    constructor
    · exact (hC.2 k hk).1
    · have hkn : k ≠ n := fun h => hk (h ▸ hn)
      change setAt C.neqs n S k = ∅
      rw [setAt_of_ne C.neqs n S hkn]
      exact (hC.2 k hk).2

lemma ruleStep_valid {X : Type} {C : Config X} {children : List (Node X)}
    (h : RuleStep C children) (hC : ValidConfig C) :
    ∀ d ∈ children, NodeValid d := by
  cases h with
  | UnsatOne h =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    trivial
  | UnsatDiseq h =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    trivial
  | UnsatBds x h =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    trivial
  | ConstrBds hp hdec ha hx =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact hC
  | InfEq h =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact hC
  | LiftEq hn hideal hbds =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact hC
  | LiftDiseq hn hp =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact hC
  | LowerEq hn hp =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact validConfig_update_eqs hC hn _
  | LowerDiseq hn hp hbds =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact validConfig_update_neqs hC hn _
  | RngLift hn hideal hbds hnarrow =>
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact hC
  | PrimeSqr hn hprime hideal =>
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact validConfig_update_eqs hC hn _
    · exact validConfig_update_eqs hC hn _

/-! ## Local soundness of the transition rules -/

def NodeHolds {X : Type} : Node X → Valuation X → Prop
  | Node.unsat, _ => False
  | Node.config C, σ => Satisfies C σ

lemma ruleStep_sound {X : Type} {C : Config X} {children : List (Node X)}
    (hvalid : ValidConfig C) (h : RuleStep C children) :
    ∀ σ : Valuation X, Satisfies C σ →
      ∃ d, d ∈ children ∧ NodeHolds d σ := by
  cases h with
  | UnsatOne h =>
    intro σ hσ
    exfalso
    rcases h with hInt | ⟨n, hn, hMod⟩
    · have h1 := eval_eq_zero_of_mem_IInf σ hInt hσ.2.1
      simp at h1
    · have hmem : toMod n (1 : MvPolynomial X ℤ) ∈ IMod n (C.eqs n) := by
        simpa using hMod
      have hmod := evalMod_eq_zero_of_mem_IMod n σ hmem
        (fun q hq => hσ.2.2.2.1 n hn q hq)
      rw [evalMod_one] at hmod
      exact zmod_one_ne_zero (hvalid.1 n hn) hmod
  | UnsatDiseq h =>
    intro σ hσ
    exfalso
    rcases h with ⟨p, hpneq, hpideal⟩ | ⟨n, hn, p, hpneq, hpideal⟩
    · have h0 := eval_eq_zero_of_mem_IInf σ hpideal hσ.2.1
      exact hσ.2.2.1 p hpneq h0
    · have hmod := evalMod_eq_zero_of_mem_IMod n σ hpideal
        (fun q hq => hσ.2.2.2.1 n hn q hq)
      exact hσ.2.2.2.2 n hn p hpneq hmod
  | UnsatBds x h =>
    intro σ hσ
    exfalso
    exact h (σ x) (hσ.1 x)
  | @ConstrBds x p q a hp hdec ha hx =>
    intro σ hσ
    have hpeq : MvPolynomial.eval σ p = 0 :=
      eval_eq_zero_of_mem_IInf σ hp hσ.2.1
    rw [hdec] at hpeq
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hpeq
    have hqB : (calcBds C.B q).contains (MvPolynomial.eval σ q) :=
      calcBds_sound C.B σ q hσ.1
    have hdiv : (Interval.divBy a (calcBds C.B q)).contains (σ x) :=
      divBy_sound ha hqB hpeq
    refine ⟨Node.config
      { C with B := setAt C.B x (Interval.inter (C.B x) (Interval.divBy a (calcBds C.B q))) },
      by simp, ?_⟩
    apply satisfies_setB hσ
    intro y
    by_cases hy : y = x
    · subst hy
      rw [setAt_self]
      exact inter_contains_iff.mpr ⟨hσ.1 y, hdiv⟩
    · rw [setAt_of_ne C.B x _ hy]
      exact hσ.1 y
  | @InfEq x c h =>
    intro σ hσ
    have hcx : (C.B x).contains (σ x) := hσ.1 x
    rw [h] at hcx
    have hxc : σ x = c := by
      rcases closed_contains_iff.mp hcx with ⟨h1, h2⟩
      omega
    have hnew : MvPolynomial.eval σ (MvPolynomial.X x - MvPolynomial.C c) = 0 := by
      change (MvPolynomial.eval σ) (MvPolynomial.X x - MvPolynomial.C c) = 0
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hxc]
      ring
    refine ⟨Node.config
      { C with intEqs := insert (MvPolynomial.X x - MvPolynomial.C c) C.intEqs },
      by simp, ?_⟩
    exact satisfies_add_intEq hσ hnew
  | @LiftEq n p hn hideal hbds =>
    intro σ hσ
    have hn2 : 2 ≤ n := hvalid.1 n hn
    have hnpos : (0 : ℤ) < (n : ℤ) := by omega
    have hmod := evalMod_eq_zero_of_mem_IMod n σ hideal
      (fun q hq => hσ.2.2.2.1 n hn q hq)
    have hb := eval_bounds_of_subset hbds hσ.1
    have habs : |MvPolynomial.eval σ p| < (n : ℤ) :=
      abs_lt_of_bounds hnpos hb.1 hb.2
    have hzero := eval_eq_zero_of_evalMod_eq_zero_abs n σ p hmod habs
    refine ⟨Node.config { C with intEqs := insert p C.intEqs }, by simp, ?_⟩
    exact satisfies_add_intEq hσ hzero
  | @LiftDiseq n p hn hp =>
    intro σ hσ
    have hmodne := hσ.2.2.2.2 n hn p hp
    have hne : MvPolynomial.eval σ p ≠ 0 := by
      intro hzero
      apply hmodne
      rw [evalMod_eq_cast, hzero]
      simp
    refine ⟨Node.config { C with intNEqs := insert p C.intNEqs }, by simp, ?_⟩
    exact satisfies_add_intNEq hσ hne
  | @LowerEq n p hn hp =>
    intro σ hσ
    have hzero := eval_eq_zero_of_mem_IInf σ hp hσ.2.1
    have hmod : evalMod n σ p = 0 := by
      rw [evalMod_eq_cast, hzero]
      simp
    have hmod' : evalMod n σ (simplify n p) = 0 := by
      rw [evalMod_simplify]
      exact hmod
    refine ⟨Node.config
      { C with eqs := setAt C.eqs n (insert (simplify n p) (C.eqs n)) },
      by simp, ?_⟩
    exact satisfies_add_modEq hσ hmod'
  | @LowerDiseq n p hn hp hbds =>
    intro σ hσ
    have hn2 : 2 ≤ n := hvalid.1 n hn
    have hnpos : (0 : ℤ) < (n : ℤ) := by omega
    have hne := hσ.2.2.1 p hp
    have hb := eval_bounds_of_subset hbds hσ.1
    have habs : |MvPolynomial.eval σ p| < (n : ℤ) :=
      abs_lt_of_bounds hnpos hb.1 hb.2
    have hmodne : evalMod n σ p ≠ 0 := by
      intro hmod0
      exact hne (eval_eq_zero_of_evalMod_eq_zero_abs n σ p hmod0 habs)
    have hmodne' : evalMod n σ (simplify n p) ≠ 0 := by
      intro h0
      apply hmodne
      rw [← evalMod_simplify]
      exact h0
    refine ⟨Node.config
      { C with neqs := setAt C.neqs n (insert (simplify n p) (C.neqs n)) },
      by simp, ?_⟩
    exact satisfies_add_modNEq hσ hmodne'
  | @RngLift n p hn hideal hbds hnarrow =>
    intro σ hσ
    have hn2 : 2 ≤ n := hvalid.1 n hn
    have hnpos : (0 : ℤ) < (n : ℤ) := by omega
    have hmod := evalMod_eq_zero_of_mem_IMod n σ hideal
      (fun q hq => hσ.2.2.2.1 n hn q hq)
    have hcast : ((MvPolynomial.eval σ p : ℤ) : ZMod n) = 0 := by
      rw [← evalMod_eq_cast]
      exact hmod
    have hdvd : (n : ℤ) ∣ MvPolynomial.eval σ p :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hcast
    have hb := eval_bounds_of_subset hbds hσ.1
    rcases hdvd with ⟨k, hk⟩
    have hklo : -2 < k := by nlinarith [hnpos, hb.1, hb.2, hk]
    have hkhi : k < 2 := by nlinarith [hnpos, hb.1, hb.2, hk]
    have hk3 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk3 with hk1 | hk0 | hkneg
    · have hev : MvPolynomial.eval σ p = -(n : ℤ) := by rw [hk, hk1]; ring
      have hnew : MvPolynomial.eval σ (p + MvPolynomial.C (n : ℤ)) = 0 := by
        change (MvPolynomial.eval σ) (p + MvPolynomial.C (n : ℤ)) = 0
        rw [map_add, MvPolynomial.eval_C, hev]
        ring
      refine ⟨Node.config { C with intEqs := insert (p + MvPolynomial.C (n : ℤ)) C.intEqs },
        by simp, ?_⟩
      exact satisfies_add_intEq hσ hnew
    · have hev : MvPolynomial.eval σ p = 0 := by rw [hk, hk0]; ring
      refine ⟨Node.config { C with intEqs := insert p C.intEqs }, by simp, ?_⟩
      exact satisfies_add_intEq hσ hev
    · have hev : MvPolynomial.eval σ p = (n : ℤ) := by rw [hk, hkneg]; ring
      have hnew : MvPolynomial.eval σ (p - MvPolynomial.C (n : ℤ)) = 0 := by
        change (MvPolynomial.eval σ) (p - MvPolynomial.C (n : ℤ)) = 0
        rw [map_sub, MvPolynomial.eval_C, hev]
        ring
      refine ⟨Node.config { C with intEqs := insert (p - MvPolynomial.C (n : ℤ)) C.intEqs },
        by simp, ?_⟩
      exact satisfies_add_intEq hσ hnew
  | @PrimeSqr n s hn hprime hideal =>
    intro σ hσ
    have hmod0 := evalMod_eq_zero_of_mem_IMod n σ hideal
      (fun q hq => hσ.2.2.2.1 n hn q hq)
    have hsq : (evalMod n σ s) ^ 2 - evalMod n σ s = 0 := by
      rw [← evalMod_pow, ← evalMod_sub]
      exact hmod0
    rcases prime_square_root_case hprime hsq with ht0 | ht1
    · refine ⟨Node.config
        { C with eqs := setAt C.eqs n (insert s (C.eqs n)) },
        by simp, ?_⟩
      exact satisfies_add_modEq hσ ht0
    · have hsub : evalMod n σ (s - 1) = 0 := by
        rw [evalMod_sub, evalMod_one, ht1]
        ring
      refine ⟨Node.config
        { C with eqs := setAt C.eqs n (insert (s - 1) (C.eqs n)) },
        by simp, ?_⟩
      exact satisfies_add_modEq hσ hsub

/-! ## Semantic induction over closed derivation trees -/

lemma closedTree_no_nodeHolds {X : Type} {d : Node X} (h : ClosedTree d) :
    NodeValid d → ∀ σ : Valuation X, ¬ NodeHolds d σ := by
  induction h with
  | unsat =>
    intro _ σ hσ
    exact hσ
  | @step C children hrule hchildren ih =>
    intro hv σ hσ
    obtain ⟨d, hdmem, hdholds⟩ := ruleStep_sound hv hrule σ hσ
    have hdvalid : NodeValid d := ruleStep_valid hrule hv d hdmem
    exact (ih d hdmem hdvalid) σ hdholds

end Formalization37PertsevaCav25Smt.Analysis

/-- Proof-side owner for `Formalization37PertsevaCav25Smt.formalization37pertsevacav25smt_soundness`; its statement is fixed by the proof charter. -/
theorem Formalization37PertsevaCav25Smt.Analysis.soundness_proof (hprior : Formalization37PertsevaCav25Smt.Prior) {X : Type} (C : Formalization37PertsevaCav25Smt.Config X) (hC : Formalization37PertsevaCav25Smt.ValidConfig C) (hT : Formalization37PertsevaCav25Smt.ClosedTree (Formalization37PertsevaCav25Smt.Node.config C)) : ¬ Formalization37PertsevaCav25Smt.Satisfiable C := by
  intro hsat
  rcases hsat with ⟨σ, hσ⟩
  exact Formalization37PertsevaCav25Smt.Analysis.closedTree_no_nodeHolds hT hC σ hσ
