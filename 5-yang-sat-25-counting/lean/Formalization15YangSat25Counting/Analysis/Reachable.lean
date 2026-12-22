import Formalization15YangSat25Counting.Analysis.PreprocessCorrect

/-!
# Reachable residual components and cache-key semantics

This file introduces the invariant tying every residual component reached by
`Program.count` to the preprocessed root component, proves its preservation
under restriction, satisfied-constraint dropping and component splitting, and
proves that the semantic cache key determines the residual model count.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program

section RootAndReach

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

/-- Root components are well formed: every listed term's variable is in the root
variable set and all coefficients are strictly positive. -/
def RootWellFormed (R : Component VarID Cid) : Prop :=
  (∀ i ∈ R.cstrIds, ∀ t ∈ (R.cstr i).terms, t.lit.var ∈ R.vars) ∧
  (∀ i ∈ R.cstrIds, ∀ t ∈ (R.cstr i).terms, 0 < t.coeff)

/-- A component is reachable from a root `R` when its variables and constraint
ids are subsets of the root's, and each active constraint's residual terms are
the root constraint's terms filtered to the component's residual variables. -/
def IsReach (R φ : Component VarID Cid) : Prop :=
  φ.vars ⊆ R.vars ∧
  φ.cstrIds ⊆ R.cstrIds ∧
  (∀ i ∈ φ.cstrIds, (φ.cstr i).terms =
    (R.cstr i).terms.filter (fun t => t.lit.var ∈ φ.vars))

lemma IsReach.terms_vars_mem {R φ : Component VarID Cid} (hR : IsReach R φ)
    {i : Cid} (hi : i ∈ φ.cstrIds) {t : Term VarID} (ht : t ∈ (φ.cstr i).terms) :
    t.lit.var ∈ φ.vars := by
  have h := hR.2.2 i hi
  rw [h] at ht
  exact (Finset.mem_filter.mp ht).2

lemma IsReach.coeff_pos {R φ : Component VarID Cid} (hWF : RootWellFormed R)
    (hR : IsReach R φ) {i : Cid} (hi : i ∈ φ.cstrIds) {t : Term VarID}
    (ht : t ∈ (φ.cstr i).terms) : 0 < t.coeff := by
  have h := hR.2.2 i hi
  rw [h] at ht
  have htR : t ∈ (R.cstr i).terms := (Finset.mem_filter.mp ht).1
  exact hWF.2 i (hR.2.1 hi) t htR

lemma IsReach.coeff_nonneg {R φ : Component VarID Cid} (hWF : RootWellFormed R)
    (hR : IsReach R φ) {i : Cid} (hi : i ∈ φ.cstrIds) {t : Term VarID}
    (ht : t ∈ (φ.cstr i).terms) : 0 ≤ t.coeff :=
  le_of_lt (hR.coeff_pos hWF hi ht)

lemma isReach_refl {R : Component VarID Cid} (hWF : RootWellFormed R) :
    IsReach R R := by
  refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, ?_⟩
  intro i hi
  ext t
  simp only [Finset.mem_filter]
  constructor
  · intro ht
    exact ⟨ht, hWF.1 i hi t ht⟩
  · intro ht
    exact ht.1

lemma isReach_dropSatisfied {R φ : Component VarID Cid} (hR : IsReach R φ) :
    IsReach R (dropSatisfied VarID Cid φ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [dropSatisfied] using hR.1
  · intro i hi
    simp only [dropSatisfied, Finset.mem_filter] at hi
    exact hR.2.1 hi.1
  · intro i hi
    simp only [dropSatisfied, Finset.mem_filter] at hi
    exact hR.2.2 i hi.1

lemma isReach_restrict {R φ : Component VarID Cid} (hR : IsReach R φ)
    (σ : PartialAssignment VarID) :
    IsReach R (φ.restrict σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [Component.restrict, Finset.mem_filter] at hv
    exact hR.1 hv.1
  · intro i hi
    simp only [Component.restrict] at hi
    exact hR.2.1 hi
  · intro i hi
    have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
    have hterms := hR.2.2 i hiOld
    ext t
    simp only [Component.restrict, PBConstraint.restrict, Finset.mem_filter]
    rw [hterms]
    simp only [Finset.mem_filter]
    tauto

lemma isReach_childComponent {R φ : Component VarID Cid} (hR : IsReach R φ)
    {S : Finset VarID} (hS : S ⊆ φ.vars) :
    IsReach R (childComponent VarID Cid φ S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [childComponent] at hv
    exact hR.1 (hS hv)
  · intro i hi
    simp only [childComponent, childConstraintIds, Finset.mem_filter] at hi
    exact hR.2.1 hi.1
  · intro i hi
    have hiOld : i ∈ φ.cstrIds := by
      simp only [childComponent, childConstraintIds, Finset.mem_filter] at hi
      exact hi.1
    have hterms := hR.2.2 i hiOld
    ext t
    simp only [childComponent, PBConstraint.restrict, Finset.mem_filter]
    rw [hterms]
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨h.1.1, h.2⟩
    · intro h
      rcases Finset.mem_filter.mp h with ⟨hRmem, hvarS⟩
      exact ⟨⟨hRmem, hS hvarS⟩, hvarS⟩

end RootAndReach

section PreprocessRoot

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

/-- Variable set of a raw term list. -/
def litVarSet (terms : List (Term VarID)) : Finset VarID :=
  (terms.map fun t => t.lit.var).toFinset

lemma mem_litVarSet {terms : List (Term VarID)} {v : VarID} :
    v ∈ litVarSet terms ↔ ∃ t ∈ terms, t.lit.var = v := by
  unfold litVarSet
  simp [List.mem_toFinset, List.mem_map]

lemma addLiteralCoeff_vars_mem (pairs : List (Literal VarID × Int))
    (l : Literal VarID) (a : Int) (S : Finset VarID)
    (hp : ∀ p ∈ pairs, p.1.var ∈ S) (hl : l.var ∈ S) :
    ∀ p ∈ addLiteralCoeff VarID pairs l a, p.1.var ∈ S := by
  induction pairs with
  | nil =>
    intro p hp'
    simp only [addLiteralCoeff, List.mem_singleton] at hp'
    subst hp'
    exact hl
  | cons q qs ih =>
    rcases q with ⟨ql, qc⟩
    by_cases hql : ql = l
    · cases hql
      have hstep : addLiteralCoeff VarID ((l, qc) :: qs) l a = (l, qc + a) :: qs := by
        simp [addLiteralCoeff]
      rw [hstep]
      intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hmem
      · exact hl
      · exact hp p (by simp [hmem])
    · have hstep : addLiteralCoeff VarID ((ql, qc) :: qs) l a
          = (ql, qc) :: addLiteralCoeff VarID qs l a := by simp [addLiteralCoeff, hql]
      rw [hstep]
      intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hmem
      · exact hp (ql, qc) (by simp)
      · exact ih (fun q hq => hp q (by simp [hq])) p hmem

lemma normalizeGEPairs_vars_mem (terms : List (Term VarID)) :
    ∀ p ∈ (normalizeGEPairs VarID terms).1, p.1.var ∈ litVarSet terms := by
  unfold normalizeGEPairs
  have hfold : ∀ (ts : List (Term VarID))
      (acc : List (Literal VarID × Int) × Int)
      (S : Finset VarID),
      (∀ p ∈ acc.1, p.1.var ∈ S) →
      (∀ t ∈ ts, t.lit.var ∈ S) →
      ∀ p ∈ (ts.foldl
        (fun acc t =>
          if t.coeff = 0 then acc
          else if 0 < t.coeff then
            (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
          else
            let b := -t.coeff
            (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b)) acc).1,
        p.1.var ∈ S := by
    intro ts
    induction ts with
    | nil => intro acc S hacc hts; simpa using hacc
    | cons t rest ih =>
      intro acc S hacc hts
      simp only [List.foldl_cons]
      apply ih
      · change ∀ p ∈ (if t.coeff = 0 then acc
          else if 0 < t.coeff then
            (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
          else
            let b := -t.coeff
            (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b)).1,
          p.1.var ∈ S
        by_cases h0 : t.coeff = 0
        · rw [if_pos h0]; exact hacc
        · by_cases hpos : 0 < t.coeff
          · rw [if_neg h0, if_pos hpos]
            exact addLiteralCoeff_vars_mem acc.1 t.lit t.coeff S hacc (hts t (by simp))
          · rw [if_neg h0, if_neg hpos]
            apply addLiteralCoeff_vars_mem acc.1 t.lit.neg (-t.coeff) S hacc
            simpa [Literal.neg] using hts t (by simp)
      · intro u hu
        exact hts u (by simp [hu])
  have := hfold terms ([], 0) (litVarSet terms) (by simp) (by
    intro t ht
    exact mem_litVarSet.mpr ⟨t, ht, rfl⟩)
  simpa using this

lemma pairsToTerms_vars_mem (pairs : List (Literal VarID × Int)) (S : Finset VarID)
    (hp : ∀ p ∈ pairs, p.1.var ∈ S) :
    ∀ t ∈ pairsToTerms VarID pairs, t.lit.var ∈ S := by
  intro t ht
  rw [pairsToTerms_eq_filterMap, List.mem_toFinset, List.mem_filterMap] at ht
  obtain ⟨p, hpmem, hpt⟩ := ht
  rcases p with ⟨pl, pc⟩
  by_cases hpc : pc = 0
  · simp [pairToTerm, hpc] at hpt
  · simp only [pairToTerm, hpc, if_false, Option.some.injEq] at hpt
    subst hpt
    exact hp (pl, pc) hpmem

lemma normalizeGE_vars_mem (terms : List (Term VarID)) (degree : Int) :
    ∀ t ∈ (normalizeGE VarID terms degree).terms, t.lit.var ∈ litVarSet terms := by
  intro t ht
  unfold normalizeGE at ht
  exact pairsToTerms_vars_mem _ (litVarSet terms)
    (normalizeGEPairs_vars_mem terms) t ht

lemma negateTerms_vars_mem (terms : List (Term VarID)) (S : Finset VarID)
    (h : ∀ t ∈ terms, t.lit.var ∈ S) :
    ∀ t ∈ negateTerms VarID terms, t.lit.var ∈ S := by
  intro t ht
  unfold negateTerms at ht
  simp only [List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  exact h u hu

lemma preprocessCstr_terms_props (F : PBFormula VarID Cid) {i : Cid} (hi : i ∈ F.ids)
    (tag : Nat) :
    (∀ t ∈ (preprocessCstr VarID Cid F (i, tag)).terms,
      t.lit.var ∈ F.varSet ∧ 0 < t.coeff) := by
  intro t ht
  have hvarSubset : litVarSet (F.cstr i).terms ⊆ F.varSet := by
    intro v hv
    unfold PBFormula.varSet
    simp only [Finset.mem_biUnion]
    exact ⟨i, hi, by simpa [litVarSet] using hv⟩
  -- split on the raw relation and tag
  have hrawVar : ∀ u ∈ (F.cstr i).terms, u.lit.var ∈ litVarSet (F.cstr i).terms := by
    intro u hu
    exact mem_litVarSet.mpr ⟨u, hu, rfl⟩
  unfold preprocessCstr at ht
  cases hrel : (F.cstr i).rel with
  | ge =>
    simp only [hrel] at ht
    split at ht
    · rename_i htag
      have hv := normalizeGE_vars_mem (F.cstr i).terms (F.cstr i).degree t ht
      exact ⟨hvarSubset hv, normalizeGE_coeff_pos _ _ t ht⟩
    · simp at ht
  | le =>
    simp only [hrel] at ht
    split at ht
    · rename_i htag
      have hv := normalizeGE_vars_mem (negateTerms VarID (F.cstr i).terms)
        (-(F.cstr i).degree) t ht
      have hvraw : t.lit.var ∈ litVarSet (F.cstr i).terms := by
        -- variables of negateTerms are the same
        unfold normalizeGE at hv
        rcases ht with _
        -- use variables-membership lemma on pairs from negateTerms
        have hvlit : t.lit.var ∈ litVarSet (negateTerms VarID (F.cstr i).terms) := by
          exact normalizeGE_vars_mem _ _ t ht
        -- litVarSet of negateTerms equals litVarSet of terms
        have hset : litVarSet (negateTerms VarID (F.cstr i).terms)
            = litVarSet (F.cstr i).terms := by
          unfold litVarSet negateTerms
          rw [List.map_map]
          simp [Function.comp_def]
        rwa [hset] at hvlit
      exact ⟨hvarSubset hvraw, normalizeGE_coeff_pos _ _ t ht⟩
    · simp at ht
  | eq =>
    simp only [hrel] at ht
    split at ht
    · have hv := normalizeGE_vars_mem (F.cstr i).terms (F.cstr i).degree t ht
      exact ⟨hvarSubset hv, normalizeGE_coeff_pos _ _ t ht⟩
    · split at ht
      · have hvlit : t.lit.var ∈ litVarSet (negateTerms VarID (F.cstr i).terms) := by
          exact normalizeGE_vars_mem _ _ t ht
        have hset : litVarSet (negateTerms VarID (F.cstr i).terms)
            = litVarSet (F.cstr i).terms := by
          unfold litVarSet negateTerms
          rw [List.map_map]
          simp [Function.comp_def]
        have hv : t.lit.var ∈ litVarSet (F.cstr i).terms := by
          rwa [hset] at hvlit
        exact ⟨hvarSubset hv, normalizeGE_coeff_pos _ _ t ht⟩
      · simp at ht

lemma preprocess_root_wellFormed (F : PBFormula VarID Cid) :
    RootWellFormed (preprocess VarID Cid F) := by
  constructor
  · intro i hi t ht
    simp only [preprocess] at hi
    simp only [Finset.mem_biUnion] at hi
    obtain ⟨j, hj, hk⟩ := hi
    -- i is a raw key of j, so i = (j, tag)
    rcases i with ⟨j', tag⟩
    have hj' : j' = j := rawConstraintKeys_fst j j' tag (F.cstr j) hk
    subst j'
    have hcstr : (preprocess VarID Cid F).cstr (j, tag)
        = preprocessCstr VarID Cid F (j, tag) := rfl
    rw [hcstr] at ht
    have := (preprocessCstr_terms_props F hj tag t ht).1
    simpa [preprocess] using this
  · intro i hi t ht
    simp only [preprocess] at hi
    simp only [Finset.mem_biUnion] at hi
    obtain ⟨j, hj, hk⟩ := hi
    rcases i with ⟨j', tag⟩
    have hj' : j' = j := rawConstraintKeys_fst j j' tag (F.cstr j) hk
    subst j'
    have hcstr : (preprocess VarID Cid F).cstr (j, tag)
        = preprocessCstr VarID Cid F (j, tag) := rfl
    rw [hcstr] at ht
    exact (preprocessCstr_terms_props F hj tag t ht).2

lemma preprocess_root_reach (F : PBFormula VarID Cid) :
    IsReach (preprocess VarID Cid F) (preprocess VarID Cid F) :=
  isReach_refl (preprocess_root_wellFormed F)

end PreprocessRoot

section KeySemantics

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma key_cstrIds_eq {φ φ' : Component VarID Cid}
    (hkey : φ.key = φ'.key) : φ.cstrIds = φ'.cstrIds :=
  congrArg ComponentKey.cstrIds hkey

lemma key_vars_eq {φ φ' : Component VarID Cid}
    (hkey : φ.key = φ'.key) : φ.vars = φ'.vars :=
  congrArg ComponentKey.vars hkey

lemma key_gaps_eq {φ φ' : Component VarID Cid}
    (hkey : φ.key = φ'.key) : φ.key.gaps = φ'.key.gaps :=
  congrArg ComponentKey.gaps hkey

lemma key_degree_eq {φ φ' : Component VarID Cid}
    (hkey : φ.key = φ'.key) {i : Cid} (hi : i ∈ φ.cstrIds) :
    (φ.cstr i).degree = (φ'.cstr i).degree := by
  have hi' : i ∈ φ'.cstrIds := by
    rw [← key_cstrIds_eq hkey]
    exact hi
  have hmem : (i, (φ.cstr i).degree) ∈ φ'.key.gaps := by
    rw [← key_gaps_eq hkey]
    simp only [Component.key, Finset.mem_image]
    exact ⟨i, hi, rfl⟩
  simp only [Component.key, Finset.mem_image] at hmem
  obtain ⟨j, hj, hpair⟩ := hmem
  have hji : j = i := congrArg Prod.fst hpair
  have hdeg : (φ'.cstr j).degree = (φ.cstr i).degree := congrArg Prod.snd hpair
  subst hji
  exact hdeg.symm

lemma pbConstraint_eq_of_terms_degree {c c' : PBConstraint VarID}
    (ht : c.terms = c'.terms) (hd : c.degree = c'.degree) : c = c' := by
  cases c with
  | mk t d =>
    cases c' with
    | mk t' d' =>
      simp only [PBConstraint.mk.injEq]
      exact ⟨ht, hd⟩

lemma key_cstr_eq {R φ φ' : Component VarID Cid}
    (hR : IsReach R φ) (hR' : IsReach R φ') (hkey : φ.key = φ'.key)
    {i : Cid} (hi : i ∈ φ.cstrIds) : φ.cstr i = φ'.cstr i := by
  have hi' : i ∈ φ'.cstrIds := by rw [← key_cstrIds_eq hkey]; exact hi
  have hterms : (φ.cstr i).terms = (φ'.cstr i).terms := by
    rw [hR.2.2 i hi, hR'.2.2 i hi', key_vars_eq hkey]
  have hdeg : (φ.cstr i).degree = (φ'.cstr i).degree := key_degree_eq hkey hi
  exact pbConstraint_eq_of_terms_degree hterms hdeg

lemma componentSatisfied_iff_of_key_eq {R φ φ' : Component VarID Cid}
    (hR : IsReach R φ) (hR' : IsReach R φ') (hkey : φ.key = φ'.key)
    (σ : VarID → Bool) :
    componentSatisfied φ σ ↔ componentSatisfied φ' σ := by
  have hids : φ.cstrIds = φ'.cstrIds := key_cstrIds_eq hkey
  constructor
  · intro h i hi
    have hiOld : i ∈ φ.cstrIds := by rw [hids]; exact hi
    have hc := key_cstr_eq hR hR' hkey hiOld
    rw [← hc]
    exact h i hiOld
  · intro h i hi
    have hi' : i ∈ φ'.cstrIds := by rw [← hids]; exact hi
    have hc := key_cstr_eq hR hR' hkey hi
    rw [hc]
    exact h i hi'

/-- Any equality of variable finsets transports assignments and their extensions. -/
noncomputable def finsetAssignEquiv {VarID : Type} [DecidableEq VarID]
    {s t : Finset VarID} (h : s = t) :
    ((↑s : Type) → Bool) ≃ ((↑t : Type) → Bool) where
  toFun f y := f ⟨y.1, by rw [h]; exact y.2⟩
  invFun g x := g ⟨x.1, by rw [← h]; exact x.2⟩
  left_inv f := by
    funext x
    simp
  right_inv g := by
    funext y
    simp

lemma extendOnSet_assignEquiv {VarID : Type} [DecidableEq VarID]
    {s t : Finset VarID} (h : s = t) (f : (↑s : Type) → Bool) :
    extendOnSet t (finsetAssignEquiv h f) = extendOnSet s f := by
  funext w
  unfold extendOnSet
  by_cases hw : w ∈ s
  · have hw' : w ∈ t := by rw [← h]; exact hw
    simp only [finsetAssignEquiv, Equiv.coe_fn_mk, hw, hw', dif_pos]
  · have hw' : w ∉ t := by rw [← h]; exact hw
    simp only [hw, hw', dif_pos, dif_neg, not_false_eq_true]

lemma componentModelCount_eq_of_vars_eq_sat {VarID : Type} [DecidableEq VarID]
    {Cid : Type} {φ φ' : Component VarID Cid}
    (hvar : φ.vars = φ'.vars)
    (hsat : ∀ σ, componentSatisfied φ σ ↔ componentSatisfied φ' σ) :
    componentModelCount φ = componentModelCount φ' := by
  classical
  unfold componentModelCount
  apply Fintype.card_congr
  let e := finsetAssignEquiv hvar
  apply Equiv.subtypeEquiv e
  intro f
  have hext : extendOnSet φ'.vars (e f) = extendOnSet φ.vars f :=
    extendOnSet_assignEquiv hvar f
  rw [hext]
  exact hsat _

lemma componentModelCount_eq_of_key_eq {R φ φ' : Component VarID Cid}
    (hR : IsReach R φ) (hR' : IsReach R φ') (hkey : φ.key = φ'.key) :
    componentModelCount φ = componentModelCount φ' := by
  apply componentModelCount_eq_of_vars_eq_sat (key_vars_eq hkey)
  intro σ
  exact componentSatisfied_iff_of_key_eq hR hR' hkey σ

end KeySemantics

end Formalization15YangSat25Counting.Analysis
