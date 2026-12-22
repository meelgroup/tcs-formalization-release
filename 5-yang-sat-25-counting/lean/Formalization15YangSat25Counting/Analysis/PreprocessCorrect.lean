import Formalization15YangSat25Counting.Analysis.Semantics
import Mathlib.Data.List.Nodup

/-!
# Correctness of preprocessing

This file proves that `Program.preprocess` preserves the counted quantity:
normalization of general pseudo-Boolean constraints to positive-coefficient
`>=` form preserves satisfaction under every total assignment, and the root
component has the same variable set as the input formula.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program

section Normalize

variable {VarID : Type} [DecidableEq VarID]

/-- Value contributed by one term under a total assignment. -/
def termVal (t : Term VarID) (σ : VarID → Bool) : Int :=
  if t.lit.eval σ then t.coeff else 0

/-- Raw list sum of term values. -/
def listTermSum (ts : List (Term VarID)) (σ : VarID → Bool) : Int :=
  (ts.map fun t => termVal t σ).sum

lemma rawWeight_eq_listTermSum (c : GeneralPBConstraint VarID) (σ : VarID → Bool) :
    c.rawWeight σ = listTermSum c.terms σ := by
  unfold GeneralPBConstraint.rawWeight listTermSum
  induction c.terms with
  | nil => simp
  | cons t ts ih =>
    simp [termVal, ih, List.sum_cons]
    omega

lemma literal_eval_neg (l : Literal VarID) (σ : VarID → Bool) :
    l.neg.eval σ = !(l.eval σ) := by
  cases l with
  | mk var pos =>
    cases pos <;> simp [Literal.neg, Literal.eval]

/-- Value of one pair in an association list. -/
def pairValue (p : Literal VarID × Int) (σ : VarID → Bool) : Int :=
  if p.1.eval σ then p.2 else 0

/-- Weight of a literal-coefficient association list. -/
def pairWeight (pairs : List (Literal VarID × Int)) (σ : VarID → Bool) : Int :=
  (pairs.map fun p => pairValue p σ).sum

lemma pairValue_cons (l : Literal VarID) (a : Int) (rest : List (Literal VarID × Int))
    (σ : VarID → Bool) :
    pairWeight ((l, a) :: rest) σ = pairValue (l, a) σ + pairWeight rest σ := by
  simp [pairWeight, List.map_cons, List.sum_cons]

lemma addLiteralCoeff_weight (pairs : List (Literal VarID × Int)) (l : Literal VarID)
    (a : Int) (σ : VarID → Bool) :
    pairWeight (addLiteralCoeff VarID pairs l a) σ
      = pairWeight pairs σ + (if l.eval σ then a else 0) := by
  induction pairs with
  | nil => simp [addLiteralCoeff, pairWeight, pairValue]
  | cons p ps ih =>
    rcases p with ⟨pl, pc⟩
    by_cases hp : pl = l
    · cases hp
      have hstep : addLiteralCoeff VarID ((l, pc) :: ps) l a
          = (l, pc + a) :: ps := by simp [addLiteralCoeff]
      rw [hstep, pairValue_cons, pairValue_cons]
      simp only [pairValue]
      by_cases hl : l.eval σ <;> simp [hl] <;> omega
    · have hstep : addLiteralCoeff VarID ((pl, pc) :: ps) l a
          = (pl, pc) :: addLiteralCoeff VarID ps l a := by simp [addLiteralCoeff, hp]
      rw [hstep, pairValue_cons, pairValue_cons, ih]
      omega

lemma addLiteralCoeff_key_mem (pairs : List (Literal VarID × Int)) (l : Literal VarID)
    (a : Int) (k : Literal VarID) :
    k ∈ (addLiteralCoeff VarID pairs l a).map Prod.fst
      ↔ k = l ∨ k ∈ pairs.map Prod.fst := by
  induction pairs with
  | nil => simp [addLiteralCoeff]
  | cons p ps ih =>
    rcases p with ⟨pl, pc⟩
    by_cases hp : pl = l
    · cases hp
      have hstep : addLiteralCoeff VarID ((l, pc) :: ps) l a = (l, pc + a) :: ps := by
        simp [addLiteralCoeff]
      rw [hstep]
      simp
    · have hstep : addLiteralCoeff VarID ((pl, pc) :: ps) l a
          = (pl, pc) :: addLiteralCoeff VarID ps l a := by simp [addLiteralCoeff, hp]
      rw [hstep, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
      constructor
      · rintro (hpl | hl | hm)
        · exact Or.inr (Or.inl hpl)
        · exact Or.inl hl
        · exact Or.inr (Or.inr hm)
      · rintro (hl | hpl | hm)
        · exact Or.inr (Or.inl hl)
        · exact Or.inl hpl
        · exact Or.inr (Or.inr hm)

lemma addLiteralCoeff_keys_nodup (pairs : List (Literal VarID × Int)) (l : Literal VarID)
    (a : Int) (h : (pairs.map Prod.fst).Nodup) :
    ((addLiteralCoeff VarID pairs l a).map Prod.fst).Nodup := by
  induction pairs with
  | nil => simp [addLiteralCoeff]
  | cons p ps ih =>
    have h' := h
    simp only [List.map_cons, List.nodup_cons] at h'
    by_cases hp : p.1 = l
    · subst hp
      simp only [addLiteralCoeff, if_pos rfl, List.map_cons]
      exact List.nodup_cons.mpr ⟨h'.1, h'.2⟩
    · simp only [addLiteralCoeff, if_neg hp, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hpnew
        have hmem := (addLiteralCoeff_key_mem ps l a p.1).mp hpnew
        exact hmem.elim hp (fun hmemold => h'.1 hmemold)
      · exact ih h'.2

/-- One normalization step preserves the invariant `pairWeight - shift`. -/
lemma normalizeGE_step_spec (t : Term VarID) (pairs : List (Literal VarID × Int))
    (shift : Int) (σ : VarID → Bool) :
    let step : List (Literal VarID × Int) × Int :=
      if t.coeff = 0 then (pairs, shift)
      else if 0 < t.coeff then
        (addLiteralCoeff VarID pairs t.lit t.coeff, shift)
      else
        let b := -t.coeff
        (addLiteralCoeff VarID pairs t.lit.neg b, shift + b)
    pairWeight step.1 σ - step.2 = (pairWeight pairs σ - shift) + termVal t σ := by
  dsimp only
  by_cases h0 : t.coeff = 0
  · simp [h0, termVal]
  · by_cases hpos : 0 < t.coeff
    · simp only [h0, hpos, if_false, if_true]
      rw [addLiteralCoeff_weight]
      simp [termVal]
      omega
    · have hneg : t.coeff < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
      have hbpos : 0 < -t.coeff := by omega
      simp only [h0, hpos, if_false]
      rw [addLiteralCoeff_weight]
      have hnegEval : t.lit.neg.eval σ = !(t.lit.eval σ) := literal_eval_neg t.lit σ
      simp only [termVal]
      by_cases hl : t.lit.eval σ
      · simp [hnegEval, hl]
        omega
      · simp [hnegEval, hl]

lemma normalizeGEPairs_foldl_spec (terms : List (Term VarID))
    (pairs : List (Literal VarID × Int)) (shift : Int) (σ : VarID → Bool) :
    let r := terms.foldl
      (fun acc t =>
        if t.coeff = 0 then acc
        else if 0 < t.coeff then
          (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b))
      (pairs, shift)
    pairWeight r.1 σ - r.2 = (pairWeight pairs σ - shift) + listTermSum terms σ := by
  induction terms generalizing pairs shift with
  | nil => simp [listTermSum, pairWeight]
  | cons t ts ih =>
    have hstep := normalizeGE_step_spec t pairs shift σ
    -- unfold one foldl step
    have hfold : (t :: ts).foldl
      (fun acc t =>
        if t.coeff = 0 then acc
        else if 0 < t.coeff then
          (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b))
      (pairs, shift)
      = ts.foldl
      (fun acc t =>
        if t.coeff = 0 then acc
        else if 0 < t.coeff then
          (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b))
      (if t.coeff = 0 then (pairs, shift)
        else if 0 < t.coeff then
          (addLiteralCoeff VarID pairs t.lit t.coeff, shift)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID pairs t.lit.neg b, shift + b)) := by
      simp only [List.foldl_cons]
    rw [hfold]
    dsimp only at hstep ⊢
    have hih := ih (if t.coeff = 0 then (pairs, shift)
        else if 0 < t.coeff then
          (addLiteralCoeff VarID pairs t.lit t.coeff, shift)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID pairs t.lit.neg b, shift + b)).1
      (if t.coeff = 0 then (pairs, shift)
        else if 0 < t.coeff then
          (addLiteralCoeff VarID pairs t.lit t.coeff, shift)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID pairs t.lit.neg b, shift + b)).2
    simp only [listTermSum, List.map_cons, List.sum_cons]
    rw [hih, hstep]
    simp only [listTermSum] at hih ⊢
    omega

lemma normalizeGEPairs_spec (terms : List (Term VarID)) (σ : VarID → Bool) :
    pairWeight (normalizeGEPairs VarID terms).1 σ - (normalizeGEPairs VarID terms).2
      = listTermSum terms σ := by
  unfold normalizeGEPairs
  have h := normalizeGEPairs_foldl_spec terms [] 0 σ
  dsimp only at h
  rw [h]
  simp [pairWeight]

lemma normalizeGEPairs_keys_nodup (terms : List (Term VarID)) :
    ((normalizeGEPairs VarID terms).1.map Prod.fst).Nodup := by
  unfold normalizeGEPairs
  -- use a direct generalized induction
  suffices h : ∀ (ts : List (Term VarID)) (pairs : List (Literal VarID × Int)) (shift : Int),
      (pairs.map Prod.fst).Nodup →
      ((ts.foldl
        (fun acc t =>
          if t.coeff = 0 then acc
          else if 0 < t.coeff then
            (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
          else
            let b := -t.coeff
            (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b))
        (pairs, shift)).1.map Prod.fst).Nodup by
    simpa using h terms [] 0 (by simp)
  intro ts
  induction ts with
  | nil => intro pairs shift hp; simpa using hp
  | cons t ts ih =>
    intro pairs shift hp
    simp only [List.foldl_cons]
    apply ih
    change (List.map Prod.fst
      (if t.coeff = 0 then (pairs, shift)
       else if 0 < t.coeff then
        (addLiteralCoeff VarID pairs t.lit t.coeff, shift)
       else
        let b := -t.coeff
        (addLiteralCoeff VarID pairs t.lit.neg b, shift + b)).1).Nodup
    by_cases h0 : t.coeff = 0
    · rw [if_pos h0]
      exact hp
    · by_cases hpos : 0 < t.coeff
      · rw [if_neg h0, if_pos hpos]
        exact addLiteralCoeff_keys_nodup pairs t.lit t.coeff hp
      · rw [if_neg h0, if_neg hpos]
        exact addLiteralCoeff_keys_nodup pairs t.lit.neg (-t.coeff) hp

/-- Map one nonzero-coefficient pair to a term. -/
def pairToTerm (p : Literal VarID × Int) : Option (Term VarID) :=
  if p.2 = 0 then none else some { coeff := p.2, lit := p.1 }

lemma pairsToTerms_eq_filterMap (pairs : List (Literal VarID × Int)) :
    pairsToTerms VarID pairs
      = (pairs.filterMap pairToTerm).toFinset := by
  unfold pairsToTerms pairToTerm
  rfl

lemma filterMap_pairToTerm_nodup (pairs : List (Literal VarID × Int))
    (h : (pairs.map Prod.fst).Nodup) :
    (pairs.filterMap pairToTerm).Nodup := by
  induction pairs with
  | nil => simp [List.filterMap]
  | cons p ps ih =>
    have h' := h
    simp only [List.map_cons, List.nodup_cons] at h'
    simp only [List.filterMap, pairToTerm] at ih ⊢
    by_cases hp2 : p.2 = 0
    · simp only [hp2, if_true]
      exact ih h'.2
    · simp only [hp2, if_false, List.nodup_cons]
      refine ⟨?_, ih h'.2⟩
      intro hmem
      simp only [List.mem_filterMap] at hmem
      obtain ⟨q, hqmem, hqeq⟩ := hmem
      have hlit : q.1 = p.1 := by
        unfold pairToTerm at hqeq
        split at hqeq
        · simp at hqeq
        · injection hqeq with h
          simpa using congrArg Term.lit h
      have hqkey : q.1 ∈ ps.map Prod.fst := by
        simp only [List.mem_map]
        exact ⟨q, hqmem, rfl⟩
      rw [hlit] at hqkey
      exact h'.1 hqkey

lemma termVal_pairToTerm (p : Literal VarID × Int) (σ : VarID → Bool) :
    (match pairToTerm p with
      | none => 0
      | some t => termVal t σ) = pairValue p σ := by
  unfold pairToTerm pairValue termVal
  by_cases h : p.2 = 0 <;> simp [h]

lemma list_map_termVal_filterMap_sum (pairs : List (Literal VarID × Int))
    (σ : VarID → Bool) :
    (List.map (fun t => termVal t σ) (pairs.filterMap pairToTerm)).sum
      = pairWeight pairs σ := by
  induction pairs with
  | nil => simp [pairWeight]
  | cons p ps ih =>
    rcases p with ⟨pl, pc⟩
    by_cases hp2 : pc = 0
    · subst pc
      simp only [List.filterMap, pairToTerm, if_true, List.map_cons, List.sum_cons]
      have hz : pairValue (pl, 0) σ = 0 := by simp [pairValue]
      rw [ih]
      simp [pairWeight, hz]
    · simp only [List.filterMap, pairToTerm, hp2, if_false, List.map_cons, List.sum_cons]
      rw [ih]
      simp [termVal, pairValue, pairWeight, List.map_cons, List.sum_cons]

lemma pairsToTerms_pbTotalWeight (pairs : List (Literal VarID × Int))
    (h : (pairs.map Prod.fst).Nodup) (d : Int) (σ : VarID → Bool) :
    pbTotalWeight ({ terms := pairsToTerms VarID pairs, degree := d } : PBConstraint VarID) σ
      = pairWeight pairs σ := by
  unfold pbTotalWeight
  change (pairsToTerms VarID pairs).sum (fun t => termVal t σ) = pairWeight pairs σ
  rw [pairsToTerms_eq_filterMap]
  have hnodup := filterMap_pairToTerm_nodup pairs h
  rw [List.sum_toFinset (fun t => termVal t σ) hnodup]
  exact list_map_termVal_filterMap_sum pairs σ

lemma addLiteralCoeff_coeff_pos (pairs : List (Literal VarID × Int)) (l : Literal VarID)
    (a : Int) (ha : 0 < a) (hp : ∀ p ∈ pairs, 0 < p.2) :
    ∀ p ∈ addLiteralCoeff VarID pairs l a, 0 < p.2 := by
  induction pairs with
  | nil =>
    intro p hp'
    simp only [addLiteralCoeff, List.mem_singleton] at hp'
    subst hp'
    exact ha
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
      · have hqc : 0 < qc := hp (l, qc) (by simp)
        omega
      · exact hp p (by simp [hmem])
    · have hstep : addLiteralCoeff VarID ((ql, qc) :: qs) l a
          = (ql, qc) :: addLiteralCoeff VarID qs l a := by simp [addLiteralCoeff, hql]
      rw [hstep]
      intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hmem
      · exact hp (ql, qc) (by simp)
      · exact ih (fun q hq => hp q (by simp [hq])) p hmem

lemma normalizeGE_step_coeff_pos (t : Term VarID)
    (acc : List (Literal VarID × Int) × Int)
    (hacc : ∀ p ∈ acc.1, 0 < p.2) :
    ∀ p ∈ (if t.coeff = 0 then acc
      else if 0 < t.coeff then
        (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
      else
        let b := -t.coeff
        (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b)).1, 0 < p.2 := by
  by_cases h0 : t.coeff = 0
  · rw [if_pos h0]
    exact hacc
  · by_cases hpos : 0 < t.coeff
    · rw [if_neg h0, if_pos hpos]
      exact addLiteralCoeff_coeff_pos acc.1 t.lit t.coeff hpos hacc
    · rw [if_neg h0, if_neg hpos]
      apply addLiteralCoeff_coeff_pos
      · have hneg : t.coeff < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
        omega
      · exact hacc

lemma normalizeGEPairs_foldl_coeff_pos (terms : List (Term VarID))
    (acc : List (Literal VarID × Int) × Int)
    (hacc : ∀ p ∈ acc.1, 0 < p.2) :
    ∀ p ∈ (terms.foldl
      (fun acc t =>
        if t.coeff = 0 then acc
        else if 0 < t.coeff then
          (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
        else
          let b := -t.coeff
          (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b)) acc).1, 0 < p.2 := by
  induction terms generalizing acc with
  | nil => simpa using hacc
  | cons t ts ih =>
    simp only [List.foldl_cons]
    apply ih
    change ∀ p ∈ (if t.coeff = 0 then acc
      else if 0 < t.coeff then
        (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
      else
        let b := -t.coeff
        (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b)).1, 0 < p.2
    exact normalizeGE_step_coeff_pos t acc hacc

lemma normalizeGEPairs_coeff_pos (terms : List (Term VarID)) :
    ∀ p ∈ (normalizeGEPairs VarID terms).1, 0 < p.2 := by
  unfold normalizeGEPairs
  exact normalizeGEPairs_foldl_coeff_pos terms ([], 0) (by simp)

lemma pairsToTerms_coeff_pos (pairs : List (Literal VarID × Int))
    (hp : ∀ p ∈ pairs, 0 < p.2) :
    ∀ t ∈ pairsToTerms VarID pairs, 0 < t.coeff := by
  intro t ht
  rw [pairsToTerms_eq_filterMap, List.mem_toFinset, List.mem_filterMap] at ht
  obtain ⟨p, hpmem, hpt⟩ := ht
  rcases p with ⟨pl, pc⟩
  by_cases hpc : pc = 0
  · simp [pairToTerm, hpc] at hpt
  · simp only [pairToTerm, hpc, if_false, Option.some.injEq] at hpt
    subst hpt
    exact hp (pl, pc) hpmem

lemma normalizeGE_coeff_pos (terms : List (Term VarID)) (degree : Int) :
    ∀ t ∈ (normalizeGE VarID terms degree).terms, 0 < t.coeff := by
  intro t ht
  unfold normalizeGE at ht
  exact pairsToTerms_coeff_pos _ (normalizeGEPairs_coeff_pos terms) t ht

lemma normalizeGE_pbTotalWeight (terms : List (Term VarID)) (degree : Int)
    (σ : VarID → Bool) :
    pbTotalWeight (normalizeGE VarID terms degree) σ
      = listTermSum terms σ + (normalizeGEPairs VarID terms).2 := by
  unfold normalizeGE
  set r := normalizeGEPairs VarID terms
  have hw : pbTotalWeight
      ({ terms := pairsToTerms VarID r.1, degree := degree + r.2 } : PBConstraint VarID) σ
      = pairWeight r.1 σ :=
    pairsToTerms_pbTotalWeight r.1 (normalizeGEPairs_keys_nodup terms) _ σ
  change pbTotalWeight
      ({ terms := pairsToTerms VarID r.1, degree := degree + r.2 } : PBConstraint VarID) σ = _
  rw [hw]
  have hspec := normalizeGEPairs_spec terms σ
  change pairWeight r.1 σ - r.2 = listTermSum terms σ at hspec
  omega

lemma normalizeGE_satisfied_iff (terms : List (Term VarID)) (degree : Int)
    (σ : VarID → Bool) :
    PBSat (normalizeGE VarID terms degree) σ ↔ degree ≤ listTermSum terms σ := by
  unfold PBSat normalizeGE
  set r := normalizeGEPairs VarID terms
  have hw : pbTotalWeight
      ({ terms := pairsToTerms VarID r.1, degree := degree + r.2 } : PBConstraint VarID) σ
      = listTermSum terms σ + r.2 := by
    have := normalizeGE_pbTotalWeight terms degree σ
    simpa [normalizeGE, r] using this
  change degree + r.2 ≤ pbTotalWeight
      ({ terms := pairsToTerms VarID r.1, degree := degree + r.2 } : PBConstraint VarID) σ ↔ _
  rw [hw]
  omega

lemma listTermSum_negateTerms (terms : List (Term VarID)) (σ : VarID → Bool) :
    listTermSum (negateTerms VarID terms) σ = - listTermSum terms σ := by
  unfold listTermSum negateTerms
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have hterm : termVal { t with coeff := -t.coeff } σ = - termVal t σ := by
      cases t with
      | mk coeff lit =>
        simp [termVal]
        split <;> simp
    rw [hterm, ih]
    omega

lemma normalizeGE_negated_satisfied_iff (terms : List (Term VarID)) (degree : Int)
    (σ : VarID → Bool) :
    PBSat (normalizeGE VarID (negateTerms VarID terms) (-degree)) σ
      ↔ listTermSum terms σ ≤ degree := by
  rw [normalizeGE_satisfied_iff, listTermSum_negateTerms]
  omega

lemma normalizeGE_general_ge_iff (terms : List (Term VarID)) (degree : Int)
    (σ : VarID → Bool) :
    PBSat (normalizeGE VarID terms degree) σ
      ↔ (GeneralPBConstraint.mk terms PBRelation.ge degree).Satisfied σ := by
  simp only [normalizeGE_satisfied_iff, GeneralPBConstraint.Satisfied,
    rawWeight_eq_listTermSum]

lemma normalizeGE_general_le_iff (terms : List (Term VarID)) (degree : Int)
    (σ : VarID → Bool) :
    PBSat (normalizeGE VarID (negateTerms VarID terms) (-degree)) σ
      ↔ (GeneralPBConstraint.mk terms PBRelation.le degree).Satisfied σ := by
  simp only [normalizeGE_negated_satisfied_iff, GeneralPBConstraint.Satisfied,
    rawWeight_eq_listTermSum]

end Normalize

section Preprocess

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma rawConstraintKeys_fst (i j : Cid) (tag : Nat) (c : GeneralPBConstraint VarID)
    (hk : (j, tag) ∈ rawConstraintKeys VarID Cid i c) : j = i := by
  unfold rawConstraintKeys at hk
  cases hrel : c.rel with
  | ge | le =>
    rw [hrel] at hk
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hk
    exact hk.1
  | eq =>
    rw [hrel] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

lemma preprocessCstr_satisfied_of_raw_satisfied (F : PBFormula VarID Cid)
    (i : Cid) (tag : Nat) (σ : VarID → Bool)
    (hk : (i, tag) ∈ rawConstraintKeys VarID Cid i (F.cstr i))
    (hraw : (F.cstr i).Satisfied σ) :
    PBSat (preprocessCstr VarID Cid F (i, tag)) σ := by
  cases hrel : (F.cstr i).rel with
  | ge =>
    unfold rawConstraintKeys at hk
    rw [hrel] at hk
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hk
    obtain ⟨_, htag⟩ := hk
    subst tag
    simp only [preprocessCstr, hrel, if_true]
    rw [normalizeGE_satisfied_iff]
    have hw : listTermSum (F.cstr i).terms σ = (F.cstr i).rawWeight σ :=
      (rawWeight_eq_listTermSum (F.cstr i) σ).symm
    have hraw' : (F.cstr i).degree ≤ (F.cstr i).rawWeight σ := by
      simpa [GeneralPBConstraint.Satisfied, hrel] using hraw
    omega
  | le =>
    unfold rawConstraintKeys at hk
    rw [hrel] at hk
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hk
    obtain ⟨_, htag⟩ := hk
    subst tag
    simp only [preprocessCstr, hrel, if_true]
    rw [normalizeGE_negated_satisfied_iff]
    have hw : listTermSum (F.cstr i).terms σ = (F.cstr i).rawWeight σ :=
      (rawWeight_eq_listTermSum (F.cstr i) σ).symm
    have hraw' : (F.cstr i).rawWeight σ ≤ (F.cstr i).degree := by
      simpa [GeneralPBConstraint.Satisfied, hrel] using hraw
    omega
  | eq =>
    unfold rawConstraintKeys at hk
    rw [hrel] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    rcases hk with ⟨_, htag⟩ | ⟨_, htag⟩
    · subst tag
      simp only [preprocessCstr, hrel, if_true, zero_ne_one, if_false]
      rw [normalizeGE_satisfied_iff]
      have hw : listTermSum (F.cstr i).terms σ = (F.cstr i).degree := by
        simpa [GeneralPBConstraint.Satisfied, hrel, rawWeight_eq_listTermSum] using hraw
      omega
    · subst tag
      simp only [preprocessCstr, hrel, one_ne_zero, if_false, if_true]
      rw [normalizeGE_negated_satisfied_iff]
      have hw : listTermSum (F.cstr i).terms σ = (F.cstr i).degree := by
        simpa [GeneralPBConstraint.Satisfied, hrel, rawWeight_eq_listTermSum] using hraw
      omega

lemma raw_satisfied_of_all_rawKeys (F : PBFormula VarID Cid)
    (i : Cid) (σ : VarID → Bool)
    (hall : ∀ tag, (i, tag) ∈ rawConstraintKeys VarID Cid i (F.cstr i) →
      PBSat (preprocessCstr VarID Cid F (i, tag)) σ) :
    (F.cstr i).Satisfied σ := by
  cases hrel : (F.cstr i).rel with
  | ge =>
    have h0 := hall 0 (by simp [rawConstraintKeys, hrel])
    have h0' := h0
    simp only [preprocessCstr, hrel, if_true] at h0'
    rw [normalizeGE_satisfied_iff] at h0'
    simp only [GeneralPBConstraint.Satisfied, hrel]
    rw [rawWeight_eq_listTermSum]
    exact h0'
  | le =>
    have h0 := hall 0 (by simp [rawConstraintKeys, hrel])
    have h0' := h0
    simp only [preprocessCstr, hrel, if_true] at h0'
    rw [normalizeGE_negated_satisfied_iff] at h0'
    simp only [GeneralPBConstraint.Satisfied, hrel]
    rw [rawWeight_eq_listTermSum]
    exact h0'
  | eq =>
    have h0 := hall 0 (by simp [rawConstraintKeys, hrel])
    have h1 := hall 1 (by simp [rawConstraintKeys, hrel])
    have h0' := h0
    have h1' := h1
    simp only [preprocessCstr, hrel, if_true, zero_ne_one, if_false] at h0'
    simp only [preprocessCstr, hrel, one_ne_zero, if_false, if_true] at h1'
    rw [normalizeGE_satisfied_iff] at h0'
    rw [normalizeGE_negated_satisfied_iff] at h1'
    simp only [GeneralPBConstraint.Satisfied, hrel]
    rw [rawWeight_eq_listTermSum]
    omega

lemma preprocess_satisfied_iff (F : PBFormula VarID Cid) (σ : VarID → Bool) :
    componentSatisfied (preprocess VarID Cid F) σ ↔ F.Satisfies σ := by
  constructor
  · intro hcomp i hi
    apply raw_satisfied_of_all_rawKeys F i σ
    intro tag hk
    apply hcomp (i, tag)
    unfold preprocess
    simp only [Finset.mem_biUnion]
    exact ⟨i, hi, hk⟩
  · intro hF k hk
    unfold preprocess at hk
    simp only [Finset.mem_biUnion] at hk
    obtain ⟨i, hi, hki⟩ := hk
    rcases k with ⟨j, tag⟩
    have hji : j = i := rawConstraintKeys_fst i j tag (F.cstr i) hki
    subst j
    exact preprocessCstr_satisfied_of_raw_satisfied F i tag σ hki (hF i hi)

lemma componentModelCount_preprocess (F : PBFormula VarID Cid) :
    componentModelCount (preprocess VarID Cid F) = modelCount F := by
  classical
  unfold componentModelCount modelCount
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro σ
  have hfun : extendOnSet (preprocess VarID Cid F).vars σ = F.extendAssignment σ := rfl
  rw [hfun]
  exact preprocess_satisfied_iff F (F.extendAssignment σ)

end Preprocess
