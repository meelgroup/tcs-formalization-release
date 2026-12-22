import Formalization15YangSat25Counting.Analysis.Cardinality

/-!
# Correctness of propagation

This file proves that the bounded propagation loop either reports a sound
conflict (the current residual component is unsatisfiable) or preserves the
model count while refining the partial assignment, and that its conflict-free
exit has no remaining zero-degree constraints.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program

section BasicSemantics

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma pbTotalWeight_nonneg (c : PBConstraint VarID)
    (h : ∀ t ∈ c.terms, 0 ≤ t.coeff) (τ : VarID → Bool) :
    0 ≤ pbTotalWeight c τ := by
  unfold pbTotalWeight
  apply Finset.sum_nonneg
  intro t ht
  by_cases hb : t.lit.eval τ
  · simp [hb, h t ht]
  · simp [hb]

lemma componentSatisfied_dropSatisfied_iff (φ : Component VarID Cid)
    (hpos : ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, 0 ≤ t.coeff)
    (τ : VarID → Bool) :
    componentSatisfied (dropSatisfied VarID Cid φ) τ
      ↔ componentSatisfied φ τ := by
  unfold componentSatisfied
  constructor
  · intro h i hi
    by_cases hdeg : 0 < (φ.cstr i).degree
    · have hi' : i ∈ (dropSatisfied VarID Cid φ).cstrIds := by
        simp only [dropSatisfied, Finset.mem_filter]
        exact ⟨hi, hdeg⟩
      exact h i hi'
    · have hle : (φ.cstr i).degree ≤ 0 := le_of_not_gt hdeg
      have hnon := pbTotalWeight_nonneg (φ.cstr i) (hpos i hi) τ
      exact le_trans hle hnon
  · intro h i hi
    simp only [dropSatisfied, Finset.mem_filter] at hi
    exact h i hi.1

lemma componentModelCount_dropSatisfied (φ : Component VarID Cid)
    (hpos : ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, 0 ≤ t.coeff) :
    componentModelCount (dropSatisfied VarID Cid φ) = componentModelCount φ := by
  apply componentModelCount_eq_of_vars_eq_sat (φ := dropSatisfied VarID Cid φ) (φ' := φ)
  · rfl
  · intro σ
    exact componentSatisfied_dropSatisfied_iff φ hpos σ

lemma pbTotalWeight_le_constraintMaxWeight (c : PBConstraint VarID)
    (h : ∀ t ∈ c.terms, 0 ≤ t.coeff) (τ : VarID → Bool) :
    pbTotalWeight c τ ≤ constraintMaxWeight VarID c := by
  unfold pbTotalWeight constraintMaxWeight
  apply Finset.sum_le_sum
  intro t ht
  by_cases hb : t.lit.eval τ
  · simp [hb]
  · simp [hb, h t ht]

lemma pbTotalWeight_le_maxWeight_sub (c : PBConstraint VarID)
    (h : ∀ t ∈ c.terms, 0 ≤ t.coeff) {t : Term VarID} (ht : t ∈ c.terms)
    (τ : VarID → Bool) (hfalse : t.lit.eval τ = false) :
    pbTotalWeight c τ ≤ constraintMaxWeight VarID c - t.coeff := by
  unfold pbTotalWeight constraintMaxWeight
  have herase :
      c.terms.sum (fun u : Term VarID => if u.lit.eval τ then u.coeff else 0)
        = (c.terms.erase t).sum (fun u : Term VarID => if u.lit.eval τ then u.coeff else 0) := by
    have h := Finset.add_sum_erase c.terms
      (fun u : Term VarID => if u.lit.eval τ then u.coeff else 0) ht
    rw [← h]
    simp [hfalse]
  rw [herase]
  have hle : (c.terms.erase t).sum (fun u : Term VarID => if u.lit.eval τ then u.coeff else 0)
      ≤ (c.terms.erase t).sum (fun u : Term VarID => u.coeff) := by
    apply Finset.sum_le_sum
    intro u hu
    have huMem : u ∈ c.terms := Finset.mem_of_mem_erase hu
    by_cases hb : u.lit.eval τ
    · simp [hb]
    · simp [hb, h u huMem]
  have hsplit2 : (c.terms.erase t).sum (fun u : Term VarID => u.coeff)
      = c.terms.sum (fun u : Term VarID => u.coeff) - t.coeff := by
    have h := Finset.add_sum_erase c.terms (fun u : Term VarID => u.coeff) ht
    omega
  omega

end BasicSemantics

section ForcedLiteral

variable {VarID : Type} [DecidableEq VarID] [LinearOrder VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma chooseForcedLiteral_witness {φ : Component VarID Cid} {l : Literal VarID}
    (hchoose : chooseForcedLiteral VarID Cid φ = some l) :
    ∃ i ∈ φ.cstrIds, ∃ t ∈ (φ.cstr i).terms,
      t.lit = l ∧
      constraintMaxWeight VarID (φ.cstr i) - t.coeff < (φ.cstr i).degree := by
  unfold chooseForcedLiteral at hchoose
  set posSet := forcedPosVars VarID Cid φ
  set negSet := forcedNegVars VarID Cid φ
  cases hmin : Finset.min (posSet ∪ negSet) with
  | top =>
    simp [hmin] at hchoose
  | coe v =>
    have hvunion : v ∈ posSet ∪ negSet := Finset.mem_of_min hmin
    rw [Finset.mem_union] at hvunion
    by_cases hvpos : v ∈ posSet
    · have hl : ({ var := v, pos := true } : Literal VarID) = l := by
        simpa [hmin, hvpos] using hchoose
      have hvpos' : v ∈ forcedPosVars VarID Cid φ := by simpa [posSet] using hvpos
      unfold forcedPosVars at hvpos'
      rw [Finset.mem_biUnion] at hvpos'
      obtain ⟨i, hi, hvterm⟩ := hvpos'
      rw [Finset.mem_image] at hvterm
      obtain ⟨t, ht, htvar⟩ := hvterm
      rw [Finset.mem_filter] at ht
      refine ⟨i, hi, t, ht.1, ?_, ht.2.2⟩
      cases t with
      | mk coeff lit =>
        cases lit with
        | mk var pos =>
          simp only at htvar ht
          subst htvar
          have hpos : pos = true := ht.2.1
          cases pos
          · simp at hpos
          · simpa [Literal.mk.injEq, hpos] using hl
    · have hvneg : v ∈ negSet := hvunion.resolve_left hvpos
      have hl : ({ var := v, pos := false } : Literal VarID) = l := by
        simpa [hmin, hvpos] using hchoose
      have hvneg' : v ∈ forcedNegVars VarID Cid φ := by simpa [negSet] using hvneg
      unfold forcedNegVars at hvneg'
      rw [Finset.mem_biUnion] at hvneg'
      obtain ⟨i, hi, hvterm⟩ := hvneg'
      rw [Finset.mem_image] at hvterm
      obtain ⟨t, ht, htvar⟩ := hvterm
      rw [Finset.mem_filter] at ht
      refine ⟨i, hi, t, ht.1, ?_, ht.2.2⟩
      cases t with
      | mk coeff lit =>
        cases lit with
        | mk var pos =>
          simp only at htvar ht
          subst htvar
          have hneg : pos = false := ht.2.1
          cases pos
          · simpa [Literal.mk.injEq, hneg] using hl
          · simp at hneg

lemma forced_literal_true {φ : Component VarID Cid} {l : Literal VarID}
    (hpos : ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, 0 ≤ t.coeff)
    (hchoose : chooseForcedLiteral VarID Cid φ = some l)
    (τ : VarID → Bool) (hsat : componentSatisfied φ τ) :
    l.eval τ = true := by
  cases hval : l.eval τ with
  | true => rfl
  | false =>
    obtain ⟨i, hi, t, ht, hlit, hbound⟩ := chooseForcedLiteral_witness hchoose
    have hfalse : t.lit.eval τ = false := by
      rw [hlit]; exact hval
    have hle := pbTotalWeight_le_maxWeight_sub (φ.cstr i) (hpos i hi) ht τ hfalse
    have hc := hsat i hi
    unfold PBSat at hc
    omega

lemma literal_evalPartial_congr (l : Literal VarID) {σ1 σ2 : PartialAssignment VarID}
    (h : σ1 l.var = σ2 l.var) :
    l.evalPartial σ1 = l.evalPartial σ2 := by
  cases l with
  | mk var pos =>
    unfold Literal.evalPartial
    rw [h]

lemma pbConstraint_restrict_eq_of_agree (c : PBConstraint VarID)
    (σ1 σ2 : PartialAssignment VarID)
    (h : ∀ t ∈ c.terms, σ1 t.lit.var = σ2 t.lit.var) :
    c.restrict σ1 = c.restrict σ2 := by
  unfold PBConstraint.restrict
  simp only [PBConstraint.mk.injEq]
  constructor
  · ext t
    simp only [Finset.mem_filter]
    constructor
    · intro ht
      exact ⟨ht.1, by rw [← h t ht.1]; exact ht.2⟩
    · intro ht
      exact ⟨ht.1, by rw [h t ht.1]; exact ht.2⟩
  · unfold PBConstraint.gap PBConstraint.satisfiedWeight
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [literal_evalPartial_congr t.lit (h t ht)]

lemma componentModelCount_restrict_assignLiteral_none_congr (φ : Component VarID Cid)
    (hTV : TermsInVars φ) (σ : PartialAssignment VarID)
    (hσ : ∀ v ∈ φ.vars, σ v = none) (l : Literal VarID) :
    componentModelCount (φ.restrict (assignLiteral σ l))
      = componentModelCount (φ.restrict (assignLiteral (fun _ => none) l)) := by
  have hagreeVar : ∀ u ∈ φ.vars,
      assignLiteral σ l u = assignLiteral (fun _ => none) l u := by
    intro u hu
    unfold assignLiteral
    by_cases h : u = l.var
    · simp [h]
    · simp [h, hσ u hu]
  have hpc : ∀ i ∈ φ.cstrIds,
      (φ.cstr i).restrict (assignLiteral σ l)
        = (φ.cstr i).restrict (assignLiteral (fun _ => none) l) := by
    intro i hi
    apply pbConstraint_restrict_eq_of_agree
    intro t ht
    exact hagreeVar t.lit.var (hTV i hi t ht)
  have hvar_eq : (φ.restrict (assignLiteral σ l)).vars
      = (φ.restrict (assignLiteral (fun _ => none) l)).vars := by
    ext u
    simp only [Component.restrict, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1, by rw [← hagreeVar u h.1]; exact h.2⟩
    · intro h
      exact ⟨h.1, by rw [hagreeVar u h.1]; exact h.2⟩
  apply componentModelCount_eq_of_vars_eq_sat hvar_eq
  intro τ
  unfold componentSatisfied
  constructor
  · intro h i hi
    have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
    have hc := hpc i hiOld
    have h' := h i hi
    change PBSat ((φ.cstr i).restrict (assignLiteral σ l)) τ at h'
    change PBSat ((φ.cstr i).restrict (assignLiteral (fun _ => none) l)) τ
    rw [← hc]
    exact h'
  · intro h i hi
    have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
    have hc := hpc i hiOld
    have h' := h i hi
    change PBSat ((φ.cstr i).restrict (assignLiteral (fun _ => none) l)) τ at h'
    change PBSat ((φ.cstr i).restrict (assignLiteral σ l)) τ
    rw [hc]
    exact h'

lemma restrict_assignLiteral_vars_of_none (φ : Component VarID Cid)
    (σ : PartialAssignment VarID) (hσ : ∀ v ∈ φ.vars, σ v = none)
    (l : Literal VarID) :
    (φ.restrict (assignLiteral σ l)).vars = φ.vars.erase l.var := by
  ext u
  simp only [Component.restrict, Finset.mem_filter, Finset.mem_erase]
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    intro huv
    rw [huv] at h
    simp [assignLiteral] at h
  · intro h
    refine ⟨h.2, ?_⟩
    simp only [assignLiteral]
    by_cases huv : u = l.var
    · exact absurd huv h.1
    · simp [huv, hσ u h.2]

lemma TermsInVars_restrict {φ : Component VarID Cid} (hTV : TermsInVars φ)
    (σ : PartialAssignment VarID) : TermsInVars (φ.restrict σ) := by
  intro i hi t ht
  have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
  have hcstr : ((φ.restrict σ).cstr i) = (φ.cstr i).restrict σ := rfl
  rw [hcstr] at ht
  have htOld : t ∈ (φ.cstr i).terms := (Finset.mem_filter.mp ht).1
  have hσnone : σ t.lit.var = none := (Finset.mem_filter.mp ht).2
  simp only [Component.restrict, Finset.mem_filter]
  exact ⟨hTV i hiOld t htOld, hσnone⟩

end ForcedLiteral

section PropagationLoop

variable {VarID : Type} [DecidableEq VarID] [LinearOrder VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma restrict_terms_coeff_nonneg {φ : Component VarID Cid}
    (h : ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, 0 ≤ t.coeff)
    (σ : PartialAssignment VarID) :
    ∀ i ∈ (φ.restrict σ).cstrIds, ∀ t ∈ ((φ.restrict σ).cstr i).terms, 0 ≤ t.coeff := by
  intro i hi t ht
  have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
  have hcstr : ((φ.restrict σ).cstr i) = (φ.cstr i).restrict σ := rfl
  rw [hcstr] at ht
  exact h i hiOld t (Finset.mem_filter.mp ht).1

lemma dropSatisfied_cstrIds_subset (φ : Component VarID Cid) :
    (dropSatisfied VarID Cid φ).cstrIds ⊆ φ.cstrIds := by
  intro i hi
  simp only [dropSatisfied, Finset.mem_filter] at hi
  exact hi.1

lemma propagateLoop_spec {R : Component VarID Cid} (hWF : RootWellFormed R) :
    ∀ (fuel : Nat) (φ : Component VarID Cid) (σ : PartialAssignment VarID),
      IsReach R φ →
      (∀ v ∈ φ.vars, σ v = none) →
      φ.vars.card + 1 ≤ fuel →
      let r := propagateLoop VarID Cid fuel φ σ
      ((r.conflict = true ∧ componentModelCount φ = 0) ∨
       (r.conflict = false ∧
        IsReach R r.component ∧
        r.component.vars ⊆ φ.vars ∧
        componentModelCount φ = componentModelCount r.component ∧
        (∀ v ∈ r.component.vars, r.assignment v = none) ∧
        (∀ i ∈ r.component.cstrIds, 0 < (r.component.cstr i).degree) ∧
        (∀ i ∈ r.component.cstrIds,
          (r.component.cstr i).degree
            ≤ constraintMaxWeight VarID (r.component.cstr i)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro φ σ hR hσ hfuel
    omega
  | succ n ih =>
    intro φ σ hR hσ hfuel
    let φ0 := dropSatisfied VarID Cid φ
    let conflicts := φ0.cstrIds.filter
      (fun i => constraintMaxWeight VarID (φ0.cstr i) < (φ0.cstr i).degree)
    have hR0 : IsReach R φ0 := isReach_dropSatisfied hR
    have hpos : ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, 0 ≤ t.coeff :=
      fun i hi t ht => hR.coeff_nonneg hWF hi ht
    have hpos0 : ∀ i ∈ φ0.cstrIds, ∀ t ∈ (φ0.cstr i).terms, 0 ≤ t.coeff :=
      fun i hi t ht => hR0.coeff_nonneg hWF hi ht
    have hσ0 : ∀ v ∈ φ0.vars, σ v = none := by
      intro v hv
      apply hσ v
      simpa [φ0, dropSatisfied] using hv
    have hcount0 : componentModelCount φ0 = componentModelCount φ :=
      componentModelCount_dropSatisfied φ hpos
    have hstep_unfold : propagateLoop VarID Cid (n + 1) φ σ
        = (if 0 < conflicts.card then
            { component := φ0, assignment := σ, conflict := true }
          else
            match chooseForcedLiteral VarID Cid φ0 with
            | none => { component := φ0, assignment := σ, conflict := false }
            | some l =>
              let σ' := assignLiteral σ l
              let φ' := φ0.restrict σ'
              propagateLoop VarID Cid n φ' σ') := by
      simp only [propagateLoop, φ0, conflicts]
      rfl
    rw [hstep_unfold]
    by_cases hcon : 0 < conflicts.card
    · -- conflict branch
      left
      rw [if_pos hcon]
      constructor
      · rfl
      · have hnonempty : conflicts.Nonempty := Finset.card_pos.mp hcon
        obtain ⟨i, hi⟩ := hnonempty
        have hiFilter : constraintMaxWeight VarID (φ0.cstr i) < (φ0.cstr i).degree :=
          (Finset.mem_filter.mp hi).2
        have hiIds : i ∈ φ0.cstrIds := (Finset.mem_filter.mp hi).1
        have hunsat : ∀ f : (↑φ0.vars : Type) → Bool,
            ¬ componentSatisfied φ0 (extendOnSet φ0.vars f) := by
          intro f hsat
          have hc := hsat i hiIds
          unfold PBSat at hc
          have hle := pbTotalWeight_le_constraintMaxWeight (φ0.cstr i)
            (hpos0 i hiIds) (extendOnSet φ0.vars f)
          omega
        have hzero : componentModelCount φ0 = 0 :=
          componentModelCount_eq_zero_of_unsat φ0 hunsat
        rw [← hcount0, hzero]
    · -- no conflict branch
      have hnoConflict : ∀ i ∈ φ0.cstrIds,
          ¬ (constraintMaxWeight VarID (φ0.cstr i) < (φ0.cstr i).degree) := by
        intro i hi hlt
        have hmem : i ∈ conflicts := Finset.mem_filter.mpr ⟨hi, hlt⟩
        have hcard : 0 < conflicts.card := Finset.card_pos.mpr ⟨i, hmem⟩
        exact hcon hcard
      have hdegLe : ∀ i ∈ φ0.cstrIds,
          (φ0.cstr i).degree ≤ constraintMaxWeight VarID (φ0.cstr i) := by
        intro i hi
        exact le_of_not_gt (hnoConflict i hi)
      have hdegPos : ∀ i ∈ φ0.cstrIds, 0 < (φ0.cstr i).degree := by
        intro i hi
        simp only [φ0, dropSatisfied, Finset.mem_filter] at hi
        exact hi.2
      rw [if_neg hcon]
      by_cases hchoose : chooseForcedLiteral VarID Cid φ0 = none
      · -- propagation stops
        right
        rw [hchoose]
        refine ⟨rfl, hR0, ?_, hcount0.symm, hσ0, hdegPos, hdegLe⟩
        · simpa [φ0, dropSatisfied]
      · -- a forced literal is applied
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hchoose
        obtain ⟨i0, hi0, t0, ht0, hlit0, hbound0⟩ := chooseForcedLiteral_witness hl
        have hlvar_mem : l.var ∈ φ0.vars := by
          rw [← hlit0]
          exact hR0.terms_vars_mem hi0 ht0
        have hforce : ∀ τ : VarID → Bool,
            componentSatisfied φ0 τ → l.eval τ = true :=
          forced_literal_true hpos0 hl
        have hTV0 : TermsInVars φ0 := hR0.termsInVars
        let σ' := assignLiteral σ l
        let φ' := φ0.restrict σ'
        have hR' : IsReach R φ' := isReach_restrict hR0 σ'
        have hTV' : TermsInVars φ' := TermsInVars_restrict hTV0 σ'
        have hσ' : ∀ v ∈ φ'.vars, σ' v = none := by
          intro v hv
          simp only [φ', Component.restrict, Finset.mem_filter] at hv
          exact hv.2
        have hφ'vars : φ'.vars = φ0.vars.erase l.var := by
          exact restrict_assignLiteral_vars_of_none φ0 σ hσ0 l
        have hcard_lt : φ'.vars.card + 1 ≤ n := by
          have hcard0 : φ0.vars.card = φ.vars.card := by
            simp [φ0, dropSatisfied]
          have heraseCard : (φ0.vars.erase l.var).card = φ0.vars.card - 1 :=
            Finset.card_erase_of_mem hlvar_mem
          have hfuel' : φ0.vars.card ≤ n := by omega
          have hposcard : 0 < φ0.vars.card := Finset.card_pos.mpr ⟨l.var, hlvar_mem⟩
          rw [hφ'vars, heraseCard]
          omega
        have hrec := ih φ' σ' hR' hσ' hcard_lt
        have hcount_step : componentModelCount φ0
            = componentModelCount (φ0.restrict (assignLiteral (fun _ => none) l)) :=
          componentModelCount_forced_literal φ0 hTV0 l (hv := hlvar_mem) hforce
        have hσeq : componentModelCount φ'
            = componentModelCount (φ0.restrict (assignLiteral (fun _ => none) l)) :=
          componentModelCount_restrict_assignLiteral_none_congr φ0 hTV0 σ hσ0 l
        have hcount_all : componentModelCount φ = componentModelCount φ' := by
          rw [← hcount0, hcount_step, ← hσeq]
        rw [hl]
        -- the result is that of the recursive call
        rcases hrec with hconf | hnorm
        · left
          refine ⟨hconf.1, ?_⟩
          rw [hcount_all, hconf.2]
        · right
          refine ⟨hnorm.1, hnorm.2.1, ?_, ?_, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
            hnorm.2.2.2.2.2.2⟩
          · intro v hv
            have hv' : v ∈ φ'.vars := hnorm.2.2.1 hv
            have hv'' : v ∈ φ0.vars := Finset.mem_of_mem_erase (by rwa [hφ'vars] at hv')
            simpa [φ0, dropSatisfied] using hv''
          · rw [hcount_all]
            exact hnorm.2.2.2.1

lemma propagate_spec {R : Component VarID Cid} (hWF : RootWellFormed R)
    {φ : Component VarID Cid} {σ : PartialAssignment VarID}
    (hR : IsReach R φ) (hσ : ∀ v ∈ φ.vars, σ v = none) :
    let r := propagate VarID Cid φ σ
    ((r.conflict = true ∧ componentModelCount φ = 0) ∨
     (r.conflict = false ∧
      IsReach R r.component ∧
      r.component.vars ⊆ φ.vars ∧
      componentModelCount φ = componentModelCount r.component ∧
      (∀ v ∈ r.component.vars, r.assignment v = none) ∧
      (∀ i ∈ r.component.cstrIds, 0 < (r.component.cstr i).degree) ∧
      (∀ i ∈ r.component.cstrIds,
        (r.component.cstr i).degree
          ≤ constraintMaxWeight VarID (r.component.cstr i)))) := by
  exact propagateLoop_spec hWF (φ.vars.card + 1) φ σ hR hσ (le_refl _)

lemma propagate_no_conflict_cstrIds_empty_of_vars_empty {R : Component VarID Cid}
    (hWF : RootWellFormed R) {φ : Component VarID Cid}
    (hR : IsReach R φ)
    (hdegPos : ∀ i ∈ φ.cstrIds, 0 < (φ.cstr i).degree)
    (hdegLe : ∀ i ∈ φ.cstrIds,
      (φ.cstr i).degree ≤ constraintMaxWeight VarID (φ.cstr i))
    (hempty : φ.vars = ∅) : φ.cstrIds = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hpos := hdegPos i hi
  have hle := hdegLe i hi
  have htermsEmpty : (φ.cstr i).terms = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hvar := hR.terms_vars_mem hi ht
    rw [hempty] at hvar
    simpa using hvar
  have hmax : constraintMaxWeight VarID (φ.cstr i) = 0 := by
    simp [constraintMaxWeight, htermsEmpty]
  omega

end PropagationLoop

end Formalization15YangSat25Counting.Analysis
