import Formalization15YangSat25Counting.Analysis.Reachable
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Cardinality lemmas for residual components

This file develops the assignment-splitting identity for `componentModelCount`
and its consequences for forced assignments.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program

section Agreement

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma literal_eval_congr {l : Literal VarID} {σ τ : VarID → Bool}
    (h : σ l.var = τ l.var) : l.eval σ = l.eval τ := by
  cases l with
  | mk var pos =>
    cases pos <;> simp [Literal.eval, h]

lemma pbTotalWeight_congr_on_terms (c : PBConstraint VarID) (σ τ : VarID → Bool)
    (h : ∀ t ∈ c.terms, σ t.lit.var = τ t.lit.var) :
    pbTotalWeight c σ = pbTotalWeight c τ := by
  unfold pbTotalWeight
  apply Finset.sum_congr rfl
  intro t ht
  rw [literal_eval_congr (h t ht)]

lemma PBSat_congr_on_terms (c : PBConstraint VarID) (σ τ : VarID → Bool)
    (h : ∀ t ∈ c.terms, σ t.lit.var = τ t.lit.var) :
    PBSat c σ ↔ PBSat c τ := by
  unfold PBSat
  rw [pbTotalWeight_congr_on_terms c σ τ h]

lemma componentSatisfied_congr_on_terms (φ : Component VarID Cid)
    (σ τ : VarID → Bool)
    (h : ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, σ t.lit.var = τ t.lit.var) :
    componentSatisfied φ σ ↔ componentSatisfied φ τ := by
  unfold componentSatisfied
  constructor <;> intro hs i hi
  · exact (PBSat_congr_on_terms (φ.cstr i) σ τ (h i hi)).mp (hs i hi)
  · exact (PBSat_congr_on_terms (φ.cstr i) σ τ (h i hi)).mpr (hs i hi)

/-- A total assignment agrees with a partial assignment. -/
def Agrees (σp : PartialAssignment VarID) (τ : VarID → Bool) : Prop :=
  ∀ v b, σp v = some b → τ v = b

lemma componentSatisfied_restrict_iff (φ : Component VarID Cid)
    (σp : PartialAssignment VarID) (τ : VarID → Bool) (hagree : Agrees σp τ) :
    componentSatisfied (φ.restrict σp) τ ↔ componentSatisfied φ τ := by
  unfold componentSatisfied
  constructor
  · intro h i hi
    have hi' : i ∈ (φ.restrict σp).cstrIds := by simpa [Component.restrict] using hi
    have hc := h i hi'
    exact (restrict_satisfied_iff (φ.cstr i) σp τ hagree).mp hc
  · intro h i hi
    have hi' : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
    exact (restrict_satisfied_iff (φ.cstr i) σp τ hagree).mpr (h i hi')

/-- Every term variable of a component belongs to its variable set. -/
def TermsInVars (φ : Component VarID Cid) : Prop :=
  ∀ i ∈ φ.cstrIds, ∀ t ∈ (φ.cstr i).terms, t.lit.var ∈ φ.vars

lemma IsReach.termsInVars {R φ : Component VarID Cid} (hR : IsReach R φ) :
    TermsInVars φ := fun i hi t ht => hR.terms_vars_mem hi ht

lemma componentSatisfied_restrict_of_agree (φ : Component VarID Cid)
    (hTV : TermsInVars φ) (σp : PartialAssignment VarID) (τ : VarID → Bool)
    (g : (↑(φ.restrict σp).vars : Type) → Bool)
    (hagree : Agrees σp τ)
    (hext : ∀ (w : VarID) (hw : w ∈ (φ.restrict σp).vars),
      g ⟨w, hw⟩ = τ w) :
    componentSatisfied (φ.restrict σp) (extendOnSet (φ.restrict σp).vars g)
      ↔ componentSatisfied φ τ := by
  have hcongr : componentSatisfied (φ.restrict σp)
        (extendOnSet (φ.restrict σp).vars g)
      ↔ componentSatisfied (φ.restrict σp) τ := by
    apply componentSatisfied_congr_on_terms
    intro i hi t ht
    have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
    have hcstr : ((φ.restrict σp).cstr i) = (φ.cstr i).restrict σp := rfl
    rw [hcstr] at ht
    have htOld : t ∈ (φ.cstr i).terms := (Finset.mem_filter.mp ht).1
    have hσnone : σp t.lit.var = none := (Finset.mem_filter.mp ht).2
    have hvarIn : t.lit.var ∈ (φ.restrict σp).vars := by
      simp only [Component.restrict, Finset.mem_filter]
      exact ⟨hTV i hiOld t htOld, hσnone⟩
    rw [extendOnSet_agree _ _ hvarIn]
    exact hext t.lit.var hvarIn
  rw [hcongr, componentSatisfied_restrict_iff φ σp τ hagree]

end Agreement

section LiteralSplit

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

/-- Assignment on `s` restricted to `s.erase v`. -/
def restrictAssign (s : Finset VarID) (v : VarID) (f : (↑s : Type) → Bool) :
    (↑(s.erase v) : Type) → Bool :=
  fun x => f ⟨x.1, Finset.mem_of_mem_erase x.2⟩

/-- Assignment on `s.erase v` extended to `s` with value `b` at `v`. -/
def extendAssign (s : Finset VarID) (v : VarID) (b : Bool)
    (g : (↑(s.erase v) : Type) → Bool) : (↑s : Type) → Bool :=
  fun x => if h : x.1 = v then b else g ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩

lemma extendAssign_of_ne (s : Finset VarID) (v : VarID) (b : Bool)
    (g : (↑(s.erase v) : Type) → Bool) (x : ↑s) (hx : x.1 ≠ v) :
    extendAssign s v b g x = g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := by
  simp [extendAssign, hx]

lemma extendAssign_at (s : Finset VarID) (v : VarID) (b : Bool)
    (g : (↑(s.erase v) : Type) → Bool) {hv : v ∈ s} :
    extendAssign s v b g ⟨v, hv⟩ = b := by
  simp [extendAssign]

lemma restrictAssign_extendAssign (s : Finset VarID) (v : VarID) (b : Bool)
    (g : (↑(s.erase v) : Type) → Bool) :
    restrictAssign s v (extendAssign s v b g) = g := by
  funext x
  have hx : x.1 ≠ v := (Finset.mem_erase.mp x.2).1
  simp [restrictAssign, extendAssign, hx]

lemma extendAssign_restrictAssign (s : Finset VarID) (v : VarID) (b : Bool)
    (f : (↑s : Type) → Bool) {hv : v ∈ s}
    (hf : f ⟨v, hv⟩ = b) :
    extendAssign s v b (restrictAssign s v f) = f := by
  funext x
  by_cases hx : x.1 = v
  · have hxsub : x = ⟨v, hv⟩ := Subtype.ext hx
    subst hxsub
    simp [extendAssign, hf]
  · simp [extendAssign, restrictAssign, hx]

lemma restrict_assignLiteral_vars (φ : Component VarID Cid) (l : Literal VarID) :
    (φ.restrict (assignLiteral (fun _ => none) l)).vars = φ.vars.erase l.var := by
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
    simp [assignLiteral, h.1]

lemma literal_neg_var (l : Literal VarID) : l.neg.var = l.var := rfl

/-- The total extension of `extendAssign s v b g` agrees with the assignment
that sets `v` to `b`. -/
lemma extendOnSet_extendAssign (s : Finset VarID) (v : VarID) (b : Bool)
    (g : (↑(s.erase v) : Type) → Bool) {hv : v ∈ s} :
    extendOnSet s (extendAssign s v b g) v = b := by
  unfold extendOnSet
  simp only [dif_pos hv]
  exact extendAssign_at s v b g

lemma extendOnSet_extendAssign_erase (s : Finset VarID) (v : VarID) (b : Bool)
    (g : (↑(s.erase v) : Type) → Bool) {w : VarID} (hw : w ∈ s.erase v) :
    extendOnSet s (extendAssign s v b g) w = extendOnSet (s.erase v) g w := by
  have hws : w ∈ s := Finset.mem_of_mem_erase hw
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  unfold extendOnSet
  simp only [dif_pos hws, dif_pos hw]
  have := extendAssign_of_ne s v b g ⟨w, hws⟩ hwv
  simpa using this

lemma agrees_assignLiteral_of_eq (l : Literal VarID) (s : Finset VarID)
    (b : Bool) (g : (↑(s.erase l.var) : Type) → Bool)
    {hv : l.var ∈ s} (hb : b = l.pos) :
    Agrees (assignLiteral (fun _ => none) l)
      (extendOnSet s (extendAssign s l.var b g)) := by
  intro v x h
  simp only [assignLiteral] at h
  by_cases hvx : v = l.var
  · rw [if_pos hvx] at h
    injection h with hx
    subst hvx
    rw [← hx, ← hb]
    exact extendOnSet_extendAssign s l.var b g (hv := hv)
  · rw [if_neg hvx] at h
    simp at h

lemma agrees_assignLiteral_neg (l : Literal VarID) (s : Finset VarID)
    (g : (↑(s.erase l.var) : Type) → Bool) {hv : l.var ∈ s} :
    Agrees (assignLiteral (fun _ => none) l.neg)
      (extendOnSet s (extendAssign s l.var l.neg.pos g)) := by
  have hv' : l.neg.var ∈ s := by simpa [Literal.neg] using hv
  apply agrees_assignLiteral_of_eq l.neg s l.neg.pos g (hv := hv')
  rfl

/-- The restricted component with its variable set explicitly written as
`φ.vars.erase l.var`. -/
def restrictLiteral (φ : Component VarID Cid) (l : Literal VarID) :
    Component VarID Cid :=
  { vars := φ.vars.erase l.var
    cstrIds := φ.cstrIds
    cstr := fun i => (φ.cstr i).restrict (assignLiteral (fun _ => none) l) }

lemma componentSatisfied_restrictLiteral_iff (φ : Component VarID Cid)
    (l : Literal VarID) (σ : VarID → Bool) :
    componentSatisfied (restrictLiteral φ l) σ
      ↔ componentSatisfied (φ.restrict (assignLiteral (fun _ => none) l)) σ := by
  rfl

lemma componentModelCount_restrictLiteral (φ : Component VarID Cid)
    (l : Literal VarID) :
    componentModelCount (φ.restrict (assignLiteral (fun _ => none) l))
      = componentModelCount (restrictLiteral φ l) := by
  apply componentModelCount_eq_of_vars_eq_sat
  · exact restrict_assignLiteral_vars φ l
  · intro σ
    exact (componentSatisfied_restrictLiteral_iff φ l σ).symm

lemma componentSatisfied_restrict_assign_equiv (φ : Component VarID Cid)
    (hTV : TermsInVars φ) (l : Literal VarID) {hv : l.var ∈ φ.vars}
    (g : (↑(φ.vars.erase l.var) : Type) → Bool) (b : Bool) (hb : b = l.pos) :
    componentSatisfied (restrictLiteral φ l)
        (extendOnSet (φ.vars.erase l.var) g)
      ↔ componentSatisfied φ
        (extendOnSet φ.vars (extendAssign φ.vars l.var b g)) := by
  have hσl : (φ.restrict (assignLiteral (fun _ => none) l)) =
      restrictLiteral φ l := by
    cases φ with
    | mk vars ids cstr =>
      simp only [Component.restrict, restrictLiteral]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, assignLiteral]
      by_cases h : u = l.var <;> simp [h]
  -- rewrite LHS using the explicit restricted component
  rw [← hσl]
  -- Now relate to total assignment τ
  let τ := extendOnSet φ.vars (extendAssign φ.vars l.var b g)
  have hag : Agrees (assignLiteral (fun _ => none) l) τ :=
    agrees_assignLiteral_of_eq l φ.vars b g (hv := hv) hb
  have hcongr : componentSatisfied (φ.restrict (assignLiteral (fun _ => none) l))
        (extendOnSet (φ.vars.erase l.var) g)
      ↔ componentSatisfied (φ.restrict (assignLiteral (fun _ => none) l)) τ := by
    apply componentSatisfied_congr_on_terms
    intro i hi t ht
    have hiOld : i ∈ φ.cstrIds := by simpa [Component.restrict] using hi
    have hcstr : ((φ.restrict (assignLiteral (fun _ => none) l)).cstr i)
        = (φ.cstr i).restrict (assignLiteral (fun _ => none) l) := rfl
    rw [hcstr] at ht
    have htOld : t ∈ (φ.cstr i).terms := (Finset.mem_filter.mp ht).1
    have hσnone : assignLiteral (fun _ => none) l t.lit.var = none :=
      (Finset.mem_filter.mp ht).2
    have hne : t.lit.var ≠ l.var := by
      intro h
      rw [h] at hσnone
      simp [assignLiteral] at hσnone
    have hmem : t.lit.var ∈ φ.vars.erase l.var :=
      Finset.mem_erase.mpr ⟨hne, hTV i hiOld t htOld⟩
    have hmem_s : t.lit.var ∈ φ.vars := Finset.mem_of_mem_erase hmem
    rw [extendOnSet_agree _ _ hmem]
    change g ⟨t.lit.var, hmem⟩ = extendOnSet φ.vars (extendAssign φ.vars l.var b g) t.lit.var
    rw [extendOnSet_agree _ _ hmem_s]
    have hwe := extendOnSet_extendAssign_erase φ.vars l.var b g hmem
    rw [extendOnSet_agree _ _ hmem, extendOnSet_agree _ _ hmem_s] at hwe
    change g ⟨t.lit.var, hmem⟩ = extendAssign φ.vars l.var b g ⟨t.lit.var, hmem_s⟩
    exact hwe.symm
  rw [hcongr]
  exact componentSatisfied_restrict_iff φ (assignLiteral (fun _ => none) l) τ hag

lemma bool_eq_not_of_ne {a b : Bool} (h : b ≠ a) : b = !a := by
  cases b <;> cases a <;> simp_all

lemma literal_neg_pos_ne (l : Literal VarID) : l.neg.pos ≠ l.pos := by
  cases l with
  | mk var pos => cases pos <;> simp [Literal.neg]

/-- Splitting an assignment on `φ.vars` by the truth value of literal `l` gives a
bijection with the disjoint union of assignments on the two restricted components. -/
noncomputable def literalSplitEquiv (φ : Component VarID Cid) (hTV : TermsInVars φ)
    (l : Literal VarID) {hv : l.var ∈ φ.vars} :
    {f : (↑φ.vars : Type) → Bool // componentSatisfied φ (extendOnSet φ.vars f)}
      ≃ ({g : (↑(φ.vars.erase l.var) : Type) → Bool //
            componentSatisfied (restrictLiteral φ l) (extendOnSet (φ.vars.erase l.var) g)}
         ⊕ {g : (↑(φ.vars.erase l.var) : Type) → Bool //
            componentSatisfied (restrictLiteral φ l.neg) (extendOnSet (φ.vars.erase l.var) g)}) where
  toFun f :=
    if hb : f.1 ⟨l.var, hv⟩ = l.pos then
      Sum.inl ⟨restrictAssign φ.vars l.var f.1, by
        apply (componentSatisfied_restrict_assign_equiv φ hTV l (hv := hv)
          (restrictAssign φ.vars l.var f.1) l.pos rfl).mpr
        have hfe : extendAssign φ.vars l.var l.pos (restrictAssign φ.vars l.var f.1) = f.1 :=
          extendAssign_restrictAssign φ.vars l.var l.pos f.1 (hv := hv) hb
        rw [hfe]
        exact f.2⟩
    else
      Sum.inr ⟨restrictAssign φ.vars l.var f.1, by
        have hbneg : f.1 ⟨l.var, hv⟩ = l.neg.pos := by
          have := bool_eq_not_of_ne hb
          simpa [Literal.neg] using this
        have hv' : l.neg.var ∈ φ.vars := by simpa [Literal.neg] using hv
        apply (componentSatisfied_restrict_assign_equiv φ hTV l.neg (hv := hv')
          (restrictAssign φ.vars l.var f.1) l.neg.pos rfl).mpr
        have hfe : extendAssign φ.vars l.var l.neg.pos
            (restrictAssign φ.vars l.var f.1) = f.1 :=
          extendAssign_restrictAssign φ.vars l.var l.neg.pos f.1 (hv := hv) hbneg
        simp only [literal_neg_var]
        rw [hfe]
        exact f.2⟩
  invFun s :=
    match s with
    | Sum.inl g =>
      ⟨extendAssign φ.vars l.var l.pos g.1, by
        have h := (componentSatisfied_restrict_assign_equiv φ hTV l (hv := hv)
          g.1 l.pos rfl).mp g.2
        exact h⟩
    | Sum.inr g =>
      ⟨extendAssign φ.vars l.var l.neg.pos g.1, by
        have hv' : l.neg.var ∈ φ.vars := by simpa [Literal.neg] using hv
        have h := (componentSatisfied_restrict_assign_equiv φ hTV l.neg (hv := hv')
          g.1 l.neg.pos rfl).mp g.2
        exact h⟩
  left_inv f := by
    by_cases hb : f.1 ⟨l.var, hv⟩ = l.pos
    · simp only [dif_pos hb]
      apply Subtype.ext
      exact extendAssign_restrictAssign φ.vars l.var l.pos f.1 (hv := hv) hb
    · have hbneg : f.1 ⟨l.var, hv⟩ = l.neg.pos := by
        have := bool_eq_not_of_ne hb
        simpa [Literal.neg] using this
      simp only [dif_neg hb]
      apply Subtype.ext
      exact extendAssign_restrictAssign φ.vars l.var l.neg.pos f.1 (hv := hv) hbneg
  right_inv s := by
    cases s with
    | inl g =>
      have hpos : extendAssign φ.vars l.var l.pos g.1 ⟨l.var, hv⟩ = l.pos :=
        extendAssign_at φ.vars l.var l.pos g.1 (hv := hv)
      simp only [dif_pos hpos]
      congr 1
      apply Subtype.ext
      exact restrictAssign_extendAssign φ.vars l.var l.pos g.1
    | inr g =>
      have hpos : extendAssign φ.vars l.var l.neg.pos g.1 ⟨l.var, hv⟩ = l.neg.pos :=
        extendAssign_at φ.vars l.var l.neg.pos g.1 (hv := hv)
      have hne : l.neg.pos ≠ l.pos := literal_neg_pos_ne l
      have hnot : extendAssign φ.vars l.var l.neg.pos g.1 ⟨l.var, hv⟩ ≠ l.pos := by
        rw [hpos]; exact hne
      simp only [dif_neg hnot]
      congr 1
      apply Subtype.ext
      exact restrictAssign_extendAssign φ.vars l.var l.neg.pos g.1

lemma componentModelCount_literal_split (φ : Component VarID Cid) (hTV : TermsInVars φ)
    (l : Literal VarID) {hv : l.var ∈ φ.vars} :
    componentModelCount φ
      = componentModelCount (φ.restrict (assignLiteral (fun _ => none) l))
        + componentModelCount (φ.restrict (assignLiteral (fun _ => none) l.neg)) := by
  classical
  rw [componentModelCount_restrictLiteral φ l,
    componentModelCount_restrictLiteral φ l.neg]
  unfold componentModelCount
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (literalSplitEquiv φ hTV l (hv := hv))

lemma componentModelCount_eq_zero_of_unsat (φ : Component VarID Cid)
    (h : ∀ f : (↑φ.vars : Type) → Bool,
      ¬ componentSatisfied φ (extendOnSet φ.vars f)) :
    componentModelCount φ = 0 := by
  classical
  unfold componentModelCount
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun x => h x.1 x.2⟩

/-- If literal `l` is true in every satisfying assignment of `φ`, then its
falsifying branch has zero count. -/
lemma componentModelCount_neg_branch_eq_zero (φ : Component VarID Cid)
    (hTV : TermsInVars φ) (l : Literal VarID) {hv : l.var ∈ φ.vars}
    (hforce : ∀ τ : VarID → Bool, componentSatisfied φ τ → l.eval τ = true) :
    componentModelCount (restrictLiteral φ l.neg) = 0 := by
  apply componentModelCount_eq_zero_of_unsat
  intro g hg
  let τ := extendOnSet φ.vars (extendAssign φ.vars l.var l.neg.pos g)
  have hv' : l.neg.var ∈ φ.vars := by simpa [Literal.neg] using hv
  have hsat : componentSatisfied φ τ :=
    (componentSatisfied_restrict_assign_equiv φ hTV l.neg (hv := hv')
      g l.neg.pos rfl).mp hg
  have htrue := hforce τ hsat
  have hτv : τ l.var = l.neg.pos := by
    unfold τ
    exact extendOnSet_extendAssign φ.vars l.var l.neg.pos g (hv := hv)
  have hfalse : l.eval τ = false := by
    cases l with
    | mk var pos =>
      cases pos <;> simp [Literal.eval, Literal.neg, hτv] at htrue ⊢
  rw [hfalse] at htrue
  contradiction

/-- Forced-literal step: if `l` is true in every satisfying assignment, the
model count of `φ` equals that of the component restricted by `l`. -/
lemma componentModelCount_forced_literal (φ : Component VarID Cid)
    (hTV : TermsInVars φ) (l : Literal VarID) {hv : l.var ∈ φ.vars}
    (hforce : ∀ τ : VarID → Bool, componentSatisfied φ τ → l.eval τ = true) :
    componentModelCount φ
      = componentModelCount (φ.restrict (assignLiteral (fun _ => none) l)) := by
  have hs := componentModelCount_literal_split φ hTV l (hv := hv)
  have hz : componentModelCount (φ.restrict (assignLiteral (fun _ => none) l.neg)) = 0 := by
    rw [componentModelCount_restrictLiteral]
    exact componentModelCount_neg_branch_eq_zero φ hTV l (hv := hv) hforce
  rw [hs, hz, Nat.add_zero]

end LiteralSplit

end Formalization15YangSat25Counting.Analysis
