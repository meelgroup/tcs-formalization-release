import Formalization15YangSat25Counting.Analysis.SplitCorrect

/-!
# Correctness of the top-down PBMC counter

This file defines the semantic cache-soundness invariant, the outcome
specification for recursive `count` calls, and proves the recursive counting
procedure correct by induction on its fuel parameter.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program

section Cache

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

/-- Every cache entry stores the exact model count of every reachable residual
component with the same semantic key. -/
def CacheSounds (R : Component VarID Cid) (ζ : Cache VarID Cid) : Prop :=
  ∀ k v, (k, v) ∈ ζ → ∀ φ : Component VarID Cid,
    IsReach R φ → φ.key = k → componentModelCount φ = v

lemma cacheSounds_nil (R : Component VarID Cid) : CacheSounds R [] := by
  intro k v h
  simp at h

lemma cacheLookup_mem (ζ : Cache VarID Cid) (k : ComponentKey VarID Cid) {v : Nat}
    (h : cacheLookup VarID Cid ζ k = some v) : (k, v) ∈ ζ := by
  induction ζ with
  | nil => simp [cacheLookup] at h
  | cons p ps ih =>
    unfold cacheLookup at h
    by_cases hp : p.1 = k
    · simp only [List.find?, hp, if_true] at h
      injection h with hv
      subst hv
      exact List.mem_cons.mpr (Or.inl (Prod.ext hp.symm rfl))
    · simp only [List.find?, hp, if_false] at h
      exact List.mem_cons.mpr (Or.inr (ih h))

lemma cacheLookup_store_self (ζ : Cache VarID Cid) (k : ComponentKey VarID Cid) (v : Nat) :
    cacheLookup VarID Cid (cacheStore VarID Cid ζ k v) k = some v := by
  simp only [cacheStore, cacheLookup, List.find?]
  simp

lemma mem_cacheStore (ζ : Cache VarID Cid) (k : ComponentKey VarID Cid) (v : Nat)
    {k' : ComponentKey VarID Cid} {v' : Nat}
    (h : (k', v') ∈ cacheStore VarID Cid ζ k v) :
    (k' = k ∧ v' = v) ∨ ((k', v') ∈ ζ ∧ k' ≠ k) := by
  unfold cacheStore at h
  rw [List.mem_cons] at h
  rcases h with hhead | htail
  · left
    cases hhead
    exact ⟨rfl, rfl⟩
  · right
    rw [List.mem_filter] at htail
    exact ⟨htail.1, by simpa using htail.2⟩

lemma cacheSounds_store {R : Component VarID Cid} {ζ : Cache VarID Cid}
    (hζ : CacheSounds R ζ) {φ : Component VarID Cid} (hR : IsReach R φ)
    {v : Nat} (hv : componentModelCount φ = v) :
    CacheSounds R (cacheStore VarID Cid ζ φ.key v) := by
  intro k w hkw ψ hRψ hkey
  rcases mem_cacheStore ζ φ.key v hkw with ⟨hk, hw⟩ | ⟨hmem, hne⟩
  · subst hk; subst hw
    have hcomp := componentModelCount_eq_of_key_eq hR hRψ hkey.symm
    rw [← hcomp]
    exact hv
  · exact hζ k w hmem ψ hRψ hkey

lemma cacheSounds_lookup {R : Component VarID Cid} {ζ : Cache VarID Cid}
    (hζ : CacheSounds R ζ) {φ : Component VarID Cid} (hR : IsReach R φ)
    {v : Nat} (h : cacheLookup VarID Cid ζ φ.key = some v) :
    componentModelCount φ = v :=
  hζ φ.key v (cacheLookup_mem ζ φ.key h) φ hR rfl

end Cache

section Leaf

variable {VarID : Type} [DecidableEq VarID]
variable {Cid : Type} [DecidableEq Cid]

lemma componentModelCount_eq_one_of_empty (φ : Component VarID Cid)
    (hv : φ.vars = ∅) (hc : φ.cstrIds = ∅) :
    componentModelCount φ = 1 := by
  classical
  have hnotmem : ∀ x : (↑φ.vars : Type), False :=
    fun x => (Finset.eq_empty_iff_forall_notMem.mp hv) x.1 x.2
  let f0 : (↑φ.vars : Type) → Bool := fun x => False.elim (hnotmem x)
  have hsat0 : componentSatisfied φ (extendOnSet φ.vars f0) := by
    intro i hi
    have hi' := hi
    rw [hc] at hi'
    exact absurd hi' (Finset.notMem_empty _)
  let d : {f : (↑φ.vars : Type) → Bool //
      componentSatisfied φ (extendOnSet φ.vars f)} := ⟨f0, hsat0⟩
  haveI : Unique {f : (↑φ.vars : Type) → Bool //
      componentSatisfied φ (extendOnSet φ.vars f)} :=
    { default := d
      uniq := fun a => Subtype.ext (funext fun x => False.elim (hnotmem x)) }
  unfold componentModelCount
  exact Fintype.card_unique

end Leaf

section OutcomeAndFold

variable {VarID : Type} [DecidableEq VarID] [LinearOrder VarID]
variable {Cid : Type} [DecidableEq Cid]

/-- Semantic specification of the three possible outcomes of a recursive Count call. -/
def OutcomeSpec (R : Component VarID Cid) (φ : Component VarID Cid) (level : Nat) :
    CountOutcome VarID Cid → Prop
  | .normal v ζ => v = componentModelCount φ ∧ CacheSounds R ζ
  | .backjump ζ => 0 < level ∧ componentModelCount φ = 0 ∧ CacheSounds R ζ
  | .exitZero ζ => level = 0 ∧ componentModelCount φ = 0 ∧ CacheSounds R ζ

/-- The fold step used in the component-product branch of `count`. -/
abbrev countFoldStep (fuel level : Nat) (σp : PartialAssignment VarID) :
    CountOutcome VarID Cid → Component VarID Cid → CountOutcome VarID Cid :=
  fun st c =>
    match st with
    | .normal acc cache =>
      match count VarID Cid fuel level c σp cache with
      | .normal v cache' => .normal (acc * v) cache'
      | .backjump cache' => .backjump cache'
      | .exitZero cache' => .exitZero cache'
    | .backjump cache => .backjump cache
    | .exitZero cache => .exitZero cache

lemma foldl_countFoldStep_backjump (fuel level : Nat) (σp : PartialAssignment VarID)
    (cs : List (Component VarID Cid)) (cache : Cache VarID Cid) :
    cs.foldl (countFoldStep (VarID := VarID) (Cid := Cid) fuel level σp)
      (.backjump cache) = .backjump cache := by
  induction cs generalizing cache with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons]
    simpa [countFoldStep] using ih cache

lemma foldl_countFoldStep_exitZero (fuel level : Nat) (σp : PartialAssignment VarID)
    (cs : List (Component VarID Cid)) (cache : Cache VarID Cid) :
    cs.foldl (countFoldStep (VarID := VarID) (Cid := Cid) fuel level σp)
      (.exitZero cache) = .exitZero cache := by
  induction cs generalizing cache with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons]
    simpa [countFoldStep] using ih cache

lemma fold_parts_spec {R : Component VarID Cid} (cs : List (Component VarID Cid))
    (level : Nat) (σp : PartialAssignment VarID) (n : Nat) (acc : Nat)
    (cache : Cache VarID Cid)
    (hchild : ∀ c ∈ cs, IsReach R c ∧ c.vars.card + 1 ≤ n ∧
      ∀ v ∈ c.vars, σp v = none)
    (hcspec : ∀ c ∈ cs, ∀ cache : Cache VarID Cid, CacheSounds R cache →
      OutcomeSpec R c level (count VarID Cid n level c σp cache))
    (hcache : CacheSounds R cache) :
    match cs.foldl (countFoldStep (VarID := VarID) (Cid := Cid) n level σp)
        (CountOutcome.normal acc cache : CountOutcome VarID Cid) with
    | .normal total cache' =>
      total = acc * (cs.map componentModelCount).prod ∧ CacheSounds R cache'
    | .backjump cache' =>
      0 < level ∧ (cs.map componentModelCount).prod = 0 ∧ CacheSounds R cache'
    | .exitZero cache' =>
      level = 0 ∧ (cs.map componentModelCount).prod = 0 ∧ CacheSounds R cache' := by
  induction cs generalizing acc cache with
  | nil =>
    simpa using hcache
  | cons c cs ih =>
    have hc_mem : c ∈ c :: cs := by simp
    obtain ⟨hRc, hsmallc, hσc⟩ := hchild c hc_mem
    have hchild_tail : ∀ d ∈ cs, IsReach R d ∧ d.vars.card + 1 ≤ n ∧
        ∀ v ∈ d.vars, σp v = none := by
      intro d hd
      exact hchild d (by simp [hd])
    have hcspec_tail : ∀ d ∈ cs, ∀ cache : Cache VarID Cid, CacheSounds R cache →
        OutcomeSpec R d level (count VarID Cid n level d σp cache) := by
      intro d hd cache' hc'
      exact hcspec d (by simp [hd]) cache' hc'
    have hcs := hcspec c hc_mem cache hcache
    cases hres : count VarID Cid n level c σp cache with
    | normal v cache1 =>
      rw [hres] at hcs
      dsimp only [OutcomeSpec] at hcs
      obtain ⟨hv, hcache1⟩ := hcs
      have hstep : countFoldStep (VarID := VarID) (Cid := Cid) n level σp
          (.normal acc cache) c = .normal (acc * v) cache1 := by
        simp [countFoldStep, hres]
      simp only [List.foldl_cons, hstep]
      have htail := ih (acc * v) cache1 hchild_tail hcspec_tail hcache1
      cases hcs' : cs.foldl (countFoldStep (VarID := VarID) (Cid := Cid) n level σp)
          (CountOutcome.normal (acc * v) cache1) with
      | normal total cache' =>
        rw [hcs'] at htail
        dsimp only at htail
        obtain ⟨htot, hsnd⟩ := htail
        simp only
        constructor
        · rw [List.map_cons, List.prod_cons]
          rw [hv] at htot
          rw [htot, mul_assoc]
        · exact hsnd
      | backjump cache' =>
        rw [hcs'] at htail
        dsimp only at htail
        obtain ⟨hlev, hprod, hsnd⟩ := htail
        simp only
        refine ⟨hlev, ?_, hsnd⟩
        rw [List.map_cons, List.prod_cons, hprod, Nat.mul_zero]
      | exitZero cache' =>
        rw [hcs'] at htail
        dsimp only at htail
        obtain ⟨hlev, hprod, hsnd⟩ := htail
        simp only
        refine ⟨hlev, ?_, hsnd⟩
        rw [List.map_cons, List.prod_cons, hprod, Nat.mul_zero]
    | backjump cache1 =>
      rw [hres] at hcs
      dsimp only [OutcomeSpec] at hcs
      obtain ⟨hlev, hcount0, hcache1⟩ := hcs
      have hstep : countFoldStep (VarID := VarID) (Cid := Cid) n level σp
          (.normal acc cache) c = .backjump cache1 := by
        simp [countFoldStep, hres]
      simp only [List.foldl_cons, hstep]
      rw [foldl_countFoldStep_backjump]
      simp only
      refine ⟨hlev, ?_, hcache1⟩
      rw [List.map_cons, List.prod_cons, hcount0, Nat.zero_mul]
    | exitZero cache1 =>
      rw [hres] at hcs
      dsimp only [OutcomeSpec] at hcs
      obtain ⟨hlev, hcount0, hcache1⟩ := hcs
      have hstep : countFoldStep (VarID := VarID) (Cid := Cid) n level σp
          (.normal acc cache) c = .exitZero cache1 := by
        simp [countFoldStep, hres]
      simp only [List.foldl_cons, hstep]
      rw [foldl_countFoldStep_exitZero]
      simp only
      refine ⟨hlev, ?_, hcache1⟩
      rw [List.map_cons, List.prod_cons, hcount0, Nat.zero_mul]

lemma constraintVars_nonempty_of_deg_pos_le_max {VarID : Type} [DecidableEq VarID]
    (c : PBConstraint VarID) (hpos : 0 < c.degree)
    (hle : c.degree ≤ constraintMaxWeight VarID c) :
    (constraintVars VarID c).Nonempty := by
  by_contra hne
  have hcv : constraintVars VarID c = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => hne ⟨v, hv⟩)
  have hterms : c.terms = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hmem : t.lit.var ∈ constraintVars VarID c :=
      Finset.mem_image.mpr ⟨t, ht, rfl⟩
    rw [hcv] at hmem
    exact Finset.notMem_empty _ hmem
  have hmax : constraintMaxWeight VarID c = 0 := by
    simp [constraintMaxWeight, hterms]
  omega

lemma count_spec {R : Component VarID Cid} (hWF : RootWellFormed R) :
    ∀ (fuel level : Nat) (φ : Component VarID Cid)
      (σ : PartialAssignment VarID) (ζ : Cache VarID Cid),
      IsReach R φ →
      (∀ v ∈ φ.vars, σ v = none) →
      CacheSounds R ζ →
      φ.vars.card + 1 ≤ fuel →
      OutcomeSpec R φ level (count VarID Cid fuel level φ σ ζ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro level φ σ ζ hR hσ hζ hfuel
    omega
  | succ n ih =>
    intro level φ σ ζ hR hσ hζ hfuel
    classical
    rw [count.eq_2]
    cases hlook : cacheLookup VarID Cid ζ φ.key with
    | some v =>
      simp only [hlook, OutcomeSpec]
      exact ⟨(cacheSounds_lookup hζ hR hlook).symm, hζ⟩
    | none =>
      simp only [hlook]
      have hprop_spec := propagate_spec hWF hR hσ
      generalize hprop_eq : propagate VarID Cid φ σ = prop at hprop_spec ⊢
      rcases prop with ⟨φp, σp, conflict⟩
      have hfuelp : φ.vars.card ≤ n := by omega
      by_cases hconf : conflict = true
      · -- conflict branch
        simp only [hconf, if_true]
        have hcount_zero : componentModelCount φ = 0 := by
          rcases hprop_spec with ⟨_, hzero⟩ | hnorm
          · exact hzero
          · simp [hconf] at hnorm
        have hζ0 : CacheSounds R (cacheStore VarID Cid ζ φ.key 0) :=
          cacheSounds_store hζ hR hcount_zero
        by_cases hlev : 0 < level
        · have hca : conflictAnalysis VarID σp level = true := by
            simp [conflictAnalysis, hlev]
          simp only [hca, if_true, backjump, clearRelatedCache, exitReturnZero]
          simp only [OutcomeSpec]
          exact ⟨hlev, hcount_zero, cacheSounds_nil R⟩
        · have hlev0 : level = 0 := by omega
          have hca : conflictAnalysis VarID σp level = false := by
            simp [conflictAnalysis, hlev]
          simp only [hca, exitReturnZero]
          simp only [OutcomeSpec]
          exact ⟨hlev0, hcount_zero, hζ0⟩
      · -- no conflict branch
        have hcfalse : conflict = false := by
          cases conflict <;> simp_all
        have hif : (conflict = true) = False := by simp [hcfalse]
        simp only [hif, if_false]
        have hno := hprop_spec.resolve_left (by intro h; rcases h with ⟨h,_⟩; simp [hconf] at h)
        obtain ⟨_, hRφp, hsubvars, hcountprop, hσp, hdegPos, hdegLe⟩ := hno
        dsimp only at hRφp hsubvars hcountprop hσp hdegPos hdegLe
        have hnonempty : ∀ i ∈ φp.cstrIds,
            (constraintVars VarID (φp.cstr i)).Nonempty := by
          intro i hi
          exact constraintVars_nonempty_of_deg_pos_le_max (φp.cstr i)
            (hdegPos i hi) (hdegLe i hi)
        by_cases hlarge : 1 < (splitComponent VarID Cid φp).length
        · -- product branch
          have hsp := splitComponent_length_gt_one_props hRφp hnonempty hlarge
          obtain ⟨hpartChild, hpartNon, hpartSubset, hpartDisj, hpartCover,
            hpartNodup, hpartSmall, hpartReach, hpartProd⟩ := hsp
          have hprod : componentModelCount φ =
              ((splitComponent VarID Cid φp).map componentModelCount).prod := by
            rw [hcountprop]
            exact hpartProd
          have hchildfold : ∀ c ∈ splitComponent VarID Cid φp,
              IsReach R c ∧ c.vars.card + 1 ≤ n ∧
                ∀ v ∈ c.vars, σp v = none := by
            intro c hc
            refine ⟨hpartReach c hc, ?_, ?_⟩
            · have hlt := hpartSmall c hc
              have hle : φp.vars.card ≤ φ.vars.card := Finset.card_le_card hsubvars
              omega
            · intro v hv
              exact hσp v (hpartSubset c hc hv)
          have hcspecfold : ∀ c ∈ splitComponent VarID Cid φp,
              ∀ cache : Cache VarID Cid, CacheSounds R cache →
                OutcomeSpec R c level
                  (count VarID Cid n level c σp cache) := by
            intro c hc cache hcache
            exact ih level c σp cache (hpartReach c hc)
              (fun v hv => hσp v (hpartSubset c hc hv)) hcache
              (by have hlt := hpartSmall c hc
                  have hle : φp.vars.card ≤ φ.vars.card := Finset.card_le_card hsubvars
                  omega)
          have hfold := fold_parts_spec (R := R)
            (splitComponent VarID Cid φp) level σp n 1 ζ hchildfold hcspecfold hζ
          simp only [hlarge, if_true]
          -- identify the fold with countFoldStep
          change OutcomeSpec R φ level
            (match (splitComponent VarID Cid φp).foldl
                (countFoldStep (VarID := VarID) (Cid := Cid) n level σp)
                (CountOutcome.normal 1 ζ) with
             | .normal total cache =>
                 .normal total (cacheStore VarID Cid cache φ.key total)
             | .backjump cache => .backjump cache
             | .exitZero cache => .exitZero cache)
          cases hst : (splitComponent VarID Cid φp).foldl
              (countFoldStep (VarID := VarID) (Cid := Cid) n level σp)
              (CountOutcome.normal 1 ζ) with
          | normal total cache =>
            rw [hst] at hfold
            dsimp only at hfold
            obtain ⟨htot, hcache⟩ := hfold
            have htotal : total = componentModelCount φ := by
              rw [hprod]
              simpa using htot
            simp only [OutcomeSpec]
            exact ⟨htotal, cacheSounds_store hcache hR htotal.symm⟩
          | backjump cache =>
            rw [hst] at hfold
            dsimp only at hfold
            obtain ⟨hlev, hprod0, hcache⟩ := hfold
            have hzero : componentModelCount φ = 0 := by
              rw [hprod]; exact hprod0
            simp only [OutcomeSpec]
            exact ⟨hlev, hzero, hcache⟩
          | exitZero cache =>
            rw [hst] at hfold
            dsimp only at hfold
            obtain ⟨hlev, hprod0, hcache⟩ := hfold
            have hzero : componentModelCount φ = 0 := by
              rw [hprod]; exact hprod0
            simp only [OutcomeSpec]
            exact ⟨hlev, hzero, hcache⟩
        · -- no split branch
          simp only [hlarge, if_false]
          cases hpick : pickNextLit VarID Cid φp σp with
          | none =>
            simp only [hpick]
            have hvarsEmpty : φp.vars = ∅ :=
              (pickNextLit_eq_none_iff φp σp).mp hpick
            have hidsEmpty : φp.cstrIds = ∅ :=
              propagate_no_conflict_cstrIds_empty_of_vars_empty hWF hRφp
                hdegPos hdegLe hvarsEmpty
            have hcountp : componentModelCount φp = 1 :=
              componentModelCount_eq_one_of_empty φp hvarsEmpty hidsEmpty
            have hcountq : componentModelCount φ = 1 := by
              rw [hcountprop, hcountp]
            simp only [OutcomeSpec]
            exact ⟨hcountq.symm, cacheSounds_store hζ hR hcountq⟩
          | some l =>
            simp only [hpick]
            have hlmem : l.var ∈ φp.vars := pickNextLit_some_mem φp σp hpick
            have hTVp : TermsInVars φp := hRφp.termsInVars
            let σtrue : PartialAssignment VarID := assignLiteral σp l
            let φtrue : Component VarID Cid := φp.restrict σtrue
            let σfalse : PartialAssignment VarID := assignLiteral σp l.neg
            let φfalse : Component VarID Cid := φp.restrict σfalse
            have hRtrue : IsReach R φtrue := isReach_restrict hRφp σtrue
            have hRfalse : IsReach R φfalse := isReach_restrict hRφp σfalse
            have hσtrue : ∀ v ∈ φtrue.vars, σtrue v = none := by
              intro v hv
              simp only [φtrue, Component.restrict, Finset.mem_filter] at hv
              exact hv.2
            have hσfalse : ∀ v ∈ φfalse.vars, σfalse v = none := by
              intro v hv
              simp only [φfalse, Component.restrict, Finset.mem_filter] at hv
              exact hv.2
            have hφtruevars : φtrue.vars = φp.vars.erase l.var :=
              restrict_assignLiteral_vars_of_none φp σp hσp l
            have hvneg : l.neg.var ∈ φp.vars := by
              simpa [Literal.neg] using hlmem
            have hφfalsevars : φfalse.vars = φp.vars.erase l.var := by
              have h := restrict_assignLiteral_vars_of_none φp σp hσp l.neg
              simpa [φfalse, σfalse, Literal.neg] using h
            have htvars : φtrue.vars.card + 1 ≤ n := by
              have hposcard : 0 < φp.vars.card := Finset.card_pos.mpr ⟨l.var, hlmem⟩
              rw [hφtruevars, Finset.card_erase_of_mem hlmem]
              have hle : φp.vars.card ≤ φ.vars.card := Finset.card_le_card hsubvars
              omega
            have hfvars : φfalse.vars.card + 1 ≤ n := by
              have hposcard : 0 < φp.vars.card := Finset.card_pos.mpr ⟨l.var, hlmem⟩
              rw [hφfalsevars, Finset.card_erase_of_mem hlmem]
              have hle : φp.vars.card ≤ φ.vars.card := Finset.card_le_card hsubvars
              omega
            have hsplitCount : componentModelCount φp =
                componentModelCount φtrue + componentModelCount φfalse := by
              have hlit := componentModelCount_literal_split φp hTVp l (hv := hlmem)
              have hconstrue := componentModelCount_restrict_assignLiteral_none_congr
                φp hTVp σp hσp l
              have hconstrueFalse := componentModelCount_restrict_assignLiteral_none_congr
                φp hTVp σp hσp l.neg
              rw [show φtrue = φp.restrict (assignLiteral σp l) from rfl,
                show φfalse = φp.restrict (assignLiteral σp l.neg) from rfl]
              rw [hlit, ← hconstrue, ← hconstrueFalse]
            have hcountsplit : componentModelCount φ =
                componentModelCount φtrue + componentModelCount φfalse := by
              rw [hcountprop, hsplitCount]
            cases htrue : count VarID Cid n (level + 1)
                (φp.restrict (assignLiteral σp l)) (assignLiteral σp l) ζ with
            | normal v1 cache1 =>
              have hspec1 := ih (level + 1) φtrue σtrue ζ hRtrue hσtrue hζ htvars
              rw [show count VarID Cid n (level + 1) φtrue σtrue ζ =
                count VarID Cid n (level + 1)
                  (φp.restrict (assignLiteral σp l)) (assignLiteral σp l) ζ from rfl,
                htrue] at hspec1
              dsimp only [OutcomeSpec] at hspec1
              obtain ⟨hv1, hcache1⟩ := hspec1
              cases hfalse : count VarID Cid n (level + 1)
                  (φp.restrict (assignLiteral σp l.neg)) (assignLiteral σp l.neg) cache1 with
              | normal v2 cache2 =>
                have hspec2 := ih (level + 1) φfalse σfalse cache1
                  hRfalse hσfalse hcache1 hfvars
                rw [hfalse] at hspec2
                dsimp only [OutcomeSpec] at hspec2
                obtain ⟨hv2, hcache2⟩ := hspec2
                simp only [hfalse, OutcomeSpec]
                have htotal : v1 + v2 = componentModelCount φ := by
                  rw [hcountsplit, ← hv1, ← hv2]
                refine ⟨htotal, ?_⟩
                exact cacheSounds_store hcache2 hR htotal.symm
              | backjump cache2 =>
                have hspec2 := ih (level + 1) φfalse σfalse cache1
                  hRfalse hσfalse hcache1 hfvars
                rw [hfalse] at hspec2
                dsimp only [OutcomeSpec] at hspec2
                obtain ⟨_, hv20, hcache2⟩ := hspec2
                simp only [hfalse, OutcomeSpec]
                have htotal : v1 = componentModelCount φ := by
                  rw [hcountsplit, ← hv1, hv20, add_zero]
                refine ⟨htotal, ?_⟩
                exact cacheSounds_store hcache2 hR htotal.symm
              | exitZero cache2 =>
                have hspec2 := ih (level + 1) φfalse σfalse cache1
                  hRfalse hσfalse hcache1 hfvars
                rw [hfalse] at hspec2
                dsimp only [OutcomeSpec] at hspec2
                obtain ⟨hlev0, _⟩ := hspec2
                omega
            | backjump cache1 =>
              dsimp only
              have hspec1 := ih (level + 1) φtrue σtrue ζ hRtrue hσtrue hζ htvars
              rw [show count VarID Cid n (level + 1) φtrue σtrue ζ =
                count VarID Cid n (level + 1)
                  (φp.restrict (assignLiteral σp l)) (assignLiteral σp l) ζ from rfl,
                htrue] at hspec1
              dsimp only [OutcomeSpec] at hspec1
              obtain ⟨_, hv10, hcache1⟩ := hspec1
              cases hfalse : count VarID Cid n (level + 1)
                  (φp.restrict (assignLiteral σp l.neg)) (assignLiteral σp l.neg) cache1 with
              | normal v2 cache2 =>
                have hspec2 := ih (level + 1) φfalse σfalse cache1
                  hRfalse hσfalse hcache1 hfvars
                rw [hfalse] at hspec2
                dsimp only [OutcomeSpec] at hspec2
                obtain ⟨hv2, hcache2⟩ := hspec2
                simp only [hfalse, OutcomeSpec]
                have htotal : v2 = componentModelCount φ := by
                  rw [hcountsplit, hv10, ← hv2, zero_add]
                refine ⟨htotal, ?_⟩
                exact cacheSounds_store hcache2 hR htotal.symm
              | backjump cache2 =>
                have hspec2 := ih (level + 1) φfalse σfalse cache1
                  hRfalse hσfalse hcache1 hfvars
                rw [hfalse] at hspec2
                dsimp only [OutcomeSpec] at hspec2
                obtain ⟨_, hv20, hcache2⟩ := hspec2
                have hzero : componentModelCount φ = 0 := by
                  rw [hcountsplit, hv10, hv20, add_zero]
                dsimp only
                by_cases hlevel0 : level = 0
                · simp only [hlevel0, if_true, OutcomeSpec]
                  exact ⟨trivial, hzero, hcache2⟩
                · have hlevelpos : 0 < level := by omega
                  simp only [if_neg hlevel0, OutcomeSpec]
                  exact ⟨hlevelpos, hzero, hcache2⟩
              | exitZero cache2 =>
                have hspec2 := ih (level + 1) φfalse σfalse cache1
                  hRfalse hσfalse hcache1 hfvars
                rw [hfalse] at hspec2
                dsimp only [OutcomeSpec] at hspec2
                obtain ⟨hlev0, _⟩ := hspec2
                omega
            | exitZero cache1 =>
              have hspec1 := ih (level + 1) φtrue σtrue ζ hRtrue hσtrue hζ htvars
              rw [htrue] at hspec1
              dsimp only [OutcomeSpec] at hspec1
              obtain ⟨hlev0, _⟩ := hspec1
              omega

end OutcomeAndFold

end Formalization15YangSat25Counting.Analysis
