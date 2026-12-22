import Formalization15YangSat25Counting.Model.Prelude
import Formalization15YangSat25Counting.Model.Program
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Semantic residual component counting

This file defines the total-assignment semantics of a normalized residual
component and relates it to partial-assignment restriction.
-/

namespace Formalization15YangSat25Counting.Analysis

open Formalization15YangSat25Counting

universe u v

/-- Weight of the true terms of a normalized constraint under a total assignment. -/
def pbTotalWeight {VarID : Type u} (c : PBConstraint VarID) (σ : VarID → Bool) : Int :=
  c.terms.sum fun t => if t.lit.eval σ then t.coeff else 0

/-- A normalized `>=` constraint holds under a total assignment. -/
def PBSat {VarID : Type u} (c : PBConstraint VarID) (σ : VarID → Bool) : Prop :=
  c.degree ≤ pbTotalWeight c σ

/-- Every residual constraint listed in a component holds under a total assignment. -/
def componentSatisfied {VarID : Type u} {Cid : Type v}
    (φ : Component VarID Cid) (σ : VarID → Bool) : Prop :=
  ∀ i ∈ φ.cstrIds, PBSat (φ.cstr i) σ

/-- Extend an assignment on a finite variable set to all `VarID`, defaulting to false. -/
def extendOnSet {VarID : Type u} [DecidableEq VarID] (s : Finset VarID)
    (σ : (↑s : Type u) → Bool) : VarID → Bool :=
  fun w => if h : w ∈ s then σ ⟨w, h⟩ else false

/-- The model count of a residual component: total assignments to its residual
variables satisfying all its listed residual constraints. -/
noncomputable def componentModelCount {VarID : Type u} {Cid : Type v}
    [DecidableEq VarID] (φ : Component VarID Cid) : Nat :=
  letI := Classical.decPred
    (fun σ : (↑φ.vars : Type u) → Bool =>
      componentSatisfied φ (extendOnSet φ.vars σ))
  Fintype.card
    {σ : (↑φ.vars : Type u) → Bool // componentSatisfied φ (extendOnSet φ.vars σ)}

lemma satisfiedWeight_eq_pbTotalWeight {VarID : Type u} (c : PBConstraint VarID)
    (σ : VarID → Bool) :
    c.satisfiedWeight (fun v => some (σ v)) = pbTotalWeight c σ := by
  unfold PBConstraint.satisfiedWeight pbTotalWeight
  apply Finset.sum_congr rfl
  intro t ht
  cases t with
  | mk coeff lit =>
    cases lit with
    | mk var pos =>
      cases h : σ var <;> cases pos <;> simp [Literal.evalPartial, Literal.eval, h]

lemma literal_evalPartial_some {VarID : Type u} (l : Literal VarID) (σ : VarID → Bool) :
    l.evalPartial (fun v => some (σ v)) = some (l.eval σ) := by
  cases l with
  | mk var pos => cases pos <;> simp [Literal.evalPartial, Literal.eval]

lemma extendOnSet_agree {VarID : Type u} [DecidableEq VarID] (s : Finset VarID)
    (σ : (↑s : Type u) → Bool) {v : VarID} (hv : v ∈ s) :
    extendOnSet s σ v = σ ⟨v, hv⟩ := by
  simp only [extendOnSet]
  rw [dif_pos hv]

lemma extendOnSet_of_notMem {VarID : Type u} [DecidableEq VarID] (s : Finset VarID)
    (σ : (↑s : Type u) → Bool) {v : VarID} (hv : v ∉ s) :
    extendOnSet s σ v = false := by
  simp only [extendOnSet]
  rw [dif_neg hv]

lemma term_restrict_decomp {VarID : Type u} (t : Term VarID)
    (σp : PartialAssignment VarID) (τ : VarID → Bool)
    (hagree : ∀ v b, σp v = some b → τ v = b) :
    (if σp t.lit.var = none then (if t.lit.eval τ then t.coeff else 0) else 0)
      + (match t.lit.evalPartial σp with
         | some true => t.coeff
         | _ => 0)
      = if t.lit.eval τ then t.coeff else 0 := by
  cases t with
  | mk coeff lit =>
    cases lit with
    | mk var pos =>
      cases hσ : σp var with
      | none =>
        cases pos <;> simp [Literal.eval, Literal.evalPartial, hσ]
      | some b =>
        have hτ : τ var = b := hagree var b hσ
        cases b <;> cases pos <;> simp [Literal.eval, Literal.evalPartial, hσ, hτ]

/-- Restriction decomposes the total weight into assigned-true contribution plus
the weight of the restricted constraint. -/
lemma restrict_pbTotalWeight_add {VarID : Type u} (c : PBConstraint VarID)
    (σp : PartialAssignment VarID) (τ : VarID → Bool)
    (hagree : ∀ v b, σp v = some b → τ v = b) :
    pbTotalWeight (c.restrict σp) τ + c.satisfiedWeight σp = pbTotalWeight c τ := by
  unfold pbTotalWeight PBConstraint.satisfiedWeight
  -- rewrite the restricted sum over the filtered terms
  have hrestrict :
      (c.restrict σp).terms.sum (fun t => if t.lit.eval τ then t.coeff else 0)
        = ∑ t ∈ c.terms,
            if σp t.lit.var = none then
              (if t.lit.eval τ then t.coeff else 0)
            else 0 := by
    simp [PBConstraint.restrict, Finset.sum_filter]
  rw [hrestrict, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have := term_restrict_decomp t σp τ hagree
  -- rewrite evalPartial in the sum
  convert this using 1

lemma restrict_satisfied_iff {VarID : Type u} (c : PBConstraint VarID)
    (σp : PartialAssignment VarID) (τ : VarID → Bool)
    (hagree : ∀ v b, σp v = some b → τ v = b) :
    PBSat (c.restrict σp) τ ↔ PBSat c τ := by
  unfold PBSat PBConstraint.restrict PBConstraint.gap
  have h := restrict_pbTotalWeight_add c σp τ hagree
  change c.degree - c.satisfiedWeight σp ≤ pbTotalWeight (c.restrict σp) τ ↔
    c.degree ≤ pbTotalWeight c τ
  rw [← h]
  omega

end Formalization15YangSat25Counting.Analysis
