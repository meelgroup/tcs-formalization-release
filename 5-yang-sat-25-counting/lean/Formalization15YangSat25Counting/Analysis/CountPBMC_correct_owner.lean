import Formalization15YangSat25Counting.Model.Prior
import Formalization15YangSat25Counting.Model.Prelude
import Formalization15YangSat25Counting.Model.Program
import Formalization15YangSat25Counting.Meta.ModelClosure
import Formalization15YangSat25Counting.Analysis.CountCorrect

open Formalization15YangSat25Counting
open Formalization15YangSat25Counting.Program
open Formalization15YangSat25Counting.Analysis

/-- Proof-side owner for `Formalization15YangSat25Counting.formalization15yangsat25counting_correct`; its statement is fixed by the proof charter. -/
theorem Formalization15YangSat25Counting.Analysis.countPBMC_correct_owner (hprior : Formalization15YangSat25Counting.Prior) {VarID Cid : Type} [LinearOrder VarID] [DecidableEq VarID] [DecidableEq Cid] (F : Formalization15YangSat25Counting.PBFormula VarID Cid) : Formalization15YangSat25Counting.Program.countPBMC (VarID := VarID) (Cid := Cid) F = Formalization15YangSat25Counting.modelCount F := by
  classical
  let R : Component VarID (Cid × Nat) := preprocess VarID Cid F
  let σ0 : PartialAssignment VarID := fun _ => none
  let ζ0 : Cache VarID (Cid × Nat) := []
  have hWF : RootWellFormed R := preprocess_root_wellFormed (Cid := Cid) F
  have hRreach : IsReach R R := preprocess_root_reach (Cid := Cid) F
  have hσ0 : ∀ v ∈ R.vars, σ0 v = none := fun _ _ => rfl
  have hζ0 : CacheSounds R ζ0 := cacheSounds_nil R
  have hfuel : R.vars.card + 1 ≤ 2 ^ (F.varSet.card + 2) := by
    change F.varSet.card + 1 ≤ 2 ^ (F.varSet.card + 2)
    have hlt : F.varSet.card + 2 < 2 ^ (F.varSet.card + 2) :=
      Nat.lt_two_pow_self
    omega
  have hspec := count_spec hWF (2 ^ (F.varSet.card + 2)) 0 R σ0 ζ0
    hRreach hσ0 hζ0 hfuel
  simp only [countPBMC, countPBMCOutcome]
  change outcomeResult VarID (Cid × Nat) R.key
    (count VarID (Cid × Nat) (2 ^ (F.varSet.card + 2)) 0 R σ0 ζ0) = modelCount F
  have hcountModel : componentModelCount R = modelCount F :=
    componentModelCount_preprocess (Cid := Cid) F
  cases hr : count VarID (Cid × Nat) (2 ^ (F.varSet.card + 2)) 0 R σ0 ζ0 with
  | normal v cache =>
    rw [hr] at hspec
    dsimp only [OutcomeSpec] at hspec
    obtain ⟨hv, hcache⟩ := hspec
    have hres : outcomeResult VarID (Cid × Nat) R.key (.normal v cache) = v := by
      unfold outcomeResult
      cases hlook : cacheLookup VarID (Cid × Nat) cache R.key with
      | none => simp [hlook]
      | some w =>
        have hw : componentModelCount R = w :=
          cacheSounds_lookup hcache hRreach hlook
        have hwv : w = v := by rw [← hw, hv]
        simp [hlook, hwv]
    change outcomeResult VarID (Cid × Nat) R.key (.normal v cache) = modelCount F
    rw [hres, hv, hcountModel]
  | backjump cache =>
    rw [hr] at hspec
    dsimp only [OutcomeSpec] at hspec
    obtain ⟨hlev, _, _⟩ := hspec
    omega
  | exitZero cache =>
    rw [hr] at hspec
    dsimp only [OutcomeSpec] at hspec
    obtain ⟨_, hzero, _⟩ := hspec
    change outcomeResult VarID (Cid × Nat) R.key (.exitZero cache) = modelCount F
    rw [show outcomeResult VarID (Cid × Nat) R.key
        (CountOutcome.exitZero cache) = 0 by rfl]
    rw [← hcountModel, hzero]
