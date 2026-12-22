import Formalization24WangNeurips25Stre.Model.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Independent first-visit test for the printed scans in STORM++. -/
namespace WangCheck
open Formalization24WangNeurips25Stre
open Formalization24WangNeurips25Stre.Program
open Formalization24WangNeurips25Stre.Model
open Arlib.Computation

theorem foldValue {α β : Type} (f : β → α → Charged CostOp StoreCell β)
    (xs : List α) (b : β) :
    (Charged.foldl f xs b).val = xs.foldl (fun z i => (f z i).val) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => rw [Charged.val_foldl_cons, List.foldl_cons, ih]

theorem stormActive (N g : ℕ) :
    (initStorm (N := N) g).val.active = Finset.range g := by
  simp only [initStorm, Charged.val_bind, Charged.val_pure, Charged.repeatFor, foldValue]
  change (List.range g).foldl (fun a i => insert i a) (∅ : Finset ℕ) = _
  induction g with
  | zero => simp
  | succ g ih => rw [List.range_succ, List.foldl_append, ih, Finset.range_add_one]; rfl

theorem initialCopies (N U k δ : ℕ) :
    (initParallel (N := N) U k δ).val.copies =
      (guessList U δ).map (fun g => (initStorm (N := N) g).val) := by
  simp only [initParallel, Charged.val_bind, Charged.val_pure, foldValue]
  generalize guessList U δ = xs
  suffices ∀ acc : List (StormState N),
      xs.foldl (fun a g => a ++ [(initStorm (N := N) g).val]) acc =
        acc ++ xs.map (fun g => (initStorm (N := N) g).val) by
    simpa using this []
  induction xs with
  | nil => simp
  | cons x xs ih => intro acc; simp [ih]

theorem twiceScans (U δ : ℕ) :
    2 * sumGuessSizes U δ = δ * guessCount U δ * (guessCount U δ + 1) := by
  unfold sumGuessSizes guessList
  generalize guessCount U δ = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, ih]
    simp
    ring

theorem stormSize (N g : ℕ) :
    (initStorm (N := N) g).val.candidates.length = g := by
  simp only [initStorm, Charged.val_bind, Charged.val_pure, Charged.repeatFor, foldValue]
  change ((List.range g).foldl (fun a _ => a ++ [[]]) ([] : List (List (Copy N)))).length = g
  induction g with
  | zero => rfl
  | succ g ih => simp [List.range_succ, List.foldl_append]

theorem foldInvariant {α β γ : Type} (f : β → α → Charged CostOp StoreCell β)
    (p : β → γ) (xs : List α) (b : β)
    (h : ∀ z i, p (f z i).val = p z) :
    p (Charged.foldl f xs b).val = p b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => rw [Charged.val_foldl_cons, ih, h]

variable {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]

theorem arrivalPreserves (oracle : Query N → Score) (k : ℕ) (i : Fin N) (s : StormState N) :
    let t := (stormArrival oracle k i s).val
    (t.active, t.candidates.length) = (s.active, s.candidates.length) := by
  let p := fun z : StormState N => (z.active, z.candidates.length)
  change p (stormArrival oracle k i s).val = p s
  unfold stormArrival
  apply foldInvariant
  intro z j
  simp only [Charged.val_bind]
  split_ifs <;> simp only [Charged.val_bind, Charged.val_pure, p, Operations.updateCandidates,
    Charged.val_opUpdate, List.length_set]
  split <;> simp only [Charged.val_bind, Charged.val_pure]
  split <;> simp

omit [Add Score] in
theorem innerCalls (oracle : Query N → Score) (s : StormState N) :
    (argmaxIndex oracle s).cost .fEval = (activeIndices s).length := by
  unfold argmaxIndex
  dsimp only
  generalize activeIndices s = js
  generalize (none : Option (ℕ × Score)) = best
  induction js generalizing best with
  | nil => rfl
  | cons j js ih =>
    rw [Charged.cost_foldl_cons, Pi.add_apply, ih]
    cases best <;> simp [evalQuery, Operations.chargeFEval, Operations.chargeCompare, CostVec.one,
      Nat.add_comm]

/-- Only objective evaluations in the visit procedure. Arrival updates,
comparisons, initialization, bookkeeping and the outer scan are all excluded. -/
noncomputable def firstVisitCalls (oracle : Query N → Score) (i : Fin N) (U k δ : ℕ) : ℕ :=
  ((initParallel (N := N) U k δ).val.copies.map (fun s =>
    (stormVisit oracle 1 (stormArrival oracle k i s).val).cost .fEval)).sum

theorem oneCopy (oracle : Query N → Score) (i : Fin N) (k g : ℕ) :
    (stormVisit oracle 1 (stormArrival oracle k i (initStorm g).val).val).cost .fEval = g := by
  let t := (stormArrival oracle k i (initStorm g).val).val
  have hp := arrivalPreserves oracle k i (initStorm g).val
  have ha : t.active = Finset.range g :=
    (congrArg Prod.fst hp).trans (stormActive N g)
  have hl : t.candidates.length = g :=
    (congrArg Prod.snd hp).trans (stormSize N g)
  have hc : (argmaxIndex oracle t).cost .fEval = g := by
    rw [innerCalls, activeIndices, ha, hl]
    have he : (List.range g).filter (fun j => decide (j ∈ Finset.range g)) = List.range g := by
      apply List.filter_eq_self.mpr
      intro a h
      simpa using h
    rw [he, List.length_range]
  change (stormVisit oracle 1 t).cost .fEval = g
  unfold stormVisit
  rw [ha, Finset.card_range]
  split
  · rename_i h; rw [h]; rfl
  · rw [Charged.cost_bind, Pi.add_apply, hc]
    split <;> simp [Operations.updateActive, Operations.updateHistory, CostVec.one]

theorem allCopies (oracle : Query N → Score) (i : Fin N) (U k δ : ℕ) :
    firstVisitCalls oracle i U k δ = sumGuessSizes U δ := by
  unfold firstVisitCalls sumGuessSizes
  rw [initialCopies, List.map_map]
  simp [Function.comp_def, oneCopy]

/-- At δ = 1 the inner scans alone use U(U+1)/2 objective calls. -/
theorem quadratic (oracle : Query N → Score) (i : Fin N) (U k : ℕ) :
    2 * firstVisitCalls oracle i U k 1 = U * (U + 1) := by
  rw [allCopies, twiceScans]
  simp [guessCount]

/-- Every proposed linear coefficient fails beyond every proposed threshold. -/
theorem exceedsLinear (oracle : Query N → Score) (i : Fin N) (k C U₀ : ℕ) :
    ∃ U : ℕ, U₀ ≤ U ∧ 1 ≤ U ∧ C * U < firstVisitCalls oracle i U k 1 := by
  let U := U₀ + 2 * C + 1
  refine ⟨U, by unfold U; omega, by unfold U; omega, ?_⟩
  have h : 2 * C < U + 1 := by unfold U; omega
  have hx := Nat.mul_lt_mul_of_pos_left h (show 0 < U by unfold U; omega)
  rw [← quadratic oracle i U k] at hx
  nlinarith

theorem visitDominates (N U k δ : ℕ) :
    sumGuessSizes U δ ≤ visitResponseWork (initParallel (N := N) U k δ).val := by
  unfold visitResponseWork
  dsimp only
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [initialCopies, List.map_map]
  unfold sumGuessSizes
  generalize guessList U δ = gs
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    simp only [Function.comp_apply, stormActive, Finset.card_range]
    split <;> omega

noncomputable def single : Fin 1 → StreamEntry Unit :=
  fun _ => ⟨fun _ => true, 1, true⟩

theorem responseWitness (U : ℕ) :
    visitResponseWork (initParallel (N := 1) U 1 1).val ∈ stormppResponses single U 1 1 := by
  unfold stormppResponses stormppResult stormppCharged runStormPP streamEntries
  rw [show List.finRange 1 = [0] by decide]
  simp only [List.map_cons, List.map_nil, Charged.val_bind, Charged.val_foldl_cons,
    Charged.val_foldl_nil, Charged.val_pure]
  simp [single, parallelStep]
  split <;> rfl

theorem noPaperResponseBound : ¬ PaperResponseBound := by
  intro h
  obtain ⟨C, _, hb⟩ := h 1 1 le_rfl le_rfl
  obtain ⟨c, hc⟩ := exists_nat_gt C
  obtain ⟨U, _, hu, hbad⟩ := exceedsLinear (fun _ : Query 1 => (0 : ℕ)) 0 1 c 1
  rw [allCopies] at hbad
  have hcount : visitCount single ≤ U := by
    have he : visitCount single = 1 := by rfl
    rwa [he]
  have hupper := hb Unit 1 single U hcount (by intro i; simp [single]) _
    (responseWitness U)
  have hlower := lt_of_lt_of_le hbad (visitDominates 1 U 1 1)
  have hreal : (c : ℝ) * (U : ℝ) <
      (visitResponseWork (initParallel (N := 1) U 1 1).val : ℝ) := by exact_mod_cast hlower
  exact (not_lt_of_ge (hupper.trans (mul_le_mul_of_nonneg_right hc.le
    (Nat.cast_nonneg U)))) hreal

#print axioms quadratic
#print axioms noPaperResponseBound
end WangCheck
