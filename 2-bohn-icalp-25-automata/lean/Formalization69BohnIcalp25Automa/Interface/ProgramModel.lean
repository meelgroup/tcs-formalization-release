import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Arlib.Computation.Charged
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Dedup

/-!
# The program and the model are the same algorithm

`Formalization69BohnIcalp25Automa.Model.Program` is what the paper's claims are about: a charged
computation whose state is sealed and whose cost is an operator applied to it.
`Formalization69BohnIcalp25Automa.Interface.Pseudocode` is the same algorithm as mathematics for the
answer/output object the correctness theorem measures. Time and space stay over
`Formalization69BohnIcalp25Automa.Model.Program`; this file is only the transport for correctness.

It is a ladder. Each theorem below is proved from the ones above it, and
`run_val_eq_pseudocode` is the top: it is the one lemma the analysis rewrites
through, and the only one anything outside this file should need.

The comparisons preserve the ordered discoveries, the FIFO queue and the
first failure through the charged loops.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa

open Arlib.Computation Model.Operations Interface

/-- INTERNAL: Lift pointwise agreement through the early-exit loop by list induction generalized over the accumulator. Unfold Charged.foldlWhile on a cons and split the step result, retaining the preceding accumulator on none. -/
theorem foldlWhile_eq_scan {S T X : Type} (pack : S → T) (f : T → X → Model.Operations.Task (Option T)) (g : S → X → Option S) (h : ∀ s x, (f (pack s) x).val = (g s x).map pack) (xs : List X) (s : S) : (Arlib.Computation.Charged.foldlWhile f xs (pack s)).val = pack (Interface.Pseudocode.scan g xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hs := h s x
    unfold Charged.val at hs
    rw [Charged.foldlWhile, Pseudocode.scan]
    simp only [hs]
    cases g s x with
    | none => rfl
    | some next => exact ih next

/-- INTERNAL: Use the identity packing to preserve the first hit, including a hit on the last element. For downstream rewrites, prove the pure scan equals xs.findSome? (fun x => (check x).val) by induction using List.findSome?_cons. -/
theorem firstFailure_eq_scan {α V : Type} (xs : List V) (check : V → Model.Operations.Task (Program.Hit α)) : (Program.firstFailure xs check).val = Interface.Pseudocode.scan (fun found x => if found.isSome then none else some (check x).val) xs (none : Program.Hit α) := by
  unfold Program.firstFailure
  refine foldlWhile_eq_scan id _ _ ?_ xs none
  intro found x
  cases found <;> rfl

/-- INTERNAL: The first stored hit agrees with the ordered list search in both phases.
TEXLINE: appendix/saturation.tex:165-186 -/
theorem firstFailure_eq_findSome {α V : Type} (xs : List V)
    (check : V → Model.Operations.Task (Program.Hit α)) :
    (Program.firstFailure xs check).val = xs.findSome? (fun x => (check x).val) := by
  rw [firstFailure_eq_scan]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Pseudocode.scan, List.findSome?_cons]
    dsimp
    cases (check x).val with
    | none => exact ih
    | some r => cases xs <;> rfl

/-- INTERNAL: Identify the Boolean visited scan with membership in Search.visited by induction generalized over the found flag and List.mem_toFinset. Split membership and the observation result to preserve the exact seen list, queue and hit. -/
theorem discover_val {α V : Type} [DecidableEq V] (observe : V → List α → Model.Operations.Task (Program.Hit α)) (s : Interface.Pseudocode.Search α V) (v : V) (w : List α) : (Program.discover observe (Program.Search.mk s.seen s.queue s.hit) v w).val = (fun t : Interface.Pseudocode.Search α V => Program.Search.mk t.seen t.queue t.hit) (Interface.Pseudocode.discover (fun v w => (observe v w).val) s v w) := by
  let check (found : Bool) (e : Program.Entry α V) : Model.Operations.Task (Option Bool) := do
    visit
    if ← test found then pure none else pure (some (← same v e.1))
  let step := fun (found : Bool) (e : Program.Entry α V) =>
    if found then none else some (decide (v = e.1))
  have known (xs : List (Program.Entry α V)) :
      (Charged.foldlWhile check xs false).val = true ↔ v ∈ xs.map Prod.fst := by
    have lift := foldlWhile_eq_scan id check step (by intro b e; cases b <;> rfl) xs false
    change (Charged.foldlWhile check xs false).val = Pseudocode.scan step xs false at lift
    rw [lift]
    clear lift
    induction xs with
    | nil => simp [Pseudocode.scan]
    | cons e xs ih =>
      rw [Pseudocode.scan, List.map_cons, List.mem_cons]
      by_cases h : v = e.1
      · have stop : Pseudocode.scan step xs true = true := by cases xs <;> rfl
        rw [show step false e = some true by simp [step, h]]
        exact iff_of_true stop (Or.inl h)
      · simpa [step, h] using ih
  simp only [Program.discover, Charged.val_bind, Pseudocode.discover,
    Pseudocode.Search.visited, List.mem_toFinset]
  have hk : (test (Charged.foldlWhile check s.seen false).val).val = true ↔
      v ∈ s.seen.map Prod.fst := known _
  by_cases hm : v ∈ s.seen.map Prod.fst
  · rw [ite_eq_left (hk.mpr hm), ite_eq_left hm]
    rfl
  · rw [ite_eq_right (mt hk.mp hm), ite_eq_right hm]
    simp only [Charged.val_bind, inspect, Charged.val_op]
    cases (observe v w).val <;> rfl

/-- INTERNAL: Pack the three search fields into Program.Search and lift discovery through the letter scan. A stored hit stops expansion, while a fresh successor receives exactly the appended path label. -/
theorem expand_val {α V : Type} [DecidableEq V] (letters : List α) (step : V → α → Model.Operations.Task V) (observe : V → List α → Model.Operations.Task (Program.Hit α)) (s : Interface.Pseudocode.Search α V) (e : Program.Entry α V) : (Program.expand letters step observe (Program.Search.mk s.seen s.queue s.hit) e).val = (fun t : Interface.Pseudocode.Search α V => Program.Search.mk t.seen t.queue t.hit) (Interface.Pseudocode.expand letters (fun v a => (step v a).val) (fun v w => (observe v w).val) s e) := by
  unfold Program.expand Pseudocode.expand
  refine foldlWhile_eq_scan
    (fun t : Pseudocode.Search α V => Program.Search.mk t.seen t.queue t.hit) _ _ ?_ letters s
  rintro ⟨seen, queue, _ | hit⟩ a
  · exact congrArg some (discover_val observe ⟨seen, queue, none⟩
      (step e.1 a).val (e.2 ++ [a]))
  · rfl

/-- INTERNAL: Match both initializations, including outgoing-edge seeding for positive access, then lift the FIFO removal step over List.finRange bound. Split the hit and queue cases to preserve termination and discovery order for every fuel value. -/
theorem explore_val {α V : Type} [DecidableEq V] (letters : List α) (step : V → α → Model.Operations.Task V) (observe : V → List α → Model.Operations.Task (Program.Hit α)) (root : V) (bound : ℕ) (positive : Bool) : (Program.explore letters step observe root bound positive).val = (fun t : Interface.Pseudocode.Search α V => Program.Search.mk t.seen t.queue t.hit) (Interface.Pseudocode.explore letters (fun v a => (step v a).val) (fun v w => (observe v w).val) root bound positive) := by
  let pack := fun t : Pseudocode.Search α V => Program.Search.mk t.seen t.queue t.hit
  let empty : Pseudocode.Search α V := ⟨[], [], none⟩
  -- The continuation lies inside each branch of the charged seed test.
  cases positive <;>
    simp only [Program.explore, Pseudocode.explore, Charged.val_bind, test, Charged.val_op,
      Bool.false_eq_true, ↓reduceIte]
  case' false => rw [discover_val observe empty root []]
  case' true => rw [expand_val letters step observe empty (root, [])]
  all_goals
    refine foldlWhile_eq_scan pack _ _ ?_ (List.finRange bound) _
    rintro ⟨seen, queue, _ | hit⟩ i
    · cases queue with
      | nil => rfl
      | cons e tail => exact congrArg some (expand_val letters step observe ⟨seen, tail, none⟩ e)
    · rfl

/-- INTERNAL: Specialize exploration to the leading transition table with an empty observation and project the ordered access entries used by both phases. -/
theorem access_val {α : Type} (F : FDFA α) (letters : List α) : (Program.explore letters (Model.Operations.transition F.step) (fun _ _ => pure none) F.start F.n false).val.seen = Interface.Pseudocode.access F letters := by
  rw [explore_val]
  rfl

/-- INTERNAL: Reduce the two charged transition lookups and use DFA.inter_step to identify the progress and leading coordinates of the prepared transition. -/
theorem preparedStep_val {α : Type} (F : FDFA α) (q : Fin F.n) (p : Program.Prepared F q) (a : α) : (Program.preparedStep F q p a).val = (Interface.Pseudocode.prepared F q).step p a := by
  rfl

/-- INTERNAL: Split the mode to recover unrestricted full eligibility and the ordinary leading-return test exactly. -/
theorem eligible_val {n : ℕ} (m : Mode) (q t : Fin n) : (Program.eligible m q t).val = Interface.Pseudocode.eligible m q t := by
  cases m <;> rfl

/-- INTERNAL: Split both period lists and the orientation bit, reusing Interface.failure_true and Interface.failure_false for positive periods. Both empty-period branches return none. -/
theorem failure_val {α : Type} (left : Bool) (u x v y : List α) : (Program.failure left u x v y).val = Interface.Pseudocode.failure left u x v y := by
  cases x with
  | nil => cases y <;> rfl
  | cons a w =>
    cases y with
    | nil => rfl
    | cons b z =>
      cases left
      · exact Interface.failure_false u v a b w z
      · exact Interface.failure_true u v a b w z

/-- INTERNAL: Rewrite the trailing right transition and both eligibility observations, then split the final bits to identify negated equality with Boolean xor. The jointly guarded mismatch constructs the same oriented payload even when w is empty. -/
theorem shiftTest_val {α : Type} (F : FDFA α) (m : Mode) (u : List α) (q q' : Fin F.n) (a : α) (z : Program.Prepared F q × Program.Prepared F q') (w : List α) : (Program.shiftTest F m u q q' a z w).val = Interface.Pseudocode.shiftTest F m u q q' a z w := by
  have branch (e l r : Bool) (p : Model.Operations.Task (Program.Hit α)) :
      (if (test ((test e).val && !(same l r).val)).val then p else pure none).val =
        if e && Bool.xor l r then p.val else none := by
    cases e <;> cases l <;> cases r <;> rfl
  simp only [Program.shiftTest, Charged.val_bind, branch, preparedStep_val, eligible_val,
    finalBit, push, Model.Operations.join, Charged.val_op, Charged.val_opMany,
    failure_val, Pseudocode.shiftTest, Pseudocode.rightDerivative, Pseudocode.shiftFailure,
    Pseudocode.guardedShift]
  rfl

/-- INTERNAL: Reduce the prepared starts and sizes, identify the paired transition with DFA.inter_step, and rewrite the observation pointwise. Project the hit from ordinary exploration of the joint derivative root. -/
theorem shiftAt_val {α : Type} (F : FDFA α) (m : Mode) (letters : List α) (e : Program.Entry α (Fin F.n)) (a : α) : (Program.shiftAt F m letters e a).val = Interface.Pseudocode.shiftAt F m letters e a := by
  simp only [Program.shiftAt, Charged.val_bind, Charged.val_pure, explore_val,
    preparedStep_val, shiftTest_val]
  rfl

/-- INTERNAL: Rewrite both early-exit scans to their pure findSome? forms and apply shiftAt_val pointwise. This preserves the first mismatch in the supplied entry and letter orders. -/
theorem shifts_val {α : Type} (F : FDFA α) (m : Mode) (letters : List α) (entries : List (Program.Entry α (Fin F.n))) : (Program.firstFailure entries (fun e => Program.firstFailure letters (Program.shiftAt F m letters e))).val = Interface.Pseudocode.shifts F m letters entries := by
  simp only [firstFailure_eq_findSome, shiftAt_val, Pseudocode.shifts]

/-- INTERNAL: Induct on the word generalized over its starting endpoint, using Charged.val_foldl_nil, Charged.val_foldl_cons and DFA.evalFrom_cons. This permits each copy to begin at the preceding copy's endpoint. -/
theorem readCopy_val {α : Type} (F : FDFA α) (q : Fin F.n) (x : List α) (p : Program.Prepared F q) : (Program.readCopy F q x p).val = (Interface.Pseudocode.prepared F q).evalFrom p x := by
  unfold Program.readCopy
  induction x generalizing p with
  | nil => rfl
  | cons a x ih =>
    rw [Charged.val_foldl_cons, Charged.val_bind, preparedStep_val, DFA.evalFrom_cons]
    exact ih _

/-- INTERNAL: Unfold repeatFor and induct on its index list with an arbitrary initial word to obtain the flattened repetitions followed by that word. Specialize to the empty word and rewrite failure_val to preserve orientation. -/
theorem powerFailure_val {α : Type} (first : Bool) (u x : List α) (j : ℕ) : (Program.failure first u x u (Arlib.Computation.Charged.repeatFor (fun _ w => do Model.Operations.visit; Model.Operations.join x w) j []).val).val = Interface.Pseudocode.powerFailure first u x j := by
  have copies (is : List ℕ) (w : List α) :
      (Charged.foldl (fun acc _ => do visit; Model.Operations.join x acc) is w).val =
        (List.replicate is.length x).flatten ++ w := by
    induction is generalizing w with
    | nil => rfl
    | cons i is ih =>
      rw [Charged.val_foldl_cons, ih, List.length_cons, List.replicate_succ',
        List.flatten_append, List.flatten_cons, List.append_assoc]
      simp only [List.flatten_nil, List.append_nil]
      rfl
  rw [failure_val, Charged.repeatFor, copies, List.length_range, List.append_nil]
  rfl

/-- INTERNAL: Use identity packing on the endpoint, optional first bit and optional hit, splitting those options and the bit comparison at each step. The initial endpoint supplies no observation, and a mismatch at index i constructs exponent i.val + 1. -/
theorem orbit_val {α : Type} (F : FDFA α) (q : Fin F.n) (u x : List α) (bound : ℕ) : (Program.orbit F q u x bound).val = Interface.Pseudocode.orbit F q u x bound := by
  simp only [Program.orbit, Pseudocode.orbit, Charged.val_bind, Charged.val_pure]
  apply congrArg (fun out : Program.Prepared F q × Option Bool × Program.Hit α => out.2.2)
  refine foldlWhile_eq_scan id _ _ ?_ (List.finRange bound) _
  rintro ⟨p, first, _ | hit⟩ i
  · cases first with
    | none =>
      simp only [id, Charged.val_bind, inspect, Charged.val_op, readCopy_val]
      rfl
    | some b =>
      simp only [id, Charged.val_bind, inspect, Charged.val_op, readCopy_val, finalBit,
        Option.map_id]
      cases b <;> cases F.final q ((Pseudocode.prepared F q).evalFrom p x).1 <;>
        simp only [same, test, Charged.val_op, decide_true, decide_false, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, Charged.val_bind, Charged.val_pure, successor,
          powerFailure_val]
  · rfl

/-- INTERNAL: Specialize exploration to positive prepared paths and retain the exact reverse discovery list. Rewrite the first-failure scan to findSome? and match each eligibility branch and orbit result. -/
theorem powersAt_val {α : Type} (F : FDFA α) (m : Mode) (letters : List α) (e : Program.Entry α (Fin F.n)) : (Program.powersAt F m letters e).val = Interface.Pseudocode.powersAt F m letters e := by
  have branch (b : Bool) (p : Model.Operations.Task (Program.Hit α)) :
      (if b then p else pure none).val = if b then p.val else none := by
    cases b <;> rfl
  simp only [Program.powersAt, Charged.val_bind, explore_val, preparedStep_val,
    firstFailure_eq_findSome, eligible_val, branch, orbit_val]
  rfl

/-- INTERNAL: Reduce the sorted alphabet and access computation, then split the shift result before rewriting the conditional power scan and exhaustion. The equality transports the complete Result for both modes, including witness order, without assuming semantic completeness. -/
theorem run_val_eq_pseudocode {α : Type} [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) : (Program.Run F m).val = Interface.Pseudocode.run F m := by
  let letters := Finset.univ.sort (α := α)
  let entries := Pseudocode.access F letters
  simp only [Program.Run, Pseudocode.run, Charged.val_bind, alphabet, start, dimension,
    inspect, Charged.val_op, Charged.val_opMany, access_val, shifts_val]
  cases Pseudocode.shifts F m letters entries with
  | some result => rfl
  | none =>
    simp only [Charged.val_bind, Charged.val_op, firstFailure_eq_findSome, powersAt_val,
      Pseudocode.powerPhase]
    cases entries.findSome? (Pseudocode.powersAt F m letters) <;> rfl

end Formalization69BohnIcalp25Automa

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · Compared the entire result by projecting the charged scans and preserving first-hit order.
* r1 · attempted · Rewriting the final bits inside a dependent conditional failed, so the guard was compared for arbitrary Boolean inputs first.
* r1 · attempted · The seed test encloses the continuation, so the search proof splits the initialization before comparing the folds.
* r1 · attempted · Unfolding the visited test before rewriting membership hid the exact charged condition.
* r1 · attempted · Reflexivity alone stopped at the charged search and the pure scan.
-/
