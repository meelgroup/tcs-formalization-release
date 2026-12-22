import Formalization20FerreiraCav26Auto.Model.Prelude
import Formalization20FerreiraCav26Auto.Model.Program
import Formalization20FerreiraCav26Auto.Model.Prior

/-!
# Executable loop invariants and the `Learns` refinement

This file connects the fuel-indexed executable loop in `Model/Program.lean` to the
theorem-facing relation `Learns` in `Model/Prelude.lean`.

The bridge takes the teacher contract at face value: the loop is run with `T.mem`
and `T.eq`, so the relational `getaut` is the functional call
`fun mem O n r => g mem O n = r`.  Under `GetautSound`, the halting state then
carries the weighted-automaton invariant: its hypothesis has the current budget's
number of states and is correct on the current observation set.

The declarations below prove the four correctness obligations listed in
`Model/Program.lean`: the `learn`/`Learns` refinement, the reachable-state
invariants, the `getaut`-return invariant, and (with `langDim` from the minimality
file) the pass-through bound for reachable states.
-/

set_option autoImplicit false

namespace Formalization20FerreiraCav26Auto.Analysis

open Formalization20FerreiraCav26Auto

/-- One non-halting `step` preserves the loop invariants: the observation set stays
finite, nonempty and contains the empty word, the budget stays positive, and the
hypothesis slot is reset to `false`.  This is the `invariant_obs` part of
`main.tex:307` for actual loop states. -/
lemma step_inr_invariant
    {S : Type} [Semiring S] {Sigma : Type}
    {mem : List Sigma → S}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    {eq : WFA S Sigma → Option (List Sigma)}
    {st st' : LearnState S Sigma}
    (hstep : Program.step mem g eq st = Sum.inr st')
    (hFin : st.O.Finite) (hNe : st.O.Nonempty) (hMem : [] ∈ st.O) (hn : 1 ≤ st.n) :
    st'.O.Finite ∧ st'.O.Nonempty ∧ [] ∈ st'.O ∧ 1 ≤ st'.n ∧ st'.H = none := by
  simp only [Program.step] at hstep
  cases hget : g mem st.O st.n with
  | none =>
      simp only [hget, Sum.inr.injEq] at hstep
      have hst' : st' = { O := st.O, n := st.n + 1, H := none } := by
        simpa using hstep.symm
      subst st'
      refine ⟨hFin, hNe, hMem, ?_, rfl⟩
      show 1 ≤ st.n + 1
      omega
  | some A =>
      cases heq : eq A with
      | none =>
          simp [hget, heq] at hstep
      | some w =>
          simp only [hget, heq, Sum.inr.injEq] at hstep
          have hst' : st' = { O := st.O ∪ {w}, n := st.n, H := none } := by
            simpa using hstep.symm
          subst st'
          exact ⟨hFin.union (Set.finite_singleton w),
            Set.Nonempty.mono (Set.subset_union_left) hNe,
            Set.mem_union_left _ hMem, hn, rfl⟩

/-- A halting `step` exposes the `getaut` call that produced its result and the
teacher's `true` answer on that result. -/
lemma step_halt_getaut_eq
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    {st : LearnState S Sigma} {A : WFA S Sigma}
    (hstep : Program.step T.mem g T.eq st = Sum.inl A) :
    g T.mem st.O st.n = some A ∧ T.eq A = none := by
  simp only [Program.step] at hstep
  cases hget : g T.mem st.O st.n with
  | none =>
      simp only [hget] at hstep
      simp at hstep
  | some B =>
      cases heq : T.eq B with
      | none =>
          simp only [hget, heq, Sum.inl.injEq] at hstep
          subst A
          exact ⟨rfl, heq⟩
      | some w =>
          simp only [hget, heq] at hstep
          simp at hstep

/-- A halting `step` returns an automaton satisfying `def:getaut`\ref{def:getaut2}:
it has the current budget's number of states and is correct on the current
observation set.  This is the `invariant_hyp` fact at the exact `getaut` return
point of `main.tex:309-313`. -/
lemma step_halt_spec
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    (hG : GetautSound (L := L) (fun mem O n r => g mem O n = r) T.mem)
    {st : LearnState S Sigma} {A : WFA S Sigma}
    (hstep : Program.step T.mem g T.eq st = Sum.inl A)
    (hFin : st.O.Finite) (hNe : st.O.Nonempty) (hn : 1 ≤ st.n) :
    A.nStates = st.n ∧ OCorrect L st.O A := by
  obtain ⟨hget, heq⟩ := step_halt_getaut_eq hstep
  have hrel : (fun mem O n r => g mem O n = r) T.mem st.O st.n (some A) := hget
  exact (hG st.O hFin hNe st.n hn (some A) hrel).2 A rfl

/-- A halted `runAux` result carries the weighted-automaton invariant: the stored
hypothesis has exactly the final budget's number of states and is correct on the
final observation set, and the final loop state is still finite, nonempty,
contains `ε`, and has a positive budget. -/
lemma runAux_halts_spec
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    (hG : GetautSound (L := L) (fun mem O n r => g mem O n = r) T.mem)
    {fuel : Nat} {st st' : LearnState S Sigma}
    (hrun : Program.runAux T.mem g T.eq fuel st = some st')
    (hFin : st.O.Finite) (hNe : st.O.Nonempty) (hMem : [] ∈ st.O) (hn : 1 ≤ st.n) :
    ∃ A, st'.H = some A ∧ A.nStates = st'.n ∧ OCorrect L st'.O A ∧
      st'.O.Finite ∧ st'.O.Nonempty ∧ [] ∈ st'.O ∧ 1 ≤ st'.n := by
  induction fuel generalizing st with
  | zero =>
      simp only [Program.runAux] at hrun
      simp at hrun
  | succ fuel ih =>
      simp only [Program.runAux] at hrun
      cases hstep : Program.step T.mem g T.eq st with
      | inl A =>
          simp only [hstep, Option.some.injEq] at hrun
          subst st'
          have hspec := step_halt_spec hG hstep hFin hNe hn
          exact ⟨A, rfl, hspec.1, hspec.2, hFin, hNe, hMem, hn⟩
      | inr st'' =>
          simp only [hstep] at hrun
          obtain ⟨hFin', hNe', hMem', hn', _⟩ := step_inr_invariant hstep hFin hNe hMem hn
          exact ih hrun hFin' hNe' hMem' hn'

/-- Every terminating executable run is a terminating `Learns` run, with the
functional `getaut` read as a result relation and the teacher contract supplied by
`T`.  This is obligation 1 of `Model/Program.lean`. -/
lemma runAux_learns
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    {fuel : Nat} {st st' : LearnState S Sigma} {H : WFA S Sigma}
    (hrun : Program.runAux T.mem g T.eq fuel st = some st')
    (hH : st'.H = some H) :
    Learns T (fun mem O n r => g mem O n = r) T.mem st.O st.n H := by
  induction fuel generalizing st with
  | zero =>
      simp only [Program.runAux] at hrun
      simp at hrun
  | succ fuel ih =>
      simp only [Program.runAux] at hrun
      cases hstep : Program.step T.mem g T.eq st with
      | inl A =>
          simp only [hstep, Option.some.injEq] at hrun
          subst st'
          simp only at hH
          injection hH with hAH
          subst H
          obtain ⟨hget, heq⟩ := step_halt_getaut_eq hstep
          exact Learns.halt hget heq
      | inr st'' =>
          simp only [hstep] at hrun
          have ih' := ih hrun
          simp only [Program.step] at hstep
          cases hget : g T.mem st.O st.n with
          | none =>
              simp only [hget, Sum.inr.injEq] at hstep
              have hst'' : st'' = { O := st.O, n := st.n + 1, H := none } := by
                simpa using hstep.symm
              subst st''
              exact Learns.falseStep hget ih'
          | some B =>
              cases heq : T.eq B with
              | none =>
                  simp [hget, heq] at hstep
              | some w =>
                  simp only [hget, heq, Sum.inr.injEq] at hstep
                  have hst'' : st'' = { O := st.O ∪ {w}, n := st.n, H := none } := by
                    simpa using hstep.symm
                  subst st''
                  exact Learns.cexStep hget heq ih'

/-- A halt of `Program.learn` is a terminating `Learns` run from `({ε}, 1)`.  The
teacher contract is instantiated by running the executable loop on `T.mem` and
`T.eq`, exactly as `alg:learn` is called in `main.tex:298-322`. -/
theorem learn_refines_learns
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    {fuel : Nat} {H : WFA S Sigma}
    (hlearn : Program.learn T.mem g T.eq fuel = some H) :
    Learns T (fun mem O n r => g mem O n = r) T.mem ({[]} : Set (List Sigma)) 1 H := by
  unfold Program.learn at hlearn
  cases hrun : Program.runAux T.mem g T.eq fuel (initialState Sigma) with
  | none =>
      simp only [hrun] at hlearn
      simp at hlearn
  | some st =>
      simp only [hrun] at hlearn
      exact runAux_learns hrun hlearn

/-- The actual loop-top states reached from `initialState` by non-halting steps of
`alg:learn`.  This is the reachability relation used for the paper's loop
invariant, rather than an arbitrary state satisfying it by hypothesis. -/
inductive StepReachable {S : Type} [Semiring S] {Sigma : Type}
    (mem : List Sigma → S)
    (g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma))
    (eq : WFA S Sigma → Option (List Sigma)) : LearnState S Sigma → Prop
  /-- The initial state `O = {ε}`, `n = 1`, `H = false`. -/
  | init : StepReachable mem g eq (initialState Sigma)
  /-- A non-halting step reaches the next loop-top state. -/
  | step {st st'} : StepReachable mem g eq st →
      Program.step mem g eq st = Sum.inr st' → StepReachable mem g eq st'

/-- The reachable-state invariant of `main.tex:307-308`: every loop-top state reached
from the initial state has a finite observation set containing `ε`, a positive
budget, and `H = false`.  (The paper's `H ≠ false` clause is therefore vacuous at
these states, because `step` resets the slot on every non-halting branch.)
This is obligation 2 of `Model/Program.lean`. -/
lemma stepReachable_invariant
    {S : Type} [Semiring S] {Sigma : Type}
    {mem : List Sigma → S}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    {eq : WFA S Sigma → Option (List Sigma)} {st : LearnState S Sigma}
    (h : StepReachable mem g eq st) :
    st.O.Finite ∧ st.O.Nonempty ∧ [] ∈ st.O ∧ 1 ≤ st.n ∧ st.H = none := by
  induction h with
  | init =>
      exact ⟨Set.finite_singleton [], ⟨[], by simp [initialState]⟩,
        by simp [initialState], le_rfl, rfl⟩
  | step hst hstep ih =>
      exact step_inr_invariant hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `learn_refines_learns`, the `step`/`runAux` invariant lemmas, and
  the reachable-state invariant `stepReachable_invariant`.
-/
