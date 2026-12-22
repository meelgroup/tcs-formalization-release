import Formalization20FerreiraCav26Auto.Model.Prelude
import Formalization20FerreiraCav26Auto.Meta.CostSeal

/-!
# Executable transcription of `alg:learn`

This module holds the running algorithm of `main.tex:298-322` as executable Lean
definitions.  The theorem `thm:flearn_correct` (`Model/Theorem.lean`) is stated
over the theorem-facing relation `Learns` from `Model/Prelude.lean`, because
`getaut` is partial and not asserted to be deterministic.  This file is the
concrete refinement: it takes a *functional* `getaut` and an equivalence-query
function and runs the loop for an explicit number of iterations.  The equality
between the two presentations is a correctness obligation for the analysis
layer, not an assumption here.  The paper claims no time, space or query bound,
so this file introduces no cost currency and no charged computation.

Nothing here is `noncomputable` and nothing here returns a `Prop`; the only
`Prop`-valued object of the algorithm, the run relation, is vocabulary and lives
in `Model/Prelude.lean`.

## Algorithm correspondence ledger

Paper `alg:learn` (`main.tex:298-322`), with `getaut` in the `[mem, O, n]` order
of `def:getaut`:

| Paper step | Lean |
| --- | --- |
| `O ← {ε}; n ← 1; H ← false` (`learning_init`) | `Prelude.initialState Sigma` (used by `learn`) |
| `while true` (`loop`) | `step`, iterated by `runAux` with explicit fuel |
| `O` finite observation set (`invariant_obs`) | `LearnState.O`; preserved by `step` |
| `H ≠ false ⇒ H` is `n`-state `O`-correct (`invariant_hyp`) | holds at the `getaut` return point, not at the loop top; see the analysis obligations below |
| `H ← getaut[mem, O, n]` (`learning_getaut`) | the `getaut mem st.O st.n` call in `step` |
| `if H = false then n ← n + 1; continue` (`learning_continue`) | `step`'s `none` branch: `.inr ⟨O, n + 1, none⟩` |
| `res ← eq(H)` (`eq_query`) | the `eq H` call in `step` |
| `if res = true then return H` (`learning_term`) | `step`'s `some H`, `eq H = none` branch: `.inl H` |
| `O ← O ∪ {res}` (`cex_update`) | `step`'s `some w` branch: `.inr ⟨O ∪ {w}, n, none⟩` |

## Subroutine ledger

* **`getaut`** — paper `def:getaut`, `main.tex:328-343`.  Inputs `mem`, `O`, `n`;
  output `false` or a WFA; specified only for finite nonempty `O` and `n ≥ 1`.
  Here it is an explicit *implementation parameter*
  `getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)`,
  returning `none` for `false`.  Correctness is not asserted here: the theorem
  takes the relational `Getaut` together with `GetautSound` as its hypothesis.
  There is no cost obligation (correctness-only target).
* **`eq`** — paper `def:teacher`, `main.tex:267-282`.  Input a WFA, output
  `true` or a counterexample word.  Here it is the teacher field
  `T.eq : WFA S Sigma → Option (List Sigma)` (`none` is `true`).  Its contract is
  `Teacher.eq_true_iff` and `Teacher.eq_cex`, without a computability or
  cost obligation.
* **`step`** — the body of one loop iteration.  It is called at a *loop-top*
  state (a pre-step state) and returns either `Sum.inl H` (halt with `H`) or
  `Sum.inr st'` (the next loop-top state).  This is concrete executable code.
* **`runAux`** — `runAux fuel st` performs at most `fuel` transitions starting at
  the loop-top state `st`.  The index `fuel` is *remaining iterations*, not an
  iteration counter.  `runAux 0 st = none` is the empty execution (no halt
  observed).  `runAux (fuel + 1) st = some st'` means the run halted, and `st'`
  is the final state, whose `O` and `n` are the final observation set and final
  budget.  This is concrete executable code; the invariant `st'.H = some H` is a
  proof obligation for the analysis layer.
* **`learn`** — the paper's returned value.  `learn mem getaut eq fuel` starts at
  `initialState Sigma` and projects the final state's `H`, i.e. returns the WFA
  recorded at the `learning_term` halt.  It returns `none` when the fuel is
  exhausted before a halt; that `none` is divergence-within-fuel, *not* the
  `false` sentinel (which lives inside `LearnState.H`).  This is concrete
  executable code.

## Correctness obligations handed to the analysis layer

1. `learn` is a refinement of `Learns`: whenever `learn mem getaut eq fuel = some H`
   with `getaut` functional and sound, there is a terminating `Learns` run from
   `({[]}, 1)` returning `H` (and conversely a `Learns` run gives enough fuel).
2. Reachable-state invariants: every loop-top state reached from
   `initialState Sigma` has `O.Finite`, `[] ∈ O`, and `1 ≤ n`.
3. At each `getaut` return `some A`, `A.nStates = n` and `A` is `O`-correct for
   the *current* `O`; this is not asserted for a stale hypothesis carried across
   a counterexample update.
4. The pass-through lemma: if the final budget exceeds `langDim L`, then some
   `getaut` call at budget `langDim L` returned `none`.

These are deliberately left as proof obligations; none of them is assumed here.
-/

set_option autoImplicit false

namespace Formalization20FerreiraCav26Auto.Program

open Formalization20FerreiraCav26Auto

variable {S : Type} [Semiring S] {Sigma : Type}

/-- One iteration of the paper's main loop, at a loop-top state.

`getaut mem st.O st.n` is the `getaut[mem, O, n]` call.  On `false` (`none`) it
increments the budget by exactly one at the same observation set; on
`some H` it asks `eq H` and either halts (`Sum.inl H`) or adds the
counterexample word to `O` while keeping `n` (`Sum.inr`). -/
def step (mem : List Sigma → S)
    (getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma))
    (eq : WFA S Sigma → Option (List Sigma))
    (st : LearnState S Sigma) : WFA S Sigma ⊕ LearnState S Sigma :=
  match getaut mem st.O st.n with
  | none => Sum.inr { O := st.O, n := st.n + 1, H := none }
  | some A =>
    match eq A with
    | none => Sum.inl A
    | some w => Sum.inr { O := st.O ∪ ({w} : Set (List Sigma)), n := st.n, H := none }

/-- Fuel-indexed iteration of `step` from a loop-top state.

`none` means no halt was reached within the fuel.  `some st'` means the run
halted and `st'` is the final state (its `H` field is the returned automaton,
its `O` and `n` are the final observation set and budget). -/
def runAux (mem : List Sigma → S)
    (getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma))
    (eq : WFA S Sigma → Option (List Sigma)) :
    Nat → LearnState S Sigma → Option (LearnState S Sigma)
  | 0, _ => none
  | fuel + 1, st =>
    match step mem getaut eq st with
    | Sum.inl A => some { st with H := some A }
    | Sum.inr st' => runAux mem getaut eq fuel st'

/-- The paper's algorithm: start at `O = {ε}`, `n = 1`, `H = false`, run for at
most `fuel` iterations, and return the automaton recorded at the halt branch. -/
def learn (mem : List Sigma → S)
    (getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma))
    (eq : WFA S Sigma → Option (List Sigma)) (fuel : Nat) : Option (WFA S Sigma) :=
  Option.bind (runAux mem getaut eq fuel (initialState Sigma)) (fun st => st.H)

end Formalization20FerreiraCav26Auto.Program

#executableModule Formalization20FerreiraCav26Auto.Model.Program

#programSeal Formalization20FerreiraCav26Auto.Program
