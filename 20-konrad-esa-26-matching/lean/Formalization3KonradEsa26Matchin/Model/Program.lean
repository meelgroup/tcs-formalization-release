import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Meta.CostSeal

/-!
# The ALT round loop without freezing (`alg:1-eps`), as an executable program

This module transcribes the loop of Algorithm `alg:1-eps` (main.tex:126-143) at
the level of abstraction the paper uses: the state is a matching `M` together
with counters `c : B → ℕ`; one round is the paper's lines 8-9; the loop is the
paper's line 4 with the round choice supplied by the caller. There is no cost
currency, no machine model and no probability here: `lem:aug-path-length` is a
correctness claim, and the only freedom (the per-round matching `N_r`) is a
universally quantified input.

## Correspondence ledger

Paper line -> Lean declaration

* main.tex:132, line 2 — `M = ∅` and `c(b) = 0` for all `b`
  -> `initialState : Finset (A × B) × (B → ℕ)`, the pair `(∅, fun _ => 0)`.
* main.tex:135, line 5 — `\cmin(a) := min {c(b) : b ∈ Γ(a)}`
  -> `Formalization3KonradEsa26Matchin.cmin` in `Model/Prelude.lean` (a
  specification of the quantity the lemma is about, not recomputed here).
* main.tex:136, line 6 — the demand subgraph `H_r`
  -> `Formalization3KonradEsa26Matchin.Demand` in `Model/Prelude.lean`.
* main.tex:137, line 7 — "compute a maximal matching `N_r` in `H_r`"
  -> an *explicit implementation parameter*: `step` and `run` take `N` as an
  argument, and `run` takes the whole list of per-round `N`s. Maximality is not
  required, so every maximal choice is covered by quantifying over all inputs.
  That each supplied `N` is a matching inside the current `H_r` is the
  caller's validity condition, recorded as a correctness obligation below.
* main.tex:138, line 8 — `M ← {ab ∈ M : b ∉ B(N_r)} ∪ N_r`
  -> `stepM` in `Model/Prelude.lean`, applied inside `step` to the first
  component of the state.
* main.tex:139, line 9 — increment `c(b)` for each `b ∈ B(N_r)`
  -> `stepC` in `Model/Prelude.lean`, applied inside `step` to the second
  component of the state.
* main.tex:134, line 4 — `FOR each round r = 1, …, 49/ε²`
  -> `run`, a fold over a caller-supplied list of per-round matchings. The
  numerical bound `49/ε²` is intentionally omitted: it plays no role in
  `lem:aug-path-length`, and `Reachable` in `Model/Prelude.lean` admits any
  finite number of rounds, including zero. This is a statement decision
  recorded in the handoff, not a missing step.
* main.tex:141, line 11 — `RETURN M`
  -> `runMatching`, the first component of the final state.
* main.tex:201 — the state `(M_r, c_r)` at the beginning of iteration `r`
  -> `states`, the list of pre-round states (`states s Ns` has length
  `|Ns| + 1`: entry `0` is the initial state, entry `r` is the state at the
  beginning of round `r+1`, and the last entry is the final state). The
  theorem itself uses the inductive `Reachable` relation, which records the
  same states.

## Omissions and relaxations

* **Freezing** (`c(b) ≤ 3/ε`, main.tex:148) is omitted: the target is the
  no-freezing variant `alg:1-eps`.
* **`ε` and the `49/ε²` round bound** (main.tex:134) are omitted; no round
  budget appears in the terms or the types of this module.
* **`OPT`** is an analysis parameter, not an input to the algorithm; it does
  not appear in this module.
* **Counter semantics.** `stepC` increments `c(b)` whenever `b ∈ B(N_r)`,
  including the first time `b` receives a mate (main.tex:160), rather than
  counting only partner changes (main.tex:157).

## Subroutine records

1. `initialState` — main.tex:132. Input: the vertex types. Output:
   `(∅, fun _ => 0)`. Validity: none. Implementation: closed definition.
   Correctness obligation: none beyond unfolding (proof-side: it is the
   `Reachable.init` state). Cost obligation: none (no resource claim).
2. `step` — main.tex:138-139. Inputs: a state `(M,c)` and an edge set `N`.
   Output: `(stepM M N, stepC c N)`. Validity condition (caller): `N` is a
   matching inside `Demand E M c`; this is *not* checked by the executable and
   is a proof obligation for later passes (`Reachable.step` carries exactly
   this hypothesis). Implementation: closed composition of `stepM`/`stepC`.
   Correctness obligation: for a legal `N`, `(stepM M N, stepC c N)` is the
   paper's next state of `alg:1-eps`. Cost obligation: none.
3. `run` — main.tex:134, the round loop. Inputs: an initial state and a list of
   per-round edge sets. Output: the final state. Validity condition (caller):
   each list entry is a matching inside the demand subgraph of the state it is
   applied to. Implementation: structural recursion on the list. Correctness
   obligation: if every entry satisfies the caller's validity condition, the
   final state is the state reached after `|Ns|` legal rounds, i.e.
   `Reachable E (run s Ns).1 (run s Ns).2` from `s = initialState`. Cost
   obligation: none.
4. `runMatching` — main.tex:141. Inputs: an initial state and a list of
   per-round edge sets. Output: the final matching. Implementation: first
   projection of `run`. Correctness obligation: it is the paper's returned
   `M`. Cost obligation: none.
5. `states` — main.tex:201. Inputs: an initial state and a list of per-round
   edge sets. Output: the list of states at the beginning of each round
   (pre-step convention, see the ledger above). Implementation: structural
   recursion on the list. Correctness obligation: entry `r` of
   `states initialState Ns` is the state at the beginning of round `r+1`, and
   the last entry is the final state. Cost obligation: none.

An implementation parameter (`N`, and the list of `N`s) is used only for the
paper's unspecified maximal-matching choice; it is not an oracle that returns an
answer to the lemma.
-/

namespace Formalization3KonradEsa26Matchin.Program

set_option autoImplicit false

open Formalization3KonradEsa26Matchin

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The initial state of `alg:1-eps` (main.tex:132, line 2): `M = ∅` and
`c(b) = 0` for every `b ∈ B`. -/
def initialState : Finset (A × B) × (B → ℕ) := (∅, fun _ => 0)

/-- One ALT round (main.tex:138-139, lines 8-9) as a function of the current
state and the round's matching `N` inside the demand subgraph. The validity
condition on `N` (a matching in `Demand E M c`) is the caller's and is recorded
as a correctness obligation, not checked here. -/
def step (s : Finset (A × B) × (B → ℕ)) (N : Finset (A × B)) :
    Finset (A × B) × (B → ℕ) :=
  (stepM s.1 N, stepC s.2 N)

/-- The paper's round loop (main.tex:134, line 4), run for as many rounds as the
caller supplies matchings. The numerical bound `49/ε²` is deliberately absent
(see the module docstring). -/
def run : Finset (A × B) × (B → ℕ) → List (Finset (A × B)) →
    Finset (A × B) × (B → ℕ)
  | s, [] => s
  | s, N :: Ns => run (step s N) Ns

/-- The matching returned by the algorithm (main.tex:141, line 11). -/
def runMatching (s : Finset (A × B) × (B → ℕ)) (Ns : List (Finset (A × B))) :
    Finset (A × B) :=
  (run s Ns).1

/-- The state trace of a run, with the pre-step convention: `states s Ns` is
`[s, step s N_1, step (step s N_1) N_2, …, final]`, so entry `r` is the state
at the beginning of round `r+1` (main.tex:201) and the last entry is the final
state. -/
def states : Finset (A × B) × (B → ℕ) → List (Finset (A × B)) →
    List (Finset (A × B) × (B → ℕ))
  | s, [] => [s]
  | s, N :: Ns => s :: states (step s N) Ns

end Formalization3KonradEsa26Matchin.Program

#executableModule Formalization3KonradEsa26Matchin.Model.Program

#programSeal Formalization3KonradEsa26Matchin.Program
