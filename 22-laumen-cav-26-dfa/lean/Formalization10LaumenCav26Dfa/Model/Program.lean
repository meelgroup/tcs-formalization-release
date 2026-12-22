import Formalization10LaumenCav26Dfa.Model.Prelude
import Formalization10LaumenCav26Dfa.Meta.CostSeal

/-!
# The `L#_box` learner as an executable program

This file transcribes the nondeterministic learner `L#_box` (sections/lsharpbox.tex:14-61,
with the SMT call of sections/encoding.tex:1-30) as a total, executable Lean program. It
has three kinds of parameters:

* a teacher `tch : Teacher α` (membership and validity oracles),
* an SMT solver `smt : SmtSolver α`,
* a **scheduler** `sched : ℕ → LState α → Rule α`, which in each round picks the rule
  to apply and its arguments.

The paper's algorithm is explicitly nondeterministic (lsharpbox.tex:43,120). The
scheduler is how we capture this: the headline quantifies over **every** scheduler, so
any finite sequence of rule applications with any admissible choices is the run of some
scheduler (take `sched i _ :=` the `i`-th choice). If a scheduler names a rule whose
guard fails, that round does nothing. No priority order is built in. The implementation
heuristic "promotion > extension > identification > validity" (lsharpbox.tex:122) is
*not* part of the algorithm.

The program does not add any cost currency, since the selected claim (correctness.tex:43)
is correctness-only. Each round does, however, return the queries and solver calls it
issued (`Event`). So the later termination and query-bound theorem
(correctness.tex:62-106) can be stated on this same program.

## Correspondence ledger

| Paper | Lean |
|---|---|
| data structures `T`, `Q_□`, `S`, `n` (lsharpbox.tex:15-41) | `LState` (`tree`, `qbox`, `basis`, `n`) |
| "if we have not done so already" | `queried`: `w ∈ dom F_T ∪ Q_□` |
| membership query and its effect on `T`, `Q_□` (lsharpbox.tex:18-32) | `query` |
| initialisation and the query for `ε` (lsharpbox.tex:20,30,34,40,43) | `init` |
| `p # q` (decision procedure for the Prelude's `Apart`) | `apartB`, `witnessB`, `conflict` |
| promotion rule (lsharpbox.tex:45-46) | `Rule.promote`, `promoteOk`, `step` |
| extension rule (lsharpbox.tex:48-49) | `Rule.extend`, `extendOk`, `step` |
| identification rule (lsharpbox.tex:51-53) | `Rule.identify`, `identifyOk`, `step` |
| validity rule, numbering `I` restricted to `S` (encoding.tex:7-8) | `Rule.validity e`, `numberingOk` |
| validity: SMT UNSAT, `n := n+1` (lsharpbox.tex:57) | `step`, `smt.solve … = none` branch |
| validity: SAT, teacher "yes", return `H` (lsharpbox.tex:58-59) | `step`, `Outcome.returned` |
| validity: SAT, counterexample `w`, query `w` and its prefixes (lsharpbox.tex:59-61) | `processCex` |
| "repeatedly and nondeterministically applies the four rules" (lsharpbox.tex:43) | `run` (fuel-indexed, total) |
| hypothesis extracted from the model (encoding.tex:30) | `SmtModel.toDFA` (Prelude) |

### Represented differently (with classification)

* *Nondeterminism* → universally quantified scheduler plus fuel (statement decision).
  A run that reaches the return step within `fuel` rounds is reported as
  `Outcome.returned s H`. From then on the run is frozen.
* *Rule guards* are decided by executable Boolean checks. Apartness uses `apartB`,
  which searches the tree's finitely many words for a witness. `apartB T p q = true`
  implies the Prelude's `Apart T p q` unconditionally, which is what promotion needs.
  The converse uses the invariant that `out` is supported on `tree.states`
  (proof obligation, `Analysis/`).
* *Identification* requires `q ∉ S` (`C(q)` is only defined there) and `q = p₀ ++ [a]`
  with `p₀ ∈ S`. Concretely, `q ≠ []` and `q.dropLast ∈ S`. Its `p, r ∈ C(q)` means
  `p, r ∈ S` with `¬ q # p`, `¬ q # r`. The paper's "then v also becomes a witness" is
  a consequence, not an action (not modelled as an action).
* *Promotion* may fire on any non-basis tree state, not only on frontier states
  (Remark, lsharpbox.tex:116). Its effect is `S := S ∪ {q}`, `n := max n |S|`.
* *Extension* uses the paper's length bound `|v| ≤ n − |S| + 1` with natural
  subtraction. That is harmless, since `|S| ≤ n` is a reachable invariant (proof
  obligation).
* *Validity / basis numbering.* The scheduler supplies the numbering `e` of the basis.
  The step runs only if `e` is injective on `S` with `e p < |S|`, i.e. a bijection
  `S → [0, |S|)`, the 0-based form of `I_q ≤ |S|`. So correctness is claimed for every
  admissible numbering, as the paper leaves it arbitrary. The solver receives exactly
  the current tree, basis, `e` and `n`. `SmtConstraints` (Prelude) computes `C(q)` from
  them.
* *Counterexample processing* is one compound round. It queries every not-yet-queried
  prefix of `w` (including `ε` and `w`) in increasing length (`List.inits` order). The
  paper leaves the order unspecified. There is no pending queue.
* *Footnote shortcut* in the example (not querying `bb`) is omitted. It is an optional
  optimisation, not part of the algorithm.
* *Optimisations* (sections/optimisations.tex) are not part of the target algorithm
  and are omitted.

## Subroutines

* **Teacher** (introduction.tex:14-19). Input: a word, or a round, size and hypothesis.
  Output: `MemAnswer`, or `Option (List α)`. Implementation: the explicit parameter
  `tch`. Correctness contract: `Teacher.Correct L₁ L₂ tch` (Prelude), a hypothesis of
  the headline. There is no cost contract, since none is claimed.
* **SMT solver** (encoding.tex:3,30). Input: round, `T`, `S`, `e`, `n`. Output: a
  model, or UNSAT. Implementation: the explicit parameter `smt`. Correctness contract:
  `SmtSolver.Correct smt` (Prelude), which is generic soundness and completeness for
  constraints (1)-(4) and a hypothesis of the headline. There is no cost contract. The
  paper's `smtcorrect` (encoding.tex:32-35) is **not** a contract. Its UNSAT half is an
  open same-paper proof obligation for `Analysis/`, which also needs the reachable
  invariants (`S` pairwise apart, `[] ∈ S ⊆ Q_T`, `|S| ≤ n`).
* **Membership-query effect** `query`, **apartness check** `apartB`, and
  **counterexample processing** `processCex` are implemented here concretely.
  Same-paper facts about them (`apartB` sound for `Apart`, tree monotonicity,
  consistency of `out` with `L₁`/`L₂`) are proof obligations for `Analysis/`.

### Public entry points

* `run tch smt sched fuel : Execution α`. `outcome` is the state after `fuel` rounds:
  index `0` is the state right after initialisation, including the `ε` query, and
  index `k+1` is the state after round `k`, a post-step state. `log` lists the events
  of the initialisation and of rounds `0 … fuel-1`, in order.
* The returned value is `Outcome.returned s H` with `H : DFA α (Fin s.n)`. So `H` has
  exactly `s.n` states, where `s` is the learner state at which the validity query was
  answered "yes".
-/

set_option autoImplicit false

namespace Formalization10LaumenCav26Dfa.Program

open Formalization10LaumenCav26Dfa

universe u

/-- The learner's state (lsharpbox.tex:15-41): observation tree `T`, the set `Q_□` of
words answered with `□`, the basis `S`, and the hypothesis size bound `n`. Plain data,
with every invariant proved separately. -/
structure LState (α : Type u) where
  /-- The observation tree `T`. -/
  tree : ObsTree α
  /-- `Q_□`: the words whose membership query was answered `□`. -/
  qbox : Finset (List α)
  /-- The basis `S`. -/
  basis : Finset (List α)
  /-- The lower bound `n` on the number of states of the next hypothesis. -/
  n : ℕ

/-- A rule application chosen by the scheduler, with the rule's arguments
(lsharpbox.tex:45-57). -/
inductive Rule (α : Type u)
  /-- Promotion of the tree state `q`. -/
  | promote (q : List α)
  /-- Extension: query `q ++ v` for the basis state `q`. -/
  | extend (q v : List α)
  /-- Identification: query `q ++ v` where `v ⊢ p # r` and `p, r ∈ C(q)`. -/
  | identify (q p r v : List α)
  /-- Validity, with basis numbering `e` (the basis part of encoding.tex's `I`). -/
  | validity (e : List α → ℕ)

/-- What a round did, which is observable for the later query-count theorem. -/
inductive Event (α : Type u)
  /-- A membership query for `w`, and the teacher's answer. -/
  | memQuery (w : List α) (answer : MemAnswer)
  /-- Promotion of `q` to the basis. -/
  | promoted (q : List α)
  /-- An SMT call at size `n`. `sat` is whether a model was returned. -/
  | smtCall (n : ℕ) (sat : Bool)
  /-- A validity query for a hypothesis with `n` states, and the teacher's answer. -/
  | validityQuery (n : ℕ) (answer : Option (List α))
  /-- A round whose chosen rule's guard failed, so nothing happened. -/
  | skipped

/-- The outcome after some rounds: still running in state `s`, or finished in state
`s` returning the hypothesis `H` with exactly `s.n` states. -/
inductive Outcome (α : Type u)
  /-- Still running, in state `s`. -/
  | running (s : LState α)
  /-- Returned `H : DFA α (Fin s.n)`. The validity query for it was answered "yes" in
  state `s`. -/
  | returned (s : LState α) (H : DFA α (Fin s.n))

/-- A run: the outcome reached and the ordered log of events. -/
structure Execution (α : Type u) where
  /-- The outcome after the given number of rounds. -/
  outcome : Outcome α
  /-- Every query and solver call issued, in order. -/
  log : List (Event α)

variable {α : Type u} [DecidableEq α]

/-- "If we have not done so already": `w` has been queried iff `F_T(w)` is defined or
`w ∈ Q_□` (lsharpbox.tex:24-32). -/
def queried (s : LState α) (w : List α) : Bool :=
  (s.tree.out w).isSome || decide (w ∈ s.qbox)

/-- `F_T` updated at `w` to `b`. -/
def setOut (o : List α → Option Bool) (w : List α) (b : Bool) : List α → Option Bool :=
  fun u => if u = w then some b else o u

/-- Membership query for `w` and its effect (lsharpbox.tex:18-32). Add `w` and all its
prefixes to `T`. On `+` set `F_T(w) := +`, on `-` set `F_T(w) := -`, and on `□` add `w`
to `Q_□`. Returns the new state and the event. -/
def query (tch : Teacher α) (s : LState α) (w : List α) : LState α × Event α :=
  let states := s.tree.states ∪ w.inits.toFinset
  let a := tch.mem w
  match a with
  | .pos => ({ s with tree := ⟨states, setOut s.tree.out w true⟩ }, .memQuery w a)
  | .neg => ({ s with tree := ⟨states, setOut s.tree.out w false⟩ }, .memQuery w a)
  | .dontCare => ({ s with tree := ⟨states, s.tree.out⟩, qbox := insert w s.qbox },
      .memQuery w a)

/-- Initialisation (lsharpbox.tex:20,30,34,40,43). `T` has just the root `ε` with
`F(ε)` undefined, `Q_□ = ∅`, `S = {ε}` and `n = 1`. Then the membership query for `ε`
is performed and recorded. -/
def init (tch : Teacher α) : LState α × Event α :=
  query tch ⟨⟨{[]}, fun _ => none⟩, ∅, {[]}, 1⟩ []

/-- Two outputs conflict iff both are defined and differ (preliminaries.tex:51). -/
def conflict : Option Bool → Option Bool → Bool
  | some b, some c => b != c
  | _, _ => false

/-- Decides `v ⊢ p # q` (the Prelude's `Witness`). -/
def witnessB (T : ObsTree α) (v p q : List α) : Bool :=
  conflict (T.out (p ++ v)) (T.out (q ++ v))

/-- Decides `p # q` by searching the tree states that extend `p` for a witness suffix.
Soundness (`= true → Apart T p q`) holds unconditionally. Completeness needs `out`
to be supported on `T.states` (reachable invariant). -/
def apartB (T : ObsTree α) (p q : List α) : Bool :=
  decide (∃ t ∈ T.states, (p.isPrefixOf t && witnessB T (t.drop p.length) p q) = true)

/-- Guard of promotion (lsharpbox.tex:45-46). `q ∈ Q_T ∖ S` and `C(q) = ∅`, i.e. `q` is
apart from every basis state. -/
def promoteOk (s : LState α) (q : List α) : Bool :=
  decide (q ∈ s.tree.states) && decide (q ∉ s.basis) &&
    decide (∀ p ∈ s.basis, apartB s.tree q p = true)

/-- Guard of extension (lsharpbox.tex:48-49). `q ∈ S`, `|v| ≤ n − |S| + 1`, and `q ++ v`
not yet queried. -/
def extendOk (s : LState α) (q v : List α) : Bool :=
  decide (q ∈ s.basis) && decide (v.length ≤ s.n - s.basis.card + 1) &&
    !queried s (q ++ v)

/-- Guard of identification (lsharpbox.tex:51-53). The rule needs all of:
* `q ∈ Q_T ∖ S`;
* `q` is a successor `p₀ a` of a basis state `p₀`;
* `p, r ∈ C(q)`;
* `v ⊢ p # r`;
* `q ++ v` not yet queried. -/
def identifyOk (s : LState α) (q p r v : List α) : Bool :=
  decide (q ∈ s.tree.states) && decide (q ∉ s.basis) &&
    decide (q ≠ []) && decide (q.dropLast ∈ s.basis) &&
    decide (p ∈ s.basis) && !apartB s.tree q p &&
    decide (r ∈ s.basis) && !apartB s.tree q r &&
    witnessB s.tree v p r && !queried s (q ++ v)

/-- Admissibility of the basis numbering (encoding.tex:7-8, 0-based). `e` is injective
on `S` with `e p < |S|` for every `p ∈ S`. -/
def numberingOk (s : LState α) (e : List α → ℕ) : Bool :=
  decide (∀ p ∈ s.basis, e p < s.basis.card) &&
    decide (∀ p ∈ s.basis, ∀ q ∈ s.basis, e p = e q → p = q)

/-- Counterexample processing (lsharpbox.tex:59-61). Pose membership queries for `w` and
all its prefixes, skipping words already queried, in increasing length. -/
def processCex (tch : Teacher α) (s : LState α) (w : List α) : LState α × List (Event α) :=
  w.inits.foldl
    (fun (acc : LState α × List (Event α)) u =>
      if queried acc.1 u then acc
      else
        let r := query tch acc.1 u
        (r.1, acc.2 ++ [r.2]))
    (s, [])

/-- One round `i` of `L#_box`: apply the rule `r` chosen by the scheduler, if its guard
holds (lsharpbox.tex:43-61). -/
def step (tch : Teacher α) (smt : SmtSolver α) (i : ℕ) (s : LState α) (r : Rule α) :
    Outcome α × List (Event α) :=
  match r with
  | .promote q =>
      if promoteOk s q then
        let S' := insert q s.basis
        (.running { s with basis := S', n := max s.n S'.card }, [.promoted q])
      else (.running s, [.skipped])
  | .extend q v =>
      if extendOk s q v then
        let r := query tch s (q ++ v)
        (.running r.1, [r.2])
      else (.running s, [.skipped])
  | .identify q p r' v =>
      if identifyOk s q p r' v then
        let r := query tch s (q ++ v)
        (.running r.1, [r.2])
      else (.running s, [.skipped])
  | .validity e =>
      if numberingOk s e then
        match smt.solve i s.tree s.basis e s.n with
        | none =>
            -- UNSAT: increment `n` (lsharpbox.tex:57)
            (.running { s with n := s.n + 1 }, [.smtCall s.n false])
        | some M =>
            let H := M.toDFA
            match tch.valid i s.n H with
            | none =>
                -- the teacher accepts `H`: the algorithm returns it (lsharpbox.tex:59)
                (.returned s H, [.smtCall s.n true, .validityQuery s.n none])
            | some w =>
                -- counterexample `w`: query `w` and its prefixes (lsharpbox.tex:59-61)
                let c := processCex tch s w
                (.running c.1, [.smtCall s.n true, .validityQuery s.n (some w)] ++ c.2)
      else (.running s, [.skipped])

/-- The run of `L#_box` for `fuel` rounds under scheduler `sched`. It starts with the
initialisation. Round `k` applies `sched k s` to the current state `s`. Once the
algorithm has returned, later rounds change nothing. -/
def run (tch : Teacher α) (smt : SmtSolver α) (sched : ℕ → LState α → Rule α) :
    ℕ → Execution α
  | 0 =>
      let s := init tch
      ⟨.running s.1, [s.2]⟩
  | k + 1 =>
      let x := run tch smt sched k
      match x.outcome with
      | .running s =>
          let r := step tch smt k s (sched k s)
          ⟨r.1, x.log ++ r.2⟩
      | .returned s H => ⟨.returned s H, x.log⟩

end Formalization10LaumenCav26Dfa.Program

#executableModule Formalization10LaumenCav26Dfa.Model.Program

#programSeal Formalization10LaumenCav26Dfa.Program
