import Formalization10LaumenCav26Dfa.Model.Prior
import Formalization10LaumenCav26Dfa.Model.Program
import Formalization10LaumenCav26Dfa.Meta.ModelClosure
import Formalization10LaumenCav26Dfa.Analysis.CorrectnSeparates
import Formalization10LaumenCav26Dfa.Analysis.CorrectnMinimal

/-!
# Correctness of `L#_box` (Proposition `correctn`, sections/correctness.tex:43-49)

> When the `L#_box` algorithm returns a DFA `H`, then `H` is a minimal separating DFA
> for `L₁` and `L₂`. In other words, there does not exist a (complete) DFA `H'` with
> fewer states than `H` that would be accepted by the teacher.

## Reading

* *Hypotheses.* The alphabet `α` is finite (preliminaries.tex:21) and `L₁, L₂` are
  disjoint (correctness.tex:6). The teacher meets its contract `Teacher.Correct`
  (introduction.tex:14-19), with arbitrary and possibly adaptive counterexamples. The
  SMT solver meets the generic contract `SmtSolver.Correct` (sound and complete for
  constraints (1)-(4)). The run is *any* run of the nondeterministic learner: every
  scheduler, every number of rounds. `L₁` need not be regular; that is only needed
  for termination. No learner invariant is assumed, and neither is any same-paper
  lemma (`extensionlemma`, `notsmallers`, `notsmallersmt`, `smtcorrect`,
  `la: apartness refinement`). Those are proof obligations under `Analysis/`.
* *"Returns `H`".* `(Program.run tch smt sched fuel).outcome = .returned s H`. Then
  `H : DFA α (Fin s.n)` has exactly `s.n` states, where `s` is the learner state at
  which the solver produced `H` and the teacher accepted it.
* *Conclusion.* `IsMinimalSeparating L₁ L₂ H` (Prelude): `H` separates `L₁, L₂`, and no
  complete DFA with strictly fewer states separates them. By `Teacher.Correct.valid_none`,
  "separates" is exactly "would be accepted by the teacher". The competitors are Mathlib
  `DFA`s, which are complete, with any finite state type in an arbitrary universe `v`.
* *Claims.* There are two, both "cannot fail": `correctn_separates` and
  `correctn_minimal`. The capstone `correctn` assembles them.

## Paper defects recorded here

* **Partial DFAs.** On the introduction's reading of "minimal separating DFA" over
  possibly partial DFAs (preliminaries.tex:55), the claim is false. Take `Σ = {a}`,
  `L₁ = {ε}`, `L₂ = Σ⁺`. A 1-state partial DFA (accepting start state, no transitions)
  separates them. Every complete separating DFA needs 2 states, and `L#_box` returns a
  2-state `H` after promoting `a`. We therefore state the proposition's own "In other
  words … (complete) DFA" reading.
* **Typo.** preliminaries.tex:64 defines `L(A)` without the acceptance condition
  `F(q) = +`. We use the standard `DFA.accepts`.
* **`notsmallersmt`.** It says "with `n` states". The proof of `correctn`
  (correctness.tex:48) needs "with `n` or fewer states". The latter is the version to
  prove, via padding.
* **`smtcorrect`.** encoding.tex:32-35 states it without proof. Its UNSAT direction is
  false without run invariants. Take `T = {ε, a}` with no outputs, `S = {ε, a}` (not
  apart) and `n = 1`. A 1-state DFA with a morphism from `T` exists, yet constraint (3)
  forces `f(a) = I_a = 2 ∉ [1..1]`. It holds under the reachable invariants
  `[] ∈ S ⊆ Q_T`, `S` pairwise apart and `|S| ≤ n`. Those are proof obligations, not
  hypotheses.

The main result as stated, over complete DFAs, still stands.
-/

set_option autoImplicit false

namespace Formalization10LaumenCav26Dfa

open Program

universe u v

/-- `correctn`, first claim: when `L#_box` returns `H`, then `H` separates `L₁` and
`L₂` (correctness.tex:45, lsharpbox.tex:59). -/
theorem correctn_separates (hprior : Prior) {α : Type u} [Fintype α] [DecidableEq α]
    (L₁ L₂ : Language α) (hdisj : Disjoint L₁ L₂)
    (tch : Teacher α) (htch : tch.Correct L₁ L₂)
    (smt : SmtSolver α) (hsmt : smt.Correct)
    (sched : ℕ → LState α → Rule α) (fuel : ℕ)
    (s : LState α) (H : DFA α (Fin s.n))
    (hret : (run tch smt sched fuel).outcome = .returned s H) :
    Separates L₁ L₂ H := by
    exact Formalization10LaumenCav26Dfa.Analysis.correctn_separates_proof hprior (α := α) L₁ L₂ hdisj tch htch smt hsmt sched fuel s H hret

/-- `correctn`, second claim: when `L#_box` returns `H`, no complete DFA with fewer
states than `H` separates `L₁` and `L₂`, i.e. none would be accepted by the teacher
(correctness.tex:45-49). -/
theorem correctn_minimal (hprior : Prior) {α : Type u} [Fintype α] [DecidableEq α]
    (L₁ L₂ : Language α) (hdisj : Disjoint L₁ L₂)
    (tch : Teacher α) (htch : tch.Correct L₁ L₂)
    (smt : SmtSolver α) (hsmt : smt.Correct)
    (sched : ℕ → LState α → Rule α) (fuel : ℕ)
    (s : LState α) (H : DFA α (Fin s.n))
    (hret : (run tch smt sched fuel).outcome = .returned s H) :
    ∀ (σ' : Type v) [Fintype σ'] (H' : DFA α σ'),
      Fintype.card σ' < Fintype.card (Fin s.n) → ¬ Separates L₁ L₂ H' := by
    exact Formalization10LaumenCav26Dfa.Analysis.correctn_minimal_proof hprior (α := α) L₁ L₂ hdisj tch htch smt hsmt sched fuel s H hret

/-- **Proposition `correctn`** (correctness.tex:43-46). Take any run of `L#_box` against a
correct teacher and a correct SMT solver, for disjoint `L₁, L₂` over a finite alphabet.
If the run returns a DFA `H`, then `H` is a minimal separating DFA: it separates `L₁`
and `L₂`, and no complete DFA with fewer states does. -/
theorem correctn (hprior : Prior) {α : Type u} [Fintype α] [DecidableEq α]
    (L₁ L₂ : Language α) (hdisj : Disjoint L₁ L₂)
    (tch : Teacher α) (htch : tch.Correct L₁ L₂)
    (smt : SmtSolver α) (hsmt : smt.Correct)
    (sched : ℕ → LState α → Rule α) (fuel : ℕ)
    (s : LState α) (H : DFA α (Fin s.n))
    (hret : (run tch smt sched fuel).outcome = .returned s H) :
    IsMinimalSeparating.{u, v} L₁ L₂ H :=
  ⟨correctn_separates hprior L₁ L₂ hdisj tch htch smt hsmt sched fuel s H hret,
    correctn_minimal hprior L₁ L₂ hdisj tch htch smt hsmt sched fuel s H hret⟩

end Formalization10LaumenCav26Dfa

#modelClosureOfType Formalization10LaumenCav26Dfa.correctn
#print axioms Formalization10LaumenCav26Dfa.correctn

#surplusIn Formalization10LaumenCav26Dfa.Model from Formalization10LaumenCav26Dfa.correctn
