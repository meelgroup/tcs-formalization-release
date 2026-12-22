import Formalization10LaumenCav26Dfa.Model.Prior
import Formalization10LaumenCav26Dfa.Model.Program
import Formalization10LaumenCav26Dfa.Meta.ModelClosure

/-!
# `correctn`, separation half

When the learner returns `H`, then `H` separates `L₁` and `L₂` (correctness.tex:43-46,
lsharpbox.tex:59). The only `step` branch producing `Outcome.returned` is the validity
branch where the teacher answered `none` to that exact `H`. The validity clause of
`Teacher.Correct` turns that answer into `Separates L₁ L₂ H`. A run is frozen once it has
returned, so induction on the fuel carries this through `run`.
-/

namespace Formalization10LaumenCav26Dfa.Analysis

open Formalization10LaumenCav26Dfa

/-- A single round returns only a hypothesis the teacher accepted, so that hypothesis
separates.
INTERNAL: one-step unfolding of `Program.step` used by `correctn_separates_proof`.
TEXLINE: sections/lsharpbox.tex:57-59 -/
theorem step_returned_separates.{u} {α : Type u} [DecidableEq α] (L₁ L₂ : Language α)
    (tch : Teacher α) (htch : tch.Correct L₁ L₂) (smt : SmtSolver α) (i : ℕ)
    (s : Program.LState α) (r : Program.Rule α) (s' : Program.LState α)
    (H : DFA α (Fin s'.n))
    (h : (Program.step tch smt i s r).1 = .returned s' H) : Separates L₁ L₂ H := by
  cases r with
  | promote q => simp only [Program.step] at h; split at h <;> simp at h
  | extend q v => simp only [Program.step] at h; split at h <;> simp at h
  | identify q p r v => simp only [Program.step] at h; split at h <;> simp at h
  | validity e =>
    simp only [Program.step] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · rename_i hv
          simp only [Program.Outcome.returned.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          cases h2
          exact (htch.2.2.1 _ _ _).1 hv
        · simp at h
    · simp at h

/-- For any fuel, a returned hypothesis separates. This is the generalized form needed
for the induction on the fuel.
INTERNAL: induction over `Program.run` for `correctn_separates_proof`.
TEXLINE: sections/correctness.tex:43-49 -/
theorem run_returned_separates.{u} {α : Type u} [DecidableEq α] (L₁ L₂ : Language α)
    (tch : Teacher α) (htch : tch.Correct L₁ L₂) (smt : SmtSolver α)
    (sched : ℕ → Program.LState α → Program.Rule α) :
    ∀ (k : ℕ) (s : Program.LState α) (H : DFA α (Fin s.n)),
      (Program.run tch smt sched k).outcome = .returned s H → Separates L₁ L₂ H := by
  intro k
  induction k with
  | zero => intro s H h; simp [Program.run] at h
  | succ k ih =>
    intro s H h
    simp only [Program.run] at h
    split at h
    · exact step_returned_separates L₁ L₂ tch htch smt _ _ _ s H h
    · rename_i s₀ H₀ heq
      simp only [Program.Outcome.returned.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases h2
      exact ih _ _ heq

end Formalization10LaumenCav26Dfa.Analysis

/-- Proof-side owner for `Formalization10LaumenCav26Dfa.correctn_separates`; its statement is fixed by the proof charter.
PAPER: sections/correctness.tex:43-46 (the "separating" half of `correctn`; return step at
sections/lsharpbox.tex:59). -/
theorem Formalization10LaumenCav26Dfa.Analysis.correctn_separates_proof.{u} (hprior : Prior) {α : Type u} [Fintype α] [DecidableEq α] (L₁ L₂ : Language α) (hdisj : Disjoint L₁ L₂) (tch : Formalization10LaumenCav26Dfa.Teacher α) (htch : tch.Correct L₁ L₂) (smt : Formalization10LaumenCav26Dfa.SmtSolver α) (hsmt : smt.Correct) (sched : ℕ → Formalization10LaumenCav26Dfa.Program.LState α → Formalization10LaumenCav26Dfa.Program.Rule α) (fuel : ℕ) (s : Formalization10LaumenCav26Dfa.Program.LState α) (H : DFA α (Fin s.n)) (hret : (Formalization10LaumenCav26Dfa.Program.run tch smt sched fuel).outcome = .returned s H) : Formalization10LaumenCav26Dfa.Separates L₁ L₂ H := by
  exact Formalization10LaumenCav26Dfa.Analysis.run_returned_separates L₁ L₂ tch htch smt
    sched fuel s H hret

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · via `step_returned_separates` and `run_returned_separates`; no Prior use
-/
