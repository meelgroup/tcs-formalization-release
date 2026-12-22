import Formalization20FerreiraCav26Auto.Model.Prelude
import Formalization20FerreiraCav26Auto.Model.Program
import Formalization20FerreiraCav26Auto.Model.Prior
import Formalization20FerreiraCav26Auto.Meta.ModelClosure

-- The hypotheses `hprior` and `hGetaut` are part of the charter-fixed statement but
-- are not needed for the recognition half of the theorem, so silence the linter.
set_option linter.unusedVariables false

/-- Proof-side owner for `Formalization20FerreiraCav26Auto.thm_flearn_correct_sem`: the
`H recognizes L` half of `thm:flearn_correct`.

PAPER: main.tex:362 — "If `learn[T] = H`, then `alg:learn` terminates in
`learning_term`. Hence `H` recognizes `L` by `def:teacher`(2)." The `halt`
constructor of `Learns` carries the final `eq H = true` answer (`T.eq H = none`),
and `Teacher.eq_true_iff` turns it into `H.sem = L`; the two recursive
constructors only pass the result through. -/
theorem Formalization20FerreiraCav26Auto.Analysis.thm_flearn_correct_sem_proof {S : Type} [Semiring S] {Sigma : Type} [Fintype Sigma] (hprior : Prior) {L : List Sigma → S} (T : Teacher S Sigma L) (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop) (hGetaut : GetautSound (L := L) Getaut T.mem) {H : WFA S Sigma} (hrun : Learns T Getaut T.mem ({[]} : Set (List Sigma)) 1 H) : H.sem = L := by
  have key : ∀ (mu : List Sigma → S) (O : Set (List Sigma)) (n : Nat) (H : WFA S Sigma),
      Learns T Getaut mu O n H → H.sem = L := by
    intro mu O n H h
    induction h with
    | halt _ heq => exact (T.eq_true_iff _).mp heq
    | falseStep _ _ => assumption
    | cexStep _ _ _ => assumption
  exact key T.mem {[]} 1 H hrun

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · closed · `thm_flearn_correct_sem_proof` proved by induction on `Learns`;
  `halt` via `T.eq_true_iff`, both recursive cases by assumption.
-/

namespace Formalization20FerreiraCav26Auto.Analysis

/-- The original computability assumptions define a special case. Project
to the semantic teacher with toTeacher to instantiate thm_flearn_correct. -/
structure EncodedTeacher (S : Type) [Semiring S] (Sigma : Type) (L : List Sigma → S)
    extends Teacher S Sigma L where
  /-- `mem` is computable under some Gödel numbering. -/
  mem_computable : ∃ (σS : Primcodable S) (σL : Primcodable (List Sigma)),
      @Computable (List Sigma) S σL σS mem
  /-- `eq` is computable under some Gödel numbering. -/
  eq_computable :
      ∃ (σW : Primcodable (WFA S Sigma)) (σO : Primcodable (Option (List Sigma))),
        @Computable (WFA S Sigma) (Option (List Sigma)) σW σO eq

end Formalization20FerreiraCav26Auto.Analysis
