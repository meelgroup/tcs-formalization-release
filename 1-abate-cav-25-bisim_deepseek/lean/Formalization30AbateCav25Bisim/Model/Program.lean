import Formalization30AbateCav25Bisim.Model.Prelude
import Formalization30AbateCav25Bisim.Meta.CostSeal

/-!
# Program: CEGIS loop and quotient extraction

This file transcribes, at the paper's semantic abstraction level, the relational
CEGIS learner-verifier loop of `text/ndbl.tex:58-93,178-229` and the
quotient-extraction queries of `text/ndbl.tex:211-229`.  The theorem states no
resource bound, so no cost currency and no machine-level model are introduced;
the procedure is non-deterministic (relational), not probabilistic.

## Correspondence ledger

Paper location -> Lean declaration:

* `text/ndbl.tex:58-93` (finite sample set `D`, templates, CEGIS overview) and
  `text/ndbl.tex:178-199` (learner and verifier) ->
  `CEGISState` (active template and finite sample set `samples : FiniteSampleSet S`),
  `LearnerCandidate`, `VerifierResult`, `CEGISStep`, `CEGISRun`, `RunEndsUnsat`.
  The exact semantic query predicates are `LearnerSampleOK`, `LearnerSat`,
  `VerifierCounterexample`, `VerifierSat`, `VerifierUnsat` and the sample-set
  vocabulary `FiniteSampleSet` in `Model/Prelude.lean`; they are predicates
  over `D` and `S`, not solver booleans, and no decidability or probability is
  assumed.
* `text/ndbl.tex:186-187,262` (template refinement after learner failure) ->
  `CEGISStep.refine`.  It is enabled only by the learner-failure predicate
  `¬ LearnerSat` on `D.carrier`; the replacement template must satisfy
  `TemplateLabelPreserving` and carries its own `Fintype` class field in
  `Template`.  No expressiveness order, termination bound, BDT restriction or
  affine restriction is assumed.
* `text/ndbl.tex:193-199` (verifier SAT counterexample insertion and UNSAT
  termination) -> `CEGISStep.counterexample` adds the returned pair to `D`
  via `Set.insert (s, t) D.carrier` (no `DecidableEq S`), retaining all old
  samples; `RunEndsUnsat` records the exact terminal verifier UNSAT answer for
  the final returned parameters.  It stores no global `Psi` assumption:
  `VerifierUnsat` is the negation of the global verifier SAT predicate.
* `text/ndbl.tex:211-229` (quotient extraction) -> `InterClassWitness`,
  `SelfLoopWitness`, `SelfLoopCounterexample`, `InitialClassWitness`,
  `QuotientExtraction`.  The quotient objects themselves are `QState`,
  `QTransQuery`, `QSelfLoopQuery`, `QInitQuery`, `QTrans`, `QInit` and
  `QObs` in `Model/Prelude.lean`.  Extraction uses only the final classifier
  `f`; ranking parameters `eta_hat`, the sample set `D` and the refinement
  history are not inputs to these declarations.

## Subroutines

All declarations below are definitions in the canonical program namespace; the
file contains no proofs, lemmas, axioms or `sorry`.

* **Learner query** (`text/ndbl.tex:178-188`).
  Inputs: concrete `sigma`, active template `T`, finite sample set `D`.
  Output: `LearnerCandidate` (parameters `theta : T.Theta`, `eta : T.C -> T.H`)
  satisfying `LearnerSampleOK`, or failure `¬ LearnerSat`.
  Validity: no validity condition beyond exact semantic satisfaction; `D` is
  finite by the `FiniteSampleSet` field.  Implementation declaration:
  `LearnerCandidate`, `CEGISStep.counterexample`, `CEGISStep.refine`.
  Correctness obligation for Analysis: `LearnerSat` is exactly the existence
  of a witness and `LearnerCandidate` is exactly a packaged witness; template
  refinement preserves label preservation of the active template.
  Cost obligation: none (correctness-only result).
* **Verifier query** (`text/ndbl.tex:193-199`).
  Inputs: `sigma`, active template `T`, candidate `theta`, `eta`.
  Output: `VerifierResult.sat` with a concrete pair `s, t` satisfying
  `VerifierCounterexample`, or `VerifierResult.unsat` carrying
  `VerifierUnsat` (no counterexample in `S`).
  Implementation declaration: `VerifierResult`; its predicates are exact in
  `Model/Prelude.lean`.
  Correctness obligation for Analysis: `VerifierUnsat` implies the global
  implication `∀ s t, f theta s = f theta t -> Psi ...`; this is derived, not
  assumed by the headline.  Cost obligation: none.
* **Counterexample insertion / sample update** (`text/ndbl.tex:91,193-199`).
  Inputs: state `⟨T, D⟩`, pair `(s,t)`; output state
  `⟨T, ⟨Set.insert (s,t) D.carrier, hD'⟩⟩`.  Validity: `hD'` is the finiteness
  obligation for the enlarged set.  Correctness obligation for Analysis:
  `Set.insert (s,t) D.carrier` is finite and contains all prior samples.  Cost
  obligation: none.
* **Template refinement** (`text/ndbl.tex:186-187,262`).
  Inputs: state `⟨T,D⟩` with `¬ LearnerSat sigma T D.carrier`, a replacement
  template `T'` satisfying `TemplateLabelPreserving obs T'` and carrying
  `Fintype T'.C`; output `⟨T', D⟩`.
  Correctness obligation for Analysis: every state reachable from a
  label-preserving initial template has a label-preserving active template
  (the starting template is a caller guard in `Model/Theorem.lean`).
  Cost obligation: none; no termination or expressiveness is claimed.
* **Loop and successful termination** (`text/ndbl.tex:58-93,193-199`).
  `CEGISRun` is the finite sequence of `CEGISStep` rounds; `RunEndsUnsat` is
  the successful endpoint: the final active template and final parameters
  satisfy the exact `VerifierUnsat` predicate globally.  Index convention:
  `CEGISRun.nil c` is the zero-round run; `CEGISRun.cons` prepends one step.
  No theorem asserts that a run terminates or that any step exists.
* **Quotient extraction queries** (`text/ndbl.tex:211-229`).
  Inputs after success: only the final classifier `f` (plus `sigma`, `I` for
  the quotient).  `InterClassWitness` packages a witness for the
  distinct-class existential query; `SelfLoopCounterexample` packages the
  existential whose absence is the self-loop query; `SelfLoopWitness`
  packages the closedness predicate; `InitialClassWitness` packages a class
  meeting `I`; `QuotientExtraction` records witness-selection outcomes for
  all satisfied queries.  Correctness obligations for Analysis: the witness
  types agree with the corresponding `QTransQuery`, `QSelfLoopQuery` and
  `QInitQuery` predicates, the self-loop condition is universal over every
  member of the class, the quotient is non-blocking, and `QObs` is
  well-defined by label preservation.  Cost obligation: none.
-/

set_option autoImplicit false

namespace Formalization30AbateCav25Bisim.Program

/-- A CEGIS loop state: the active classifier/ranking template and the current
finite sample set `D`. -/
structure CEGISState (S : Type) where
  template : Template S
  samples : FiniteSampleSet S

/-- A learner SAT witness: parameters satisfying the sample implication on `D`. -/
structure LearnerCandidate {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (D : FiniteSampleSet S) : Type where
  theta : T.Theta
  eta : T.C -> T.H
  sampleOK : LearnerSampleOK sigma T D.carrier theta eta

/-- The exact verifier outcome for a candidate: a global equal-class
counterexample pair, or a no-counterexample UNSAT certificate. -/
inductive VerifierResult {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (theta : T.Theta) (eta : T.C -> T.H) : Type
  | sat (s t : S) (h : VerifierCounterexample sigma T theta eta s t) :
      VerifierResult sigma T theta eta
  | unsat (h : VerifierUnsat sigma T theta eta) :
      VerifierResult sigma T theta eta

/-- One round of the learner-verifier loop: either the learner fails and the
active template may be replaced by any label-preserving template, or the
learner returns a candidate and the verifier finds a counterexample pair that
is inserted into the sample set. -/
inductive CEGISStep {S Pi : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (obs : S -> Set Pi) : CEGISState S -> CEGISState S -> Type 1
  | refine (T T' : Template S) (D : FiniteSampleSet S)
      (hFail : ¬ LearnerSat sigma T D.carrier)
      (hLP : TemplateLabelPreserving obs T') :
      CEGISStep sigma obs ⟨T, D⟩ ⟨T', D⟩
  | counterexample (T : Template S) (D : FiniteSampleSet S)
      (theta : T.Theta) (eta : T.C -> T.H)
      (hSample : LearnerSampleOK sigma T D.carrier theta eta)
      (s t : S)
      (hCex : VerifierCounterexample sigma T theta eta s t)
      (hD' : (Set.insert (s, t) D.carrier).Finite) :
      CEGISStep sigma obs ⟨T, D⟩
        ⟨T, { carrier := Set.insert (s, t) D.carrier, finite := hD' }⟩

/-- A finite sequence of CEGIS rounds from an initial state to a final state. -/
inductive CEGISRun {S Pi : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (obs : S -> Set Pi) : CEGISState S -> CEGISState S -> Type 1
  | nil (c : CEGISState S) : CEGISRun sigma obs c c
  | cons {a b c : CEGISState S} :
      CEGISStep sigma obs a b -> CEGISRun sigma obs b c -> CEGISRun sigma obs a c

/-- Successful termination of a CEGIS run: the exact verifier answers UNSAT
for the final returned parameters `theta_hat`, `eta_hat` over all of `S`.
This is a Type-valued proof-carrying wrapper (`PLift`) so that the program
module remains executable; its inhabitedness is exactly `VerifierUnsat`, which
is the negation of the global verifier SAT witness predicate over all of `S`.
It contains no global `Psi` assumption separate from the exact verifier query. -/
def RunEndsUnsat {S Pi : Type} {k : Nat} {sigma : Fin k -> S -> S}
    {obs : S -> Set Pi} {c0 cfin : CEGISState S}
    (_run : CEGISRun sigma obs c0 cfin)
    (theta_hat : cfin.template.Theta)
    (eta_hat : cfin.template.C -> cfin.template.H) : Type :=
  PLift (VerifierUnsat sigma cfin.template theta_hat eta_hat)

/-- A witness for the distinct-class existential successor query. -/
structure InterClassWitness {S C : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (f : S -> C) (c d : QState f) : Type where
  sample : S
  index : Fin k
  inSource : f sample = c.val
  inTarget : f (sigma index sample) = d.val

/-- A witness for the quotient initial-state existence query. -/
structure InitialClassWitness {S C : Type} (I : Set S) (f : S -> C)
    (c : QState f) : Type where
  sample : S
  initial : sample ∈ I
  inClass : f sample = c.val

/-- A witness of an internal successor in the quotient class; this is the
positive certificate for the universal-existential self-loop condition. -/
structure SelfLoopWitness {S C : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (f : S -> C) (c : QState f) : Type where
  closed : QSelfLoopQuery sigma f c

/-- A counterexample to the self-loop condition: a member of the class all of
whose indexed successors leave the class. -/
structure SelfLoopCounterexample {S C : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (f : S -> C) (c : QState f) : Type where
  sample : S
  inClass : f sample = c.val
  leaves : ∀ i : Fin k, f (sigma i sample) ≠ c.val

/-- Witness-selection outcomes of the independent quotient extraction queries.
The final classifier `f` is the only classifier data used; ranking parameters
and the sample set are absent. -/
structure QuotientExtraction (S Pi C : Type) {k : Nat}
    (sigma : Fin k -> S -> S) (I : Set S) (f : S -> C) : Type where
  interClass : ∀ (c d : QState f), c ≠ d -> QTransQuery sigma f c d ->
    InterClassWitness sigma f c d
  selfLoop : ∀ (c : QState f), QSelfLoopQuery sigma f c ->
    SelfLoopWitness sigma f c
  initial : ∀ (c : QState f), QInitQuery I f c ->
    InitialClassWitness I f c

end Formalization30AbateCav25Bisim.Program

#executableModule Formalization30AbateCav25Bisim.Model.Program
#programSeal Formalization30AbateCav25Bisim.Program
