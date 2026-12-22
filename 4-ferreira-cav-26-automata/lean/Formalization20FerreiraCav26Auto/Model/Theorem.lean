import Formalization20FerreiraCav26Auto.Model.Prelude
import Formalization20FerreiraCav26Auto.Model.Program
import Formalization20FerreiraCav26Auto.Model.Prior
import Formalization20FerreiraCav26Auto.Meta.ModelClosure
import Formalization20FerreiraCav26Auto.Analysis.FlearnSemProof
import Formalization20FerreiraCav26Auto.Analysis.FlearnMinimalProof

/-!
# Partial correctness of `alg:learn` (`thm:flearn_correct`)

This is the headline of the paper at `main.tex:351-359`, with the proof at
`main.tex:361-363`:

> Let `getaut` be sound.  If `learn[T]` terminates and returns `H`, then `H` is
> a minimal WFA recognizing `L`.

The statement is conditional partial correctness: it assumes one terminating run
of the loop.  It does not assume that `getaut` is complete, that the loop
terminates in general, or that a minimal WFA is unique.

## Correspondence ledger

| Paper | Lean |
| --- | --- |
| `thm:flearn_correct` (`main.tex:351-359`) | `thm_flearn_correct` (capstone), assembled from the two part theorems below |
| "`H` recognizes `L`" | `thm_flearn_correct_sem : H.sem = L` |
| "`H` is a minimal WFA" | `thm_flearn_correct_minimal : Minimal H` |
| semiring `S` and finite alphabet `Σ` (`main.tex:99-139`) | `{S} [Semiring S]`, `{Sigma} [Fintype Sigma]` (the alphabet is a setting binder; the argument is cardinality-agnostic) |
| target weighted language `L` | implicit `{L : List Sigma → S}` |
| teacher `T = ⟨mem, eq⟩` (`def:teacher`, `main.tex:267-282`) | `(T : Teacher S Sigma L)` |
| `getaut` is sound (`def:getaut`, `main.tex:328-343`) | `(hGetaut : GetautSound (L := L) Getaut T.mem)`, over a relation `Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop` in `[mem, O, n]` order |
| "`learn[T]` terminates and `learn[T] = H`" | `(hrun : Learns T Getaut T.mem ({[]} : Set (List Sigma)) 1 H)` |
| conclusion `H` minimal and `sem(H) = L` | `H.sem = L ∧ Minimal H` |

## Statement decisions

* **`Recognizable L` is not a headline binder.**  The paper fixes `L ∈ S^rat` for
  the section, and `langDim` needs a witnessing WFA, but a terminating run
  already yields recognizability: the halt constructor gives `T.eq H = none`
  and `Teacher.eq_true_iff` gives `H.sem = L`.  The analysis layer derives
  `Recognizable L` from `hrun`, so adding it as a hypothesis would be an
  unnecessary (though faithful) strengthening.  `langDim` is still defined in
  `Model/Prelude.lean` for the equivalent formulation `H.nStates = langDim L`.
* **The equivalence-query true answer is `none`.**  `Teacher.eq` returns
  `Option (List Sigma)`, `none` meaning `true`; the halt branch of `Learns` uses
  `T.eq H = none`.
* **The returned object is the automaton**, not the `Option` wrapper: the
  conclusion names `H : WFA S Sigma` and the `false` sentinel is never a result.
* **The final budget is not a theorem binder.**  It is exposed by the run
  relation (`Learns` starts at `n = 1`) for the analysis pass-through argument;
  it is not returned by the algorithm.

## Paper issues recorded here (not formalized)

* `thm:flearn_terminate` (`main.tex:367`) and the finite-semiring corollary
  (`main.tex:385`) are outside this target.  Their hypothesis is not usable as
  written: for a nonempty alphabet, a fixed minimal WFA is `O`-correct for every
  observation set, so repeating it while `O` grows strictly gives an infinite
  sequence satisfying the stated premise; the corollary's "trivially satisfied"
  step therefore does not go through.  This development neither states nor uses
  those results and does not rely on termination for the partial-correctness
  theorem.
* The paper is inconsistent about `getaut`'s argument order: `def:getaut`
  (`main.tex:328-343`) and `alg:learn` (`main.tex:298-322`) use `[mem, O, n]`,
  while the naive baseline (`main.tex:446`) writes `[mem, n, O]`.  The Lean
  interface and program use `[mem, O, n]`.

## Proof obligations left to the analysis layer

The paper's one-line argument "`H` not minimal ⇒ final `n > |L|` ⇒ some
`getaut[mem, O, |L|]` returned `false`" hides a pass-through induction.  The
analysis must derive: `H.sem = L` from the halt `eq` answer; `H.nStates = final n`
from `GetautSound`'s second direction at the halt call; that a final budget above
`langDim L` forces some `false` step at budget `langDim L`; and the existence of a
`langDim L`-state `O`-correct WFA for the relevant `O`.  None of these is a
hypothesis here.
-/

set_option autoImplicit false

namespace Formalization20FerreiraCav26Auto

variable {S : Type} [Semiring S] {Sigma : Type} [Fintype Sigma]

/-- Part of `thm:flearn_correct`: the returned hypothesis recognizes the target
language.  This follows from the teacher's equivalence-query contract at the halt
branch (`eq H = true` iff `sem(H) = L`). -/
theorem thm_flearn_correct_sem
    (hprior : Prior)
    {L : List Sigma → S} (T : Teacher S Sigma L)
    (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop)
    (hGetaut : GetautSound (L := L) Getaut T.mem)
    {H : WFA S Sigma}
    (hrun : Learns T Getaut T.mem ({[]} : Set (List Sigma)) 1 H) :
    H.sem = L := by
    exact Formalization20FerreiraCav26Auto.Analysis.thm_flearn_correct_sem_proof hprior (L := L) T Getaut hGetaut (H := H) hrun

/-- Part of `thm:flearn_correct`: the returned hypothesis is minimal in the
paper's weak sense (no WFA with strictly fewer states has the same semantics).
The proof is the paper's contradiction argument via the pass-through lemma and
`GetautSound`. -/
theorem thm_flearn_correct_minimal
    (hprior : Prior)
    {L : List Sigma → S} (T : Teacher S Sigma L)
    (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop)
    (hGetaut : GetautSound (L := L) Getaut T.mem)
    {H : WFA S Sigma}
    (hrun : Learns T Getaut T.mem ({[]} : Set (List Sigma)) 1 H) :
    Minimal H := by
    exact Formalization20FerreiraCav26Auto.Analysis.thm_flearn_correct_minimal_proof hprior (L := L) T Getaut hGetaut (H := H) hrun

/-- `thm:flearn_correct` (`main.tex:351-359`): if the learning loop terminates
and returns `H`, then `H` is a minimal WFA recognizing `L`. -/
theorem thm_flearn_correct
    (hprior : Prior)
    {L : List Sigma → S} (T : Teacher S Sigma L)
    (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop)
    (hGetaut : GetautSound (L := L) Getaut T.mem)
    {H : WFA S Sigma}
    (hrun : Learns T Getaut T.mem ({[]} : Set (List Sigma)) 1 H) :
    H.sem = L ∧ Minimal H :=
  ⟨thm_flearn_correct_sem hprior T Getaut hGetaut hrun,
   thm_flearn_correct_minimal hprior T Getaut hGetaut hrun⟩

#modelClosureOfType thm_flearn_correct
#print axioms thm_flearn_correct

#surplusIn Formalization20FerreiraCav26Auto.Model from Formalization20FerreiraCav26Auto.thm_flearn_correct
