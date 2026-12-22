import Formalization31DuretlutzCav26Ltl.Analysis.ReducedCriterion
import Formalization31DuretlutzCav26Ltl.Model.Prior
import Formalization31DuretlutzCav26Ltl.Model.Program
import Formalization31DuretlutzCav26Ltl.Meta.ModelClosure
import Formalization31DuretlutzCav26Ltl.Analysis.RepresentativesProof
import Formalization31DuretlutzCav26Ltl.Analysis.UnrestrictedCounterexampleProof
import Formalization31DuretlutzCav26Ltl.Analysis.WeakProof
import Formalization31DuretlutzCav26Ltl.Analysis.LanguageProof

/-!
# Correctness of the MTDWA translation

* main.tex 401–468, 477–526. The binders P and ι range over every finite
  ordered proposition type and every syntactic obligation, including raw inputs.
* Lines 609–623 and 1128–1144. The representative obligation compares the
  finite computation against **all** valuations of the delayed symbols.
  The choice by a shortest return and full DNF or CNF is supplied here.
* Lines 646–665. The two parts assert validity and SCC weakness, and equality
  on all infinite words. The main result uses the same `Program.translation`
  for both. The paper's local truth argument still needs an infinite-run proof.
* Separate counterexample to unrestricted reuse at 551–623 and 1137–1144.
  With a = false and p = true as proposition names, retain C for its class.
  From H the destinations in letter order 00,01,10,11 are H,H,C,C. From C
  they are H,tt,C,tt. Thus the component has both labels and the constant 10
  word is accepted despite never satisfying X C. Starting directly at C
  also obstructs permanent registration of that input. These observations
  concern the permissive reading only. They identify no implementation policy.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl

universe u

/-- The representative pass must preserve the full Boolean function and select
one syntax per encountered class, even for the class of the supplied start. -/
theorem formalization31duretlutzcav26ltl_representatives (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    let D := Program.translation ι
    let leaf := fun r => ∃ q ∈ D.Q, MTBDD.leaf r ∈ (Program.rawTr q).subtrees
    let choose := Program.select ι
    ∀ r, leaf r → IsO r ∧ IsO (choose r) ∧
      Program.propValue (choose r) 0 = Program.propValue r 0 ∧
      ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r := by
    exact Formalization31DuretlutzCav26Ltl.Analysis.representativesProof hprior P ι hι

/-- Finiteness, ordered closed roots, determinism and uniform labels on every SCC. -/
theorem formalization31duretlutzcav26ltl_weak (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    IsMTDWA (Program.translation ι) := by
    exact Formalization31DuretlutzCav26Ltl.Analysis.weakProof hprior P ι hι

/-- Exact language equality from position zero, with state-based Büchi acceptance. -/
theorem formalization31duretlutzcav26ltl_language (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    formulaLang ι = autLang (Program.translation ι) := by
    exact Formalization31DuretlutzCav26Ltl.Analysis.languageProof hprior P ι hι

/-- main.tex 658–661, with the explicit deterministic completion of leaf selection. -/
theorem formalization31duretlutzcav26ltl_main (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    let D := Program.translation ι
    IsMTDWA D ∧ formulaLang ι = autLang D :=
  ⟨formalization31duretlutzcav26ltl_weak hprior P ι hι,
   formalization31duretlutzcav26ltl_language hprior P ι hι⟩

/-- A witness against correctness for arbitrary consistent, key-preserving reuse.
The table must cover every reachable raw terminal. Both conclusions fail. -/
theorem formalization31duretlutzcav26ltl_unrestricted_counterexample (hprior : Prior) :
    let H : Formula Bool := .eventually (.bin .conj (.atom false) (.next (.atom true)))
    let C : Formula Bool := .bin .imp (.bin .imp (.atom true) H) H
    let ι := Formula.next C
    let table := [C, H, Formula.tt, Formula.ff]
    let choose := Program.prefer ι table
    let D := Program.translateWith ι choose
    let leaf := fun r => ∃ q ∈ D.Q, MTBDD.leaf r ∈ (Program.rawTr q).subtrees
    let w : Word Bool := fun _ p => !p
    IsO ι ∧ IsMTDBA D ∧
    (∀ r, leaf r → choose r ∈ table ∧ Program.propValue (choose r) 0 = Program.propValue r 0 ∧
      ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r) ∧
    C ∈ D.Q ∧ H ∈ D.Q ∧ SameSCC D C H ∧ D.acc C ≠ D.acc H ∧
    w ∈ autLang D ∧ w ∉ formulaLang ι ∧
    ¬ IsMTDWA D ∧ formulaLang ι ≠ autLang D := by
    exact Formalization31DuretlutzCav26Ltl.Analysis.unrestrictedCounterexampleProof hprior

open Analysis.RepresentativePolicies in
/-- main.tex 658–661, with the sharing property of 401–468. The first
two conclusions use the same automaton. Neither the input nor the initial
syntax is normalized. The first letter, like all subsequent letters,
uses the representative of the completed raw leaf.

The explicit selector satisfies the local tests on every input. The last
conclusion quantifies over all consistent, equivalent choices and identifies
exactly which ones give both conclusions. The extra test is derived here.
The text at 609–623 and 1128–1144 does not prescribe it. See
`Analysis.RepresentativePolicies.diagnose_reuse` for the failure of
unrestricted reuse even with reduced diagrams. -/
theorem formalization31duretlutzcav26ltl_full
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    let D := canonicalTranslation ι
    IsMTDWA D ∧ formulaLang ι = autLang D ∧
    D.start = ι ∧ D.acc = Program.finalLabel ∧
    (∀ q v, (D.root q).eval v = Program.select ι ((Program.rawTr q).eval v)) ∧
    (∀ t ∈ D.nodes, t.ordered (fun _ => True) ∧ t.Reduced) ∧
    (∀ s ∈ D.nodes, ∀ t ∈ D.nodes, (∀ v, s.eval v = t.eval v) → s = t) ∧
    Policy ι (Program.select ι) ∧
    (∀ choose : Formula P → Formula P, Faithful ι choose →
      let B := Program.translateWith ι choose
      (Policy ι choose ↔ IsMTDWA B ∧ formulaLang ι = autLang B) ∧
      (Policy ι choose ↔ IsMTDWA B.reduce ∧ formulaLang ι = autLang B.reduce)) :=
  fullProof P ι hι

#modelClosureOfType formalization31duretlutzcav26ltl_full
#print axioms formalization31duretlutzcav26ltl_full
#modelClosureOfType Analysis.RepresentativePolicies.diagnose_reuse
#modelClosureOfType formalization31duretlutzcav26ltl_main
#print axioms formalization31duretlutzcav26ltl_main
#modelClosureOfType formalization31duretlutzcav26ltl_unrestricted_counterexample
#print axioms formalization31duretlutzcav26ltl_unrestricted_counterexample

end Formalization31DuretlutzCav26Ltl

#surplusIn Formalization31DuretlutzCav26Ltl.Model from Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_full Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_main Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_unrestricted_counterexample

/- Historical review of the earlier _main declaration only. -/
/-!
HANDOFF NOTES
Review observations only; these notes do not change theorem status.
Statement match: paper — Main.tex:609–620 specifies replacement by “a
representative of their propositional-equivalence class.” The available text
does not establish the full selection policy.; Lean — Program.translation fixes
Program.select ι. Program.represent chooses DNF or CNF using Program.readOff and
a bounded search for a nonempty return word. The theorem does not quantify over
other consistent equivalent selectors. The proven unrestricted counterexample
shows this distinction has mathematical consequences. Correspondence remains
provisional pending the omitted paper passages.
Audit surface
(Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_main): Both
conjuncts and the universal input binders are present. The provisional scope
difference is the deterministic representative completion. The initial endpoint
is ι because the empty prefix evaluates to start. The first letter evaluates its
root and then the selected terminal. There is no terminal finite observation on
an infinite word. Program.finalLabel accepts exactly some true, as required at
main.tex:646–657. The host supplied a clean exact axiom answer and successful
statement closure. Reproduce the printed axiom profile from the project root
with `cd lean && lake env lean
Formalization31DuretlutzCav26Ltl/Model/Theorem.lean`.. Lean claims: For every P
with Fintype and LinearOrder and every ι satisfying IsO, the same D :=
Program.translation ι is an MTDWA and satisfies formulaLang ι = autLang D. Prior
has no fields.. Paper: Main.tex:658–661 says “For every $\iota\in\LTL_O(\CP)$
the automaton $D_\iota=\langle \CQ, \CP, \iota, \tr, \lambda' \rangle$
constructed above is an MTDWA, and it satisfies $L(\iota)=L(D_\iota)$.”
Audit surface
(Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_weak): The
SCC property matches the quoted criterion. Its scope is the particular selector
in Program.translation. The missing construction and diagram definitions are
needed to settle exact correspondence. This theorem is a direct proof dependency
of the selected declaration.. Lean claims: For every finite ordered proposition
type and obligation, Program.translation yields an IsMTDWA automaton, including
finite reachable states and diagram nodes, closed ordered roots, deterministic
successors and SCC-uniform acceptance.. Paper: Main.tex:658–661 says the
constructed automaton “is an MTDWA.” Main.tex:413–418 describes weakness as each
SCC containing “only accepting states, or only rejecting states.”
Audit surface
(Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_language):
The equality is exact for the selected construction.
Analysis.LanguageRun.settlesL proves eventual agreement of the observed Boolean
label with formula satisfaction on every word. The restriction to a particular
selector matters because another consistent equivalent selector can change the
language. The precise paper acceptance convention remains to be checked. This is
a direct proof dependency.. Lean claims: For every finite ordered proposition
type and obligation, the words satisfying the formula at position zero are
exactly those whose run in Program.translation has accepting prefix endpoints
arbitrarily late.. Paper: Main.tex:658–661 asserts “$L(\iota)=L(D_\iota)$.”
Main.tex:663 appeals to local truth and structural induction.
-/
