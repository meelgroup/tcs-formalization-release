import Formalization31DuretlutzCav26Ltl.Analysis.CanonicalTranslation
import Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies
import Formalization31DuretlutzCav26Ltl.Analysis.UnrestrictedCounterexampleProof

/-!
# Exactly when does a representative choice work after MTBDD reduction?

Reduction never changes a run or creates a different label. It could hide
a defect in the ordering of a diagram. For the reverse direction we recover
the grammar from reachable states and prove the original diagram valid
independently, using the order of the construction.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies

open Program
universe u
variable {P : Type u} [Fintype P] [LinearOrder P]
variable {ι : Formula P} {choose : Formula P → Formula P}

/-- Given equivalent, consistent selection, the conjunction in main.tex
658–661 holds on reduced roots exactly for the policies of Model.ProblemSetting.
No assumption about the grammar of the selected representatives is needed. -/
theorem reduced_iff (hi : IsO ι) (h : Faithful ι choose) :
    let D := (translateWith ι choose).reduce
    Policy ι choose ↔ IsMTDWA D ∧ formulaLang ι = autLang D := by
  let D := translateWith ι choose
  constructor
  · intro policy
    obtain ⟨weak, lang⟩ := main P ι hi choose policy
    exact ⟨Automaton.isMTDWA_reduce weak, lang.trans D.autLang_reduce.symm⟩
  · rintro ⟨weak, lang⟩
    have states : ∀ r, RawLeaf ι choose r → IsO (choose r) := by
      intro r hr
      obtain ⟨u, _, hu⟩ := hr.prefix
      rw [← hu]
      apply (weak.1.2.2.2.2.2 _ ?_).1
      rw [Automaton.Q_reduce]
      exact reached D u
    apply (policy_iff hi h).mpr
    refine ⟨⟨h.valid hi states, ?_⟩, lang.trans D.autLang_reduce⟩
    intro q hq r hr same
    exact weak.2 q (by rw [Automaton.Q_reduce]; exact hq)
      r (by rw [Automaton.Q_reduce]; exact hr) ((D.sameSCC_reduce q r).mpr same)

/-- The negative example fails precisely the returning-label condition.
Both failures survive diagram reduction. On this very input the explicit
selector gives a weak automaton and rejects the same spurious word. -/
theorem diagnose_reuse :
    let H : Formula Bool := .eventually (.bin .conj (.atom false) (.next (.atom true)))
    let C : Formula Bool := .bin .imp (.bin .imp (.atom true) H) H
    let ι := Formula.next C
    let choose := prefer ι [C, H, Formula.tt, Formula.ff]
    let D := (translateWith ι choose).reduce
    let w : Word Bool := fun _ p => !p
    IsO ι ∧ Faithful ι choose ∧ (∀ r, RawLeaf ι choose r → IsO (choose r)) ∧
    ¬ LabelTest ι choose ∧ ¬ IsMTDWA D ∧ w ∈ autLang D ∧ w ∉ formulaLang ι ∧
    IsMTDWA (canonicalTranslation ι) ∧ w ∉ autLang (canonicalTranslation ι) := by
  intro H C ι choose D w
  let B := translateWith ι choose
  obtain ⟨hi, valid, leaves, hc, hh, same, different, acc, no, fail, _⟩ :=
    unrestrictedCounterexampleProof ⟨⟩
  have faithful : Faithful ι choose :=
    ⟨fun r hr => (leaves r hr).2.1, fun r hr => (leaves r hr).2.2⟩
  have states : ∀ r, RawLeaf ι choose r → IsO (choose r) := by
    intro r hr
    obtain ⟨u, _, hu⟩ := hr.prefix
    rw [← hu]
    exact (valid.2.2.2.2.2 _ (reached B u)).1
  obtain ⟨weak, lang, _⟩ := formalization31duretlutzcav26ltl_canonical_main Bool ι hi
  refine ⟨hi, faithful, states, ?_, ?_, ?_, no, weak, ?_⟩
  · intro labels
    exact fail (main Bool ι hi choose ⟨faithful, states, labels⟩).1
  · intro weakBad
    exact different (weakBad.2 C (by rw [show D.Q = B.Q from B.Q_reduce]; exact hc)
      H (by rw [show D.Q = B.Q from B.Q_reduce]; exact hh) ((B.sameSCC_reduce C H).mpr same))
  · exact (show autLang B = autLang D from B.autLang_reduce.symm) ▸ acc
  · rw [← lang]
    exact no

#print axioms reduced_iff
#print axioms diagnose_reuse

/-- The canonical construction and the characterization of all faithful choices. -/
theorem fullProof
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
      (Policy ι choose ↔ IsMTDWA B.reduce ∧ formulaLang ι = autLang B.reduce)) := by
  obtain ⟨weak, lang, nodes, _, eval, _⟩ :=
    formalization31duretlutzcav26ltl_canonical_main P ι hι
  have valid := (select_main P ι hι).1.1
  exact ⟨weak, lang, rfl, rfl, eval, nodes,
    fun _ hs _ ht => Automaton.node_ext valid hs ht, select_policy hι,
    fun _ faithful => ⟨policy_iff hι faithful, reduced_iff hι faithful⟩⟩

end Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies
