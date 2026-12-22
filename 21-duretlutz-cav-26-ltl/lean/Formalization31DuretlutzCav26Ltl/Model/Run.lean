import Formalization31DuretlutzCav26Ltl.Model.Program

/-!
# Canonical MTBDD translation for syntactic obligations

In main.tex 401–468 a root denotes a function on all letters. Equal subtrees
already designate one node in `Automaton.nodes`. Removing redundant tests
makes even *extensionally* equal functions designate one node, including
across roots with different acceptance labels.

For the construction at 477–661, the input syntax and final labeling stay
unchanged. The completed leaves of `Program.rawTr` are first mapped through
`Program.select` (609–623, 1128–1148). Its shortest-return and DNF/CNF
policy is one explicit completion of the unspecified choice of syntax.
No attribution of that policy to the authors' implementation is intended.
Reduction comes last, so it also removes tests made redundant by selection.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl

universe u v
variable {P : Type u} {T : Type v}

namespace MTBDD

/-- Every test has two distinct children, recursively. -/
def Reduced : MTBDD P T → Prop
  | .leaf _ => True
  | .test _ l h => l ≠ h ∧ l.Reduced ∧ h.Reduced

/-- Structural comparison, local to the reduction algorithm. -/
@[instance_reducible]
def diagramDecEq [DecidableEq P] [DecidableEq T] : DecidableEq (MTBDD P T)
  | .leaf a, .leaf b =>
    decidable_of_iff (a = b) ⟨congrArg leaf, leaf.inj⟩
  | .leaf _, .test .. => isFalse (by intro e; cases e)
  | .test .., .leaf _ => isFalse (by intro e; cases e)
  | .test p l h, .test q a b =>
    letI := diagramDecEq l a
    letI := diagramDecEq h b
    decidable_of_iff (p = q ∧ l = a ∧ h = b)
      ⟨fun ⟨rfl, rfl, rfl⟩ => rfl, test.inj⟩

attribute [local instance] diagramDecEq

section Reduction

variable [DecidableEq P] [DecidableEq T]

/-- Suppress a test exactly when its already reduced children coincide. -/
def reduce : MTBDD P T → MTBDD P T
  | .leaf t => .leaf t
  | .test p l h =>
    let a := reduce l
    let b := reduce h
    if a = b then a else .test p a b

end Reduction
end MTBDD

namespace Automaton

section Reduction

variable [DecidableEq P] (D : Automaton P)

/-- Reduce just the transition forest. The initial state and labels are retained. -/
def reduce : Automaton P where
  start := D.start
  root q := (D.root q).reduce
  acc := D.acc

end Reduction
end Automaton

variable [Fintype P] [LinearOrder P]

/-- Use the disclosed selector on each completed diagram, then reduce the result. -/
def canonicalTranslation (ι : Formula P) : Automaton P :=
  (Program.translation ι).reduce

end Formalization31DuretlutzCav26Ltl
