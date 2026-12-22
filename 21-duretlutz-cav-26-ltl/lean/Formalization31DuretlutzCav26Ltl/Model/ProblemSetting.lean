import Formalization31DuretlutzCav26Ltl.Model.Program

/-!
# Representative policies for the translation of syntactic obligations

The construction in main.tex 519–549 and 609–623 applies a representative
pass to the completed leaves. Propositional equivalence (1128–1148), with X
distributed through Boolean connectives, does not determine the syntactic
label (551–585). The unrestricted counterexample in Model.Theorem shows why
a further condition matters for both conclusions at 658–661.

The return search and label test below are additional sufficient conditions
for this formalization. The deterministic completion in Program is a reference
choice. Neither that choice nor the conditions are attributed to the authors'
implementation. We use the Boolean label of 646–657 and keep the original
syntax at the empty prefix.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies

open Program
universe u
variable {P : Type u} [Fintype P] [LinearOrder P]

/-- Only the terminals of completed raw roots at reachable states are tested.
This includes the root of the unmodified input. -/
def RawLeaf (ι : Formula P) (choose : Formula P → Formula P) (r : Formula P) : Prop :=
  ∃ q ∈ (translateWith ι choose).Q, MTBDD.leaf r ∈ (rawTr q).subtrees

/-- Equality on *all* delayed valuations, including coordinates outside the
input support. The consistency requirement is confined to encountered leaves. -/
structure Faithful (ι : Formula P) (choose : Formula P → Formula P) : Prop where
  preserves : ∀ r, RawLeaf ι choose r → propValue (choose r) 0 = propValue r 0
  consistent : ∀ r, RawLeaf ι choose r → ∀ t, RawLeaf ι choose t →
    propValue t 0 = propValue r 0 → choose t = choose r

/-- A bounded test on a single truth table. Check the search result by
replaying it on the table. The search is complete by LanguageRun.returnL. -/
def Returns {s : List (Coordinate P)} (k : Key s) : Prop :=
  returnWord k ≠ [] ∧ (returnWord k).foldl progress k = k

/-- The extra label condition uses only the input support and the current
leaf. No constraint on the label is imposed when the key cannot return. -/
def LabelTest (ι : Formula P) (choose : Formula P → Formula P) : Prop :=
  ∀ r, RawLeaf ι choose r → Returns (key (support ι) r) →
    finalLabel (choose r) = readOff (key (support ι) r)

/-- Sufficient local conditions for the translation. -/
structure Policy (ι : Formula P) (choose : Formula P → Formula P) : Prop
    extends Faithful ι choose where
  obligation : ∀ r, RawLeaf ι choose r → IsO (choose r)
  labels : LabelTest ι choose

end Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies
