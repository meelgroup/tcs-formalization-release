import Mathlib.Data.Set.Defs
import Mathlib.Data.Fintype.Defs

/-!
# Prelude: vocabulary and the quantity

This file fixes the vocabulary of the Abate–Cav25 bounded-branching
bisimulation synthesis result and then states the property the headline theorem
is about.  It contains definitions only.

## Correspondence ledger

Paper location -> Lean declaration:

* `text/prelims.tex:8-25` and `text/ndbl.tex:26-30` (bounded-branching
  non-blocking transition system, indexed successor presentation) ->
  `LabelledTS`, `Trans`.  `LabelledTS.hk : Nonempty S -> 0 < k` carries the
  non-blocking positive branching guard; repetitions among `sigma i s` are
  allowed because `Trans` is the indexed image, not a cardinality condition.
* `text/prelims.tex:34-63` (CTL* without next operator and its satisfaction) ->
  `SForm`, `PForm`, `SatState`, `SatPath`, `SatSystem`.  State formulas have
  `top`, `atom`, `conj`, `neg`, `exPath`; path formulas have `ofState`,
  `conj`, `neg`, `until`; there is no next-time constructor.  Paths are
  infinite (`InfinitePath`).
* `text/prelims.tex:69-100` (partitions, label preservation, quotient,
  stutter-insensitive bisimulation) -> `LabelPreserving`, `Kernel`,
  `InfinitePath`, `BlockCuts`, `BlocksRelated`, `StutterBisim`,
  `StutterInsensitiveBisimulation`, `QState`, `QTrans`, `QInit`, `QObs`.
* `text/ndbl.tex:43-54` and `text/ndbl.tex:69-84` (`Psi` and the local
  bounded-branching condition) -> `Psi`.  The ranking parameter is the
  class-indexed family `eta : C -> H`; on a related pair with common class
  `f s = f t`, every rank term of `Psi` uses the single parameter `eta (f s)`.
  A global ranking parameter is the constant family.
* `text/ndbl.tex:58-65`, `text/ndbl.tex:72-93` (classifier and ranking
  templates, finite class set, finite sample set `D`) -> `Template`,
  `TemplateLabelPreserving`, `LearnerSampleOK`, `LearnerSat`.
  `Template` bundles the finite class type `C` (`instC : Fintype C`), the
  parameter spaces `Theta` and `H`, the classifier template `f` and the
  Nat-valued ranking template `r`.  `Template` does not assume surjectivity
  onto `C`.
* `text/ndbl.tex:178-199` (learner and verifier queries) ->
  `LearnerSampleOK`, `LearnerSat`, `VerifierCounterexample`, `VerifierSat`,
  `VerifierUnsat`.  These are their exact semantic predicates over finite `D`
  and all of `S`; they are not solver booleans.
* `text/ndbl.tex:211-229` and `text/prelims.tex:77-89` (quotient-extraction
  queries) -> `QTransQuery`, `QSelfLoopQuery`, `QInitQuery`, `QTrans`,
  `QInit`, `QObs`.  `QState f` is the subtype of represented classes
  `{c : C // ∃ s, f s = c}`, so unused classes of `C` do not become quotient
  states.  For distinct classes `QTrans` is the existential successor query;
  for a self-loop it is the universal-existential seriality query.

Paper quantities/parameters -> Lean binder:

* state space `S` and propositions `Pi` -> `{S Pi : Type}` with no
  countability assumption;
* initial region `I`, observation map `obs`, branching bound `k` and successor
  maps `sigma` -> fields of `LabelledTS S Pi`;
* finite class type `C`, parameter spaces `Theta`, `H`, templates `f`, `r` ->
  fields of `Template S`;
* ranking family `eta` -> binder `eta : T.C -> T.H` in `Psi`, `LearnerSampleOK`
  and `VerifierUnsat`.

Intentional idealizations / decisions:

* Countability of `S` (paper ambient prose at `text/prelims.tex:1-2`) is
  omitted: all definitions and proofs work for an arbitrary type `S`.
* The initial sample set `D` and sampling procedure are not specified in the
  paper; `D` is modeled as an arbitrary finite `Set (S × S)` in the program
  layer, with no distribution and no coverage assumption.  No decidable
  equality on `S` is required.
* The quotient state space uses represented classes (the image of `f`) rather
  than all of `C`: the extraction prose calls it `C`, while Definition
  `def:quotient` uses equivalence classes; an unused class would create a
  spurious quotient state from the vacuous self-loop query.  This is a
  modeling convention, recorded for review.
* Rank terms in `Psi` use the class-indexed parameter `eta (f s)` on a related
  pair; no converse converting every class-indexed family to one global
  `S × S` rank is claimed.  This follows the paper's own class-indexed
  formulation (`text/ndbl.tex:189-192`).
-/

set_option autoImplicit false

namespace Formalization30AbateCav25Bisim

/-! ## Vocabulary -/

/-- A non-blocking `k`-bounded-branching labelled transition system in the
indexed successor presentation.  `hk : Nonempty S -> 0 < k` enforces
non-blockingness on inhabited state spaces while allowing the empty state space
with `k = 0`.  Duplicated values among `sigma i s` are permitted. -/
structure LabelledTS (S Pi : Type) where
  I : Set S
  obs : S -> Set Pi
  k : Nat
  hk : Nonempty S -> 0 < k
  sigma : Fin k -> S -> S

/-- The indexed transition relation: `s -> t` iff `sigma i s = t` for some
`i : Fin k`. -/
def Trans {S : Type} {k : Nat} (sigma : Fin k -> S -> S) (s t : S) : Prop :=
  ∃ i : Fin k, sigma i s = t

/-- A classifier/ranking template package.  `C` is the finite class type,
`Theta` and `H` are the classifier and ranking parameter spaces, `f` is the
classifier template and `r` is the Nat-valued ranking template. -/
structure Template (S : Type) where
  C : Type
  instC : Fintype C
  Theta : Type
  H : Type
  f : Theta -> S -> C
  r : H -> S -> S -> Nat

/-- A relation is label-preserving when related states have equal observations. -/
def LabelPreserving {S Pi : Type} (obs : S -> Set Pi) (R : S -> S -> Prop) : Prop :=
  ∀ s t : S, R s t -> obs s = obs t

/-- A finite set of state pairs used as the learner's sample set `D`. -/
structure FiniteSampleSet (S : Type) where
  carrier : Set (S × S)
  finite : carrier.Finite

/-- The kernel relation of a classifier. -/
def Kernel {S C : Type} (f : S -> C) (s t : S) : Prop :=
  f s = f t

/-- A classifier template is label-preserving for every admitted parameter. -/
def TemplateLabelPreserving {S Pi : Type} (obs : S -> Set Pi) (T : Template S) : Prop :=
  ∀ (theta : T.Theta) (s t : S), T.f theta s = T.f theta t -> obs s = obs t

/-- The local bounded-branching condition `Psi` of `text/ndbl.tex:43-54`.
On a pair `s, t` the class-indexed ranking parameter `eta (f s)` is used in
every rank comparison; when `f s = f t = c` this is `eta c`. -/
def Psi {S : Type} {k : Nat} {C H : Type}
    (sigma : Fin k -> S -> S) (f : S -> C) (r : H -> S -> S -> Nat)
    (eta : C -> H) (s t : S) : Prop :=
  ∀ i : Fin k,
    (∃ j : Fin k, f (sigma i s) = f (sigma j t)) ∨
    (f s = f (sigma i s) ∧
      r (eta (f s)) (sigma i s) (sigma i s) < r (eta (f s)) s s) ∨
    (∃ j : Fin k, f t = f (sigma j t) ∧
      r (eta (f s)) (sigma i s) (sigma j t) < r (eta (f s)) (sigma i s) t)

/-- An infinite path from `s` in the transition relation `R`. -/
def InfinitePath {S : Type} (R : S -> S -> Prop) (s : S) (pi : Nat -> S) : Prop :=
  pi 0 = s ∧ ∀ n : Nat, R (pi n) (pi (n + 1))

/-- A strictly increasing sequence of block cut points starting at `0`. -/
def BlockCuts (cut : Nat -> Nat) : Prop :=
  cut 0 = 0 ∧ ∀ n : Nat, cut n < cut (n + 1)

/-- Two infinite paths have pointwise related corresponding nonempty blocks. -/
def BlocksRelated {S : Type} (eqv : S -> S -> Prop) (pi pi' : Nat -> S)
    (cut cut' : Nat -> Nat) : Prop :=
  ∀ n a b : Nat, cut n ≤ a -> a < cut (n + 1) ->
    cut' n ≤ b -> b < cut' (n + 1) -> eqv (pi a) (pi' b)

/-- The path-stuttering bisimulation matching property of `def:stuttBisim`. -/
def StutterBisim {S : Type} (R : S -> S -> Prop) (eqv : S -> S -> Prop) : Prop :=
  ∀ s s' : S, eqv s s' -> ∀ pi : Nat -> S, InfinitePath R s pi ->
    ∃ pi' : Nat -> S, InfinitePath R s' pi' ∧
      ∃ cut cut' : Nat -> Nat, BlockCuts cut ∧ BlockCuts cut' ∧
        BlocksRelated eqv pi pi' cut cut'

/-- A label-preserving stutter-insensitive bisimulation. -/
def StutterInsensitiveBisimulation {S Pi : Type} (R : S -> S -> Prop)
    (obs : S -> Set Pi) (eqv : S -> S -> Prop) : Prop :=
  Equivalence eqv ∧ LabelPreserving obs eqv ∧ StutterBisim R eqv

/-- The represented classes of a classifier, used as quotient states. -/
def QState {S C : Type} (f : S -> C) : Type :=
  {c : C // ∃ s : S, f s = c}

/-- The existential quotient transition query for a pair of classes. -/
def QTransQuery {S C : Type} {k : Nat} (sigma : Fin k -> S -> S) (f : S -> C)
    (c d : QState f) : Prop :=
  ∃ s : S, ∃ i : Fin k, f s = c.val ∧ f (sigma i s) = d.val

/-- The self-loop quotient query: every state of the class has an indexed
successor in the same class. -/
def QSelfLoopQuery {S C : Type} {k : Nat} (sigma : Fin k -> S -> S) (f : S -> C)
    (c : QState f) : Prop :=
  ∀ s : S, f s = c.val -> ∃ i : Fin k, f (sigma i s) = c.val

/-- The quotient initial-state query: the class meets the concrete initial
region. -/
def QInitQuery {S C : Type} (I : Set S) (f : S -> C) (c : QState f) : Prop :=
  ∃ s : S, s ∈ I ∧ f s = c.val

/-- The extracted quotient transition relation: distinct classes use the
existential successor query; a self-loop uses the universal-existential
seriality query. -/
def QTrans {S C : Type} {k : Nat} (sigma : Fin k -> S -> S) (f : S -> C)
    (c d : QState f) : Prop :=
  (c ≠ d ∧ QTransQuery sigma f c d) ∨
  (c = d ∧ QSelfLoopQuery sigma f c)

/-- The extracted quotient initial region. -/
def QInit {S C : Type} (I : Set S) (f : S -> C) (c : QState f) : Prop :=
  QInitQuery I f c

/-- The observation inherited by a quotient class from any representative. -/
def QObs {S Pi C : Type} (obs : S -> Set Pi) (f : S -> C)
    (c : QState f) : Set Pi :=
  obs (Classical.choose c.property)

/-
CTL* state and path formulas without a next-time operator: `SForm` has
`top`, `atom`, `conj`, `neg` and `exPath`; `PForm` has `ofState`, `conj`,
`neg` and `until`.
-/
mutual
inductive SForm (Pi : Type) : Type
  | top : SForm Pi
  | atom (p : Pi) : SForm Pi
  | conj (a b : SForm Pi) : SForm Pi
  | neg (a : SForm Pi) : SForm Pi
  | exPath (psi : PForm Pi) : SForm Pi

inductive PForm (Pi : Type) : Type
  | ofState (phi : SForm Pi) : PForm Pi
  | conj (a b : PForm Pi) : PForm Pi
  | neg (a : PForm Pi) : PForm Pi
  | until (a b : PForm Pi) : PForm Pi
end

/-
Satisfaction of CTL* state and path formulas; existential path quantification
uses infinite paths.
-/
mutual
def SatState {S Pi : Type} (R : S -> S -> Prop) (obs : S -> Set Pi) :
    S -> SForm Pi -> Prop
  | _, .top => True
  | s, .atom p => p ∈ obs s
  | s, .conj a b => SatState R obs s a ∧ SatState R obs s b
  | s, .neg a => ¬ SatState R obs s a
  | s, .exPath psi => ∃ pi : Nat -> S, InfinitePath R s pi ∧ SatPath R obs pi psi

def SatPath {S Pi : Type} (R : S -> S -> Prop) (obs : S -> Set Pi) :
    (Nat -> S) -> PForm Pi -> Prop
  | pi, .ofState phi => SatState R obs (pi 0) phi
  | pi, .conj a b => SatPath R obs pi a ∧ SatPath R obs pi b
  | pi, .neg a => ¬ SatPath R obs pi a
  | pi, .until a b =>
      ∃ n : Nat, SatPath R obs (fun m => pi (m + n)) b ∧
        ∀ m : Nat, m < n -> SatPath R obs (fun q => pi (q + m)) a
end

/-- System satisfaction: every initial state satisfies the state formula. -/
def SatSystem {S Pi : Type} (R : S -> S -> Prop) (I : Set S) (obs : S -> Set Pi)
    (phi : SForm Pi) : Prop :=
  ∀ s : S, s ∈ I -> SatState R obs s phi

/-- The learner sample implication on the finite sample set `D`. -/
def LearnerSampleOK {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (D : Set (S × S)) (theta : T.Theta)
    (eta : T.C -> T.H) : Prop :=
  ∀ s t : S, (s, t) ∈ D -> T.f theta s = T.f theta t ->
    Psi sigma (T.f theta) T.r eta s t

/-- The learner query over `D`: existence of a satisfying parameter pair. -/
def LearnerSat {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (D : Set (S × S)) : Prop :=
  ∃ theta : T.Theta, ∃ eta : T.C -> T.H, LearnerSampleOK sigma T D theta eta

/-- A verifier counterexample pair for a classifier/ranking candidate. -/
def VerifierCounterexample {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (theta : T.Theta) (eta : T.C -> T.H) (s t : S) : Prop :=
  T.f theta s = T.f theta t ∧ ¬ Psi sigma (T.f theta) T.r eta s t

/-- The verifier SAT query: existence of a global equal-class counterexample. -/
def VerifierSat {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (theta : T.Theta) (eta : T.C -> T.H) : Prop :=
  ∃ s t : S, VerifierCounterexample sigma T theta eta s t

/-- The exact verifier UNSAT answer: no equal-class counterexample exists in
all of `S`. -/
def VerifierUnsat {S : Type} {k : Nat} (sigma : Fin k -> S -> S)
    (T : Template S) (theta : T.Theta) (eta : T.C -> T.H) : Prop :=
  ¬ VerifierSat sigma T theta eta

/-! ## The quantity -/

/-- Satisfaction preservation of the extracted finite quotient for every
CTL*-without-next state formula, at the initial regions. -/
def QuotientPreservesCTLStar {S Pi C : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (I : Set S) (obs : S -> Set Pi)
    (f : S -> C) : Prop :=
  ∀ phi : SForm Pi,
    SatSystem (Trans sigma) I obs phi ↔
      SatSystem (QTrans sigma f) (QInit I f) (QObs obs f) phi

/-- The combined property asserted of a final classifier: its kernel is a
label-preserving stutter-insensitive bisimulation, and the finite quotient
extracted from it preserves every CTL*-without-next state formula. -/
def QuotientTheoremProperty {S Pi C : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (I : Set S) (obs : S -> Set Pi)
    (f : S -> C) : Prop :=
  StutterInsensitiveBisimulation (Trans sigma) obs (Kernel f) ∧
    QuotientPreservesCTLStar sigma I obs f

end Formalization30AbateCav25Bisim
