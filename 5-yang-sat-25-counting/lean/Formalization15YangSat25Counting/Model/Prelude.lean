import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Prelude: pseudo-Boolean vocabulary and the counted quantity

This module fixes the paper-level vocabulary used by the audit surface of
`Formalization15YangSat25Counting`, following Section 2.1 (`batch-root.tex:105-116`),
Algorithm 1 (`batch-root.tex:132-146`), Algorithm 2 (`batch-root.tex:152-182`), the
caching scheme (`batch-root.tex:191-213`), and the headline at
`batch-root.tex:352-354` (label `batch:pbmc`).

## Correspondence ledger

Paper location / notion                 -> Lean declaration
Section 2.1, literal                    -> `Literal`
Section 2.1, weighted literal term      -> `Term`
Section 2.1, normalized `>=` constraint -> `PBConstraint`
Section 2.1, general constraint         -> `PBRelation`, `GeneralPBConstraint`
Section 2.1, pseudo-Boolean formula     -> `PBFormula`
"variables occurring in F"               -> `PBFormula.varSet`
partial assignment `sigma`              -> `PartialAssignment`
literal truth under a total assignment  -> `Literal.eval`
literal truth under a partial assignment-> `Literal.evalPartial`
`sigma union {l}`                       -> `assignLiteral`
sum of already true weights             -> `PBConstraint.satisfiedWeight`
gap = degree - satisfiedWeight          -> `PBConstraint.gap`
restriction by `sigma`                  -> `PBConstraint.restrict`, `Component.restrict`
current component `varphi`              -> `Component`
component cache key                     -> `ComponentKey`, `Component.key`
cache `zeta`                            -> `Cache`
normal return / Backjump / ExitReturnZero -> `CountOutcome`
#SAT(F) (model count)                   -> `modelCount`

## Statement and representation decisions

* The input domain is the paper's general pseudo-Boolean syntax: a finite set of
  constraints, each a finite indexed list of weighted literals compared to an integer
  degree by `>=`, `=`, or `<=`. The list representation keeps repeated terms additive,
  matching the paper's indexed sum; the normalized `PBConstraint` uses a `Finset` of
  terms only after Preprocess has combined identical literals.
* Coefficients, degrees, gaps and weights are `Int`; model counts, cache values and
  objective values are `Nat`.
* `PBFormula.varSet` is exactly the set of variables syntactically occurring in the
  constraints, including variables on zero-coefficient terms before normalization.
  `modelCount` quantifies over total `Bool` assignments on that finite set only; it
  never quantifies over unused elements of an ambient identifier type.
* The empty constraint family and the empty variable set are admitted. Their count is
  determined by the definitions: an empty formula has count `1` over the unique
  empty assignment; a variable-free formula has count `1` when its constant
  constraints hold and `0` otherwise. This is a harmless explicit extension of the
  paper's "one or more constraints" wording, required by the theorem's "any" wording.
* No cost currency, probability monad or machine-level model is introduced: the
  selected claim is a deterministic exact-count correctness claim.
-/

universe u v

namespace Formalization15YangSat25Counting

/-! ## Vocabulary -/

/-- A Boolean literal: `pos = true` denotes `x`, `pos = false` denotes `¬x`. -/
structure Literal (VarID : Type u) where
  var : VarID
  pos : Bool
  deriving DecidableEq, Repr

/-- A weighted literal `coeff * lit`. -/
structure Term (VarID : Type u) where
  coeff : Int
  lit : Literal VarID
  deriving DecidableEq, Repr

/-- The comparison symbol of a general pseudo-Boolean constraint. -/
inductive PBRelation where
  | ge
  | eq
  | le
  deriving DecidableEq, Repr

/-- A general pseudo-Boolean constraint, in the paper's Section 2.1 syntax. The terms
are a list so that repeated occurrences contribute additively, as in the indexed sum
of the paper. -/
structure GeneralPBConstraint (VarID : Type u) where
  terms : List (Term VarID)
  rel : PBRelation
  degree : Int
  deriving DecidableEq, Repr

/-- A pseudo-Boolean formula: a finite set of constraint identifiers together with the
constraint assigned to each identifier. -/
structure PBFormula (VarID : Type u) (CstrID : Type v) where
  ids : Finset CstrID
  cstr : CstrID → GeneralPBConstraint VarID

/-- A normalized pseudo-Boolean constraint `sum t.coeff * t.lit >= degree`, used after
Preprocess. Identical literal occurrences have been combined into one term and all
coefficients are positive; the `Finset` representation is therefore faithful. -/
structure PBConstraint (VarID : Type u) where
  terms : Finset (Term VarID)
  degree : Int
  deriving DecidableEq

/-- A partial Boolean assignment: `none` is unassigned. -/
abbrev PartialAssignment (VarID : Type u) := VarID → Option Bool

/-- A residual component: its residual unassigned variable set, its unresolved
constraint identifiers, and the residual normalized constraint assigned to each
identifier. Constraints in `cstrIds` carry their current gap as `degree`. -/
structure Component (VarID : Type u) (Cid : Type v) where
  vars : Finset VarID
  cstrIds : Finset Cid
  cstr : Cid → PBConstraint VarID

/-- The semantic cache key of a residual component: its unassigned variable IDs, its
unresolved constraint IDs and the current gap of each unresolved constraint. -/
structure ComponentKey (VarID : Type u) (Cid : Type v) where
  vars : Finset VarID
  cstrIds : Finset Cid
  gaps : Finset (Cid × Int)
  deriving DecidableEq

/-- The cache `zeta`, represented as a finite association list. -/
abbrev Cache (VarID : Type u) (Cid : Type v) :=
  List (ComponentKey VarID Cid × Nat)

/-- Outcomes of a Count call. `normal` is the ordinary Algorithm 2 return of a count
together with the updated cache; `backjump` is the non-local Backjump request clearing
the related cache and abandoning the current recursive frame; `exitZero` is the
top-level ExitReturnZero. -/
inductive CountOutcome (VarID : Type u) (Cid : Type v) where
  | normal (value : Nat) (cache : Cache VarID Cid)
  | backjump (cache : Cache VarID Cid)
  | exitZero (cache : Cache VarID Cid)

/-- Evaluate a literal under a total Boolean assignment. -/
def Literal.eval (l : Literal VarID) (σ : VarID → Bool) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Evaluate a literal under a partial assignment; `none` iff its variable is
unassigned. -/
def Literal.evalPartial (l : Literal VarID) (σ : PartialAssignment VarID) : Option Bool :=
  match σ l.var with
  | none => none
  | some b => some (if l.pos then b else !b)

/-- The complement of a literal. -/
def Literal.neg (l : Literal VarID) : Literal VarID :=
  { var := l.var, pos := !l.pos }

/-- Extend a branch-local partial assignment by the literal `l`, assigning its variable
the truth value that makes `l` true. This is the Lean reading of `sigma union {l}`. -/
def assignLiteral [DecidableEq VarID] (σ : PartialAssignment VarID)
    (l : Literal VarID) : PartialAssignment VarID :=
  fun v => if v = l.var then some l.pos else σ v

/-- The set of variables syntactically occurring in the constraints of `F`. It includes
variables occurring on zero-coefficient terms before normalization. -/
def PBFormula.varSet [DecidableEq VarID] (F : PBFormula VarID CstrID) : Finset VarID :=
  F.ids.biUnion fun i => ((F.cstr i).terms.map (fun t => t.lit.var)).toFinset

/-- The integer weight of a general constraint under a total assignment: the sum of the
coefficients of its true literals, with repeated terms summed additively. -/
def GeneralPBConstraint.rawWeight (c : GeneralPBConstraint VarID)
    (σ : VarID → Bool) : Int :=
  c.terms.foldr (fun t acc => acc + if t.lit.eval σ then t.coeff else 0) 0

/-- Satisfaction of a general pseudo-Boolean constraint under a total assignment. -/
def GeneralPBConstraint.Satisfied (c : GeneralPBConstraint VarID)
    (σ : VarID → Bool) : Prop :=
  match c.rel with
  | PBRelation.ge => c.degree ≤ c.rawWeight σ
  | PBRelation.eq => c.rawWeight σ = c.degree
  | PBRelation.le => c.rawWeight σ ≤ c.degree

/-- Satisfaction of a pseudo-Boolean formula under a total assignment. -/
def PBFormula.Satisfies (F : PBFormula VarID CstrID) (σ : VarID → Bool) : Prop :=
  ∀ i ∈ F.ids, (F.cstr i).Satisfied σ

/-- The sum of coefficients of the terms of a normalized constraint that are already
true under a partial assignment. -/
def PBConstraint.satisfiedWeight (c : PBConstraint VarID)
    (σ : PartialAssignment VarID) : Int :=
  c.terms.sum fun t =>
    match t.lit.evalPartial σ with
    | some true => t.coeff
    | _ => 0

/-- The current gap `degree - satisfiedWeight` of a normalized constraint under a
partial assignment. -/
def PBConstraint.gap (c : PBConstraint VarID) (σ : PartialAssignment VarID) : Int :=
  c.degree - c.satisfiedWeight σ

/-- Restriction of a normalized constraint by a partial assignment: terms on assigned
variables are removed and the degree is replaced by the current gap. -/
def PBConstraint.restrict (c : PBConstraint VarID) (σ : PartialAssignment VarID) :
    PBConstraint VarID :=
  { terms := c.terms.filter fun t => σ t.lit.var = none
    degree := c.gap σ }

/-- Restriction of a residual component by a partial assignment. -/
def Component.restrict (φ : Component VarID Cid) (σ : PartialAssignment VarID) :
    Component VarID Cid :=
  { vars := φ.vars.filter fun v => σ v = none
    cstrIds := φ.cstrIds
    cstr := fun i => (φ.cstr i).restrict σ }

/-- The semantic cache key of a component, read from its residual variable IDs,
unresolved constraint IDs and current gaps. -/
def Component.key [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) : ComponentKey VarID Cid :=
  { vars := φ.vars
    cstrIds := φ.cstrIds
    gaps := φ.cstrIds.image fun i => (i, (φ.cstr i).degree) }

/-! ## The quantity -/

/-- Extend an assignment on the variables occurring in `F` to a total function on
`VarID`, defaulting to `false` outside `varSet`. -/
def PBFormula.extendAssignment [DecidableEq VarID] (F : PBFormula VarID CstrID)
    (σ : (↑F.varSet : Type u) → Bool) : VarID → Bool :=
  fun w => if h : w ∈ F.varSet then σ ⟨w, h⟩ else false

/-- `#SAT(F)`: the number of total Boolean assignments to the variables occurring in
`F` (and to no other variables) under which every constraint of `F` holds. This is the
single quantity the headline theorem equates with the algorithm's return value. -/
noncomputable def modelCount [DecidableEq VarID] (F : PBFormula VarID CstrID) : Nat :=
  letI := Classical.decPred
    (fun σ : (↑F.varSet : Type u) → Bool => F.Satisfies (F.extendAssignment σ))
  Fintype.card
    {σ : (↑F.varSet : Type u) → Bool // F.Satisfies (F.extendAssignment σ)}

end Formalization15YangSat25Counting
