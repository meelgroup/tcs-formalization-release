import Formalization15YangSat25Counting.Model.Prelude
import Mathlib.Data.Finset.Max
import Formalization15YangSat25Counting.Meta.CostSeal

/-!
# Program: the deterministic top-down PBMC counter

This module transcribes Algorithm 1 (`CountPBMC`, `batch-root.tex:132-146`) and
Algorithm 2 (`Count`, `batch-root.tex:152-182`), together with concrete executable
realizations of the paper-level subroutines invoked by the listing. All executable
declarations live in `Formalization15YangSat25Counting.Program`.

## Correspondence ledger

Algorithm 1 (`batch-root.tex:132-146`):
* `\Input{PB formula F}` -> `countPBMC` binder `F : PBFormula VarID Cid`.
* `F <- Preprocess(F)` -> `preprocess F`, called once in `countPBMCOutcome`.
* `varphi <- F; zeta <- empty; sigma <- empty` -> `preprocess F`, `[]`,
  `fun _ => none` in `countPBMCOutcome`.
* `Count(varphi, sigma, zeta)` -> `count (2 ^ (F.varSet.card + 2)) 0 ...`.
* `Return zeta[varphi]` -> `outcomeResult (preprocess F).key` reads the root cache entry;
  an `exitZero` outcome produces `0` from the same run.

Algorithm 2 (`batch-root.tex:152-182`):
* cache-hit check `varphi in zeta` -> `cacheLookup zeta (varphi.key)` at the head of
  `count` (the key of the component passed to the call, before propagation refines the
  local copy).
* `isConf <- propagate(sigma)` -> `propagate φ σ`; `propagate` explicitly applies
  forced assignments to a branch-local copy of `σ` and drops already satisfied
  constraints, and reports conflict when the maximal remaining contribution of a
  constraint is below its gap.
* conflict branch: `zeta[varphi] <- 0` -> `cacheStore ζ key 0`;
  `ConflictAnalysis(sigma)` -> `conflictAnalysis σp level`; Backjump clears the
  related cache (`backjump` / `clearRelatedCache`, here a conservative clearing of all
  entries) and returns the explicit non-local `.backjump` outcome; the root-level
  failure returns the explicit `.exitZero` outcome through `exitReturnZero`.
* `C <- SplitComponent(varphi, sigma)` -> `splitComponent φp`, which forms connected
  components of the residual-variable graph including isolated residual variables.
* `|C| > 1` product -> the fold over `parts` in `count`; each child is counted with the
  same parent `σp` and the sequentially threaded shared cache; the product is stored
  under the call's component key.
* unassigned-variable branch -> `pickNextLit φp σp` selects the least variable in
  `φp.vars` (a documented deterministic tie-breaking choice, not the paper's exact
  VCIS score ordering).
* `varphi and l, sigma union {l}` -> `φp.restrict (assignLiteral σp l)`; the two
  branches use `l` and `l.neg` and complementary truth values for the selected
  variable. `pickNextLit` returns `some l` only when a residual variable exists.
* satisfying leaf `zeta[varphi] <- 1` -> `pickNextLit` returning `none`.
* `Return zeta[varphi]` -> every normal branch stores the computed count under
  `key` and returns `.normal total cache`; `.backjump` and `.exitZero` bypass that
  ordinary return and propagate explicitly.

## Subroutine records (paper location, validity, obligations)

All subroutines below are concrete and executable; their correctness obligations are
recorded here for later proof-side passes rather than assumed as Prior facts.

* `preprocess` (`batch-root.tex:139,148`):
  - input: general finite `PBFormula VarID CstrID`;
  - output: component over constraint IDs `CstrID × Nat`, with `vars := F.varSet`;
  - validity: no precondition on `F`; total on finite formulas (empty ids allowed);
  - implementation: negate `<=`, split `=` into two `>=` constraints, flip negative
    coefficients by moving the constant to the degree, combine identical literal
    occurrences, drop zero coefficients while retaining original syntactic variables
    in `vars`;
  - correctness obligation: satisfaction of `preprocess F` under total assignments on
    `F.varSet` is equivalent to satisfaction of `F`; hence exact model count and
    variable accounting are preserved. This is a concrete count-preserving
    realization of the paper's under-specified Preprocess call; the external
    YM24/PBCount preprocessing implementation is not formalized;
  - cost obligation: none (correctness-only theorem).
* `propagate` (`batch-root.tex:148,159`):
  - input: component and branch-local partial assignment;
  - output: `PropagationResult` with refined component, refined assignment and conflict
    flag;
  - validity: applied for normalized nonnegative-coefficient residual constraints;
  - implementation: iterative degree/max-weight conflict test, dropping constraints of
    nonpositive degree, inferring a forced literal when the remaining coefficients
    excluding one term fall below the gap, updating gaps by restriction, with an
    explicit fuel `φ.vars.card + 1`;
  - correctness obligation: conflict soundness (no satisfying completion when the flag
    is true) and preservation of the residual solution set by forced assignments and
    satisfied-constraint removal;
  - cost obligation: none.
* `conflictAnalysis` (`batch-root.tex:162`):
  - input: current partial assignment and number of enclosing branching decisions;
  - output: `Bool` success;
  - concrete policy: succeeds iff `level > 0` (return to the nearest enclosing branching
    decision), fails at level `0`; no learned clauses are modeled or claimed;
  - correctness obligation: success exactly when a finite enclosing branching frame
    exists; failure at level `0` occurs only on a root conflict of an unsatisfiable
    residual;
  - cost obligation: none.
* `backjump`, `exitReturnZero`, `clearRelatedCache` (`batch-root.tex:164-168,181`):
  - input: current cache / outcome context;
  - output: explicitly cleared cache and `.backjump` / `.exitZero` control outcomes;
  - concrete policy: `clearRelatedCache` clears the finite cache entirely (a sound
    conservative superset of the paper's unspecified related-entry clearing); the
    `.backjump` outcome discards the current recursive frame, and a branch frame
    resumes with the alternate branch; an unresolvable level-`0` conflict produces the
    top-level `.exitZero` outcome returning `0`;
  - correctness obligation: pruned work contains no satisfying extension, remaining
    cache entries remain sound, and root conflict yields output `0`;
  - cost obligation: none.
* `splitComponent` (`batch-root.tex:150,170-171`):
  - input: residual component;
  - output: list of components, always nonempty; singleton list `[φ]` when at most one
    component;
  - implementation: graph on all residual variables including isolated ones, edges
    joining variables that occur in a common unresolved constraint, connected
    components built by a bounded closure expansion and a finite fuel scan;
  - correctness obligation: for `|C| > 1`, child variable sets are pairwise disjoint,
    cover the parent residual variables, each child has strictly fewer variables,
    constraints are assigned wholly to one child, and child residual counts multiply
    to the parent residual count;
  - cost obligation: none.
* `pickNextLit` (`batch-root.tex:173,184-189`):
  - input: residual component and partial assignment;
  - output: `Option (Literal VarID)`, `some l` with `l.var ∈ φ.vars` (least variable
    under the ambient linear order, positive phase), `none` iff `φ.vars = ∅`;
  - coverage note: the paper's VCIS score ordering, tie-breaking, phase preference and
    zero-degree rule are not implemented or claimed; correctness only needs an
    unassigned variable of the current component;
  - correctness obligation: returned variable is unassigned and present in the
    component;
  - cost obligation: none.
* `cacheLookup`, `cacheStore` (`batch-root.tex:158,161,171,175,178`):
  - input/output: finite association-list cache keyed by `ComponentKey`;
  - correctness obligation: lookup returns a stored value for the key and store
    replaces any prior entry for the key; cache contents always store the exact
    residual count for the semantic key.
* `count`, `countPBMCOutcome`, `countPBMC` (`batch-root.tex:132-182`):
  - `count` exposes every Algorithm 2 branch in order and uses the explicit
    `CountOutcome` control vocabulary;
  - the internal fuel `2 ^ (F.varSet.card + 2)` is an executable totality device only;
    the headline theorem has no fuel parameter, and the later proof obligation is that
    every recursive call strictly decreases `φ.vars.card`, so the fuel is never
    exhausted;
  - `countPBMC` projects a normal outcome to the final root cache entry and an
    unresolvable root conflict to `0`.
-/

set_option autoImplicit false

namespace Formalization15YangSat25Counting.Program

open Formalization15YangSat25Counting

/-! ## Preprocessing (general syntax to normalized components) -/

/-- Add `a` to the coefficient of literal `l` in an association list, combining
identical literals deterministically. -/
def addLiteralCoeff (VarID : Type) [DecidableEq VarID]
    (acc : List (Literal VarID × Int)) (l : Literal VarID) (a : Int) :
    List (Literal VarID × Int) :=
  match acc with
  | [] => [(l, a)]
  | p :: ps =>
    if p.1 = l then (p.1, p.2 + a) :: ps
    else p :: addLiteralCoeff VarID ps l a

/-- Normalize a list of weighted literals to positive-coefficient form, moving the
constant of negative coefficients into the returned degree shift. -/
def normalizeGEPairs (VarID : Type) [DecidableEq VarID]
    (terms : List (Term VarID)) : List (Literal VarID × Int) × Int :=
  terms.foldl
    (fun acc t =>
      if t.coeff = 0 then acc
      else if 0 < t.coeff then
        (addLiteralCoeff VarID acc.1 t.lit t.coeff, acc.2)
      else
        let b := -t.coeff
        (addLiteralCoeff VarID acc.1 t.lit.neg b, acc.2 + b))
    ([], 0)

/-- Convert positive-coefficient literal pairs to the normalized `Finset` of terms,
dropping zero coefficients. -/
def pairsToTerms (VarID : Type) [DecidableEq VarID]
    (pairs : List (Literal VarID × Int)) : Finset (Term VarID) :=
  (pairs.filterMap fun p =>
    if p.2 = 0 then none else some ({ coeff := p.2, lit := p.1 } : Term VarID)).toFinset

/-- Normalize a `>=` constraint to positive coefficients with duplicate identical
literals combined. -/
def normalizeGE (VarID : Type) [DecidableEq VarID]
    (terms : List (Term VarID)) (degree : Int) : PBConstraint VarID :=
  let r := normalizeGEPairs VarID terms
  { terms := pairsToTerms VarID r.1, degree := degree + r.2 }

/-- Negate all coefficients of a term list (used for `<=` and the reverse side of
`=`). -/
def negateTerms (VarID : Type) (terms : List (Term VarID)) : List (Term VarID) :=
  terms.map fun t => { t with coeff := -t.coeff }

/-- The constraint assigned to a key `(i, tag)` by Preprocess. Tags `0`/`1` carry the
`>=` side and, for an equality, the negated `<=` side. -/
def preprocessCstr (VarID : Type) [DecidableEq VarID] (CstrID : Type)
    (F : PBFormula VarID CstrID) (k : CstrID × Nat) : PBConstraint VarID :=
  let raw := F.cstr k.1
  match raw.rel with
  | PBRelation.ge =>
    if k.2 = 0 then normalizeGE VarID raw.terms raw.degree
    else { terms := ∅, degree := 0 }
  | PBRelation.le =>
    if k.2 = 0 then normalizeGE VarID (negateTerms VarID raw.terms) (-raw.degree)
    else { terms := ∅, degree := 0 }
  | PBRelation.eq =>
    if k.2 = 0 then normalizeGE VarID raw.terms raw.degree
    else if k.2 = 1 then
      normalizeGE VarID (negateTerms VarID raw.terms) (-raw.degree)
    else { terms := ∅, degree := 0 }

/-- The constraint identifiers generated from one raw constraint. -/
def rawConstraintKeys (VarID : Type) (CstrID : Type) [DecidableEq CstrID]
    (i : CstrID) (c : GeneralPBConstraint VarID) : Finset (CstrID × Nat) :=
  match c.rel with
  | PBRelation.ge => {(i, 0)}
  | PBRelation.le => {(i, 0)}
  | PBRelation.eq => {(i, 0), (i, 1)}

/-- Paper-level `Preprocess`: normalize the general input syntax and preserve the
original occurring variable set in the root component. -/
def preprocess (VarID : Type) (CstrID : Type) [DecidableEq VarID] [DecidableEq CstrID]
    (F : PBFormula VarID CstrID) : Component VarID (CstrID × Nat) :=
  { vars := F.varSet
    cstrIds := F.ids.biUnion fun i => rawConstraintKeys VarID CstrID i (F.cstr i)
    cstr := preprocessCstr VarID CstrID F }

/-! ## Propagation -/

/-- Sum of the coefficients of all terms of a normalized constraint: an upper bound on
its remaining attainable contribution (exact when no variable occurs with both
polarities). -/
def constraintMaxWeight (VarID : Type) (c : PBConstraint VarID) : Int :=
  c.terms.sum fun t => t.coeff

/-- Drop constraints whose degree is nonpositive (already satisfied under the
nonnegative-coefficient invariant). -/
def dropSatisfied (VarID : Type) (Cid : Type) [DecidableEq Cid]
    (φ : Component VarID Cid) : Component VarID Cid :=
  { φ with cstrIds := φ.cstrIds.filter fun i => 0 < (φ.cstr i).degree }

/-- Variables forced true by some active constraint: if falsifying the term's literal
leaves maximal remaining weight below the gap, the literal must be true. -/
def forcedPosVars (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) : Finset VarID :=
  φ.cstrIds.biUnion fun i =>
    let c := φ.cstr i
    let m := constraintMaxWeight VarID c
    (c.terms.filter fun t => t.lit.pos = true ∧ m - t.coeff < c.degree).image
      fun t => t.lit.var

/-- Variables forced false by some active constraint. -/
def forcedNegVars (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) : Finset VarID :=
  φ.cstrIds.biUnion fun i =>
    let c := φ.cstr i
    let m := constraintMaxWeight VarID c
    (c.terms.filter fun t => t.lit.pos = false ∧ m - t.coeff < c.degree).image
      fun t => t.lit.var

/-- Choose a forced literal deterministically by the least forced variable under the
ambient linear order; the positive phase is preferred when both phases are forced. -/
def chooseForcedLiteral (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) : Option (Literal VarID) :=
  let posSet := forcedPosVars VarID Cid φ
  let negSet := forcedNegVars VarID Cid φ
  match Finset.min (posSet ∪ negSet) with
  | none => none
  | some v =>
    if v ∈ posSet then some ({ var := v, pos := true } : Literal VarID)
    else some ({ var := v, pos := false } : Literal VarID)

/-- Result of running propagation: the refined component, refined branch-local
assignment, and whether a conflict was reported. -/
structure PropagationResult (VarID : Type) (Cid : Type) where
  component : Component VarID Cid
  assignment : PartialAssignment VarID
  conflict : Bool

/-- Bounded propagation loop: drop satisfied constraints, report a conflict if the
maximal attainable weight of an active constraint is below its gap, otherwise assign a
forced literal and repeat. Equalities/inequalities are already normalized. -/
def propagateLoop (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (fuel : Nat) (φ : Component VarID Cid) (σ : PartialAssignment VarID) :
    PropagationResult VarID Cid :=
  match fuel with
  | 0 => { component := φ, assignment := σ, conflict := false }
  | n + 1 =>
    let φ0 := dropSatisfied VarID Cid φ
    let conflicts := φ0.cstrIds.filter
      fun i => constraintMaxWeight VarID (φ0.cstr i) < (φ0.cstr i).degree
    if 0 < conflicts.card then
      { component := φ0, assignment := σ, conflict := true }
    else
      match chooseForcedLiteral VarID Cid φ0 with
      | none => { component := φ0, assignment := σ, conflict := false }
      | some l =>
        let σ' := assignLiteral σ l
        let φ' := φ0.restrict σ'
        propagateLoop VarID Cid n φ' σ'

/-- Paper-level `propagate`: initial fuel `φ.vars.card + 1`; each forced assignment
removes at least its own variable, so this is sufficient under the residual-component
invariant (a proof obligation for Analysis). -/
def propagate (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) (σ : PartialAssignment VarID) :
    PropagationResult VarID Cid :=
  propagateLoop VarID Cid (φ.vars.card + 1) φ σ

/-! ## Component splitting -/

/-- Variables occurring in a normalized constraint. -/
def constraintVars (VarID : Type) [DecidableEq VarID] (c : PBConstraint VarID) :
    Finset VarID :=
  c.terms.image fun t => t.lit.var

/-- One expansion step of the connected-component closure around `S`: add all
residual variables sharing an unresolved constraint with a variable in `S`. -/
def closureStep (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) (S : Finset VarID) : Finset VarID :=
  let touched := φ.cstrIds.biUnion fun i =>
    let cv := constraintVars VarID (φ.cstr i)
    if 0 < (cv ∩ S).card then cv else ∅
  S ∪ (touched ∩ φ.vars)

/-- Connected closure of variable `v` in the residual-variable graph, computed by at
most `φ.vars.card + 1` expansion steps. -/
def closureOf (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) (v : VarID) : Finset VarID :=
  (List.range (φ.vars.card + 1)).foldl
    (fun S _ => closureStep VarID Cid φ S) {v}

/-- Constraints belonging wholly to a connected component on variable set `S`. -/
def childConstraintIds (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) (S : Finset VarID) : Finset Cid :=
  φ.cstrIds.filter fun i => 0 < (constraintVars VarID (φ.cstr i) ∩ S).card

/-- Build the child component on variable set `S`. -/
def childComponent (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) (S : Finset VarID) : Component VarID Cid :=
  { vars := S
    cstrIds := childConstraintIds VarID Cid φ S
    cstr := fun i =>
      { terms := (φ.cstr i).terms.filter fun t => t.lit.var ∈ S
        degree := (φ.cstr i).degree } }

/-- Bounded scan over residual variables building the connected components. -/
def buildComponentsAux (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid] (φ : Component VarID Cid) (fuel : Nat)
    (unvisited : Finset VarID) : List (Component VarID Cid) :=
  match fuel with
  | 0 => []
  | n + 1 =>
    match Finset.min unvisited with
    | none => []
    | some v =>
      let block := closureOf VarID Cid φ v
      let child := childComponent VarID Cid φ block
      child :: buildComponentsAux VarID Cid φ n
        (unvisited.filter fun u => u ∉ block)

/-- Paper-level `SplitComponent`: singleton `[φ]` if the residual graph is empty,
single-connected or has at most one variable; otherwise the list of connected
components on all residual variables, including isolated ones. -/
def splitComponent (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (φ : Component VarID Cid) : List (Component VarID Cid) :=
  if φ.vars.card ≤ 1 then [φ]
  else
    let blocks := buildComponentsAux VarID Cid φ (φ.vars.card + 1) φ.vars
    if 1 < blocks.length then blocks else [φ]

/-! ## Literal selection -/

/-- Paper-level `pickNextLit`: a total deterministic selector returning the least
residual variable (under the ambient linear order) with positive phase. It is `none`
exactly when no residual variable remains. The paper's VCIS score ordering and
tie-breaking rules are not implemented or claimed. -/
def pickNextLit (VarID : Type) (Cid : Type) [LinearOrder VarID]
    (φ : Component VarID Cid) (_σ : PartialAssignment VarID) :
    Option (Literal VarID) :=
  match Finset.min φ.vars with
  | none => none
  | some v => some ({ var := v, pos := true } : Literal VarID)

/-! ## Cache, conflict analysis, Backjump and ExitReturnZero -/

/-- Lookup in the finite cache. -/
def cacheLookup (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (ζ : Cache VarID Cid) (k : ComponentKey VarID Cid) : Option Nat :=
  match ζ.find? (fun p => p.1 = k) with
  | some p => some p.2
  | none => none

/-- Store a count for a key, replacing any previous entry for the same key. -/
def cacheStore (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (ζ : Cache VarID Cid) (k : ComponentKey VarID Cid) (v : Nat) :
    Cache VarID Cid :=
  (k, v) :: ζ.filter fun p => p.1 ≠ k

/-- Paper-level `ConflictAnalysis`: succeeds exactly when an enclosing branching
decision exists (`level > 0`). No learned constraints are modeled or claimed. -/
def conflictAnalysis (VarID : Type) (_σ : PartialAssignment VarID) (level : Nat) : Bool :=
  decide (0 < level)

/-- Clear related cache entries on Backjump. The paper leaves "related" unspecified;
this concrete policy clears the whole finite cache, a sound conservative superset. -/
def clearRelatedCache (VarID : Type) (Cid : Type) (_ζ : Cache VarID Cid) :
    Cache VarID Cid :=
  []

/-- Paper-level `Backjump`: discard the current recursive frame and clear related cache
entries. -/
def backjump (VarID : Type) (Cid : Type) (ζ : Cache VarID Cid) : Cache VarID Cid :=
  clearRelatedCache VarID Cid ζ

/-- Paper-level `ExitReturnZero`: non-local termination with output `0`. -/
def exitReturnZero (VarID : Type) (Cid : Type) (ζ : Cache VarID Cid) :
    CountOutcome VarID Cid :=
  .exitZero ζ

/-! ## Recursive Count (Algorithm 2) and CountPBMC (Algorithm 1) -/

/-- Algorithm 2: deterministic recursive Count with shared cache, branch-local partial
assignment, explicit decision-level count and explicit control outcomes. -/
def count (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (fuel : Nat) (level : Nat) (φ : Component VarID Cid)
    (σ : PartialAssignment VarID) (ζ : Cache VarID Cid) : CountOutcome VarID Cid :=
  match fuel with
  | 0 => exitReturnZero VarID Cid ζ
  | n + 1 =>
    let key := φ.key
    match cacheLookup VarID Cid ζ key with
    | some v => .normal v ζ
    | none =>
      let prop := propagate VarID Cid φ σ
      let φp := prop.component
      let σp := prop.assignment
      if prop.conflict then
        let ζ0 := cacheStore VarID Cid ζ key 0
        if conflictAnalysis VarID σp level then
          .backjump (backjump VarID Cid ζ0)
        else
          exitReturnZero VarID Cid ζ0
      else
        let parts := splitComponent VarID Cid φp
        if 1 < parts.length then
          let st := parts.foldl
            (fun st c =>
              match st with
              | .normal acc cache =>
                match count VarID Cid n level c σp cache with
                | .normal v cache' => .normal (acc * v) cache'
                | .backjump cache' => .backjump cache'
                | .exitZero cache' => .exitZero cache'
              | .backjump cache => .backjump cache
              | .exitZero cache => .exitZero cache)
            (CountOutcome.normal 1 ζ : CountOutcome VarID Cid)
          match st with
          | .normal total cache =>
            .normal total (cacheStore VarID Cid cache key total)
          | .backjump cache => .backjump cache
          | .exitZero cache => .exitZero cache
        else
          match pickNextLit VarID Cid φp σp with
          | none =>
            .normal 1 (cacheStore VarID Cid ζ key 1)
          | some l =>
            let σtrue := assignLiteral σp l
            let φtrue := φp.restrict σtrue
            match count VarID Cid n (level + 1) φtrue σtrue ζ with
            | .normal v1 cache1 =>
              let σfalse := assignLiteral σp l.neg
              let φfalse := φp.restrict σfalse
              match count VarID Cid n (level + 1) φfalse σfalse cache1 with
              | .normal v2 cache2 =>
                let total := v1 + v2
                .normal total (cacheStore VarID Cid cache2 key total)
              | .backjump cache2 =>
                -- the second branch contributed 0; the first branch's count remains
                .normal v1 (cacheStore VarID Cid cache2 key v1)
              | .exitZero cache2 => .exitZero cache2
            | .backjump cache1 =>
              let σfalse := assignLiteral σp l.neg
              let φfalse := φp.restrict σfalse
              match count VarID Cid n (level + 1) φfalse σfalse cache1 with
              | .normal v2 cache2 =>
                .normal v2 (cacheStore VarID Cid cache2 key v2)
              | .backjump cache2 =>
                if level = 0 then .exitZero cache2 else .backjump cache2
              | .exitZero cache2 => .exitZero cache2
            | .exitZero cache1 => .exitZero cache1

/-- Run Algorithm 1: Preprocess `F`, initialize the root component, empty cache and
all-unassigned assignment, and invoke Count at decision level `0`. -/
def countPBMCOutcome (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (F : PBFormula VarID Cid) : CountOutcome VarID (Cid × Nat) :=
  let φ := preprocess VarID Cid F
  let σ : PartialAssignment VarID := fun _ => none
  let ζ : Cache VarID (Cid × Nat) := []
  count VarID (Cid × Nat) (2 ^ (F.varSet.card + 2)) 0 φ σ ζ

/-- Project a Count outcome at the root: a normal return reads the root cache entry
`zeta[varphi]` (falling back to the computed value if the entry is absent), while an
unresolvable root conflict (`exitZero`) returns `0` from the same run. -/
def outcomeResult (VarID : Type) (Cid : Type) [DecidableEq VarID] [DecidableEq Cid]
    (rootKey : ComponentKey VarID Cid) : CountOutcome VarID Cid → Nat
  | .normal v cache => (cacheLookup VarID Cid cache rootKey).getD v
  | .backjump _ => 0
  | .exitZero _ => 0

/-- Algorithm 1, `CountPBMC`: deterministic top-down PBMC model counter. -/
def countPBMC (VarID : Type) (Cid : Type) [LinearOrder VarID]
    [DecidableEq VarID] [DecidableEq Cid]
    (F : PBFormula VarID Cid) : Nat :=
  let φ := preprocess VarID Cid F
  outcomeResult VarID (Cid × Nat) φ.key (countPBMCOutcome VarID Cid F)

end Formalization15YangSat25Counting.Program

#executableModule Formalization15YangSat25Counting.Model.Program

#programSeal Formalization15YangSat25Counting.Program
