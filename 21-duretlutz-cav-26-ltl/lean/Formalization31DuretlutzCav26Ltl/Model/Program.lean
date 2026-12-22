import Formalization31DuretlutzCav26Ltl.Model.Prelude
import Formalization31DuretlutzCav26Ltl.Meta.CostSeal
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Function.Basic

/-!
# Translation with deterministic representatives

Correspondence and outstanding correctness obligations for the concrete operations
below. Lines refer to main.tex. There is no resource bound in 658–661.

* 426–468, 523–527. `mapLeaves`, `mergeAt` and `applyLeaves` lift terminal operations
  on ordered roots. Prove order preservation and pointwise evaluation at one letter.
  Equal subtrees are shared by value in the forest defined by `Automaton.nodes`.
* 531–549, 590–594. `rawTr` expands one formula into a diagram. `foldNeg`,
  `foldBin` and `foldNext` simplify newly constructed syntax. Existing operands
  under X and boxed continuations remain verbatim. Constants in the Boolean part
  of a completed leaf are evaluated by `propValue`, including under X. Temporal
  interiors stay unchanged. Prove fragment closure and one-step suffix truth.
* 551–585, 646–656. `label` reads syntax using `combineStatus`, with forward
  implication as in 582–583. `finalLabel` accepts only the known true value.
* 609–623, 1128–1144. `tr` maps a selector over the completed root. The paper
  specifies the comparison but leaves the syntax choice open. The completion
  here uses `support`, `key`, `progress`, `returnWord`, `readOff` and `represent`.
  Given the original input and a leaf, `select` returns one fixed formula per
  finite truth function. Prove full propositional equivalence on reachable leaves,
  support closure, agreement of substitution with raw expansion, shortest return
  and tie order, and agreement of cyclic labels with the read-off. These choices
  are additional to the paper. No correspondence with Spot is asserted.
* 519–526, 602–623, 646–661. `translation` uses the supplied syntax at time zero.
  The initial key has no reserved entry. Every later leaf uses the same selector.
  `translateWith` supplies the start, roots and labels. Its carrier is exactly
  `Automaton.Q`, including the empty prefix, so no traversal order is needed.
  Prove finiteness, obligation and terminal closure, SCC uniformity and infinite
  acceptance for these very roots. The first letter evaluates the start's root.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl.Program

universe u v
variable {P : Type u} {T : Type v}

/-! ## Ordered diagram operations -/

def mapLeaves (f : T → T) : MTBDD P T → MTBDD P T
  | .leaf t => .leaf (f t)
  | .test p l h => .test p (mapLeaves f l) (mapLeaves f h)

/-- Merge a left test at p with a right root. The two continuations already
combine each left child with any right subtree. Only earlier right tests recur. -/
def mergeAt [LinearOrder P] (p : P) (lo hi : MTBDD P T → MTBDD P T) :
    MTBDD P T → MTBDD P T
  | .leaf t => .test p (lo (.leaf t)) (hi (.leaf t))
  | .test q l h =>
      if p < q then .test p (lo (.test q l h)) (hi (.test q l h))
      else if q < p then .test q (mergeAt p lo hi l) (mergeAt p lo hi h)
      else .test p (lo l) (hi h)

def applyLeaves [LinearOrder P] (f : T → T → T) : MTBDD P T → MTBDD P T → MTBDD P T
  | .leaf t => mapLeaves (f t)
  | .test p l h => mergeAt p (applyLeaves f l) (applyLeaves f h)

/-! ## Constant folds and structural expansion -/

def foldNeg : Formula P → Formula P
  | .tt => .ff
  | .ff => .tt
  | a => .neg a

def foldNext : Formula P → Formula P
  | .tt => .tt
  | .ff => .ff
  | a => .next a

def foldBin : BoolOp → Formula P → Formula P → Formula P
  | .conj, .ff, _ | .conj, _, .ff => .ff
  | .conj, .tt, a | .conj, a, .tt => a
  | .disj, .tt, _ | .disj, _, .tt => .tt
  | .disj, .ff, a | .disj, a, .ff => a
  | .imp, .ff, _ | .imp, _, .tt => .tt
  | .imp, .tt, a => a
  | .imp, a, .ff => foldNeg a
  | .equiv, .tt, a | .equiv, a, .tt | .xor, .ff, a | .xor, a, .ff => a
  | .equiv, .ff, a | .equiv, a, .ff | .xor, .tt, a | .xor, a, .tt => foldNeg a
  | op, a, b => .bin op a b

def rawTr [LinearOrder P] : Formula P → MTBDD P (Formula P)
  | .ff => .leaf .ff
  | .tt => .leaf .tt
  | .atom p => .test p (.leaf .ff) (.leaf .tt)
  | .next a => .leaf a
  | .neg a => mapLeaves foldNeg (rawTr a)
  | .bin op a b => applyLeaves (foldBin op) (rawTr a) (rawTr b)
  | .until a b => applyLeaves (foldBin .disj) (rawTr b)
      (applyLeaves (foldBin .conj) (rawTr a) (.leaf (.until a b)))
  | .weakUntil a b => applyLeaves (foldBin .disj) (rawTr b)
      (applyLeaves (foldBin .conj) (rawTr a) (.leaf (.weakUntil a b)))
  | .strongRelease a b => applyLeaves (foldBin .conj) (rawTr b)
      (applyLeaves (foldBin .disj) (rawTr a) (.leaf (.strongRelease a b)))
  | .release a b => applyLeaves (foldBin .conj) (rawTr b)
      (applyLeaves (foldBin .disj) (rawTr a) (.leaf (.release a b)))
  | .eventually a => applyLeaves (foldBin .disj) (rawTr a) (.leaf (.eventually a))
  | .always a => applyLeaves (foldBin .conj) (rawTr a) (.leaf (.always a))

/-! ## The two labeling passes -/

def boolean (op : BoolOp) (a b : Bool) : Bool :=
  match op with
  | .conj => a && b
  | .disj => a || b
  | .imp => !a || b
  | .equiv => a == b
  | .xor => a != b

def combineStatus : BoolOp → Status → Status → Status
  | op, some a, some b => some (boolean op a b)
  | _, none, none => none
  | .imp, some a, none => some (!a)
  | .imp, none, some b => some b
  | .conj, some b, none | .conj, none, some b
  | .disj, some b, none | .disj, none, some b => some b
  | .equiv, _, _ | .xor, _, _ => some true

def label : Formula P → Status
  | .ff | .until _ _ | .strongRelease _ _ | .eventually _ => some false
  | .tt | .weakUntil _ _ | .release _ _ | .always _ => some true
  | .atom _ => none
  | .next a => label a
  | .neg a => (label a).map Bool.not
  | .bin op a b => combineStatus op (label a) (label b)

def finalLabel (q : Formula P) : Bool := label q == some true

/-! ## Extended propositional comparison and finite key progression -/

/-- Preorder traversal, including the interior of each unchanged temporal base
so that the derivatives of a base also have coordinates. -/
def bases : Formula P → List (Formula P)
  | .ff | .tt => []
  | .atom p => [.atom p]
  | .neg a | .next a => bases a
  | .bin _ a b => bases a ++ bases b
  | .eventually a => .eventually a :: bases a
  | .always a => .always a :: bases a
  | .until a b => .until a b :: (bases a ++ bases b)
  | .weakUntil a b => .weakUntil a b :: (bases a ++ bases b)
  | .strongRelease a b => .strongRelease a b :: (bases a ++ bases b)
  | .release a b => .release a b :: (bases a ++ bases b)

def nextCount : Formula P → ℕ
  | .ff | .tt | .atom _ => 0
  | .next a => nextCount a + 1
  | .neg a | .eventually a | .always a => nextCount a
  | .bin _ a b | .until a b | .weakUntil a b
  | .strongRelease a b | .release a b => nextCount a + nextCount b

def support [DecidableEq P] (ι : Formula P) : List (Coordinate P) :=
  let delays := List.range (nextCount ι + 1)
  (bases ι).eraseDups.flatMap fun b => delays.map fun d => (b, d)

/-- Full comparison over all valuations. Passing the delay through the Boolean
cases distributes X without rewriting any argument of a non-X temporal head. -/
def propValue : Formula P → ℕ → (Coordinate P → Bool) → Bool
  | .ff, _, _ => false
  | .tt, _, _ => true
  | .neg a, d, ρ => !(propValue a d ρ)
  | .bin op a b, d, ρ => boolean op (propValue a d ρ) (propValue b d ρ)
  | .next a, d, ρ => propValue a (d+1) ρ
  | b, d, ρ => ρ (b, d)

variable {s : List (Coordinate P)}

/-- Outside-support defaults make the algorithm total on arbitrary syntax.
Reachable keys must be independent of these defaults. -/
def extend [DecidableEq P] (ρ : {c // c ∈ s} → Bool) (c : Coordinate P) : Bool :=
  if h : c ∈ s then ρ ⟨c, h⟩ else false

def key [DecidableEq P] (coords : List (Coordinate P)) (φ : Formula P) : Key coords :=
  fun ρ => propValue φ 0 (extend ρ)

/-- Substitute all coordinates simultaneously, decrementing positive delays
and reading a raw derivative only for delay zero. -/
def progress [LinearOrder P] (k : Key s) (v : Letter P) : Key s :=
  fun ρ => k fun c =>
    match c.val with
    | (b, 0) => key s ((rawTr b).eval v) ρ
    | (b, d+1) => extend ρ (b, d)

/-- Lexicographic order with the first listed coordinate most significant.
The empty list yields one assignment, also for the empty alphabet of atoms. -/
def rows {A : Type u} [DecidableEq A] : List A → List (A → Bool)
  | [] => [fun _ => false]
  | a :: rest =>
      let tailRows := rows rest
      [false, true].flatMap fun b => tailRows.map fun ρ => Function.update ρ a b

def sameKey [DecidableEq P] (k l : Key s) : Bool :=
  (rows s.attach).all fun ρ => k ρ == l ρ

/-! ## Shortest nonempty return, with lexicographic ties -/

/-- The frontier stores words in order. Keep just the first word to each fresh
key, since all further steps from equal keys coincide. -/
def freshPaths [DecidableEq P] (seen : List (Key s))
    (paths : List (Key s × List (Letter P))) : List (Key s × List (Letter P)) :=
  let result := paths.foldl (fun acc path =>
    if acc.1.any (sameKey path.1) then acc
    else (path.1 :: acc.1, path :: acc.2)) (seen, [])
  result.2.reverse

/-- Inspect one length per round. Test for a return before discarding visited
keys, including the starting key. Empty frontiers terminate the search early. -/
def searchReturn [LinearOrder P] (alphabet : List (Letter P)) (target : Key s) :
    ℕ → List (Key s) → List (Key s × List (Letter P)) → List (Letter P)
  | 0, _, _ => []
  | _+1, _, [] => []
  | n+1, seen, frontier =>
      let paths := frontier.flatMap fun path =>
        alphabet.map fun v => (progress path.1 v, path.2 ++ [v])
      match paths.find? (fun path => sameKey target path.1) with
      | some path => path.2
      | none =>
          let fresh := freshPaths seen paths
          searchReturn alphabet target n (fresh.map Prod.fst ++ seen) fresh

/-- With duplicate-free support of size m there are 2^(2^m) Boolean functions.
The empty result denotes absence of a positive return. -/
def returnWord [Fintype P] [LinearOrder P] (k : Key s) : List (Letter P) :=
  let alphabet := rows ((Finset.univ : Finset P).sort (· ≤ ·))
  searchReturn alphabet k (2 ^ (2 ^ s.length)) [k] [(k, [])]

def returnStream (word : List (Letter P)) : Word P :=
  if h : word = [] then fun _ _ => false else Stream'.cycle word h

/-- A construction on keys only. Non-X temporal bases have fixed known status. -/
def readOff [Fintype P] [LinearOrder P] (k : Key s) : Bool :=
  let w := returnStream (returnWord k)
  k fun c =>
    match c.val with
    | (.atom p, d) => w.get d p
    | (b, _) => finalLabel b

/-! ## Reification and completed-leaf replacement -/

def essential [DecidableEq P] (k : Key s) (c : {x // x ∈ s}) : Bool :=
  (rows s.attach).any fun ρ =>
    k (Function.update ρ c false) != k (Function.update ρ c true)

def delayed (b : Formula P) : ℕ → Formula P
  | 0 => b
  | n+1 => foldNext (delayed b n)

/-- In DNF this is the conjunction matching a row. In CNF it is the disjunction
excluding that row. Both the inner and outer folds associate to the right. -/
def rowFormula (dnf : Bool) (coords : List {c // c ∈ s})
    (ρ : {c // c ∈ s} → Bool) : Formula P :=
  coords.foldr (fun c rest =>
    let x := delayed c.val.1 c.val.2
    let literal := if ρ c == dnf then x else foldNeg x
    foldBin (if dnf then .conj else .disj) literal rest)
    (if dnf then .tt else .ff)

/-- With a known literal in every row, a matching row in DNF forces true
and an excluded row in CNF forces false under the wildcard table. The existence
of an essential temporal base on nonconstant cycles remains to be proved. -/
def represent [Fintype P] [LinearOrder P] (k : Key s) : Formula P :=
  let coords := s.attach.filter (essential k)
  if coords.isEmpty then
    if k (fun _ => false) then .tt else .ff
  else
    let dnf := readOff k
    let selected := (rows coords).filter fun ρ => k ρ == dnf
    selected.foldr (fun ρ rest =>
      foldBin (if dnf then .disj else .conj) (rowFormula dnf coords ρ) rest)
      (if dnf then .ff else .tt)

def select [Fintype P] [LinearOrder P] (ι φ : Formula P) : Formula P :=
  represent (key (support ι) φ)

def tr [LinearOrder P] (choose : Formula P → Formula P) (q : Formula P) :
    MTBDD P (Formula P) :=
  mapLeaves choose (rawTr q)

def translateWith [LinearOrder P] (ι : Formula P) (choose : Formula P → Formula P) :
    Automaton P where
  start := ι
  root := tr choose
  acc := finalLabel

def translation [Fintype P] [LinearOrder P] (ι : Formula P) : Automaton P :=
  translateWith ι (select ι)

/-- Separate experiment for the unrestricted reading of 609–623 and 1137–1144.
Look up a completed leaf in a fixed priority list of representatives. The
counterexample must establish coverage and full key equality on its reachable
leaves. The identity fallback has no general consistency guarantee. -/
def prefer [DecidableEq P] (ι : Formula P) (table : List (Formula P)) (φ : Formula P) :
    Formula P :=
  let k := key (support ι)
  (table.find? fun r => sameKey (k r) (k φ)).getD φ

end Formalization31DuretlutzCav26Ltl.Program

#programSeal Formalization31DuretlutzCav26Ltl.Program
#executableModule Formalization31DuretlutzCav26Ltl.Model.Program
