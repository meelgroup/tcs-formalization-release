import Mathlib.Computability.DFA
import Mathlib.Data.Stream.Init
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Syntactic obligations and weak automata

* main.tex 477–515 gives `Formula`, `IsB`, `IsGm`, `IsS` and `IsO`. Membership
  concerns the original syntax. `Sat` spells out the assumed LTL semantics at 479.
* Lines 401–468 give `Letter`, `Word`, `MTBDD` and `Automaton`. A diagram node is
  identified by its whole rooted subtree. Equal subtrees across all roots denote
  one node in `Automaton.nodes`. This is a mathematical DAG without storage addresses.
* Lines 519–526 and 602–623 give the start and least carrier `Automaton.Q`.
  Roots and labels have total extensions to formula syntax. Only their restrictions
  to Q are part of the automaton. Terminal closure, order and finiteness remain
  conclusions. This encoding permits reasoning directly about residual formulas.
* Lines 551–585 and 646–661 distinguish `Status` from Boolean acceptance.
  Lines 412–416 and 1435–1439 give `SameSCC` and `autLang`. DFA evaluation reads
  finite prefixes only. Büchi acceptance observes the entire sequence of endpoints.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl

universe u v

/-! ## Vocabulary -/

abbrev Letter (P : Type u) := P → Bool
abbrev Word (P : Type u) := Stream' (Letter P)

/-- The wildcard is `none`. -/
abbrev Status := Option Bool

inductive BoolOp where
  | conj | disj | imp | equiv | xor
  deriving DecidableEq

inductive Formula (P : Type u) where
  | ff | tt
  | atom (p : P)
  | neg (φ : Formula P)
  | bin (op : BoolOp) (α β : Formula P)
  | next (φ : Formula P)
  | eventually (φ : Formula P)
  | always (φ : Formula P)
  | until (α β : Formula P)
  | strongRelease (α β : Formula P)
  | weakUntil (α β : Formula P)
  | release (α β : Formula P)
  deriving DecidableEq

variable {P : Type u} {T : Type v}

inductive IsB : Formula P → Prop where
  | ff : IsB .ff
  | tt : IsB .tt
  | atom (p : P) : IsB (.atom p)
  | neg {α : Formula P} : IsB α → IsB (.neg α)
  | bin (op : BoolOp) {α β : Formula P} : IsB α → IsB β → IsB (.bin op α β)
  | next {α : Formula P} : IsB α → IsB (.next α)

mutual
  inductive IsGm : Formula P → Prop where
    | bottom {α : Formula P} : IsB α → IsGm α
    | neg {α : Formula P} : IsS α → IsGm (.neg α)
    | conj {α β : Formula P} : IsGm α → IsGm β → IsGm (.bin .conj α β)
    | disj {α β : Formula P} : IsGm α → IsGm β → IsGm (.bin .disj α β)
    | imp {α β : Formula P} : IsS α → IsGm β → IsGm (.bin .imp α β)
    | next {α : Formula P} : IsGm α → IsGm (.next α)
    | eventually {α : Formula P} : IsGm α → IsGm (.eventually α)
    | until {α β : Formula P} : IsGm α → IsGm β → IsGm (.until α β)
    | strongRelease {α β : Formula P} : IsGm α → IsGm β → IsGm (.strongRelease α β)

  inductive IsS : Formula P → Prop where
    | bottom {α : Formula P} : IsB α → IsS α
    | neg {α : Formula P} : IsGm α → IsS (.neg α)
    | conj {α β : Formula P} : IsS α → IsS β → IsS (.bin .conj α β)
    | disj {α β : Formula P} : IsS α → IsS β → IsS (.bin .disj α β)
    | imp {α β : Formula P} : IsGm α → IsS β → IsS (.bin .imp α β)
    | next {α : Formula P} : IsS α → IsS (.next α)
    | always {α : Formula P} : IsS α → IsS (.always α)
    | release {α β : Formula P} : IsS α → IsS β → IsS (.release α β)
    | weakUntil {α β : Formula P} : IsS α → IsS β → IsS (.weakUntil α β)
end

inductive IsO : Formula P → Prop where
  | guarantee {α : Formula P} : IsGm α → IsO α
  | safety {α : Formula P} : IsS α → IsO α
  | neg {α : Formula P} : IsO α → IsO (.neg α)
  | bin (op : BoolOp) {α β : Formula P} : IsO α → IsO β → IsO (.bin op α β)
  | next {α : Formula P} : IsO α → IsO (.next α)
  | until {α β : Formula P} : IsO α → IsGm β → IsO (.until α β)
  | release {α β : Formula P} : IsO α → IsS β → IsO (.release α β)
  | weakUntil {α β : Formula P} : IsS α → IsO β → IsO (.weakUntil α β)
  | strongRelease {α β : Formula P} : IsGm α → IsO β → IsO (.strongRelease α β)

def BoolOp.holds (op : BoolOp) (a b : Prop) : Prop :=
  match op with
  | .conj => a ∧ b
  | .disj => a ∨ b
  | .imp => a → b
  | .equiv => a ↔ b
  | .xor => ¬ (a ↔ b)

/-- U and W require the left operand on [i,j). M and R include j on the right. -/
def Sat : Formula P → Word P → ℕ → Prop
  | .ff, _, _ => False
  | .tt, _, _ => True
  | .atom p, w, i => w.get i p = true
  | .neg a, w, i => ¬ Sat a w i
  | .bin op a b, w, i => op.holds (Sat a w i) (Sat b w i)
  | .next a, w, i => Sat a w (i+1)
  | .eventually a, w, i => ∃ j ≥ i, Sat a w j
  | .always a, w, i => ∀ j ≥ i, Sat a w j
  | .until a b, w, i => ∃ j ≥ i, Sat b w j ∧ ∀ k, i ≤ k → k < j → Sat a w k
  | .strongRelease a b, w, i => ∃ j ≥ i, Sat a w j ∧ ∀ k, i ≤ k → k ≤ j → Sat b w k
  | .weakUntil a b, w, i =>
      (∃ j ≥ i, Sat b w j ∧ ∀ k, i ≤ k → k < j → Sat a w k) ∨ ∀ k ≥ i, Sat a w k
  | .release a b, w, i =>
      (∃ j ≥ i, Sat a w j ∧ ∀ k, i ≤ k → k ≤ j → Sat b w k) ∨ ∀ k ≥ i, Sat b w k

def formulaLang (φ : Formula P) : Set (Word P) := {w | Sat φ w 0}

/-- A tagged base (atom or unchanged non-X temporal syntax) and its X delay.
The finite ordered list used for tabulation is computed from the input in Program. -/
abbrev Coordinate (P : Type u) := Formula P × ℕ

abbrev Key {P : Type u} (s : List (Coordinate P)) :=
  ({c // c ∈ s} → Bool) → Bool

inductive MTBDD (P : Type u) (T : Type v) where
  | leaf (value : T)
  | test (p : P) (low high : MTBDD P T)

def MTBDD.eval : MTBDD P T → Letter P → T
  | .leaf t, _ => t
  | .test p l h, v => if v p then h.eval v else l.eval v

def MTBDD.ordered [LinearOrder P] (above : P → Prop) : MTBDD P T → Prop
  | .leaf _ => True
  | .test p l h => above p ∧ l.ordered (p < ·) ∧ h.ordered (p < ·)

def MTBDD.subtrees : MTBDD P T → Set (MTBDD P T)
  | .leaf t => {.leaf t}
  | .test p l h => insert (.test p l h) (l.subtrees ∪ h.subtrees)

structure Automaton (P : Type u) where
  start : Formula P
  root : Formula P → MTBDD P (Formula P)
  acc : Formula P → Bool

namespace Automaton

variable (D : Automaton P)

def edge (q r : Formula P) : Prop := ∃ v, (D.root q).eval v = r

def Q : Set (Formula P) := {q | Relation.ReflTransGen D.edge D.start q}

def nodes : Set (MTBDD P (Formula P)) := {t | ∃ q ∈ D.Q, t ∈ (D.root q).subtrees}

def asDFA : DFA (Letter P) (Formula P) where
  start := D.start
  step q := (D.root q).eval
  accept := {q | D.acc q = true}

end Automaton

def SameSCC (D : Automaton P) (q r : Formula P) : Prop :=
  Relation.ReflTransGen D.edge q r ∧ Relation.ReflTransGen D.edge r q

/-- All stored terminals must be states, even before proving path realizability. -/
def IsMTDBA [LinearOrder P] (D : Automaton P) : Prop :=
  Finite P ∧ D.Q.Finite ∧ D.start ∈ D.Q ∧ D.nodes.Finite ∧
  (∀ r, .leaf r ∈ D.nodes → r ∈ D.Q) ∧
  ∀ q ∈ D.Q, IsO q ∧ (D.root q).ordered (fun _ => True) ∧
    ∀ v, ∃! r, r ∈ D.Q ∧ (D.root q).eval v = r

/-! ## The quantity -/

def IsMTDWA [LinearOrder P] (D : Automaton P) : Prop :=
  IsMTDBA D ∧ ∀ q ∈ D.Q, ∀ r ∈ D.Q, SameSCC D q r → D.acc q = D.acc r

/-- State n is observed before letter n, including the empty prefix at n = 0. -/
def autLang (D : Automaton P) : Set (Word P) :=
  {w | ∀ N : ℕ, ∃ n ≥ N, D.acc (D.asDFA.eval (w.take n)) = true}

end Formalization31DuretlutzCav26Ltl
