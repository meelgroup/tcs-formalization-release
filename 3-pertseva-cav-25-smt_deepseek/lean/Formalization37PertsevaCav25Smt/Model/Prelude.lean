import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Prelude: vocabulary and the target quantity

This file defines the mathematical vocabulary used by the audit surface of the
soundness theorem for the Pertseva–Cav paradox SMT calculus.  It contains only
definitions (no lemmas and no proofs).

The representation follows the restatement:

* variables `X`, valuations `σ : X → ℤ`, and integer polynomials
  `MvPolynomial X ℤ`;
* integer intervals with endpoints in `WithBot ℤ` and `WithTop ℤ`;
* coefficient reduction `Int.smod` and its polynomial-level extension
  `simplify`;
* concrete interval arithmetic `calcBds` on the canonical polynomial
  representation;
* configurations, their validity and semantics;
* the nondeterministic transition relation `RuleStep` and the inductive predicate
  `ClosedTree`.

The single property the theorem is about, `Satisfiable`, is defined in the
second section.
-/

namespace Formalization37PertsevaCav25Smt

/-! ## Vocabulary -/

/-- An integer valuation of the variables `X`. -/
abbrev Valuation (X : Type) := X → ℤ

/-- A closed integer interval whose endpoints may be infinite.
`lo : WithBot ℤ` is the lower endpoint (`⊥` is `-∞`) and
`hi : WithTop ℤ` is the upper endpoint (`⊤` is `+∞`). -/
structure Interval where
  lo : WithBot ℤ
  hi : WithTop ℤ

namespace Interval

/-- Membership of an integer in an interval. -/
def contains (I : Interval) (v : ℤ) : Prop :=
  I.lo ≤ (v : WithBot ℤ) ∧ (v : WithTop ℤ) ≤ I.hi

/-- A closed finite interval `[lo, hi]`. -/
def closed (lo hi : ℤ) : Interval :=
  { lo := (lo : WithBot ℤ), hi := (hi : WithTop ℤ) }

/-- The singleton interval `{c}`. -/
def point (c : ℤ) : Interval := closed c c

/-- The interval `[0, 0]`. -/
def zero : Interval := closed 0 0

/-- The interval `[1, 1]`. -/
def one : Interval := closed 1 1

/-- Interval inclusion, read from the endpoints. -/
def subset (I J : Interval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- An interval is empty when it contains no integer. -/
def isEmpty (I : Interval) : Prop :=
  ∀ v : ℤ, ¬ I.contains v

/-- Intersection of two intervals. -/
def inter (I J : Interval) : Interval :=
  { lo := max I.lo J.lo, hi := min I.hi J.hi }

/-- Addition of lower endpoints in `WithBot ℤ` (`⊥` is `-∞`). -/
def addBot : WithBot ℤ → WithBot ℤ → WithBot ℤ
  | none, _ => none
  | _, none => none
  | some x, some y => some (x + y)

/-- Addition of upper endpoints in `WithTop ℤ` (`⊤` is `+∞`). -/
def addTop : WithTop ℤ → WithTop ℤ → WithTop ℤ
  | none, _ => none
  | _, none => none
  | some x, some y => some (x + y)

/-- Interval addition. -/
def add (I J : Interval) : Interval :=
  { lo := addBot I.lo J.lo, hi := addTop I.hi J.hi }

/-- Negation of an upper endpoint, landing in lower endpoints. -/
def negTop : WithTop ℤ → WithBot ℤ
  | none => none
  | some x => some (-x)

/-- Negation of a lower endpoint, landing in upper endpoints. -/
def negBot : WithBot ℤ → WithTop ℤ
  | none => none
  | some x => some (-x)

/-- Interval negation. -/
def neg (I : Interval) : Interval :=
  { lo := negTop I.hi, hi := negBot I.lo }

/-- Extended integers with both `-∞` and `+∞`, used internally for the four
corner products of interval multiplication. -/
abbrev ExtInt := WithTop (WithBot ℤ)

/-- Embed a lower endpoint into `ExtInt`. -/
def extOfBot : WithBot ℤ → ExtInt
  | none => some none
  | some z => some (some z)

/-- Embed an upper endpoint into `ExtInt`. -/
def extOfTop : WithTop ℤ → ExtInt
  | none => none
  | some z => some (some z)

/-- Project an extended integer to a lower endpoint.  The impossible/infinite
fallback `+∞ ↦ -∞` is conservative for a lower bound. -/
def botOfExt : ExtInt → WithBot ℤ
  | none => none
  | some none => none
  | some (some z) => some z

/-- Project an extended integer to an upper endpoint.  The impossible/infinite
fallback `-∞ ↦ +∞` is conservative for an upper bound. -/
def topOfExt : ExtInt → WithTop ℤ
  | none => none
  | some none => none
  | some (some z) => some z

/-- Multiplication of extended integers, with the standard interval-arithmetic
convention `0 · (±∞) = 0`. -/
def extMul : ExtInt → ExtInt → ExtInt
  | some (some 0), _ => some (some 0)
  | _, some (some 0) => some (some 0)
  | none, none => none
  | none, some none => some none
  | some none, none => some none
  | some none, some none => none
  | none, some (some z) => if 0 ≤ z then none else some none
  | some none, some (some z) => if 0 ≤ z then some none else none
  | some (some z), none => if 0 ≤ z then none else some none
  | some (some z), some none => if 0 ≤ z then some none else none
  | some (some x), some (some y) => some (some (x * y))

/-- Interval multiplication by the four-corner rule. -/
def mul (I J : Interval) : Interval :=
  let a := extOfBot I.lo
  let b := extOfTop I.hi
  let c := extOfBot J.lo
  let d := extOfTop J.hi
  let p₁ := extMul a c
  let p₂ := extMul a d
  let p₃ := extMul b c
  let p₄ := extMul b d
  { lo := botOfExt (min (min p₁ p₂) (min p₃ p₄)),
    hi := topOfExt (max (max p₁ p₂) (max p₃ p₄)) }

/-- Nonnegative power of an interval. -/
def pow (I : Interval) : ℕ → Interval
  | 0 => one
  | k + 1 => mul (pow I k) I

/-- Outward integer hull of division by a positive natural number: for `I`
enclosing possible values `v`, `divPos m I` encloses all integers `x` with
`v = m * x`.  Floor/ceiling are rounded outward. -/
def divPos (m : ℕ) (I : Interval) : Interval :=
  { lo := match I.lo with
      | none => none
      | some k => some (-((-k).fdiv (m : ℤ))),
    hi := match I.hi with
      | none => none
      | some k => some (k.fdiv (m : ℤ)) }

/-- Outward integer hull for the solutions `x` of `a * x + v = 0` when `v` lies
in `I`.  For `a ≠ 0`, it computes `-I / a`; the `a = 0` fallback is unreachable
under the `ConstrBds` premise. -/
def divBy (a : ℤ) (I : Interval) : Interval :=
  if a = 0 then I
  else
    let K := if 0 < a then neg I else I
    divPos a.natAbs K

end Interval

/-- A valuation respects a bounds map `B` when every coordinate lies in its
interval. -/
def InBounds {X : Type} (B : X → Interval) (sigma : Valuation X) : Prop :=
  ∀ x : X, (B x).contains (sigma x)

/-- Reduction of an integer polynomial modulo `n` by casting coefficients to
`ZMod n`. -/
noncomputable def toMod {X : Type} (n : ℕ) :
    MvPolynomial X ℤ →+* MvPolynomial X (ZMod n) :=
  MvPolynomial.map (Int.castRingHom (ZMod n))

/-- Evaluation of an integer polynomial at an integer valuation, with the result
reduced modulo `n`. -/
noncomputable def evalMod {X : Type} (n : ℕ) (sigma : Valuation X)
    (p : MvPolynomial X ℤ) : ZMod n :=
  MvPolynomial.eval₂ (Int.castRingHom (ZMod n))
    (fun x => (sigma x : ZMod n)) p

/-- The ideal `I_∞(S)` of `ℤ[X]` generated by `S`. -/
noncomputable def IInf {X : Type} (S : Set (MvPolynomial X ℤ)) :
    Ideal (MvPolynomial X ℤ) :=
  Ideal.span S

/-- The ideal `I_n(S)` of `(ℤ/nℤ)[X]` generated by the reductions of `S`. -/
noncomputable def IMod {X : Type} (n : ℕ) (S : Set (MvPolynomial X ℤ)) :
    Ideal (MvPolynomial X (ZMod n)) :=
  Ideal.span (toMod n '' S)

namespace Int

/-- Signed residue modulo `n` with the paper's midpoint tie rule: take the
nonnegative residue `r = a mod n` when `2r ≤ n`, otherwise `r - n`. -/
def smod (n : ℕ) (a : ℤ) : ℤ :=
  let r := a % (n : ℤ)
  if 2 * r ≤ (n : ℤ) then r else r - (n : ℤ)

end Int

/-- Pointwise function update at one argument, using classical decidable equality
(no computable equality assumption on the variable type is needed). -/
noncomputable def setAt {α β : Type} (f : α → β) (a : α) (b : β) : α → β :=
  letI := Classical.decEq α
  Function.update f a b

/-- Coefficientwise signed reduction of a polynomial modulo `n`. -/
noncomputable def simplify {X : Type} (n : ℕ)
    (p : MvPolynomial X ℤ) : MvPolynomial X ℤ :=
  p.support.sum fun m =>
    MvPolynomial.monomial m (Int.smod n (p.coeff m))

/-- The canonical interval computation for `CalcBds`: for each monomial of the
polynomial, multiply the coefficient singleton by the products of the variable
interval powers, and sum the term intervals.  It is a concrete function on the
canonical polynomial representation, and its soundness is a proof obligation. -/
noncomputable def calcBds {X : Type} (B : X → Interval)
    (p : MvPolynomial X ℤ) : Interval :=
  p.support.toList.foldr
    (fun m acc =>
      Interval.add
        (Interval.mul (Interval.point (p.coeff m))
          (m.support.toList.foldr
            (fun x acc' => Interval.mul ((B x).pow (m x)) acc')
            Interval.one))
        acc)
    Interval.zero

/-- A configuration of the calculus: a bounds map, integer equality and
disequality subsystems, a finite set of active moduli, and for each modulus the
modular equality and disequality subsystems. -/
structure Config (X : Type) where
  B : X → Interval
  intEqs : Set (MvPolynomial X ℤ)
  intNEqs : Set (MvPolynomial X ℤ)
  moduli : Finset ℕ
  eqs : ℕ → Set (MvPolynomial X ℤ)
  neqs : ℕ → Set (MvPolynomial X ℤ)

/-- A valid configuration: all active moduli are at least `2`, and inactive
moduli carry no constraints. -/
def ValidConfig {X : Type} (C : Config X) : Prop :=
  (∀ n ∈ C.moduli, 2 ≤ n) ∧
  (∀ n ∉ C.moduli, C.eqs n = ∅ ∧ C.neqs n = ∅)

/-- An integer valuation satisfies a configuration when it respects the bounds,
satisfies all integer equalities and disequalities, and for every active modulus
satisfies all modular equalities and disequalities. -/
def Satisfies {X : Type} (C : Config X) (sigma : Valuation X) : Prop :=
  InBounds C.B sigma ∧
  (∀ p ∈ C.intEqs, MvPolynomial.eval sigma p = 0) ∧
  (∀ p ∈ C.intNEqs, MvPolynomial.eval sigma p ≠ 0) ∧
  (∀ n ∈ C.moduli, ∀ p ∈ C.eqs n, evalMod n sigma p = 0) ∧
  (∀ n ∈ C.moduli, ∀ p ∈ C.neqs n, evalMod n sigma p ≠ 0)

/-- A node of a derivation tree is either the distinguished unsatisfiable state
or a configuration. -/
inductive Node (X : Type) where
  | unsat : Node X
  | config : Config X → Node X

/-- The nondeterministic transition relation of the active calculus.  Each
constructor records one displayed rule with all soundness-relevant premises;
branching rules return their alternatives as children.  Non-redundancy is not
imposed: proving soundness for the larger class of all rule applications covers
the paper's non-redundant trees as well. -/
inductive RuleStep {X : Type} : Config X → List (Node X) → Prop where
  /-- UnsatOne: `1` lies in the integer ideal or in the ideal of an active
  modular equality subsystem. -/
  | UnsatOne {C : Config X}
      (h : (1 : MvPolynomial X ℤ) ∈ IInf C.intEqs ∨
        ∃ n ∈ C.moduli,
          (1 : MvPolynomial X (ZMod n)) ∈ IMod n (C.eqs n)) :
      RuleStep C [Node.unsat]

  /-- UnsatDiseq: a disequality is entailed by the equality subsystem at the
  same (integer or modular) level. -/
  | UnsatDiseq {C : Config X}
      (h : (∃ p ∈ C.intNEqs, p ∈ IInf C.intEqs) ∨
        (∃ n ∈ C.moduli, ∃ p ∈ C.neqs n,
          toMod n p ∈ IMod n (C.eqs n))) :
      RuleStep C [Node.unsat]

  /-- UnsatBds: some variable has an empty bounds interval. -/
  | UnsatBds {C : Config X} (x : X) (h : (C.B x).isEmpty) :
      RuleStep C [Node.unsat]

  /-- ConstrBds: a polynomial equality `p = a * x + q` in `I_∞(R_∞^approx)`,
  with `a ≠ 0` and `x` absent from `q`, intersects `B(x)` with the outward-sound
  hull for `-q / a`. -/
  | ConstrBds {C : Config X} {x : X} {p q : MvPolynomial X ℤ} {a : ℤ}
      (hp : p ∈ IInf C.intEqs)
      (hdec : p = MvPolynomial.C a * MvPolynomial.X x + q)
      (ha : a ≠ 0)
      (hx : x ∉ q.vars) :
      RuleStep C
        [Node.config
          { C with
            B := setAt C.B x
              (Interval.inter (C.B x) (Interval.divBy a (calcBds C.B q))) }]

  /-- InfEq: a variable whose finite interval is a singleton `{c}` may have
  `x - c` added to the integer equality subsystem. -/
  | InfEq {C : Config X} {x : X} {c : ℤ}
      (h : C.B x = Interval.closed c c) :
      RuleStep C
        [Node.config
          { C with
            intEqs := insert (MvPolynomial.X x - MvPolynomial.C c) C.intEqs }]

  /-- LiftEq: a modular equality whose polynomials lie in the integer ideal and
  whose interval computation lies in `[1 - n, n - 1]` lifts to an integer
  equality. -/
  | LiftEq {C : Config X} {n : ℕ} {p : MvPolynomial X ℤ}
      (hn : n ∈ C.moduli)
      (hideal : toMod n p ∈ IMod n (C.eqs n))
      (hbds : Interval.subset (calcBds C.B p)
        (Interval.closed (1 - (n : ℤ)) ((n : ℤ) - 1))) :
      RuleStep C
        [Node.config { C with intEqs := insert p C.intEqs }]

  /-- LiftDiseq: an active modular disequality lifts to an integer disequality. -/
  | LiftDiseq {C : Config X} {n : ℕ} {p : MvPolynomial X ℤ}
      (hn : n ∈ C.moduli)
      (hp : p ∈ C.neqs n) :
      RuleStep C
        [Node.config { C with intNEqs := insert p C.intNEqs }]

  /-- LowerEq: an integer-ideal equality lowers to `simplify n p` in an active
  modular equality subsystem. -/
  | LowerEq {C : Config X} {n : ℕ} {p : MvPolynomial X ℤ}
      (hn : n ∈ C.moduli)
      (hp : p ∈ IInf C.intEqs) :
      RuleStep C
        [Node.config
          { C with
            eqs := setAt C.eqs n (insert (simplify n p) (C.eqs n)) }]

  /-- LowerDiseq: an integer disequality with interval bound in `[1 - n, n - 1]`
  lowers to `simplify n p` in an active modular disequality subsystem. -/
  | LowerDiseq {C : Config X} {n : ℕ} {p : MvPolynomial X ℤ}
      (hn : n ∈ C.moduli)
      (hp : p ∈ C.intNEqs)
      (hbds : Interval.subset (calcBds C.B p)
        (Interval.closed (1 - (n : ℤ)) ((n : ℤ) - 1))) :
      RuleStep C
        [Node.config
          { C with
            neqs := setAt C.neqs n
              (insert (simplify n p) (C.neqs n)) }]

  /-- RngLift: a modular equality bounded in `[1 - 2n, 2n - 1]` but not in
  `[1 - n, n - 1]` branches into the three integer equalities `p - n`, `p`, and
  `p + n`. -/
  | RngLift {C : Config X} {n : ℕ} {p : MvPolynomial X ℤ}
      (hn : n ∈ C.moduli)
      (hideal : toMod n p ∈ IMod n (C.eqs n))
      (hbds : Interval.subset (calcBds C.B p)
        (Interval.closed (1 - 2 * (n : ℤ)) (2 * (n : ℤ) - 1)))
      (hnarrow : ¬ Interval.subset (calcBds C.B p)
        (Interval.closed (1 - (n : ℤ)) ((n : ℤ) - 1))) :
      RuleStep C
        [Node.config
            { C with
              intEqs := insert (p - MvPolynomial.C (n : ℤ)) C.intEqs },
          Node.config { C with intEqs := insert p C.intEqs },
          Node.config
            { C with
              intEqs := insert (p + MvPolynomial.C (n : ℤ)) C.intEqs }]

  /-- PrimeSqr: for prime active `n`, a polynomial `s` with `s^2 - s` in the
  modular equality ideal branches into adding `s` or `s - 1` to that subsystem. -/
  | PrimeSqr {C : Config X} {n : ℕ} {s : MvPolynomial X ℤ}
      (hn : n ∈ C.moduli)
      (hprime : Nat.Prime n)
      (hideal : toMod n (s ^ 2 - s) ∈ IMod n (C.eqs n)) :
      RuleStep C
        [Node.config
            { C with
              eqs := setAt C.eqs n (insert s (C.eqs n)) },
          Node.config
            { C with
              eqs := setAt C.eqs n (insert (s - 1) (C.eqs n)) }]

/-- A closed derivation tree: leaves are the distinguished `unsat` node, and an
internal node is a configuration whose children are the result of one enabled
rule application and are all closed.  The predicate is inductive, so the tree is
finite without assuming the termination theorem. -/
inductive ClosedTree {X : Type} : Node X → Prop where
  | unsat : ClosedTree Node.unsat
  | step {C : Config X} {children : List (Node X)} :
      RuleStep C children →
      (∀ d ∈ children, ClosedTree d) →
      ClosedTree (Node.config C)

/-! ## The quantity -/

/-- A configuration is satisfiable in `T_Int` when some integer valuation
satisfies its bounds, integer constraints, and active modular constraints.  The
soundness theorem states that a closed derivation tree implies this predicate is
false. -/
def Satisfiable {X : Type} (C : Config X) : Prop :=
  ∃ sigma : Valuation X, Satisfies C sigma

end Formalization37PertsevaCav25Smt
