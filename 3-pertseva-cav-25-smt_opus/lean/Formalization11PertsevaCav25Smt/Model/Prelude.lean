import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# The refutation calculus of Figure `fig:calculus`, and what it is about

The soundness theorem (`thm:soundness`, correctness.tex:13) is a statement
about *derivation trees* of a nondeterministic rule calculus whose nodes are
*configurations*. Nothing is executed and nothing is charged: the calculus is
vocabulary, and the theorem is a correctness claim over every tree it admits.

The file has two parts.

* **Vocabulary** — QF_MIA expressions, the polynomial operator `⟦·⟧`,
  `mod`/`smod`/`simp_n`, extended-integer bounds and interval arithmetic
  (`CalcBds`), ideal membership `I_n`, configurations, the eleven rules, and
  derivation trees.
* **The quantity** — satisfiability in `T_Int` of a configuration (resp. a node).

Model readings that the paper leaves open are recorded at the declaration they
affect; they are summarised here.

* Moduli are integers `≥ 2` (dp.tex:214 creates subsystems only for "integer
  constants greater than 1"). This is the field `Config.mods_ge_two`. The figure
  caption admits `n ∈ ℤ⁺_∞`, which includes `1`; at `n = 1`, `ℤ_1[X]` is the
  zero ring and UnsatOne would close satisfiable configurations.
* Bounds are pairs of extended integers in `WithBot (WithTop ℤ)`; this admits
  `lower = +∞` and `upper = -∞`, a superset of the paper's
  `{-∞} ∪ ℤ` / `ℤ ∪ {+∞}` (dp.tex:208-210) that only adds empty intervals.
* `CalcBds` (dp.tex:225, "standard interval arithmetic", no definition in the
  published text) is structural interval arithmetic on the expression syntax,
  with sign-aware extended products and `0 · (±∞) = 0`.
* ConstrBds's `-(1/a) · CalcBds(B, e')` has rational endpoints; it is rounded
  inward to integers (`Bound.negDivRound`), which keeps exactly the same set of
  integers. The rule requires `a ≠ 0` (undefined otherwise).
* `simp_n` ("replace every constant `c` by `c smod n` and simplify", dp.tex:187)
  is the relation `IsSimp`: the result has the same image in `ℤ_n[X]` as the
  constant-replaced expression, whatever "simplifying" does.
* Interval containment `CalcBds(B,e) ⊆ [l,u]` is set inclusion over `ℤ`.
-/

namespace Formalization11PertsevaCav25Smt

/-! ## Vocabulary -/

/-! ### Expressions and `⟦·⟧` -/

/-- QF_MIA expressions over the integer variables `x_0, …, x_{k-1}`
(grammar `Exp → (Exp Op Exp) | Var | Int`, `Op ∈ {×, +, -}`,
float/fig/fragment.tex:35-36). They are syntax: the subsystems `R` hold
expressions, and the side conditions `e ∉ R^≉_∞`, `x_i ∉ e'` are syntactic. -/
inductive Expr (k : ℕ) where
  /-- An integer constant. -/
  | const : ℤ → Expr k
  /-- A variable `x_i`. -/
  | var : Fin k → Expr k
  /-- `(e + f)`. -/
  | add : Expr k → Expr k → Expr k
  /-- `(e - f)`. -/
  | sub : Expr k → Expr k → Expr k
  /-- `(e × f)`. -/
  | mul : Expr k → Expr k → Expr k
  deriving DecidableEq

namespace Expr

variable {k : ℕ}

/-- The value of an expression under an integer assignment: the standard
`T_Int` interpretation of constants, `+`, `-` and `×`. -/
def eval (a : Fin k → ℤ) : Expr k → ℤ
  | const c => c
  | var i => a i
  | add e f => e.eval a + f.eval a
  | sub e f => e.eval a - f.eval a
  | mul e f => e.eval a * f.eval a

/-- `⟦e⟧`: the polynomial of `ℤ[X_0, …, X_{k-1}]` denoted by `e`, obtained by
distributing and combining like terms (fragment.tex:52). In `MvPolynomial` the
normal form is automatic. -/
noncomputable def toPoly : Expr k → MvPolynomial (Fin k) ℤ
  | const c => MvPolynomial.C c
  | var i => MvPolynomial.X i
  | add e f => e.toPoly + f.toPoly
  | sub e f => e.toPoly - f.toPoly
  | mul e f => e.toPoly * f.toPoly

/-- The variables occurring syntactically in an expression (used by the
ConstrBds side condition `x_i ∉ e'`). -/
def vars : Expr k → Finset (Fin k)
  | const _ => ∅
  | var i => {i}
  | add e f => e.vars ∪ f.vars
  | sub e f => e.vars ∪ f.vars
  | mul e f => e.vars ∪ f.vars

end Expr

/-! ### Moduli, `smod` and `simp_n` -/

/-- Index `n ∈ ℤ⁺_∞` of a subsystem: `none` is `∞` (plain integer
constraints), `some n` is the modulus `n` (bg.tex:48, dp.tex:195-207). -/
abbrev ModIdx := Option ℕ

/-- `a smod n` (bg.tex:80-81): `a mod n` if `a mod n ≤ n/2`, else
`(a mod n) - n`. Here `mod` is the SMT-LIB (Euclidean, nonnegative) remainder
`Int.emod`, and `r ≤ n/2` over the rationals is `2r ≤ n` for integer `r`. -/
def smod (a : ℤ) (n : ℕ) : ℤ :=
  if 2 * (a % (n : ℤ)) ≤ (n : ℤ) then a % (n : ℤ) else a % (n : ℤ) - (n : ℤ)

/-- The constant-replacement part of `simp_n` (dp.tex:187): every integer
constant `c` of `e` becomes `c smod n`. -/
def simpConst {k : ℕ} (n : ℕ) : Expr k → Expr k
  | .const c => .const (smod c n)
  | .var i => .var i
  | .add e f => .add (simpConst n e) (simpConst n f)
  | .sub e f => .sub (simpConst n e) (simpConst n f)
  | .mul e f => .mul (simpConst n e) (simpConst n f)

/-- `s` is a `simp_n(e)`: the result of replacing every constant `c` of `e` by
`c smod n` "and simplifying" (dp.tex:187).

*Model reading.* The simplification step is unspecified in the paper. It is
read as any rewriting that preserves the polynomial modulo `n`: `s` and
`simpConst n e` have the same image in `ℤ_n[X]`. This admits every reading of
"simplifying" (plain normalisation in `ℤ[X]`, or also reducing coefficients
mod `n`), so the calculus only gains trees. -/
def IsSimp {k : ℕ} (n : ℕ) (e s : Expr k) : Prop :=
  MvPolynomial.map (Int.castRingHom (ZMod n)) s.toPoly =
    MvPolynomial.map (Int.castRingHom (ZMod n)) (simpConst n e).toPoly

/-! ### Extended integers, bounds and `CalcBds` -/

/-- Extended integers `-∞ < ℤ < +∞`, the endpoints of a bound. Mathlib's
`WithBot (WithTop ℤ)` (the integer analogue of `EReal`) supplies the order, `max`,
`min` and `+` (with `⊥ + x = ⊥`). -/
abbrev XInt := WithBot (WithTop ℤ)

/-- A finite endpoint `z ∈ ℤ` as an extended integer. -/
@[coe] def XInt.fin (z : ℤ) : XInt := WithBot.some (WithTop.some z)

instance : Coe ℤ XInt := ⟨XInt.fin⟩

/-- Negation of an extended integer: `-(-∞) = +∞`, `-(+∞) = -∞`. -/
def XInt.neg : XInt → XInt
  | ⊥ => ⊤
  | ⊤ => ⊥
  | (z : ℤ) => ((-z : ℤ) : XInt)

/-- Sign-aware product of extended integers, with `0 · (±∞) = (±∞) · 0 = 0`
(the convention of Mathlib's `EReal.mul`). It is the product used by interval
arithmetic in `calcBds`. -/
def XInt.mul : XInt → XInt → XInt
  | ⊥, ⊥ => ⊤
  | ⊥, ⊤ => ⊥
  | ⊥, (y : ℤ) => if 0 < y then ⊥ else if y = 0 then ((0 : ℤ) : XInt) else ⊤
  | ⊤, ⊥ => ⊥
  | ⊤, ⊤ => ⊤
  | ⊤, (y : ℤ) => if 0 < y then ⊤ else if y = 0 then ((0 : ℤ) : XInt) else ⊥
  | (x : ℤ), ⊤ => if 0 < x then ⊤ else if x = 0 then ((0 : ℤ) : XInt) else ⊥
  | (x : ℤ), ⊥ => if 0 < x then ⊥ else if x = 0 then ((0 : ℤ) : XInt) else ⊤
  | (x : ℤ), (y : ℤ) => ((x * y : ℤ) : XInt)

/-- The bound of a variable or an expression: the inclusive interval
`(lo, hi)`, with `B(x)_1 = lo` and `B(x)_2 = hi` (bg.tex:59-69, dp.tex:208-210).

*Domain.* The paper has `lo ∈ {-∞} ∪ ℤ` and `hi ∈ ℤ ∪ {+∞}`; this type also
admits `lo = +∞` and `hi = -∞`, which only adds empty intervals. -/
structure Bound where
  /-- The lower endpoint `B(x)_1`. -/
  lo : XInt
  /-- The upper endpoint `B(x)_2`. -/
  hi : XInt

namespace Bound

/-- `v ∈ (lo, hi)`: `lo ≤ v ≤ hi`, an infinite endpoint imposing no constraint. -/
def Mem (b : Bound) (v : ℤ) : Prop := b.lo ≤ (v : XInt) ∧ (v : XInt) ≤ b.hi

/-- Interval intersection `(a, b) ∩ (c, d) = (max a c, min b d)` (bg.tex:61). -/
def inter (b c : Bound) : Bound := ⟨max b.lo c.lo, min b.hi c.hi⟩

/-- Interval containment `b ⊆ [l, u]`, read as inclusion of the integer sets:
every integer of `b` lies in `[l, u]` (vacuous when `b` is empty). -/
def SubsetIcc (b : Bound) (l u : ℤ) : Prop := ∀ v : ℤ, b.Mem v → l ≤ v ∧ v ≤ u

/-- Interval sum `(lo f + lo g, hi f + hi g)`. -/
def add (b c : Bound) : Bound := ⟨b.lo + c.lo, b.hi + c.hi⟩

/-- Interval difference `(lo f - hi g, hi f - lo g)`. -/
def sub (b c : Bound) : Bound := ⟨b.lo + c.hi.neg, b.hi + c.lo.neg⟩

/-- Interval product: the `min` and `max` of the four sign-aware endpoint
products. -/
def mul (b c : Bound) : Bound :=
  ⟨min (min (b.lo.mul c.lo) (b.lo.mul c.hi)) (min (b.hi.mul c.lo) (b.hi.mul c.hi)),
   max (max (b.lo.mul c.lo) (b.lo.mul c.hi)) (max (b.hi.mul c.lo) (b.hi.mul c.hi))⟩

end Bound

/-- `CalcBds(B, e)` (dp.tex:225): an interval containing the value of `e` at every
assignment permitted by `B`, computed by standard interval arithmetic on the
syntax of `e`: a constant `c` gives `[c, c]`, a variable `x` gives `B(x)`, and
`+`, `-`, `×` act on intervals (earlier draft dp.tex:1065-1080).

*Model reading.* The published text gives no definition. Its soundness
(`∀ a ∈ B, e(a) ∈ CalcBds(B, e)`) is a proof obligation, not an assumption. -/
def calcBds {k : ℕ} (B : Fin k → Bound) : Expr k → Bound
  | .const c => ⟨(c : XInt), (c : XInt)⟩
  | .var i => B i
  | .add e f => (calcBds B e).add (calcBds B f)
  | .sub e f => (calcBds B e).sub (calcBds B f)
  | .mul e f => (calcBds B e).mul (calcBds B f)

/-- The extended endpoint `-v / a` for `a ≠ 0`, with a finite value rounded to an
integer by `round` (`Int.ceil` or `Int.floor` over `ℚ`). Infinite endpoints stay
infinite, with the sign flipped when `-1/a < 0`, i.e. when `a > 0`. -/
def XInt.negDiv (round : ℚ → ℤ) (a : ℤ) : XInt → XInt
  | ⊥ => if 0 < a then ⊤ else ⊥
  | ⊤ => if 0 < a then ⊥ else ⊤
  | (v : ℤ) => ((round ((-(v : ℚ)) / (a : ℚ)) : ℤ) : XInt)

/-- The interval `-(1/a) · I` for `a ≠ 0`, rounded inward to integer endpoints
(ConstrBds, float/calculus/calculus_new.tex:55-61). For `I = [l, u]`:
`a > 0` gives `[⌈-u/a⌉, ⌊-l/a⌋]` and `a < 0` gives `[⌈-l/a⌉, ⌊-u/a⌋]`.

*Model reading.* The paper's `-(1/a) · CalcBds(B, e')` has rational endpoints
while bounds have integer endpoints (dp.tex:208-210). Inward rounding keeps
exactly the integers of the rational interval. -/
def Bound.negDivRound (I : Bound) (a : ℤ) : Bound :=
  if 0 < a then ⟨I.hi.negDiv Int.ceil a, I.lo.negDiv Int.floor a⟩
  else ⟨I.lo.negDiv Int.ceil a, I.hi.negDiv Int.floor a⟩

/-! ### Ideal membership `⟦e⟧ ∈ I_n(⟦R⟧)` -/

/-- `p ∈ I_n(⟦R⟧)` (bg.tex:146-153): the ideal generated by `⟦R⟧` with multipliers
in `ℤ[X]` for `n = ∞`, and in `ℤ_n[X]` for a modulus `n` — read as membership of
the image of `p` in `(ZMod n)[X]` in the span of the images of `⟦R⟧`. -/
noncomputable def InIdeal {k : ℕ} : ModIdx → Finset (Expr k) → MvPolynomial (Fin k) ℤ → Prop
  | none, R, p => p ∈ Ideal.span (Expr.toPoly '' (R : Set (Expr k)))
  | some n, R, p =>
      MvPolynomial.map (Int.castRingHom (ZMod n)) p ∈
        Ideal.span ((fun e => MvPolynomial.map (Int.castRingHom (ZMod n)) e.toPoly) ''
          (R : Set (Expr k)))

/-! ### Configurations and nodes -/

/-- A configuration `(B, R^≈_∞, R^≉_∞, R^≈_{n_1}, R^≉_{n_1}, …, R^≈_{n_m}, R^≉_{n_m})`
(dp.tex:214, 329-334). `mods = {n_1, …, n_m}` are the moduli of the configuration;
`eqs n` is `R^≈_n` and `neqs n` is `R^≉_n` (`n = none` is `∞`). Entries at a
modulus outside `mods` are not part of the configuration: the semantics ignores
them and every finite-modulus rule requires `n ∈ mods`.

`mods_ge_two` is the paper's own restriction: subsystems exist only for
"integer constants greater than 1" (dp.tex:214). It is needed: at `n = 1`,
UnsatOne is unsound. -/
structure Config (k : ℕ) where
  /-- The bounds `B`. -/
  B : Fin k → Bound
  /-- The moduli `n_1, …, n_m`. -/
  mods : Finset ℕ
  /-- Every modulus is an integer greater than `1` (dp.tex:214). -/
  mods_ge_two : ∀ n ∈ mods, 2 ≤ n
  /-- `R^≈_n`: expressions `e` representing `e ≈ 0` (`n = ∞`) or `e mod n ≈ 0`. -/
  eqs : ModIdx → Finset (Expr k)
  /-- `R^≉_n`: expressions `e` representing `e ≉ 0` (`n = ∞`) or `e mod n ≉ 0`. -/
  neqs : ModIdx → Finset (Expr k)

namespace Config

variable {k : ℕ}

/-- The guarded assignment `R^≈_n := R^≈_n, e`; every other component unchanged. -/
def addEq (C : Config k) (n : ModIdx) (e : Expr k) : Config k :=
  { C with eqs := Function.update C.eqs n (insert e (C.eqs n)) }

/-- The guarded assignment `R^≉_n := R^≉_n, e`; every other component unchanged. -/
def addNeq (C : Config k) (n : ModIdx) (e : Expr k) : Config k :=
  { C with neqs := Function.update C.neqs n (insert e (C.neqs n)) }

end Config

/-- A node of a derivation tree: the distinguished configuration `unsat`, or a
tuple configuration (dp.tex:339-348). -/
inductive Node (k : ℕ) where
  /-- The configuration `unsat`. -/
  | unsat : Node k
  /-- A configuration other than `unsat`. -/
  | conf : Config k → Node k

/-! ### The eleven rules (Figure `fig:calculus`, float/calculus/calculus_new.tex) -/

/-- `StepWith bounds C children`: `children` is the ordered list of conclusions of one
application to the configuration `C` of one of the eleven rules of
Figure `fig:calculus`, with every premise of the rule holding in `C`.
No rule applies to `unsat`. The paper's non-redundancy requirement
(dp.tex:343-348) is deliberately not imposed; every rule keeps its own printed
"not already present" premises.

All interval endpoints are computed in `ℤ` (`(1 : ℤ) - n`, never `ℕ`
subtraction), and every finite-modulus rule requires `n ∈ C.mods`. -/
inductive StepWith {k : ℕ} (bounds : (Fin k → Bound) → Expr k → Bound) : Config k → List (Node k) → Prop where
  /-- **UnsatOne** (lines 5-8): `1 ∈ I_n(⟦R^≈_n⟧)` ⟹ `unsat`. -/
  | unsatOne (C : Config k) (n : ModIdx) (hn : ∀ m, n = some m → m ∈ C.mods)
      (h : InIdeal n (C.eqs n) 1) :
      StepWith bounds C [.unsat]
  /-- **UnsatDiseq** (lines 11-14): `e ∈ R^≉_n`, `⟦e⟧ ∈ I_n(⟦R^≈_n⟧)` ⟹ `unsat`. -/
  | unsatDiseq (C : Config k) (n : ModIdx) (hn : ∀ m, n = some m → m ∈ C.mods)
      (e : Expr k) (he : e ∈ C.neqs n) (h : InIdeal n (C.eqs n) e.toPoly) :
      StepWith bounds C [.unsat]
  /-- **UnsatBds** (lines 19-22): `B(x_i)_1 > B(x_i)_2` ⟹ `unsat`. -/
  | unsatBds (C : Config k) (i : Fin k) (h : (C.B i).hi < (C.B i).lo) :
      StepWith bounds C [.unsat]
  /-- **ConstrBds** (lines 55-61): `⟦e⟧ ∈ I_∞(⟦R^≈_∞⟧)` with `e = a·x_i + e'`,
  `x_i ∉ e'`, `B(x_i)_1 ≤ B(x_i)_2` (printed `B(x_i)_w`, a typo) ⟹
  `B(x_i) := -(1/a)·CalcBds(B, e') ∩ B(x_i)`, rounded inward to integers.
  `a ≠ 0` is required: `-(1/a)` is undefined otherwise. -/
  | constrBds (C : Config k) (i : Fin k) (a : ℤ) (ha : a ≠ 0) (e' : Expr k)
      (hocc : i ∉ e'.vars)
      (hmem : InIdeal none (C.eqs none) (Expr.add (.mul (.const a) (.var i)) e').toPoly)
      (hcons : (C.B i).lo ≤ (C.B i).hi) :
      StepWith bounds C [.conf { C with
        B := Function.update C.B i (((bounds C.B e').negDivRound a).inter (C.B i)) }]
  /-- **InfEq** (lines 79-83): `B(x_i)_1 = B(x_i)_2 = c ∈ ℤ`,
  `⟦x_i - c⟧ ∉ I_∞(⟦R^≈_∞⟧)` ⟹ `R^≈_∞ := R^≈_∞, x_i - c`. -/
  | infEq (C : Config k) (i : Fin k) (c : ℤ) (hlo : (C.B i).lo = (c : XInt))
      (hhi : (C.B i).hi = (c : XInt))
      (hnew : ¬ InIdeal none (C.eqs none) (Expr.sub (.var i) (.const c)).toPoly) :
      StepWith bounds C [.conf (C.addEq none (.sub (.var i) (.const c)))]
  /-- **LiftEq** (lines 88-95): `n ≠ ∞`, `⟦e⟧ ∈ I_n(⟦R^≈_n⟧)`,
  `CalcBds(B, e) ⊆ [1-n, n-1]`, `⟦e⟧ ∉ I_∞(⟦R^≈_∞⟧)` ⟹ `R^≈_∞ := R^≈_∞, e`. -/
  | liftEq (C : Config k) (n : ℕ) (hn : n ∈ C.mods) (e : Expr k)
      (h1 : InIdeal (some n) (C.eqs (some n)) e.toPoly)
      (h2 : (bounds C.B e).SubsetIcc (1 - (n : ℤ)) ((n : ℤ) - 1))
      (h3 : ¬ InIdeal none (C.eqs none) e.toPoly) :
      StepWith bounds C [.conf (C.addEq none e)]
  /-- **LiftDiseq** (lines 111-116): `n ≠ ∞`, `e ∈ R^≉_n`, `e ∉ R^≉_∞` ⟹
  `R^≉_∞ := R^≉_∞, e`. -/
  | liftDiseq (C : Config k) (n : ℕ) (hn : n ∈ C.mods) (e : Expr k)
      (h1 : e ∈ C.neqs (some n)) (h2 : e ∉ C.neqs none) :
      StepWith bounds C [.conf (C.addNeq none e)]
  /-- **LowerEq** (lines 120-126): `⟦e⟧ ∈ I_∞(⟦R^≈_∞⟧)`, `n ≠ ∞`,
  `⟦simp_n(e)⟧ ∉ I_n(⟦R^≈_n⟧)`, `R^≈_n ∈ C` ⟹ `R^≈_n := R^≈_n, simp_n(e)`. -/
  | lowerEq (C : Config k) (n : ℕ) (hn : n ∈ C.mods) (e s : Expr k) (hs : IsSimp n e s)
      (h1 : InIdeal none (C.eqs none) e.toPoly)
      (h2 : ¬ InIdeal (some n) (C.eqs (some n)) s.toPoly) :
      StepWith bounds C [.conf (C.addEq (some n) s)]
  /-- **LowerDiseq** (lines 133-140): `e ∈ R^≉_∞`, `n ≠ ∞`,
  `CalcBds(B, e) ⊆ [1-n, n-1]`, `simp_n(e) ∉ R^≉_n`, `R^≉_n ∈ C` ⟹
  `R^≉_n := R^≉_n, simp_n(e)`. -/
  | lowerDiseq (C : Config k) (n : ℕ) (hn : n ∈ C.mods) (e s : Expr k) (hs : IsSimp n e s)
      (h1 : e ∈ C.neqs none)
      (h2 : (bounds C.B e).SubsetIcc (1 - (n : ℤ)) ((n : ℤ) - 1))
      (h3 : s ∉ C.neqs (some n)) :
      StepWith bounds C [.conf (C.addNeq (some n) s)]
  /-- **RngLift** (lines 145-157): `⟦e⟧ ∈ I_n(⟦R^≈_n⟧)`, `n ≠ ∞`,
  `CalcBds(B, e) ⊈ [1-n, n-1]`, `CalcBds(B, e) ⊆ [1-2n, 2n-1]` (closed, as in the
  figure; the appendix text writes the open interval), and
  `⟦e-n⟧, ⟦e⟧, ⟦e+n⟧ ∉ I_∞(⟦R^≈_∞⟧)` ⟹ three branches adding `e-n`, `e`, `e+n`
  to `R^≈_∞`. -/
  | rngLift (C : Config k) (n : ℕ) (hn : n ∈ C.mods) (e : Expr k)
      (h1 : InIdeal (some n) (C.eqs (some n)) e.toPoly)
      (h2 : ¬ (bounds C.B e).SubsetIcc (1 - (n : ℤ)) ((n : ℤ) - 1))
      (h3 : (bounds C.B e).SubsetIcc (1 - 2 * (n : ℤ)) (2 * (n : ℤ) - 1))
      (h4 : ¬ InIdeal none (C.eqs none) (Expr.sub e (.const (n : ℤ))).toPoly)
      (h5 : ¬ InIdeal none (C.eqs none) e.toPoly)
      (h6 : ¬ InIdeal none (C.eqs none) (Expr.add e (.const (n : ℤ))).toPoly) :
      StepWith bounds C [.conf (C.addEq none (.sub e (.const (n : ℤ)))), .conf (C.addEq none e),
        .conf (C.addEq none (.add e (.const (n : ℤ))))]
  /-- **ZeroOrOne** (`PrimeSqr`, lines 162-169): `⟦e⟧ ∈ I_n(⟦R^≈_n⟧)`,
  `⟦e⟧ = ⟦s⟧² - ⟦s⟧`, `n ≠ ∞`, `IsPrime(n)`, `⟦s⟧ ∉ I_n(⟦R^≈_n⟧)`,
  `⟦s-1⟧ ∉ I_n(⟦R^≈_n⟧)` ⟹ two branches adding `s` and `s-1` to `R^≈_n`. -/
  | zeroOrOne (C : Config k) (n : ℕ) (hn : n ∈ C.mods) (hp : n.Prime) (e s : Expr k)
      (h1 : InIdeal (some n) (C.eqs (some n)) e.toPoly)
      (h2 : e.toPoly = s.toPoly ^ 2 - s.toPoly)
      (h3 : ¬ InIdeal (some n) (C.eqs (some n)) s.toPoly)
      (h4 : ¬ InIdeal (some n) (C.eqs (some n)) (Expr.sub s (.const 1)).toPoly) :
      StepWith bounds C [.conf (C.addEq (some n) s), .conf (C.addEq (some n) (.sub s (.const 1)))]

/-- The concrete interval-arithmetic rules. -/
abbrev Step {k : ℕ} := @StepWith k calcBds

/-! ### Derivation trees -/

/-- A finite rooted tree whose nodes are labelled by `Node`s, children in order.
Being an inductive type, every tree is finite (dp.tex:349: a derivation grows a
tree by finitely many leaf expansions). -/
inductive DTree (k : ℕ) where
  /-- A node with its label and its ordered children. -/
  | node (label : Node k) (children : List (DTree k)) : DTree k

namespace DTree

variable {k : ℕ}

/-- The label of the root. -/
def root : DTree k → Node k
  | node l _ => l

/-- `T` is a derivation tree (dp.tex:348): every node with children is a
configuration `C` other than `unsat` whose children's roots are, in order, the
conclusions of one rule application to `C`. Leaves are unconstrained. -/
inductive DerivationWith (bounds : (Fin k → Bound) → Expr k → Bound) : DTree k → Prop where
  /-- A leaf. -/
  | leaf (l : Node k) : DerivationWith bounds (node l [])
  /-- An internal node expanded by one rule application, all of whose subtrees
  are derivation trees. -/
  | step (C : Config k) (cs : List (DTree k)) (h : StepWith bounds C (cs.map root))
      (hcs : ∀ t ∈ cs, DerivationWith bounds t) : DerivationWith bounds (node (.conf C) cs)

/-- The structural evaluator is admitted directly. The second case admits
any enclosing interpretation, including the exact interval of attainable
values. This is a union of tree classes, so an evaluator may change both
rule applicability and the child configurations. -/
def IsDerivation (t : DTree k) : Prop :=
  DerivationWith calcBds t ∨
    ∃ bounds : (Fin k → Bound) → Expr k → Bound,
      (∀ (B : Fin k → Bound) (a : Fin k → ℤ), (∀ i, (B i).Mem (a i)) →
        ∀ e : Expr k, (bounds B e).Mem (e.eval a)) ∧
      DerivationWith bounds t

/-- `T` is closed (dp.tex:348-349): every leaf is `unsat`. -/
inductive IsClosed : DTree k → Prop where
  /-- An `unsat` leaf. -/
  | leaf : IsClosed (node .unsat [])
  /-- An internal node all of whose subtrees are closed. -/
  | inner (l : Node k) (cs : List (DTree k)) (hne : cs ≠ [])
      (hcs : ∀ t ∈ cs, IsClosed t) : IsClosed (node l cs)

end DTree

/-! ## The quantity -/

/-- An integer assignment `a` satisfies the configuration `C` (dp.tex:197-210):
(i) `a(x_i)` lies in `B(x_i)` for every `i`; (ii) `e(a) = 0` for `e ∈ R^≈_∞`;
(iii) `e(a) ≠ 0` for `e ∈ R^≉_∞`; (iv) `e(a) mod n = 0` and (v) `e(a) mod n ≠ 0`
for `e ∈ R^≈_n`, resp. `R^≉_n`, at every modulus `n` of `C`. `mod` is the SMT-LIB
Euclidean remainder, `Int.emod` by the positive `(n : ℤ)` (bg.tex:76-78). -/
def Config.Sat {k : ℕ} (C : Config k) (a : Fin k → ℤ) : Prop :=
  (∀ i, (C.B i).Mem (a i)) ∧
  (∀ e ∈ C.eqs none, e.eval a = 0) ∧
  (∀ e ∈ C.neqs none, e.eval a ≠ 0) ∧
  (∀ n ∈ C.mods, ∀ e ∈ C.eqs (some n), e.eval a % (n : ℤ) = 0) ∧
  (∀ n ∈ C.mods, ∀ e ∈ C.neqs (some n), e.eval a % (n : ℤ) ≠ 0)

/-- Satisfiability in `T_Int` of a node: `unsat` is never satisfiable; a
configuration is satisfiable iff some integer assignment satisfies it. For
quantifier-free literals over `Int` variables, a `T_Int` model is determined by
its variable assignment, so this is `T_Int`-satisfiability (bg.tex:235-239). -/
def Node.Satisfiable {k : ℕ} : Node k → Prop
  | .unsat => False
  | .conf C => ∃ a : Fin k → ℤ, C.Sat a

end Formalization11PertsevaCav25Smt
