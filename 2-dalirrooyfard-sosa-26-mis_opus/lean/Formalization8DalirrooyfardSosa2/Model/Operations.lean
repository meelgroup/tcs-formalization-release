import Arlib.Computation.Charged
import Formalization8DalirrooyfardSosa2.Model.Prelude

/-!
# The resource currency: direct recursive invocations, tagged by (caller, callee)

**What the paper counts.** Theorem `thm:main-edge-query` (main.tex:80-85) bounds "the expected
number of times `RGMIS(b, π)` directly invokes `RGMIS(a, π)`", across all top-level runs.
The only resource is therefore the *direct recursive invocation* of line 3 of Algorithm
`alg:RGMIS` (main.tex:51-65), and the theorem needs it **per ordered pair**
(caller, callee). Nothing else is charged: computing / sorting the lower neighbours (line 1),
the scan and its branches (lines 2, 4, 5), drawing `π`, and the top-level root invocations
(main.tex:88-91 footnote: those are not recursive calls) all cost nothing.

Arlib's `StdOp` has no "recursive call" operation, so this is outcome 2 of the currency
choice: a project-local operation type. One `Op.call c d` is one event "the invocation with
rank `c` directly invoked the one with rank `d`". Because a ranking is a bijection
`V ≃ Fin n`, tagging the event by the ranks `(π v, π w)` of caller `v` and callee `w`
identifies the ordered vertex pair `(v, w)` exactly; ranks are used as the tag (rather than
vertices) only because Arlib's `Charged` requires the currency to live in `Type`, and this
keeps the vertex type universe-polymorphic.

The tally a run accumulates, `CostVec (Op n) = Op n → ℕ`, is then the multiset of call events
of the whole recursion tree (with multiplicity, no memoization), and the theorem reads the
single coordinate `Op.call (π b) (π a)`. No scalar rate is introduced: the claim is about one
coordinate of the tally, not about a weighted total.

`Cell` has no constructors: the paper claims no space bound, and nothing is held.
-/

set_option autoImplicit false

namespace Formalization8DalirrooyfardSosa2.Model

namespace Operations

/-- The charged primitive of Algorithm `alg:RGMIS`: one direct recursive invocation
(main.tex:51-65, line 3), tagged by the ranks of caller and callee in `Fin n`. -/
inductive Op (n : ℕ) where
  /-- The invocation of rank `caller` directly invoked the one of rank `callee`. -/
  | call (caller callee : Fin n)
  deriving DecidableEq

/-- The storage kinds: none. The paper claims no space bound and the program holds no
accounted storage, so there is no kind of cell to name (an empty type). -/
inductive Cell : Type where
  deriving DecidableEq

/-- **Charge one direct invocation `RGMIS(v, π) → RGMIS(w, π)`** (line 3 of `alg:RGMIS`):
one `Op.call (π v) (π w)` event, caller first. The program performs it immediately before
running the callee, once per invocation. Its semantics is the identity on the
(unit) value; the only effect is the tally. -/
def invoke {V : Type*} [Fintype V] (π : Ranking V) (v w : V) :
    Arlib.Computation.Charged (Op (Fintype.card V)) Cell Unit :=
  Arlib.Computation.Charged.op (Op.call (π v) (π w)) ()

end Operations

end Formalization8DalirrooyfardSosa2.Model
