import Formalization3AbateCav25Bisim.Model.Prelude
import Formalization3AbateCav25Bisim.Meta.CostSeal
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Filter

/-!
# The procedure: verification, then quotient extraction

Program for Section "Procedure" of the paper (text/ndbl.tex:88-229, Figure fig:cegis),
restricted to what `theorem experiment:quotient` is about. A candidate pair
`(θ̂, η̂)` is checked by the verifier query, and when the verifier succeeds the
finite quotient on the class set `C` is extracted by the paper's queries.

Each SMT call goes to an explicit oracle `O : SatOracle S`
(`Formalization3AbateCav25Bisim.SatOracle`, in Prelude). The oracle's contract is
`SatOracle.Exact`, which the headline takes as a hypothesis. Nothing in this file
decides a query by itself. No cost currency is introduced, because the theorem
makes no resource claim. There is no randomness: the paper's run-to-run
non-determinism (text/experiments.tex:50) comes from the learner, and the theorem
quantifies over every accepted candidate.

## Correspondence ledger (algorithm transcript → Lean)

* **L (learner)**, eqn:learner / eqn:learner2 (text/ndbl.tex:178-192), and the CEGIS
  loop with its counterexample set `D` (Figure fig:cegis): **not transcribed**. The
  claim is conditional on successful verification, and the learner only decides
  which candidates reach the verifier. The theorem quantifies over every candidate
  `(θ̂, η̂)`, which covers every run of the loop. *Statement decision.*
* **V' (piecewise verifier)**, eqn:cert2 (text/ndbl.tex:201-206) → `verify`. It
  returns `true` iff the counterexample query
  `∃ s t, ∃ c, f_θ̂(s) = c ∧ f_θ̂(t) = c ∧ ¬Ψ(θ̂, η̂_c, s, t)` is UNSAT.
* **V (single-ranking verifier)**, eqn:cert (text/ndbl.tex:194-199): covered as the
  constant family `η̂ := fun _ => η₀`. For that family the query of `verify` is
  logically equivalent to eqn:cert: `(∃ c, f s = c ∧ f t = c) ↔ f s = f t`. It is not
  syntactically identical. *Representation difference; the bridge is a one-line
  proof obligation if anyone needs it.*
* **E1 (inter-class edges)**, eq:transition (text/ndbl.tex:211-216) → `edgeQuery`.
  For `c ≠ d`, the query is SAT iff `∃ s, f_θ̂(s) = c ∧ ⋁_i f_θ̂(σ_i s) = d`.
* **E2 (self-loops)**, eq:selfloop (text/ndbl.tex:217-223) → `selfLoopQuery`. For
  `c = d`, the loop is established iff `∃ s, f_θ̂(s) = c ∧ ⋀_i f_θ̂(σ_i s) ≠ c` is UNSAT.
  At `c = d` the edge query is **not** OR-ed in. Doing so would add the spurious
  self-loops warned about at text/prelims.tex:260-262.
* The case split between E1 and E2, with one query per ordered pair `(c, d) ∈ C × C`
  → `quotientEdge`, and the loop over all pairs → `extract` (`edges` field, a
  `Finset.filter` over `Finset.univ`).
* **E3 (initial classes)**, the initial-state query (text/ndbl.tex:224-226) →
  `initQuery`, looped over `C` in `extract` (`initial` field).
* **E0 (state space and labelling)** (text/ndbl.tex:209; text/prelims.tex:86-90) →
  `FiniteQuotient` on `C` (in Prelude) and `labelQuery`. **Gap in the paper:** it
  gives no labelling query, and `L/~(R) = L(s)` for `s ∈ R` is undefined on classes
  of `C` that contain no concrete state. The convention used here is the query
  `∃ s, f_θ̂(s) = c ∧ p ∈ L(s)`. Under label preservation it gives `L(s)` for every
  `s` in class `c`, and on empty classes it gives `∅`. *Modeling convention.*
  Ranking functions are not used in extraction (text/ndbl.tex:229).
* **Returned value** → `run`. It returns `some Q` with `Q = extract O M (f θ̂)` when the
  verifier succeeds, and `none` otherwise. In the paper, a failed verification
  sends a counterexample back to the learner. That branch is outside the claim.

## Subroutines

The only subroutine is the SMT solver, which answers satisfiability queries over `S`.
* Paper location: text/ndbl.tex:193-229.
* Inputs: a Prop-valued query over one or two states.
* Output: a `Bool`.
* Implementation: the explicit parameter `O : SatOracle S`, with no implementation
  in this development.
* Correctness obligation: `SatOracle.Exact O`, a headline hypothesis. It is an
  idealization of the paper's solver; the paper never proves its solver correct.
* Cost obligation: none, since no resource is claimed.

## Proof obligations (for later proof-side passes; not stated here)

* With an exact oracle, `verify … = true` ↔ `∀ s t, f θ̂ s = f θ̂ t → Ψ(θ̂, η̂ (f θ̂ s), s, t)`.
* With an exact oracle, `(c, d) ∈ (extract O M g).edges` ↔
  `(c ≠ d ∧ ∃ s, g s = c ∧ ∃ i, g (σ_i s) = d) ∨ (c = d ∧ ¬∃ s, g s = c ∧ ∀ i, g (σ_i s) ≠ c)`.
  The same holds for `initial` and for `label` (with `label (g s) p = true ↔ p ∈ L s`
  under label preservation).
* `run … = some Q` ↔ `verify … = true ∧ Q = extract O M (f θ̂)`.
-/

set_option autoImplicit false

namespace Formalization3AbateCav25Bisim.Program

open Formalization3AbateCav25Bisim

universe u v w x y

/-- **Verifier**, piecewise form eqn:cert2 (text/ndbl.tex:201-206). It asks the oracle
whether there are states `s, t` and a class `c` with `f_θ(s) = c = f_θ(t)` and
`¬Ψ(θ, η_c, s, t)`, and returns `true` (verification succeeded) iff the answer is
UNSAT. -/
def verify {S : Type u} {C : Type v} {Θ : Type w} {H : Type x} {k : ℕ}
    (O : SatOracle S) (σ : Fin k → S → S) (f : Θ → S → C) (r : H → S → S → ℕ)
    (θ : Θ) (η : C → H) : Bool :=
  !(O.sat₂ fun s t => ∃ c : C, f θ s = c ∧ f θ t = c ∧ ¬ Psi σ f r θ (η c) s t)

/-- **Edge query** eq:transition (text/ndbl.tex:211-216): is there a state of class `c`
with a successor in class `d`? -/
def edgeQuery {S : Type u} {C : Type v} {k : ℕ}
    (O : SatOracle S) (σ : Fin k → S → S) (g : S → C) (c d : C) : Bool :=
  O.sat₁ fun s => g s = c ∧ ∃ i : Fin k, g (σ i s) = d

/-- **Self-loop query** eq:selfloop (text/ndbl.tex:217-223). The loop `c →/~ c` is
established iff no state of class `c` has all its successors outside `c`. -/
def selfLoopQuery {S : Type u} {C : Type v} {k : ℕ}
    (O : SatOracle S) (σ : Fin k → S → S) (g : S → C) (c : C) : Bool :=
  !(O.sat₁ fun s => g s = c ∧ ∀ i : Fin k, g (σ i s) ≠ c)

/-- **Initial-class query** (text/ndbl.tex:224-226): does class `c` contain an initial
state? -/
def initQuery {S : Type u} {C : Type v}
    (O : SatOracle S) (I : Set S) (g : S → C) (c : C) : Bool :=
  O.sat₁ fun s => g s = c ∧ s ∈ I

/-- **Labelling query**, a modeling convention because the paper gives none: does
class `c` contain a state whose label contains `p`? Under label preservation this
is `p ∈ L(s)` for any `s` in class `c` (text/prelims.tex:86-90). -/
def labelQuery {S : Type u} {C : Type v} {Pi : Type y}
    (O : SatOracle S) (L : S → Set Pi) (g : S → C) (c : C) (p : Pi) : Bool :=
  O.sat₁ fun s => g s = c ∧ p ∈ L s

/-- The abstract transition decision for one ordered pair `(c, d)`. For `c ≠ d` it is
the edge query eq:transition, and for `c = d` it is the self-loop query eq:selfloop
only (text/ndbl.tex:211-223). -/
def quotientEdge {S : Type u} {C : Type v} [DecidableEq C] {k : ℕ}
    (O : SatOracle S) (σ : Fin k → S → S) (g : S → C) (cd : C × C) : Bool :=
  if cd.1 = cd.2 then selfLoopQuery O σ g cd.1 else edgeQuery O σ g cd.1 cd.2

/-- **Quotient extraction** (text/ndbl.tex:209-229) for the accepted classifier `g`.
It issues one transition query per ordered pair of classes, one initial query per
class, and builds the labelling from the labelling query. -/
def extract {S : Type u} {C : Type v} [Fintype C] [DecidableEq C] {Pi : Type y} {k : ℕ}
    (O : SatOracle S) (M : LTS S Pi k) (g : S → C) : FiniteQuotient C Pi where
  edges := Finset.univ.filter fun cd : C × C => quotientEdge O M.succ g cd = true
  initial := Finset.univ.filter fun c : C => initQuery O M.init g c = true
  label := labelQuery O M.label g

/-- **The procedure for one candidate `(θ, η)`.** Run the piecewise verifier. On
success (UNSAT), return the quotient extracted for the classifier `f θ`. Otherwise
return `none`; in the paper the counterexample then goes back to the learner,
which is outside the claim. -/
def run {S : Type u} {C : Type v} [Fintype C] [DecidableEq C] {Pi : Type y}
    {Θ : Type w} {H : Type x} {k : ℕ}
    (O : SatOracle S) (M : LTS S Pi k) (f : Θ → S → C) (r : H → S → S → ℕ)
    (θ : Θ) (η : C → H) : Option (FiniteQuotient C Pi) :=
  if verify O M.succ f r θ η then some (extract O M (f θ)) else none

end Formalization3AbateCav25Bisim.Program

#programSeal Formalization3AbateCav25Bisim.Program
#executableModule Formalization3AbateCav25Bisim.Model.Program
