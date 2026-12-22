import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Order.Defs.Unbundled

/-!
# Labelled support graphs and the MEC specification

* Section/prelims.tex:6 → `MDP`, `rowMass`, `Enabled` and `Supports`. On the finite carriers
  of the theorem a PMF encodes a normalized row, including zero entries.
  A missing row has zero mass everywhere. The real-mass correspondence is a
  proof obligation. Initial mass never restricts the vertices searched.
* Section/prelims.tex:17–26 → `states`, `actions`, `SubMDP`, `graph`, `Reach` and
  `EC`. Store exactly the selected pairs. Projection recovers the domain since
  every fiber there is nonempty. Inclusion then compares actions even on
  identical domains. This also lets removal discard a complete labelled row.
  Domain, fiber, inclusion and graph recovery are proof obligations.
* Section/prelims.tex:39–41 and Section/interleave-algo.tex:12–25,164–174 →
  `LegalStart`, `Pick` and `MECClosed`. Arbitrary choices carry no probability law.
  Line 13 can pass a vertex outside the child. `Failure.invalidStart` records
  this gap in the printed domain without assigning an output to the child.
* Section/interleave-algo.tex:20,259–261 → `Target`. Maximality ranges over
  the ambient process. A state without an MEC contributes no witness.
-/

set_option autoImplicit false

namespace Formalization6BansalCav25Mdp

/-! ## Vocabulary -/

variable {S A : Type*}

/-- The initial distribution and the transition table of the ambient process. -/
structure MDP (S A : Type*) where
  dInit : PMF S
  row : S → A → Option (PMF S)
  state_enabled : ∀ s, ∃ a, (row s a).isSome = true
  action_enabled : ∀ a, ∃ s, (row s a).isSome = true

/-- Shared real-valued decoder for the two probability correspondences.
`rowMass 0` gives the paper's zero row for a disabled action. The auxiliary
total kernel at source `s` uses `rowMass (fun u => if u = s then 1 else 0)`.
Both use the same enabled probabilities. Only `some` rows supply graph edges. -/
noncomputable def rowMass (missing : S → ℝ) (r : Option (PMF S)) (t : S) : ℝ :=
  match r with
  | none => missing t
  | some μ => (μ t).toReal

def Enabled (M : MDP S A) (s : S) (a : A) : Prop :=
  (M.row s a).isSome = true

def Supports (M : MDP S A) (s : S) (a : A) (t : S) : Prop :=
  ∃ μ, M.row s a = some μ ∧ t ∈ μ.support

/-- Equality observes vertices and all labelled triples, including loops. -/
structure Graph (S A : Type*) where
  V : Finset S
  E : Finset (S × A × S)
  deriving DecidableEq

/-- Reflexivity is confined to vertices. Every step has a label in the graph. -/
def Reach (G : Graph S A) (s t : S) : Prop :=
  s ∈ G.V ∧ t ∈ G.V ∧
    Relation.ReflTransGen (fun x y => x ∈ G.V ∧ y ∈ G.V ∧ ∃ a, (x, a, y) ∈ G.E) s t

/-- The marker is `none`. An attempted singleton remains representable at any call. -/
def LegalStart (G : Graph S A) (start : Option S) : Prop :=
  ∀ v, start = some v → v ∈ G.V

/-- Newest choice first. Each entry records the graph, site, operand and choice.
The site is `none` at the initial pick and `some s` after searching from s. -/
abbrev History (S A : Type*) := List (Graph S A × Option S × Finset S × S)

/-- One policy resolves both sites on their actual nonempty operands. -/
abbrev Pick (S A : Type*) :=
  History S A → Graph S A → Option S → (U : Finset S) → U.Nonempty → {x // x ∈ U}

/-- An unfinished finite simulation and a violated input domain are distinct. -/
inductive Failure (S A : Type*) where
  | exhausted
  | emptyPick (G : Graph S A) (site : Option S)
  | invalidStart (G : Graph S A) (v : S)

/-- Only an `ok` result supplies the finite set of emitted graphs. -/
abbrev Outcome (S A : Type*) := Except (Failure S A) (Finset (Graph S A))

variable [DecidableEq S] [DecidableEq A]

def states (B : Finset (S × A)) : Finset S := B.image Prod.fst

def actions (B : Finset (S × A)) (s : S) : Finset A :=
  (B.filter fun p => p.1 = s).image Prod.snd

/-- Every positive successor of each selected action must remain in the domain. -/
def SubMDP (M : MDP S A) (B : Finset (S × A)) : Prop :=
  B.Nonempty ∧ (∀ p ∈ B, Enabled M p.1 p.2) ∧
    ∀ p ∈ B, ∀ t, Supports M p.1 p.2 t → t ∈ states B

variable [Fintype S] [Fintype A]

open scoped Classical in
/-- Mathematical input read-off. The algorithm receives this finite graph directly. -/
noncomputable def graph (M : MDP S A) (B : Finset (S × A)) : Graph S A :=
  let T := states B
  ⟨T, Finset.univ.filter fun e =>
    e.1 ∈ T ∧ (e.1, e.2.1) ∈ B ∧ e.2.2 ∈ T ∧ Supports M e.1 e.2.1 e.2.2⟩

def EC (M : MDP S A) (B : Finset (S × A)) : Prop :=
  SubMDP M B ∧ ∀ s ∈ states B, ∀ t ∈ states B, Reach (graph M B) s t

def MECClosed (M : MDP S A) (B : Finset (S × A)) : Prop :=
  ∀ Q, Maximal (EC M) Q → (∃ s ∈ states B, s ∈ states Q) → Q ⊆ B

/-! ## The quantity -/

/-- The set of full labelled graphs of ambient MECs meeting T. -/
def Target (M : MDP S A) (T : Finset S) : Set (Graph S A) :=
  {H | ∃ Q, Maximal (EC M) Q ∧ (∃ s ∈ T, s ∈ states Q) ∧ H = graph M Q}

end Formalization6BansalCav25Mdp
