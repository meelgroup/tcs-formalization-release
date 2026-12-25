import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.Finset.Defs

/-!
# Vocabulary of the bisimulation-learning quotient theorem

Shared vocabulary for `theorem experiment:quotient` (target.tex:324-326) of
Abate et al., *Bisimulation learning* (CAV 2025). It covers the transition systems,
CTL* without next, stutter-insensitive bisimulation, the verifier condition `Ψ`,
the SMT-oracle interface, and the shape of the finite quotient the extraction
queries produce. This file contains definitions only.

## Correspondence ledger

* Definition def:ts (text/prelims.tex:8-26) together with the σ-presentation
  (text/ndbl.tex:26-30) → `LTS`, `LTS.trans`. The system is given by `k` total
  successor functions `succ : Fin k → S → S`, and its transition relation is
  `s → t ↔ ∃ i, succ i s = t`. This is the paper's own w.l.o.g. presentation
  (exactly `k` successors, duplicated where necessary), so non-blocking and
  `k`-bounded branching are built in once `k ≥ 1`. *Statement decision.*
* Paths, `Paths(s)` and the suffix `π[i..]` (text/prelims.tex:23-24, 60) →
  `IsPath`, `suffix`. Both are generic in the relation, so one definition serves
  the concrete system and the quotient.
* CTL* without next, grammar (text/prelims.tex:39-42) → mutual `StateF` and `PathF`.
  There is no next constructor. Derived operators (F, G, A, …) are abbreviations
  in the paper and are not constructors here.
* CTL* semantics (text/prelims.tex:43-61) → mutual `StateF.Sat` and `PathF.Sat`
  (generic in the relation `R` and the labelling `lab`), plus `SysSat` (satisfaction
  at every initial state). `E` quantifies over infinite `R`-paths from the state.
  `U` is `∃ k, ψ₂ (π[k..]) ∧ ∀ l < k, ψ₁ (π[l..])`, where `k = 0` is allowed.
* Partition and label preservation (text/prelims.tex:69-74) → `LabelPreserving`.
  A partition is carried as an equivalence relation; see `IsStutterBisim`.
* Definition def:stuttBisim (text/prelims.tex:97-100) → `BlockMatched` and
  `IsStutterBisim`. A splitting into consecutive non-empty finite blocks is encoded
  by strictly increasing block boundaries starting at `0`. An infinite path cut into
  finite non-empty blocks necessarily has infinitely many of them, so this is the
  divergence-sensitive notion the paper defines. The paper writes the blocks as
  `B_1, B_2, …` but quantifies `∀ i ≥ 0`; blocks are 0-indexed here.
  *Typo fix, not a content change.*
* Corollary col:boundednamjoshi, the conditions cfirst-cthird (text/ndbl.tex:74-78)
  → `Psi`, with `i, j : Fin k`. Transcribed from the restatement's reading of
  those lines. This pass could not re-open the `.tex` file, because it lies
  outside the Lean project.
* State classifier and templates (text/ndbl.tex:60-72) → the binders
  `f : Θ → S → C` and `r : H → S → S → ℕ` of `Psi` and of the headline. Ranking
  values are in `ℕ`, as in the paper.
* SMT queries (text/ndbl.tex:193-229) → `SatOracle` (an explicit implementation
  parameter of the program) and its exactness contract `SatOracle.Exact`. The paper
  treats every SMT answer as correct ("if the formula is unsatisfiable, this
  proves …"). `Exact` determines the oracle's answers uniquely
  (`sat₁ q = decide (∃ s, q s)`), so quantifying over exact oracles is equivalent to
  stating the queries as Prop-valued satisfiability. *Idealization (statement
  decision): solver soundness and completeness are outside the claim.*
* The finite quotient produced by extraction (text/ndbl.tex:209-229) →
  `FiniteQuotient`. Its state space is the class set `C`, as the paper states at
  text/ndbl.tex:209, not `S/~`. The two differ when the classifier is not
  surjective. *Statement decision.*
-/

set_option autoImplicit false

namespace Formalization3AbateCav25Bisim

universe u v w

/-! ## Vocabulary -/

/-- A labelled transition system with `k`-bounded branching, presented by `k` total
successor functions (Definition def:ts, text/prelims.tex:8-26, in the presentation
of text/ndbl.tex:26-30): initial region `init`, labelling `label : S → Set Π` and
successor functions `succ i = σ_{i+1}`. -/
structure LTS (S : Type u) (Pi : Type v) (k : ℕ) where
  /-- The initial region `I ⊆ S`. -/
  init : Set S
  /-- The labelling `L : S → 𝒫(Π)`. -/
  label : S → Set Pi
  /-- The successor functions `σ_1, …, σ_k`, indexed by `Fin k`. -/
  succ : Fin k → S → S

/-- The transition relation of an `LTS`: `s → t` iff `t = σ_i(s)` for some `i`. -/
def LTS.trans {S : Type u} {Pi : Type v} {k : ℕ} (M : LTS S Pi k) (s t : S) : Prop :=
  ∃ i : Fin k, M.succ i s = t

/-- `π` is an infinite path of the relation `R` (text/prelims.tex:23-24). -/
def IsPath {X : Type u} (R : X → X → Prop) (π : ℕ → X) : Prop :=
  ∀ n : ℕ, R (π n) (π (n + 1))

/-- The suffix `π[i..]` of an infinite sequence (text/prelims.tex:60). -/
def suffix {X : Type u} (π : ℕ → X) (i : ℕ) : ℕ → X :=
  fun n => π (n + i)

mutual
  /-- State formulae of CTL* without next (text/prelims.tex:39-42):
  `φ ::= true | p | φ ∧ φ | ¬φ | E ψ`. -/
  inductive StateF (Pi : Type v) : Type v
    /-- `true` -/
    | tt : StateF Pi
    /-- an atomic proposition `p ∈ Π` -/
    | atom (p : Pi) : StateF Pi
    /-- conjunction -/
    | and (a b : StateF Pi) : StateF Pi
    /-- negation -/
    | not (a : StateF Pi) : StateF Pi
    /-- existential path quantifier `E ψ` -/
    | ex (ψ : PathF Pi) : StateF Pi
  /-- Path formulae of CTL* without next (text/prelims.tex:39-42):
  `ψ ::= φ | ψ ∧ ψ | ¬ψ | ψ U ψ`. -/
  inductive PathF (Pi : Type v) : Type v
    /-- a state formula, read at the first state of the path -/
    | state (φ : StateF Pi) : PathF Pi
    /-- conjunction -/
    | and (a b : PathF Pi) : PathF Pi
    /-- negation -/
    | not (a : PathF Pi) : PathF Pi
    /-- until `ψ₁ U ψ₂` -/
    | until (a b : PathF Pi) : PathF Pi
end

mutual
  /-- Satisfaction of a state formula at a state of the labelled relation `(R, lab)`
  (text/prelims.tex:43-51). This definition is used for both the concrete
  system and the quotient. -/
  def StateF.Sat {X : Type u} {Pi : Type v} (R : X → X → Prop) (lab : X → Set Pi) :
      StateF Pi → X → Prop
    | .tt, _ => True
    | .atom p, s => p ∈ lab s
    | .and a b, s => StateF.Sat R lab a s ∧ StateF.Sat R lab b s
    | .not a, s => ¬ StateF.Sat R lab a s
    | .ex ψ, s => ∃ π : ℕ → X, IsPath R π ∧ π 0 = s ∧ PathF.Sat R lab ψ π
  /-- Satisfaction of a path formula along an infinite sequence of states
  (text/prelims.tex:52-59). Until uses the suffixes `π[k..]`. -/
  def PathF.Sat {X : Type u} {Pi : Type v} (R : X → X → Prop) (lab : X → Set Pi) :
      PathF Pi → (ℕ → X) → Prop
    | .state φ, π => StateF.Sat R lab φ (π 0)
    | .and a b, π => PathF.Sat R lab a π ∧ PathF.Sat R lab b π
    | .not a, π => ¬ PathF.Sat R lab a π
    | .until a b, π =>
        ∃ k : ℕ, PathF.Sat R lab b (suffix π k) ∧ ∀ l < k, PathF.Sat R lab a (suffix π l)
end

/-- A system satisfies a state formula iff every initial state does
(text/prelims.tex:60-61). -/
def SysSat {X : Type u} {Pi : Type v} (R : X → X → Prop) (lab : X → Set Pi) (init : Set X)
    (φ : StateF Pi) : Prop :=
  ∀ s ∈ init, StateF.Sat R lab φ s

/-- A relation on states is label-preserving if related states carry the same label
(text/prelims.tex:69-74). -/
def LabelPreserving {S : Type u} {Pi : Type v} (L : S → Set Pi) (rel : S → S → Prop) : Prop :=
  ∀ s t : S, rel s t → L s = L t

/-- The block-matching condition of Definition def:stuttBisim (text/prelims.tex:97-100).
`π` and `π'` split into consecutive finite non-empty blocks `[a i, a (i+1))` and
`[b i, b (i+1))`, one block of each per index `i : ℕ`, and every state of
`π`'s `i`-th block is `rel`-related to every state of `π'`'s `i`-th block.
Strictly increasing boundaries starting at `0` force infinitely many finite,
non-empty blocks. This is the divergence-sensitive reading. -/
def BlockMatched {X : Type u} {Y : Type w} (rel : X → Y → Prop) (π : ℕ → X) (π' : ℕ → Y) :
    Prop :=
  ∃ a b : ℕ → ℕ, a 0 = 0 ∧ b 0 = 0 ∧ StrictMono a ∧ StrictMono b ∧
    ∀ i m n : ℕ, a i ≤ m → m < a (i + 1) → b i ≤ n → n < b (i + 1) → rel (π m) (π' n)

/-- The quantifier-free well-founded bisimulation condition `Ψ(θ, η, s, t)` of
Corollary col:boundednamjoshi (conditions cfirst-cthird, text/ndbl.tex:74-78).
For every `i`, one of the following holds: (1) some `σ_j(t)` is in the same class
as `σ_i(s)`; (2) `σ_i(s)` stays in the class of `s` and the ranking decreases,
`r_η(σ_i s, σ_i s) < r_η(s, s)`; (3) some `σ_j(t)` stays in the class of `t` and
`r_η(σ_i s, σ_j t) < r_η(σ_i s, t)`, with the same `j` in both conjuncts. -/
def Psi {S : Type u} {C : Type v} {Θ : Type w} {H : Type*} {k : ℕ}
    (σ : Fin k → S → S) (f : Θ → S → C) (r : H → S → S → ℕ) (θ : Θ) (η : H) (s t : S) :
    Prop :=
  ∀ i : Fin k,
    (∃ j : Fin k, f θ (σ i s) = f θ (σ j t)) ∨
    (f θ s = f θ (σ i s) ∧ r η (σ i s) (σ i s) < r η s s) ∨
    (∃ j : Fin k, f θ t = f θ (σ j t) ∧ r η (σ i s) (σ j t) < r η (σ i s) t)

/-- An SMT oracle for the paper's existential queries over the concrete state space
(text/ndbl.tex:193-229). `sat₁ q` answers "is `∃ s, q s` satisfiable?" for the
extraction queries, and `sat₂ q` answers "is `∃ s t, q s t` satisfiable?" for the
verifier query. This is an explicit implementation parameter of the program, and
its contract is `SatOracle.Exact`. -/
structure SatOracle (S : Type u) where
  /-- Satisfiability of a one-state query `∃ s ∈ S, q s`. -/
  sat₁ : (S → Prop) → Bool
  /-- Satisfiability of a two-state query `∃ s t ∈ S, q s t`. -/
  sat₂ : (S → S → Prop) → Bool

/-- The oracle answers every query correctly. This is the paper's treatment of the
SMT solver: an UNSAT answer proves the formula unsatisfiable, and a SAT answer
witnesses it. Exactness fixes the answers uniquely. -/
def SatOracle.Exact {S : Type u} (O : SatOracle S) : Prop :=
  (∀ q : S → Prop, O.sat₁ q = true ↔ ∃ s, q s) ∧
  (∀ q : S → S → Prop, O.sat₂ q = true ↔ ∃ s t, q s t)

/-- The finite quotient returned by quotient extraction (text/ndbl.tex:209-229). The
state space is the class set `C`. `edges` holds the established abstract transitions
`c →/~ d`, `initial` the initial classes, and `label c p` says whether `p` is in
the inherited label of class `c`. -/
structure FiniteQuotient (C : Type u) (Pi : Type v) where
  /-- Established abstract transitions `(c, d)`. -/
  edges : Finset (C × C)
  /-- Established initial classes. -/
  initial : Finset C
  /-- Inherited labelling, `label c p = true ↔ p ∈ L/~(c)`. -/
  label : C → Pi → Bool

/-! ## The quantity -/

/-- **Stutter-insensitive bisimulation** (Definition def:stuttBisim,
text/prelims.tex:97-100). `rel` is a partition (an equivalence), it is
label-preserving, and for all `s ~ s'`, every infinite path from `s` has a
block-matched infinite path from `s'`. This is the property conjunct (A) of the
theorem is about. Conjunct (B) is about `SysSat` above. -/
def IsStutterBisim {S : Type u} {Pi : Type v} {k : ℕ} (M : LTS S Pi k) (rel : S → S → Prop) :
    Prop :=
  Equivalence rel ∧ LabelPreserving M.label rel ∧
    ∀ s s' : S, rel s s' → ∀ π : ℕ → S, IsPath M.trans π → π 0 = s →
      ∃ π' : ℕ → S, IsPath M.trans π' ∧ π' 0 = s' ∧ BlockMatched rel π π'

end Formalization3AbateCav25Bisim
