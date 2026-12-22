import Std.Sat.CNF.Literal
import Mathlib.Data.Fintype.Card

/-!
# Vocabulary of `thm:am1` (the multipartite `AtMostOne` encoding)

This file holds the paper's preliminaries (main.tex:250-279) as Lean definitions,
and the static read-offs the clause and auxiliary-variable bounds are about.

## Encoding chosen, and why

* **Literals** are Lean core's `Std.Sat.Literal V = V × Bool` (`true` = positive);
  the complement is `Std.Sat.Literal.negate`. Mathlib and arlib have no
  CNF / unit-propagation vocabulary (arlib's `KnowledgeCompilation` area
  deliberately has "no CNF datatype"); core's `Std.Sat.CNF` is an array of
  clauses, so it counts duplicate clauses and has no unit propagation. The paper
  says a CNF is a *set* of clauses and its size is the number of clauses
  (main.tex:256), so clauses and formulas are `Finset`s here and the clause count
  is `Finset.card`.
* **Encodes** (main.tex:261-267) is stated without the restriction `φ|τ`:
  `SAT(φ|τ)` for a total assignment `τ` of the inputs holds iff some assignment
  `σ` of the auxiliaries makes `Sum.elim τ σ` satisfy `φ`. (Modelling choice,
  semantically equivalent; no bridge lemma is needed because `φ|τ` is not
  modelled.)
* **Unit propagation** is not defined formally in the paper (main.tex:276 only
  says "derived by unit propagation"). `UPDerives φ S` is the inductive closure in
  which the assumption literals `S` are unit clauses and a clause of `φ` whose
  other literals are all refuted yields its remaining literal. `UPConflict φ S`
  holds when every literal of some clause of `φ`, or of some assumption unit
  clause, is refuted; the second disjunct is what makes complementary
  assumptions `x, ¬x` a conflict, as the paper's reading of `φ ∧ ℓ₁ ∧ … ∧ ℓ_{m-1}`
  as one CNF requires. The closure keeps deriving past a conflict; that is
  harmless because `PropComplete` concludes `UPDerives ∨ UPConflict`.
  (Modelling note.)
* **Propagation completeness** (main.tex:271-277) quantifies over sequences
  `ℓ₁, …, ℓ_m` of *input* literals. Here it quantifies over a finite set `S` of
  input literals and a target input literal: order and multiplicity of the
  assumptions affect neither `⊨` nor `⊢₁`, and `m = 1` is `S = ∅`. Both `S` and the
  target are restricted to `Sum.inl` variables. (Modelling choice, equivalent.)
* **An encoding package** `Enc X` is a finite auxiliary type with decidable
  equality and a clause set over `X ⊕ Aux`; the inputs are `Sum.inl`. Sub-encodings
  are embedded into larger ones by injective renaming (see `Model/Program.lean`).
  It carries no correctness, size or propagation field.

## Correspondence ledger

* main.tex:256 literal / clause / CNF / size → `Lit`, `Clause`, `CNF`,
  `Enc.clauseCount`.
* main.tex:257 `SAT`, `τ ⊨ φ` → `LitSat`, `ClauseSat`, `CNFSat`.
* main.tex:261-267 Definition (CNF Encoding) → `Encodes`.
* main.tex:271-277 Definition (Propagation Completeness), `⊨`, `⊢₁`, `⊢₁ ⊥` →
  `PropComplete`, `Entails`, `UPDerives`, `UPConflict`.
* main.tex:187-190, preamble `\amo` → `AMO`.
* "auxiliary variables" (main.tex:266) and their number → `Enc.Aux`,
  `Enc.auxCount`.
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf

/-! ## Vocabulary -/

/-- A literal over variables `V` (main.tex:256): a variable with a polarity,
`true` for the variable itself and `false` for its negation. This is Lean core's
`Std.Sat.Literal`; its complement is `Std.Sat.Literal.negate`. -/
abbrev Lit (V : Type) : Type := Std.Sat.Literal V

/-- A clause is a set of literals (main.tex:256). -/
abbrev Clause (V : Type) : Type := Finset (Lit V)

/-- A CNF formula is a set of clauses (main.tex:256). Duplicate clauses collapse. -/
abbrev CNF (V : Type) : Type := Finset (Clause V)

/-- A total assignment `a` satisfies the literal `l` iff it gives `l`'s variable
`l`'s polarity. -/
def LitSat {V : Type} (a : V → Bool) (l : Lit V) : Prop := a l.1 = l.2

/-- An assignment satisfies a clause iff it satisfies one of its literals. -/
def ClauseSat {V : Type} (a : V → Bool) (C : Clause V) : Prop := ∃ l ∈ C, LitSat a l

/-- An assignment satisfies a CNF iff it satisfies every clause (`a ⊨ φ`). -/
def CNFSat {V : Type} (a : V → Bool) (φ : CNF V) : Prop := ∀ C ∈ φ, ClauseSat a C

/-- Semantic entailment `φ ∧ ⋀ S ⊨ l`: every total assignment satisfying `φ` and every
literal of `S` satisfies `l`. -/
def Entails {V : Type} (φ : CNF V) (S : Finset (Lit V)) (l : Lit V) : Prop :=
  ∀ a : V → Bool, CNFSat a φ → (∀ s ∈ S, LitSat a s) → LitSat a l

/-- Unit propagation `φ ∧ ⋀ S ⊢₁ l` (main.tex:276; the paper takes the notion from
Kučera–Savický–Vorel without a formal definition).

* `assumption`: every assumption literal (a unit clause of `φ ∧ ⋀ S`) is derived;
* `unit`: if `C ∈ φ`, `l ∈ C`, and the complement of every other literal of `C` has
  been derived, then `l` is derived.

Derivations may continue after a conflict; see `UPConflict` and `PropComplete`. -/
inductive UPDerives {V : Type} (φ : CNF V) (S : Finset (Lit V)) : Lit V → Prop
  | assumption {l : Lit V} : l ∈ S → UPDerives φ S l
  | unit {C : Clause V} {l : Lit V} :
      C ∈ φ → l ∈ C →
      (∀ l' ∈ C, l' ≠ l → UPDerives φ S (Std.Sat.Literal.negate l')) →
      UPDerives φ S l

/-- Unit propagation reaches a conflict, `φ ∧ ⋀ S ⊢₁ ⊥`: every literal of some clause
of `φ` is refuted (this includes an empty clause of `φ`), or some assumption unit
clause is refuted (this includes a complementary pair of assumptions). -/
def UPConflict {V : Type} (φ : CNF V) (S : Finset (Lit V)) : Prop :=
  (∃ C ∈ φ, ∀ l ∈ C, UPDerives φ S (Std.Sat.Literal.negate l)) ∨
    (∃ l ∈ S, UPDerives φ S (Std.Sat.Literal.negate l))

/-- `φ` over input variables `X` and auxiliary variables `Aux` **encodes** `f`
(main.tex:261-267): for every assignment `τ` of the inputs, `f τ` holds iff `φ|τ` is
satisfiable, i.e. iff some assignment `σ` of the auxiliaries completes `τ` to a model
of `φ`. -/
def Encodes {X Aux : Type} (f : (X → Bool) → Prop) (φ : CNF (X ⊕ Aux)) : Prop :=
  ∀ τ : X → Bool, f τ ↔ ∃ σ : Aux → Bool, CNFSat (Sum.elim τ σ) φ

/-- `φ` over inputs `X` and auxiliaries `Aux` is **propagation complete**
(main.tex:271-277): for every finite set `S` of *input* literals and every *input*
literal `l`, if `φ ∧ ⋀ S ⊨ l` then `φ ∧ ⋀ S ⊢₁ l` or `φ ∧ ⋀ S ⊢₁ ⊥`. -/
def PropComplete {X Aux : Type} (φ : CNF (X ⊕ Aux)) : Prop :=
  ∀ (S : Finset (Lit (X ⊕ Aux))) (l : Lit (X ⊕ Aux)),
    (∀ s ∈ S, s.1.isLeft = true) → l.1.isLeft = true →
    Entails φ S l → UPDerives φ S l ∨ UPConflict φ S

/-- The boolean function `AtMostOne(x_1, …, x_n)` (main.tex:187-190): at most one
input is true. -/
def AMO (n : ℕ) (τ : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i => τ i = true).card ≤ 1

/-- An encoding over input variables `X`: a finite type `Aux` of auxiliary variables
(main.tex:266) and a CNF over `X ⊕ Aux`, the inputs being `Sum.inl`. -/
structure Enc (X : Type) : Type 1 where
  /-- The auxiliary variables. -/
  Aux : Type
  /-- The auxiliary variables are finite. -/
  [auxFintype : Fintype Aux]
  /-- Auxiliary variables have decidable equality (needed to form clause sets). -/
  [auxDecEq : DecidableEq Aux]
  /-- The clause set. -/
  cnf : CNF (X ⊕ Aux)

attribute [instance] Enc.auxFintype Enc.auxDecEq

/-! ## The quantity -/

/-- The size of an encoding: its number of (distinct) clauses (main.tex:256). -/
def Enc.clauseCount {X : Type} (e : Enc X) : ℕ := e.cnf.card

/-- The number of auxiliary variables of an encoding: every declared auxiliary,
including those of all embedded sub-encodings. -/
def Enc.auxCount {X : Type} (e : Enc X) : ℕ := Fintype.card e.Aux

end Formalization7KrapivinSat26Cnf
