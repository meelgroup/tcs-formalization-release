import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Prelude: CTMCs and (ε, δ)-bisimilarity

Vocabulary for `thm:fundamental-properties`
(arxiv_approximate_bisimulation_ctmc.tex:415-422).

* Preliminaries, lines 258-305: `Distr(S)`, `μ(A)`, relation image `R(A)`, the CTMC
  tuple `(S, P, E, s_init, L)` with `E : S → ℝ_{>0}`, and strong bisimulation `∼`.
* Definition `def:epsilon-delta-bisimulation`, lines 347-355: `(ε, δ)`-bisimulations
  and `(ε, δ)`-bisimilarity `∼_{ε,δ}`.

Relations `R ⊆ S × S` are encoded as `R : S → S → Prop`; inclusion `R ⊆ R'` is the
ambient Pi/Prop order `R ≤ R'`. Reflexivity and symmetry use core `Std.Refl` and
`Std.Symm` (Mathlib's `Reflexive`/`Symmetric` are deprecated in favour of them at the
pinned revision); equivalence uses core `Equivalence`.
-/

namespace Formalization75SporkCav25Bisim

/-! ## Vocabulary -/

/-- A continuous-time Markov chain `M = (S, P, E, s_init, L)` (line 269) over a finite
state type `S` (line 259, `[Fintype S]`) and atomic propositions `AP`.

* `P s` is the embedded transition distribution `P(s, ·) ∈ Distr(S)`: nonnegative and
  summing to `1` (line 259). For finite `S` this is exactly `Distr(S)`, since the two
  conditions force every value into `[0, 1]`. Self-loops `P s s > 0` are allowed.
* `E s` is the exit rate, strictly positive (`E : S → ℝ_{>0}`, line 269). Positivity is
  part of the type, not a theorem hypothesis; it is what makes `Real.log (E s)` the
  natural logarithm of the paper and `Real.log` injective on the rates.
* `init` is the initial state `s_init` (unused by the theorem, kept for fidelity; it
  also records the paper's `S ≠ ∅`).
* `L s ⊆ AP` is the labelling (countability of `AP` is irrelevant here and omitted). -/
structure CTMC (S : Type*) [Fintype S] (AP : Type*) where
  /-- Transition probabilities of the embedded DTMC, `P(s, t)`. -/
  P : S → S → ℝ
  /-- `P(s, ·)` is nonnegative. -/
  P_nonneg : ∀ s t, 0 ≤ P s t
  /-- `P(s, ·)` sums to one. -/
  P_sum : ∀ s, ∑ t, P s t = 1
  /-- Exit rates `E(s)`. -/
  E : S → ℝ
  /-- Exit rates are strictly positive, `E : S → ℝ_{>0}`. -/
  E_pos : ∀ s, 0 < E s
  /-- The initial state `s_init`. -/
  init : S
  /-- The labelling `L : S → 2^AP`. -/
  L : S → Set AP

variable {S AP : Type*} [Fintype S]

/-- `P(s, A) = ∑_{a ∈ A} P(s, a)` for `A ⊆ S` (line 259, `μ(A) = ∑_{a∈A} μ(a)`),
written with `Set.indicator` so that no decidability of membership in `A` is needed. -/
noncomputable def CTMC.probSet (M : CTMC S AP) (s : S) (A : Set S) : ℝ :=
  ∑ t, A.indicator (M.P s) t

/-- The image `R(A) = {t ∈ S | ∃ a ∈ A, (a, t) ∈ R}` of `A ⊆ S` under a relation `R`
(line 263). -/
def relImage (R : S → S → Prop) (A : Set S) : Set S :=
  {t | ∃ a ∈ A, R a t}

/-- Strong (probabilistic) bisimulation on a CTMC (line 305): an equivalence `R` on `S`
such that for all `(s, s') ∈ R`, `L(s) = L(s')`, `E(s) = E(s')`, and
`P(s, C) = P(s', C)` for every equivalence class `C ∈ S/R`.

This is the paper's original definition (author instruction). Each class `C ∈ S/R` is
written as `{t | R c t}` for a representative `c : S`; quantifying over all `c` is the
same as quantifying over all classes because `R` is required to be an equivalence. -/
def CTMC.IsStrongBisim (M : CTMC S AP) (R : S → S → Prop) : Prop :=
  Equivalence R ∧ ∀ s s', R s s' →
    M.L s = M.L s' ∧ M.E s = M.E s' ∧
    ∀ c : S, M.probSet s {t | R c t} = M.probSet s' {t | R c t}

/-- Strong bisimilarity `s ∼ s'` (line 305): some strong bisimulation relates `s` and
`s'`. -/
def CTMC.StrongBisimilar (M : CTMC S AP) (s s' : S) : Prop :=
  ∃ R, M.IsStrongBisim R ∧ R s s'

/-! ## The quantity -/

/-- `(ε, δ)`-bisimulation (Definition `def:epsilon-delta-bisimulation`, lines 347-355):
`R` is reflexive and symmetric, and for every `(s, s') ∈ R`
1. `L(s) = L(s')`;
2. `|ln E(s) − ln E(s')| ≤ δ` (`Real.log` is `ln` on the positive rates);
3. for every `A ⊆ S`, `P(s, A) ≤ P(s', R(A)) + ε`. -/
def CTMC.IsEpsDeltaBisim (M : CTMC S AP) (ε δ : ℝ) (R : S → S → Prop) : Prop :=
  Std.Refl R ∧ Std.Symm R ∧ ∀ s s', R s s' →
    M.L s = M.L s' ∧ |Real.log (M.E s) - Real.log (M.E s')| ≤ δ ∧
    ∀ A : Set S, M.probSet s A ≤ M.probSet s' (relImage R A) + ε

/-- `(ε, δ)`-bisimilarity `s ∼_{ε,δ} s'` (line 354): some `(ε, δ)`-bisimulation contains
`(s, s')`. This is the union of all `(ε, δ)`-bisimulations, defined directly — not as a
greatest fixed point; that it is itself the largest `(ε, δ)`-bisimulation is item 1 of
the theorem. -/
def CTMC.EpsDeltaBisimilar (M : CTMC S AP) (ε δ : ℝ) (s s' : S) : Prop :=
  ∃ R, M.IsEpsDeltaBisim ε δ R ∧ R s s'

end Formalization75SporkCav25Bisim
