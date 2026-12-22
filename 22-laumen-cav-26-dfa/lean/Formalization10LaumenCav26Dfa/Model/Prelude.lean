import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card

/-!
# Vocabulary for `L#_box` (Laumen et al., CAV'26): separating DFAs, observation trees,
the SMT encoding, and the teacher/solver contracts

This file has the shared mathematical vocabulary. The algorithm itself is in
`Model/Program.lean` and the headline statements are in `Model/Theorem.lean`.

## Encoding choices (and why)

* **Complete DFAs.** Hypotheses and competitors are Mathlib `DFA α σ`
  (fields `step`, `start`, `accept`), which is total by construction. A DFA has
  `Fintype.card σ` states, and its language is `DFA.accepts`. We use the standard
  acceptance condition. The paper's displayed definition of `L(A)`
  (preliminaries.tex:64) leaves out `F(q) = +`, which is a typo: the commented-out
  semantics at lines 69-75 include it.
* **Observation tree = words.** A state of the PTA is identified with its access
  sequence (preliminaries.tex:111-112, lsharpbox.tex:22). So `ObsTree` is plain
  data: a finite set of words `states`, plus a partial output `out` (`some true` = `+`,
  `some false` = `-`, `none` = undefined). Well-formedness (`[] ∈ states`,
  prefix-closure, `out` supported on `states`) is not a structure field. It is
  a reachable-state invariant of the program, proved under `Analysis/`.
* **Apartness on words.** `p # q` (preliminaries.tex:188-192) holds when there is a
  suffix `v` on which `p ++ v` and `q ++ v` have conflicting outputs.
  This encoding keeps the paper's arguments provable. If `m` is a tree morphism into a
  complete DFA `B`, then `m (p ++ v) = B.evalFrom (m p) v`, so apart states get
  distinct images. That is `la: apartness refinement` specialised to complete
  targets, which is all `notsmallers` needs. The map `w ↦ B.eval w` is the morphism
  of `extensionlemma`.
* **SMT encoding re-indexed** (encoding.tex:7-19). The paper numbers tree
  states `1..m` through an injective `I`, with `I_q ≤ |S|` on the basis. Its unknowns are
  `δ_H : [1..n] × Σ → [1..n]`, `F_H : [1..n] → {0,1}` and `f : [1..m] → [1..n]`.
  Here unknowns are 0-based: `δ : Fin n → α → Fin n`, `F : Fin n → Bool`, and
  `f : List α → Fin n` is indexed by tree words directly (`f ∘ I` in the paper's
  notation; values of `f` off the tree are unconstrained). The basis part of `I`
  is an `ℕ`-valued numbering `e`. The program only calls the solver when `e` is
  injective on `S` with `e p < |S|`. Constraint (3) is then `(f p).val = e p`, and
  the fresh-index range `|S| < k ≤ n` in (4) becomes `|S| ≤ (f q).val`. The claim
  that this re-indexing is equisatisfiable with the 1-based system is an
  unproved bridge, documented here. It is not used by the headline proof.
* **Hypothesis start state.** The encoding has no variable for the initial state.
  The morphism condition `f(q₀) = q₀_H` forces `start := f []`
  (`SmtModel.toDFA`).
* **Teacher and solver are explicit oracles with explicit contracts.** The
  contracts are the paper's: introduction.tex:14-19 for queries, and generic SMT
  soundness/completeness with respect to constraints (1)-(4) for the solver. The
  paper's own `smtcorrect` (what the constraints *mean*) is **not** part of any
  contract. Both validity oracles and the solver also receive the round number.
  So an adaptive teacher, which picks counterexamples arbitrarily and possibly
  differently each time, and a solver that returns a different model each time are
  both instances. Membership answers are fixed by `L₁, L₂`, so `mem` takes no round.
-/

set_option autoImplicit false

namespace Formalization10LaumenCav26Dfa

universe u

/-! ## Vocabulary -/

/-- Three-valued membership answer: `+` (in `L₁`), `-` (in `L₂`), `□` (don't care)
(introduction.tex:16). -/
inductive MemAnswer
  | pos
  | neg
  | dontCare
  deriving DecidableEq, Repr

/-- An observation tree (PTA), with states identified with their access sequences
(lsharpbox.tex:18-28). `states` is `Q_T`. `out w` is `F_T(w)`: `some true` = `+`,
`some false` = `-`, `none` = undefined. Plain data. Well-formedness is a proved
invariant of the program, not a field. -/
structure ObsTree (α : Type u) where
  /-- The tree states `Q_T`, as access sequences. -/
  states : Finset (List α)
  /-- The partial output `F_T`. -/
  out : List α → Option Bool

/-- `v ⊢ p # q`: the words `p ++ v` and `q ++ v` both have a defined output in `T`, and
the outputs differ, i.e. they conflict (preliminaries.tex:51, 188-192). -/
def Witness {α : Type u} (T : ObsTree α) (v p q : List α) : Prop :=
  ∃ b c : Bool, T.out (p ++ v) = some b ∧ T.out (q ++ v) = some c ∧ b ≠ c

/-- Apartness `p # q` in the observation tree: some witness exists
(preliminaries.tex:188-192). -/
def Apart {α : Type u} (T : ObsTree α) (p q : List α) : Prop :=
  ∃ v : List α, Witness T v p q

/-- An assignment to the SMT unknowns of encoding.tex:9-11, re-indexed 0-based.
`δ` is `δ_H`, `F` is `F_H`, and `f` is the paper's `f ∘ I`, indexed by tree words. -/
structure SmtModel (α : Type u) (n : ℕ) where
  /-- Hypothesis transition function `δ_H`. -/
  δ : Fin n → α → Fin n
  /-- Hypothesis acceptance `F_H` (`true` = 1). -/
  F : Fin n → Bool
  /-- The morphism unknown `f`, as a function of tree words. -/
  f : List α → Fin n

/-- Constraints (1)-(4) of encoding.tex:14-19, for tree `T`, basis `S`, basis
numbering `e` (the basis part of `I`, 0-based), and hypothesis size `n`.
The candidate sets `C(q) = {p ∈ S | ¬ q # p}` (lsharpbox.tex:35-38) are computed from
this `T` and `S`.

1. `δ_T(q,a)↓ ⇒ f(qa) = δ_H(f q, a)`;
2. `F_T(q)↓ ⇒ F_T(q) = F_H(f q)`;
3. `∀ q ∈ S, f q = I_q`;
4. `∀ q ∈ Q_T ∖ S, (∃ k, |S| < k ≤ n ∧ f q = k) ∨ (∃ p ∈ C(q), f q = I_p)`.
   0-based this reads `|S| ≤ f q` or `f q = e p` for a candidate `p`. -/
def SmtConstraints {α : Type u} (T : ObsTree α) (S : Finset (List α)) (e : List α → ℕ)
    (n : ℕ) (M : SmtModel α n) : Prop :=
  (∀ w ∈ T.states, ∀ a : α, w ++ [a] ∈ T.states → M.f (w ++ [a]) = M.δ (M.f w) a) ∧
  (∀ w ∈ T.states, ∀ b : Bool, T.out w = some b → M.F (M.f w) = b) ∧
  (∀ p ∈ S, (M.f p).val = e p) ∧
  (∀ q ∈ T.states, q ∉ S →
    S.card ≤ (M.f q).val ∨ ∃ p ∈ S, ¬ Apart T q p ∧ (M.f q).val = e p)

/-- The hypothesis extracted from a satisfying assignment (encoding.tex:30). Its states
are `Fin n`, transitions are `δ_H`, accepting states are `{i | F_H i = 1}`, and the start
state is `f []`. The paper leaves the start state implicit. This choice is forced by
the morphism condition `f(q₀_T) = q₀_H`. -/
def SmtModel.toDFA {α : Type u} {n : ℕ} (M : SmtModel α n) : DFA α (Fin n) where
  step := M.δ
  start := M.f []
  accept := {i | M.F i = true}

/-- A DFA `A` *separates* `L₁` and `L₂` when `L₁ ⊆ L(A)` and `L₂ ∩ L(A) = ∅`
(introduction.tex:3). -/
def Separates {α : Type u} {σ : Type*} (L₁ L₂ : Language α) (A : DFA α σ) : Prop :=
  L₁ ≤ A.accepts ∧ Disjoint L₂ A.accepts

/-- The teacher, as oracles (introduction.tex:14-19).
`mem w` answers a membership query. `valid i k H` answers the validity query that the
learner poses in round `i` for a hypothesis with states `Fin k`: `none` means "yes",
and `some w` gives a counterexample. Every hypothesis the learner can pose comes from the
solver, so it has state type `Fin k`. The round argument lets the counterexample be
chosen adaptively. -/
structure Teacher (α : Type u) where
  /-- Membership oracle. -/
  mem : List α → MemAnswer
  /-- Validity oracle: round, hypothesis size, hypothesis ↦ yes (`none`) or a
  counterexample. -/
  valid : ℕ → (k : ℕ) → DFA α (Fin k) → Option (List α)

/-- The teacher's contract for disjoint `L₁, L₂` (introduction.tex:14-19).
A membership answer is `+` iff `w ∈ L₁`, `-` iff `w ∈ L₂`, and `□` otherwise.
A validity answer is "yes" iff the hypothesis separates. Any counterexample lies in
`(L₁ ∖ L(H)) ∪ (L₂ ∩ L(H))` and may be chosen arbitrarily.
The four conjuncts, in order: `mem` gives `+` iff the word is in `L₁`; `mem` gives `-`
iff it is in `L₂`; `valid` says "yes" iff the hypothesis separates; any counterexample
is genuine.
(Stated as a conjunction rather than a `structure`, so that the model-closure checks,
which do not look inside a structure's fields, see everything the contract mentions.) -/
def Teacher.Correct {α : Type u} (L₁ L₂ : Language α) (t : Teacher α) : Prop :=
  (∀ w, t.mem w = .pos ↔ w ∈ L₁) ∧
  (∀ w, t.mem w = .neg ↔ w ∈ L₂) ∧
  (∀ i k (H : DFA α (Fin k)), t.valid i k H = none ↔ Separates L₁ L₂ H) ∧
  (∀ i k (H : DFA α (Fin k)) w, t.valid i k H = some w →
    (w ∈ L₁ ∧ w ∉ H.accepts) ∨ (w ∈ L₂ ∧ w ∈ H.accepts))

/-- The SMT solver, as an oracle (encoding.tex:3,30). `solve i T S e n` is its answer in
round `i` on the constraint system `SmtConstraints T S e n`: `some M` means SAT with
assignment `M`, and `none` means UNSAT. -/
structure SmtSolver (α : Type u) where
  /-- The solver's answer: round, tree, basis, basis numbering, size ↦ model or UNSAT. -/
  solve : ℕ → ObsTree α → Finset (List α) → (List α → ℕ) → (n : ℕ) → Option (SmtModel α n)

/-- The generic SMT contract, which is soundness and completeness with respect to
constraints (1)-(4) and nothing about what the constraints mean.
The first conjunct is soundness: a returned model satisfies the constraints.
The second is completeness: UNSAT only if no assignment satisfies them.
(A conjunction rather than a `structure`, for the same reason as `Teacher.Correct`.) -/
def SmtSolver.Correct {α : Type u} (s : SmtSolver α) : Prop :=
  (∀ i T S e n (M : SmtModel α n), s.solve i T S e n = some M → SmtConstraints T S e n M) ∧
  (∀ i T S e n, s.solve i T S e n = none → ∀ M : SmtModel α n, ¬ SmtConstraints T S e n M)

/-! ## The quantity -/

/-- `H` is a *minimal separating DFA* for `L₁, L₂`: it separates them, and no
**complete** DFA with fewer states separates them, i.e. none would be accepted by a
correct teacher (correctness.tex:43-46, "In other words" clause).
The competitors range over complete DFAs with any finite state type in universe `v`.
On the partial-DFA reading of "minimal" the claim is false; see `Model/Theorem.lean`. -/
def IsMinimalSeparating.{v, w} {α : Type u} {σ : Type w} [Fintype σ] (L₁ L₂ : Language α)
    (H : DFA α σ) : Prop :=
  Separates L₁ L₂ H ∧
    ∀ (σ' : Type v) [Fintype σ'] (H' : DFA α σ'),
      Fintype.card σ' < Fintype.card σ → ¬ Separates L₁ L₂ H'

end Formalization10LaumenCav26Dfa
