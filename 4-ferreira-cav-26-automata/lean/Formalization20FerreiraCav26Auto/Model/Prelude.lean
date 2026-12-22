import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Computability.Partrec

/-!
# Vocabulary and quantity for `thm:flearn_correct`

This file is the vocabulary half of the audit surface for the paper
"Learning Weighted Finite Automata" (theorem `thm:flearn_correct`).  It contains
no theorem and no assumption: only the objects the theorem talks about and the
one property it concludes.

The later files are `Model/Program.lean` (the executable transcription of
`alg:learn`) and `Model/Theorem.lean` (the headline).

## Correspondence ledger

| Paper | Lean |
| --- | --- |
| semiring `S`, finite alphabet `Σ` (`main.tex:99-139`) | `{S} [Semiring S]`, `{Sigma} [Fintype Sigma]` on the theorem (the finite-alphabet field is a setting assumption, not used by the proof) |
| WFA `⟨Q, init, trans, fin⟩` with finite nonempty `Q`, `main.tex:141-147` | `WFA S Sigma` with `n : Nat`, `hn : 0 < n`, `init : Fin n → S`, `trans : Sigma → Fin n → Fin n → S`, `fin : Fin n → S` |
| state count of a WFA | `WFA.nStates` |
| row-vector/matrix product `main.tex:149-164` | `mulRow` |
| `sem(A)(ε) = init · fin`, `sem(A)(a w) = (init · trans a) · ... · fin`, left to right | `evalFrom`, `WFA.sem` |
| observation set `O ⊆ Σ*` and `O`-correctness, `main.tex:286-293` | `Set (List Sigma)` and `OCorrect L O A` |
| recognizable weighted language `L ∈ S^rat`, `main.tex:164` | `Recognizable L` |
| teacher `T = ⟨mem, eq⟩`, `main.tex:267-282` | `Teacher S Sigma L` (`mem`, `mem_spec`, `eq : WFA S Sigma → Option (List Sigma)`, `eq_true_iff`, `eq_cex`, plus computability fields) |
| `getaut[mem, O, n]` and its soundness contract `def:getaut`, `main.tex:328-343` | `GetautSound` over a result relation `Option (WFA S Sigma)` |
| loop state `(O, n, H)`, `main.tex:298-322` | `LearnState`, `initialState` |
| a terminating run of `alg:learn`, `main.tex:304-321` | inductive relation `Learns` |
| minimal WFA, `main.tex:149-164` | `Minimal` |
| language dimension `|L|`, `main.tex:164` | `langDim` |

## Representation choices

* `sem` keeps the paper's left-to-right order, `init * trans a₁ * ... * trans a_k * fin`.
  `Semiring` is Mathlib's, which does not assume commutativity.
* `false` (the `H` sentinel and `getaut`'s "no `n`-state `O`-correct WFA") is
  `Option.none`; a returned automaton is `Option.some A`.  `true` (the
  equivalence-query answer) is `Option.none` in `Teacher.eq`; a counterexample is
  `Option.some w`.  `Option` makes the two sentinels disjoint from real data.
* `getaut` is a `Prop`-valued relation over results, not a total function, so its
  partiality (only terminating calls are specified) and its non-determinism (the
  paper never asserts a unique returned WFA) are both preserved.  `GetautSound`
  restricts its statement to finite nonempty `O` and `n ≥ 1`, exactly as in
  `def:getaut`; no completeness is assumed.
* The semantic teacher contract holds for every teacher in def:teacher.
  Partial correctness needs only the answers, independently of computability.
  This strengthens the result to include noncomputable oracles and avoids
  requiring countable encodings of arbitrary semirings.
* The main loop is the big-step relation `Learns` (the theorem-facing interface).
  Its `falseStep` changes `n` to `n + 1`, its `cexStep` keeps `n` and replaces `O`
  by `O ∪ {w}`, and its `halt` constructor returns the automaton.  The executable
  fuel-indexed refinement lives in `Model/Program.lean`; the paper's `H` slot is
  not part of `Learns` because every iteration overwrites it by calling `getaut`,
  so only the initial `H = false` matters and it is fixed by not appearing.

`langDim` is not defined in Mathlib (there is no notion of a weighted-automaton
state count), so it is defined here rather than cross-checked against a library
definition.  The equivalence `Minimal A ↔ A.sem = L ∧ A.nStates = langDim L`,
the specification of `langDim`, and `1 ≤ langDim L` are proof obligations for the
analysis layer.
-/

set_option autoImplicit false

namespace Formalization20FerreiraCav26Auto

/-! ## Vocabulary -/

/-- A weighted finite automaton over a semiring `S` and an alphabet `Sigma`.
The state set is `Fin n` with `n ≥ 1`, matching the paper's finite nonempty
state set. -/
structure WFA (S : Type) [Semiring S] (Sigma : Type) where
  /-- The number of states. -/
  n : Nat
  /-- The state set is nonempty. -/
  hn : 0 < n
  /-- The initial row vector. -/
  init : Fin n → S
  /-- The transition matrix for each letter. -/
  trans : Sigma → Fin n → Fin n → S
  /-- The final column vector. -/
  fin : Fin n → S

namespace WFA

/-- The number of states of a WFA. -/
def nStates {S : Type} [Semiring S] {Sigma : Type} (A : WFA S Sigma) : Nat := A.n

end WFA

/-- Row vector times matrix: `(v * M) j = Σ i, v i * M i j`. -/
def mulRow {S : Type} [Semiring S] {n : Nat} (v : Fin n → S)
    (M : Fin n → Fin n → S) : Fin n → S :=
  fun j => ∑ i, v i * M i j

/-- The weighted run of `A` from an arbitrary row vector `v`: the paper's
left-to-right product `v * trans a₁ * ... * trans a_k * fin`. -/
def evalFrom {S : Type} [Semiring S] {Sigma : Type} (A : WFA S Sigma)
    (v : Fin A.n → S) : List Sigma → S
  | [] => ∑ i, v i * A.fin i
  | a :: w => evalFrom A (mulRow v (A.trans a)) w

/-- The weighted language recognized by a WFA, starting from `A.init`. -/
def WFA.sem {S : Type} [Semiring S] {Sigma : Type} (A : WFA S Sigma) :
    List Sigma → S :=
  evalFrom A A.init

/-- `A` is `O`-correct for `L` when its semantics agrees with `L` on every word
of `O`.  No finiteness or nonemptiness of `O` is required here. -/
def OCorrect {S : Type} [Semiring S] {Sigma : Type} (L : List Sigma → S)
    (O : Set (List Sigma)) (A : WFA S Sigma) : Prop :=
  ∀ w, w ∈ O → A.sem w = L w

/-- A weighted language is recognizable when some WFA recognizes it. -/
def Recognizable {S : Type} [Semiring S] {Sigma : Type} (L : List Sigma → S) :
    Prop :=
  ∃ A : WFA S Sigma, A.sem = L

/-- A teacher for `L`: a correct output-query oracle `mem` and an equivalence
query `eq` whose `none` answer means "recognizes `L`" and whose `some w` answer
is a genuine counterexample.  The proof works for every such pair of
oracles and thus applies to computable teachers in particular. -/
structure Teacher (S : Type) [Semiring S] (Sigma : Type) (L : List Sigma → S) where
  /-- Output-query oracle. -/
  mem : List Sigma → S
  /-- `mem` is exactly `L`. -/
  mem_spec : ∀ w, mem w = L w
  /-- Equivalence query: `none` is `true`, `some w` is a counterexample word. -/
  eq : WFA S Sigma → Option (List Sigma)
  /-- `eq A = true` exactly when `A` recognizes `L`. -/
  eq_true_iff : ∀ A, eq A = none ↔ A.sem = L
  /-- A counterexample really disagrees with `L`. -/
  eq_cex : ∀ A w, eq A = some w → A.sem w ≠ L w

/-- Soundness of a `getaut` relation, from `def:getaut` (`main.tex:328-343`).
For every finite nonempty observation set `O` and every `n ≥ 1`, and for every
terminating call returning `r`: the answer is `false` (`none`) exactly when no
`n`-state `O`-correct WFA exists, and a returned automaton `H` is an `n`-state
`O`-correct WFA.  `getaut` takes `mem` and the arguments in the paper's order
`getaut(mem, O, n)`. -/
def GetautSound {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop)
    (mem : List Sigma → S) : Prop :=
  ∀ O, O.Finite → O.Nonempty → ∀ n, 1 ≤ n → ∀ r, Getaut mem O n r →
    ((r = none ↔ ¬ ∃ A : WFA S Sigma, A.nStates = n ∧ OCorrect L O A) ∧
     (∀ H, r = some H → H.nStates = n ∧ OCorrect L O H))

/-- The state of the paper's main loop: the observation set, the state budget
and the current hypothesis (`none` is `false`). -/
structure LearnState (S : Type) [Semiring S] (Sigma : Type) where
  /-- Current observation set. -/
  O : Set (List Sigma)
  /-- Current state budget. -/
  n : Nat
  /-- Current hypothesis, `none` being the `false` sentinel. -/
  H : Option (WFA S Sigma)

/-- The initial loop state: `O = {ε}`, `n = 1`, `H = false`. -/
def initialState {S : Type} [Semiring S] (Sigma : Type) : LearnState S Sigma :=
  { O := {[]}, n := 1, H := none }

/-- A terminating big-step run of `alg:learn` from the loop-top state `(O, n)`,
returning the automaton `H`.  The `mem` index is the output-query oracle handed
to `getaut`; `alg:learn` always uses `T.mem`, which the theorem supplies.  The
starting hypothesis is `false`: it is not a parameter because the first action
of every iteration overwrites it by calling `getaut`.  The constructors record
every control-flow step of `main.tex:304-321`. -/
inductive Learns {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (T : Teacher S Sigma L)
    (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop) :
    (List Sigma → S) → Set (List Sigma) → Nat → WFA S Sigma → Prop
  /-- `getaut` returns some `H` and `eq H = true`: return `H`. -/
  | halt {mem O n H} : Getaut mem O n (some H) → T.eq H = none →
      Learns T Getaut mem O n H
  /-- `getaut` returns `false`: increment the budget and continue. -/
  | falseStep {mem O n H} : Getaut mem O n none →
      Learns T Getaut mem O (n + 1) H → Learns T Getaut mem O n H
  /-- `getaut` returns some `H` and `eq H = some w`: add `w` to `O`, keep `n`. -/
  | cexStep {mem O n H w H'} : Getaut mem O n (some H) → T.eq H = some w →
      Learns T Getaut mem (O ∪ {w}) n H' → Learns T Getaut mem O n H'

/-! ## The quantity -/

/-- Weak minimality: no WFA with strictly fewer states recognizes the same
weighted language.  This is the paper's notion; it does not assert uniqueness
of the automaton. -/
def Minimal {S : Type} [Semiring S] {Sigma : Type} (A : WFA S Sigma) : Prop :=
  ∀ A' : WFA S Sigma, A'.sem = A.sem → A.nStates ≤ A'.nStates

/-- The language dimension `|L|`: the least number of states of a WFA
recognizing `L`, defined noncomputably with `Nat.find` from recognizability.
The value is the number of states of any minimal WFA recognizing `L`. -/
noncomputable def langDim {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (hL : Recognizable L) : Nat :=
  @Nat.find (fun n => ∃ A : WFA S Sigma, A.nStates = n ∧ A.sem = L)
    (Classical.decPred _)
    (by rcases hL with ⟨A, hA⟩; exact ⟨A.nStates, A, rfl, hA⟩)

end Formalization20FerreiraCav26Auto
