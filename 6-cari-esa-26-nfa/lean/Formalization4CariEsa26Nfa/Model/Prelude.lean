import Mathlib.Computability.NFA

/-!
# Vocabulary of `prop:frameworkEquivalence`

The paper (sections/framework.tex:29-39, sections/preliminaries-new.tex:3-12) builds,
from an NFA `𝒜 = (Q, Σ, Δ, I, F)` and a *partition oracle* `𝒪`, the automaton

  `𝒜_𝒪 = (2^Q, Σ, Δ_𝒪, 𝒪(I), F')`,  `Δ_𝒪(S, a) = 𝒪(Δ(S, a))`,  `F' = {S | S ∩ F ≠ ∅}`,

and claims `L(𝒜) = L(𝒜_𝒪)`.

## Encoding choices

* **NFA.** Mathlib's `NFA α σ` (`Mathlib/Computability/NFA.lean`): `step : σ → α → Set σ`,
  `start : Set σ`, `accept : Set σ`. This is the paper's `Δ : Q × Σ → 2^Q`, which the paper
  itself identifies with the relation `Δ ⊆ Q × Σ × Q` (preliminaries-new.tex:10).
  The set extension `Δ(S, a)` is Mathlib's `NFA.stepSet`, the word extension
  `Δ(S, w)` / `Δ^*` is `NFA.evalFrom`, and `Δ(I, w)` is `NFA.eval`.
  Finiteness of `Q` and `Σ` (preliminaries-new.tex:3) is not imposed: the proposition
  never uses it, so leaving the state and letter types arbitrary is a strictly more
  general statement; finite automata are the instance `[Fintype σ] [Fintype α]`.
* **Partition oracle.** Kept unbundled: an oracle is a plain function
  `O : Set σ → Set (Set σ)`, and "`O` is a partition oracle" is the hypothesis
  `∀ S, IsPartitionOf S (O S)`. The construction `framework` is defined for every such
  function, so the partition property enters a statement only where a theorem assumes it.
  In this encoding the paper's argument is directly available: the forward lifting uses
  the cover clause of `IsPartitionOf`, the backward extraction (lemma:predecessor and the
  base step `S₀ ⊆ I`) uses the "blocks are subsets" clause.
* **Trimming of `𝒜_𝒪`.** framework.tex:39 says `𝒜_𝒪` is "trimmed after construction by
  keeping only the states reachable from `𝒪(I)`". We define both the full construction
  (`framework`) and the restriction of an arbitrary NFA to its states reachable from its
  start set (`reachableStates`, `restrictReachable`), so the headline can cover both
  readings. The restriction removes only unreachable states; it does **not** remove
  non-co-reachable states, which would be a different object from framework.tex:39.
* **No choice function `𝒪(S, q)`.** The paper's `𝒪(S, q)` (app-framework.tex:3) is proof
  notation; the statement does not need it and it is not defined here.
-/

namespace Formalization4CariEsa26Nfa

/-! ## Vocabulary -/

/-- `IsPartitionOf S P`: the family of blocks `P` is a partition of the set `S`
(framework.tex:29: "`S = S₁ ⊎ ⋯ ⊎ Sₘ`").

The three clauses are
1. every block is nonempty,
2. every block is a subset of `S`,
3. every element of `S` lies in exactly one block (cover + pairwise disjointness).

Clause 1 is a **modelling convention**: the paper does not say whether `∅` may be a
block. Nonempty blocks are the standard reading and agree with the connected-component
oracles used later in the paper (disambiguationConditions-new.tex:11-16). The
proposition `prop:frameworkEquivalence` holds under either reading, since its proof uses
only clauses 2 and the existence half of 3. -/
def IsPartitionOf {σ : Type*} (S : Set σ) (P : Set (Set σ)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, B ⊆ S) ∧ (∀ q ∈ S, ∃! B, B ∈ P ∧ q ∈ B)

/-- The framework automaton `𝒜_𝒪` of framework.tex:31-37, for an NFA `M = 𝒜` and an
oracle `O = 𝒪`, component by component:

* states: `Set σ` (the paper's `2^Q`);
* transitions: `Δ_𝒪(S, a) = 𝒪(Δ(S, a))`, i.e. `S'` is an `a`-successor of `S` iff
  `S' ∈ O (M.stepSet S a)`;
* initial states: the blocks of `𝒪(I)`, i.e. `O M.start`;
* final states: `F' = {S | S ∩ F ≠ ∅}`.

This is defined for an arbitrary function `O`; the partition-oracle property is a
hypothesis of the theorems that need it. -/
def framework {α σ : Type*} (M : NFA α σ) (O : Set σ → Set (Set σ)) : NFA α (Set σ) where
  step S a := O (M.stepSet S a)
  start := O M.start
  accept := {S | (S ∩ M.accept).Nonempty}

/-- The states of an NFA `N` reachable from its start set: `{t | ∃ w, t ∈ N.eval w}`,
where `N.eval w = N.evalFrom N.start w` (Mathlib). For `N = framework M O` these are the
subsets reachable from the initial blocks `𝒪(I)` (framework.tex:39). -/
def reachableStates {α τ : Type*} (N : NFA α τ) : Set τ :=
  {t | ∃ w, t ∈ N.eval w}

/-- The restriction of an NFA `N` to its states reachable from its start set — the
"trimmed after construction" reading of framework.tex:39. Its state type is the subtype
of reachable states, and transitions, initial and final states are inherited from `N`
by preimage under `Subtype.val`. -/
def restrictReachable {α τ : Type*} (N : NFA α τ) : NFA α (reachableStates N) where
  step t a := Subtype.val ⁻¹' N.step t.1 a
  start := Subtype.val ⁻¹' N.start
  accept := Subtype.val ⁻¹' N.accept

/-! ## The quantity

The theorem is about the **language** `L(·)` of an NFA, which is Mathlib's
`NFA.accepts : Language α` (`= {x | ∃ S ∈ M.accept, S ∈ M.eval x}`), applied to `M` and
to `framework M O` (and its reachable restriction). No new definition is introduced.

The paper defines `L(𝒜)` through accepting runs `p₀ →a₁ p₁ ⋯ →aₙ pₙ` with `p₀ ∈ I`,
`pₙ ∈ F`, `n ≥ 0` (preliminaries-new.tex:3-8) and itself notes `w ∈ L(𝒜) ↔ Δ(I, w) ∩ F ≠ ∅`
(preliminaries-new.tex:12). The run-based reading is already proved equal to `accepts`
in Mathlib: `NFA.accepts_iff_exists_path`
(`x ∈ M.accepts ↔ ∃ s ∈ M.start, ∃ t ∈ M.accept, Nonempty (M.Path s t x)`, where
`NFA.Path s t x` is a run on `x` from `s` to `t`, including the empty run on `[]`).
Because that bridge is a proved library theorem, no open cross-check is stated here.
-/

/-! ## Vocabulary of `theo:UFA-disambiguation`

Paper: sections/disambiguationConditions-new.tex:8-47 (relational oracles, common future,
the theorem), sections/preliminaries-new.tex:3-20 (runs, size, isomorphism, unambiguity).

The theorem is about three things that the language-equality vocabulary above does not
cover: unambiguity of `𝒜_{𝒪_CF}` (counting accepting runs), an isomorphism of automata,
and a time bound for computing `CF_𝒜` on a finite, explicitly given NFA. The oracle and
the framework automaton `framework M (cfOracle M)` reuse `framework`, `reachableStates`,
`restrictReachable` and `IsPartitionOf` unchanged.

Naming: these are plain names in this namespace (`IsUnambiguous M`, not
`M.IsUnambiguous`). Generalized field notation on Mathlib's `NFA` only finds
`_root_.NFA.*`, so a namespaced `NFA.IsUnambiguous` would not resolve as `M.IsUnambiguous`
inside this namespace.
-/

/-- `p` and `q` **share a common future** in `M` (disambiguationConditions-new.tex:30-31):
there is a word `v` with `Δ(p, v) ∩ F ≠ ∅` and `Δ(q, v) ∩ F ≠ ∅`. Here `Δ(p, v)` is
Mathlib's `M.evalFrom {p} v`. The empty word is allowed, so any two final states share a
common future. `CF_𝒜` is the relation `commonFuture M`. It is symmetric by definition. It
is reflexive exactly at co-reachable states, and the paper derives reflexivity on all of
`Q` from its trimming convention (disambiguationConditions-new.tex:33-34). -/
def commonFuture {α σ : Type*} (M : NFA α σ) (p q : σ) : Prop :=
  ∃ v : List α, (M.evalFrom {p} v ∩ M.accept).Nonempty ∧ (M.evalFrom {q} v ∩ M.accept).Nonempty

/-- The **relational partition oracle** `𝒪_R(S) = κ(R ∩ (S × S))`
(disambiguationConditions-new.tex:9-17): the vertex sets of the connected components of the
undirected graph on vertex set `S` whose edges are the `R`-related pairs inside `S`.

Encoding: a block is the class of a point `q ∈ S` under the reflexive–transitive closure of
`R` restricted to `S`, i.e. the set of points `p` that `q` reaches by a finite chain of
`R`-steps that stays inside `S`.

* **Agreement with the paper.** When `R` is symmetric and reflexive on `S` (the paper's
  standing assumption, disambiguationConditions-new.tex:14), this is exactly
  `κ(R ∩ (S × S))`.
* **Modelling note (conservative extension).** A point `x ∈ S` without `R x x` has no
  edge in the paper's graph, so the paper's `κ` would leave it uncovered and would
  partition only `dom(R ∩ S×S)`. Here it gets its singleton block (or joins the block of
  its neighbours), so `relOracle R S` partitions all of `S` whenever `R` is symmetric.
  Consequently `cfOracle` is a partition oracle for every NFA, not only trimmed ones.
  The two oracles coincide on trimmed NFAs, where `CF_𝒜` is reflexive.
* `relOracle R ∅ = ∅`.

That `relOracle R S` partitions `S` for symmetric `R` is a proof obligation, not an
assumption. -/
def relOracle {σ : Type*} (R : σ → σ → Prop) (S : Set σ) : Set (Set σ) :=
  {B | ∃ q ∈ S, B = {p | Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) q p}}

/-- The **common-future oracle** `𝒪_CF := 𝒪_{CF_𝒜}` (disambiguationConditions-new.tex:35).
The scheme `𝒟_CF` assigns `𝒜 ↦ 𝒪_CF` (line 46). The automaton `𝒜_{𝒪_CF}` is
`framework M (cfOracle M)`, and its trimmed reading (framework.tex:39) is
`restrictReachable (framework M (cfOracle M))`. -/
def cfOracle {α σ : Type*} (M : NFA α σ) : Set σ → Set (Set σ) :=
  relOracle (commonFuture M)

/-- An **accepting run** of `M` over `w = a₁ ⋯ aₙ` (preliminaries-new.tex:3-7): a state
sequence `p₀ →a₁ p₁ ⋯ →aₙ pₙ` with `p₀ ∈ I`, `pₙ ∈ F` and `pᵢ ∈ Δ(pᵢ₋₁, aᵢ)` for every
`i`. `n = 0` (the empty word) is included. Every field other than `states` is a
proposition, so two accepting runs over the same word are equal iff their state sequences
are equal. Runs are thus identified with their state sequences, as in the paper.

Mathlib's `NFA.Path s t x` is the same notion with the endpoints as indices. The bridge
`NFA.mem_evalFrom_iff_nonempty_path` is available for proofs. -/
structure AcceptingRun {α σ : Type*} (M : NFA α σ) (w : List α) where
  /-- The state sequence `p₀, …, pₙ`, where `n = |w|`. -/
  states : Fin (w.length + 1) → σ
  /-- `p₀ ∈ I`. -/
  start_mem : states 0 ∈ M.start
  /-- `pₙ ∈ F`. -/
  accept_mem : states (Fin.last w.length) ∈ M.accept
  /-- `pᵢ₊₁ ∈ Δ(pᵢ, aᵢ₊₁)` for `i < n`. -/
  step_mem : ∀ i : Fin w.length, states i.succ ∈ M.step (states i.castSucc) (w.get i)

/-- `M` is **unambiguous** (a UFA, preliminaries-new.tex:20): every word has at most one
accepting run, i.e. any two accepting runs over the same word have the same state
sequence. -/
def IsUnambiguous {α σ : Type*} (M : NFA α σ) : Prop :=
  ∀ (w : List α) (r₁ r₂ : AcceptingRun M w), r₁.states = r₂.states

/-- An **isomorphism** of NFAs over the same alphabet (preliminaries-new.tex:14: "identical
up to renaming the states"): a bijection `e` of the state types that preserves and
reflects initial states, final states and transitions. -/
structure NFAIso {α σ τ : Type*} (M : NFA α σ) (N : NFA α τ) where
  /-- The renaming of states. -/
  e : σ ≃ τ
  /-- Initial states correspond. -/
  start_iff : ∀ p, p ∈ M.start ↔ e p ∈ N.start
  /-- Final states correspond. -/
  accept_iff : ∀ p, p ∈ M.accept ↔ e p ∈ N.accept
  /-- Transitions correspond. -/
  step_iff : ∀ p a q, q ∈ M.step p a ↔ e q ∈ N.step (e p) a

/-- A **finite, explicitly given NFA** `𝒜 = (Q, Σ, Δ, I, F)`, the input of the part (3)
time claim. The states are a type `σ` (finite wherever `size` is used). `Δ ⊆ Q × Σ × Q`
is a finite set of triples `(p, a, q)` (preliminaries-new.tex:3, 10), and `I`, `F` are
finite sets. The alphabet type `α` need not be finite: only letters that occur in `Δ`
matter, and `|Σ|` is not part of `|𝒜|`. Decidable equality of states and letters, which
the algorithm needs, is supplied by instance arguments where it is used. It is not part of
this data. -/
structure FinNFA (α σ : Type*) where
  /-- The transition relation `Δ`, as a finite set of triples `(p, a, q)`. -/
  trans : Finset (σ × α × σ)
  /-- The initial states `I`. -/
  init : Finset σ
  /-- The final states `F`. -/
  final : Finset σ

/-- The Mathlib NFA presented by a `FinNFA`: `Δ(p, a) = {q | (p, a, q) ∈ Δ}`, start `I`,
accept `F`. `CF_𝒜` of a finite input is `commonFuture A.toNFA`, the same relation that
defines `cfOracle`. -/
def FinNFA.toNFA {α σ : Type*} (A : FinNFA α σ) : NFA α σ where
  step p a := {q | (p, a, q) ∈ A.trans}
  start := ↑A.init
  accept := ↑A.final

/-- The **size** `|𝒜| = |Q| + |Δ|` (preliminaries-new.tex:14). It counts every state
(including unreachable ones) and every transition triple, and it excludes `|Σ|`. -/
def FinNFA.size {α σ : Type*} [Fintype σ] (A : FinNFA α σ) : ℕ :=
  Fintype.card σ + A.trans.card

end Formalization4CariEsa26Nfa
