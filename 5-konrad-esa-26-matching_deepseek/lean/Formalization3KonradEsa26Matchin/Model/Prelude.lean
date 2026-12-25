import Mathlib.Data.Finset.Lattice.Fold

/-!
# Bipartite vocabulary and the quantity of `lem:aug-path-length`

This module holds the non-library vocabulary of the audit surface for the ALT
lemma `lem:aug-path-length` (main.tex:200-217) and the quantity the lemma is
about. There are no theorems, no assumptions, and no proofs here.

## Correspondence ledger

Paper location -> Lean declaration(s)

* main.tex:123-128, the bipartite graph `G = (A,B,E)` with `E ⊆ A × B`
  -> the type variables `A`, `B` and the edge set `E : Finset (A × B)`, together
  with the finite/decidable instance binders on the theorem in
  `Model/Theorem.lean`. `A` and `B` are distinct types, so a vertex is either an
  `A`-vertex or a `B`-vertex.
* main.tex:126-143 (algorithm `alg:1-eps`, line 5), `Γ(a)`
  -> `Nbrs E a`, the `B`-neighbours of `a`.
* main.tex:74, "matching"
  -> `IsMatching E M`: `M ⊆ E` plus uniqueness of the `A`-endpoint and of the
  `B`-endpoint (no two distinct edges of `M` share an endpoint).
* main.tex:74 and 137, "maximal matching"
  -> `IsMaximalIn H N`: `N` is a matching in `H`, and every edge of `H` has an
  `A`- or `B`-endpoint covered by `N`. This is the maximality the algorithm
  uses in each round; it is a hypothesis of the main theorem, not a
  strengthening of `Reachable`.
* main.tex:136-138, `A(M)` and `B(N)`
  -> `Averts M` and `Bverts M`, the sets of `A`- and `B`-endpoints of `M`.
* main.tex:136-138 (lines 8-9), the round update
  -> `stepM M N` (drop the `M`-edges whose `B`-endpoint is in `B(N)`, then add
  `N`) and `stepC c N` (increment `c` exactly on `B(N)`). The operational
  counter includes the first assignment; see main.tex:157 versus 160.
* main.tex:200-206, an augmenting path of length `2k+1`
  -> `AugPath OPT M k`, an explicit alternating sequence
  `a_0 b_1 a_1 … b_k a_k b_{k+1}` with distinct `A`-vertices `a_0 … a_k`,
  distinct `B`-vertices `b_1 … b_{k+1}`, `a_i b_{i+1} ∈ OPT`, `a_i b_i ∈ M`
  for `1 ≤ i ≤ k`, and `a_0`, `b_{k+1}` unmatched in `M`. The index `i` of
  `Fin (k+1)` is the paper's `i`, so the `M`-edges are `a_{i+1} b_{i+1}`.
* main.tex:193-196, `S_r`
  -> `Starts OPT M`, the `A(OPT)`-vertices that begin some `AugPath`.
* main.tex:135 and 159, `\cmin(a)`
  -> `cmin c E a`, the least `c(b)` over `b ∈ Γ(a)`.
* main.tex:136, the demand subgraph `H_r`
  -> `Demand E M c`: the `E`-edges from an `A`-vertex unmatched in `M` to a
  `B`-neighbour with `c(b) = cmin c E a`.
* main.tex:201, "the state at the beginning of iteration `r`" for every `r`
  -> `Reachable E M c`, an inductive relation from `(∅, 0)` through any finite
  number of rounds, each round supplied its own matching inside the current
  demand subgraph.

## Conventions and deliberate relaxations

* **`cmin` on an isolated vertex.** The paper defines `\cmin(a)` only for
  `A`-vertices with a nonempty neighbourhood (main.tex:135, 159). `cmin` is
  totalized to `0` on an empty neighbourhood. Every vertex that appears in the
  claims has an `OPT`-neighbour; the `0` branch is never load-bearing and must
  not be used to discharge a claim.
* **`c` is the operational counter.** `c(b)` increases exactly when `b ∈ B(N)`
  in a round, including the first time `b` receives a mate (main.tex:160). It is
  not the prose "number of times `b` changed partners" (main.tex:157), which
  would leave `c(b) = 0` after a first match.
* **`OPT` is any matching.** The paper fixes `OPT` to be maximum
  (main.tex:177); the statement takes any `IsMatching E OPT`, which is a
  deliberate generalization, not a restriction.
* **`N` is any matching in `H`.** The paper computes a maximal `N_r`
  (main.tex:137); `Reachable.step` accepts any matching inside `Demand E M c`,
  which covers every maximal choice. Maximality is not used by the proof.
* **No freezing, no `ε`, no round bound.** The variant modelled is
  `alg:1-eps` without the freezing constraint (main.tex:148), and the round
  bound `49/ε²` (main.tex:134) plays no part. `Reachable` admits any finite
  number of rounds, including zero.
* **No symmetric-difference object.** The paper writes paths in `M_r ⊕ OPT`;
  the alternating edge memberships are stated directly in `AugPath`. The bridge
  that every `AugPath` edge lies in `M ⊕ OPT` is a proof obligation under
  `Analysis/`.

## Layout note

`Model/Program.lean` is restricted to executable definitions. `Reachable` is a
`Prop`-valued state relation, i.e. a specification rather than an executable
step; it therefore lives here with the other shared specifications, together
with `Demand`, `stepM`, `stepC` (which its constructor mentions) and the path
vocabulary `AugPath`, `Starts`. The executable round and run functions are in
`Model/Program.lean`.
-/

namespace Formalization3KonradEsa26Matchin

set_option autoImplicit false

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-! ## Vocabulary -/

/-- `Γ(a)`: the `B`-vertices adjacent to `a`, i.e. `{b ∈ B : (a,b) ∈ E}`. -/
def Nbrs (E : Finset (A × B)) (a : A) : Finset B :=
  (E.filter (fun e => e.1 = a)).image Prod.snd

/-- `A(M)`: the `A`-endpoints of the edges in `M`. -/
def Averts (M : Finset (A × B)) : Finset A := M.image Prod.fst

/-- `B(M)`: the `B`-endpoints of the edges in `M`. -/
def Bverts (M : Finset (A × B)) : Finset B := M.image Prod.snd

/-- `M` is a matching contained in the edge set `E`: `M ⊆ E` and no two edges
of `M` share an `A`-endpoint or a `B`-endpoint (main.tex:74). -/
def IsMatching (E M : Finset (A × B)) : Prop :=
  M ⊆ E ∧ (∀ a b b', (a, b) ∈ M → (a, b') ∈ M → b = b') ∧
    (∀ a a' b, (a, b) ∈ M → (a', b) ∈ M → a = a')

/-- `N` is a maximal matching of the edge set `H` (main.tex:74): `N` is a
matching contained in `H`, and every edge of `H` has an `A`-endpoint or a
`B`-endpoint covered by `N`. This is the paper's maximality, "cannot be
enlarged by adding an edge outside of the matching to it" (main.tex:74),
required of the round's matching `N_r` in `H_r` (main.tex:137) and used by
Property P3 (main.tex:170).

It is a separate specification from `Reachable`, which continues to accept any
matching inside the demand subgraph: maximality is a condition on the caller's
per-round input, not a restriction built into the round relation. -/
def IsMaximalIn (H N : Finset (A × B)) : Prop :=
  IsMatching H N ∧ ∀ e ∈ H, e.1 ∈ Averts N ∨ e.2 ∈ Bverts N

/-- The matching update of one round (main.tex:138, line 8):
`M' = {ab ∈ M : b ∉ B(N)} ∪ N`. -/
def stepM (M N : Finset (A × B)) : Finset (A × B) :=
  (M.filter (fun e => e.2 ∉ Bverts N)) ∪ N

/-- The counter update of one round (main.tex:139, line 9): `c(b)` is
incremented by one exactly for `b ∈ B(N)` and left unchanged otherwise. The
increment also applies to the first time `b` receives a mate. -/
def stepC (c : B → ℕ) (N : Finset (A × B)) : B → ℕ :=
  fun b => c b + if b ∈ Bverts N then 1 else 0

/-- An explicit simple augmenting path `a_0 b_1 a_1 … b_k a_k b_{k+1}` of
length `2k+1` (main.tex:200-206).

The `A`-vertices `a_0, …, a_k` and the `B`-vertices `b_1, …, b_{k+1}` are each
pairwise distinct; `a_i b_{i+1} ∈ OPT` for `0 ≤ i ≤ k`; `a_i b_i ∈ M` for
`1 ≤ i ≤ k`; and `a_0` and `b_{k+1}` are unmatched in `M`. With `i : Fin (k+1)`
the field `a i` is the paper's `a_i` and `b i` is the paper's `b_{i+1}`; hence
the `M`-edges are `(a i.succ, b i.castSucc)`, i.e. `a_{i+1} b_{i+1}`. -/
structure AugPath (OPT M : Finset (A × B)) (k : ℕ) where
  /-- The `A`-vertices `a_0, …, a_k`. -/
  a : Fin (k + 1) → A
  /-- The `B`-vertices `b_1, …, b_{k+1}`. -/
  b : Fin (k + 1) → B
  /-- The `A`-vertices are pairwise distinct. -/
  a_inj : Function.Injective a
  /-- The `B`-vertices are pairwise distinct. -/
  b_inj : Function.Injective b
  /-- `a_i b_{i+1} ∈ OPT` for every `0 ≤ i ≤ k`. -/
  opt_edge : ∀ i : Fin (k + 1), (a i, b i) ∈ OPT
  /-- `a_i b_i ∈ M` for every `1 ≤ i ≤ k`. -/
  m_edge : ∀ i : Fin k, (a i.succ, b i.castSucc) ∈ M
  /-- `a_0` is unmatched in `M`. -/
  first_unmatched : ∀ b' : B, (a ⟨0, Nat.succ_pos k⟩, b') ∉ M
  /-- `b_{k+1}` is unmatched in `M`. -/
  last_unmatched : ∀ a' : A, (a', b (Fin.last k)) ∉ M

/-! ## The quantity

The quantity the lemma is about is `cmin c E a`, the minimum counter value on
the neighbourhood of `a`, and its level sets over the augmenting-path starts
`Starts OPT M`. The demand subgraph and the round relation are stated after it,
because both are defined in terms of `cmin`. -/

/-- `\cmin(a) = min { c(b) : b ∈ Γ(a) }`, the least counter value over the
`B`-neighbours of `a` (main.tex:135, 159). The minimum is taken over the
`ℕ`-values `c(b)`, not over `B`-elements, so no order on `B` is needed.

On an `A`-vertex with empty neighbourhood the paper leaves `\cmin` undefined;
this definition returns `0` there. The case is documented in the module
docstring and is never used by the claims: every vertex appearing in a claim
has an `OPT`-neighbour. -/
def cmin (c : B → ℕ) (E : Finset (A × B)) (a : A) : ℕ :=
  if h : (Nbrs E a).Nonempty then (Nbrs E a).inf' h c else 0

/-- The demand subgraph `H_r` of one round (main.tex:136, line 6): the edges
`(a,b) ∈ E` with `a` unmatched in `M` and `c(b) = cmin c E a`. -/
def Demand (E M : Finset (A × B)) (c : B → ℕ) : Finset (A × B) :=
  E.filter (fun e => e.1 ∉ Averts M ∧ c e.2 = cmin c E e.1)

/-- `(M,c)` is the state at the beginning of some iteration, reached from the
initial state `(∅, c ≡ 0)` by any finite number of ALT rounds (main.tex:201).

A round takes an arbitrary matching `N` inside the current demand subgraph
`Demand E M c` — maximality of `N` is not required (main.tex:137), and there is
no freezing constraint, no `ε` and no round bound (main.tex:134, 148). -/
inductive Reachable (E : Finset (A × B)) : Finset (A × B) → (B → ℕ) → Prop where
  /-- The initial state of `alg:1-eps` (main.tex:132, line 2): `M = ∅` and
  `c(b) = 0` for all `b`. -/
  | init : Reachable E ∅ (fun _ => 0)
  /-- One round: given a reachable state `(M,c)` and a matching `N` inside
  `Demand E M c`, the next state is `(stepM M N, stepC c N)` (main.tex:138-139). -/
  | step {M : Finset (A × B)} {c : B → ℕ} {N : Finset (A × B)}
      (hr : Reachable E M c) (hN : IsMatching (Demand E M c) N) :
      Reachable E (stepM M N) (stepC c N)

/-- `S_r`: the set of `a ∈ A(OPT)` that occur as the first vertex `a_0` of an
augmenting path of some length `2k+1` in `M ⊕ OPT` (main.tex:193-196).

The set is filtered from `Averts OPT`, matching `S_r ⊆ A(OPT)`. It is not
specialized to a fixed `k`: a start is recorded whenever *some* augmenting path
begins there. -/
noncomputable def Starts (OPT M : Finset (A × B)) : Finset A := by
  classical
  exact (Averts OPT).filter (fun a => ∃ k : ℕ, ∃ P : AugPath OPT M k,
    P.a ⟨0, Nat.succ_pos k⟩ = a)

end Formalization3KonradEsa26Matchin
