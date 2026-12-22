import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# `Formalization5ReinstadtlerEsa25H.Model.Prelude`

The shared mathematical vocabulary of the paper's weighted streaming hypergraph
matching problem (paper.tex:165-173) and the quantity its quality lemma is about.
There are no lemmas and no assumptions here; every later proof imports this file
rather than restating what a hyperedge, a conflict set or a matching weight is.

## Encoding decisions

* Hyperedges carry identities: the edges are an index type `I` together with
  `edge : I → Finset V`, not a bare set of vertex subsets.  Two distinct indices
  may have the same vertex set, and vertex disjointness is therefore decided on
  `edge a` and `edge b`, never on index inequality.  This is the author's
  explicit requirement and it makes the conflict set a `Finset I`, so a matching
  edge that meets an arriving edge in several vertices is counted exactly once
  in the acceptance test.
* The paper's array `B` of per-vertex references is modelled by the matching `M`
  it encodes (author decision): `B v ≠ ⊥` exactly when some `e ∈ M` has
  `v ∈ edge e`.  `State` below stores only `M` and the run history `D`.
* The paper's convention `W(⊥) = 0` (paper.tex:475) is encoded by
  `Phi wt edge M e = W wt (conflict edge M e)`, which is the empty sum `0`
  when no edge of `M` meets `e`.
* Weights are real numbers with a strict positivity hypothesis supplied at the
  theorem, matching the paper's `W : E → ℝ_{>0}` rather than a nonnegative type.
* No cost, space, time, query, probability or machine-model vocabulary occurs
  here.  The selected claim is the deterministic quality lemma, not the paper's
  `O(n)` space or `O(d |E|)` work remark and not the optimisation of `alpha`.

## Correspondence ledger

| Paper | Lean |
| --- | --- |
| `V`, `E` with edge identities (paper.tex:165-166) | `V`, `I`, `edge : I → Finset V` |
| hyperedge weight `W : E → ℝ_{>0}` (paper.tex:166) | `wt : I → ℝ` plus the theorem's `∀ i, 0 < wt i` |
| `W(M) := ∑_{e ∈ M} W(e)` (paper.tex:173) | `W wt M` |
| conflicting edges (paper.tex:477) | `Meets edge a b`, `conflict edge M e` |
| matching = pairwise disjoint edges (paper.tex:172) | `PairwiseDisjoint edge M` |
| matching of stream edges | `IsMatchingOfStream edge stream M` |
| `Φ_e := W(C)` (paper.tex:475) | `Phi wt edge M e` |
| current matching and replaced edges (author decision) | `State.M`, `State.D` |
-/

set_option autoImplicit false

open scoped BigOperators

namespace Formalization5ReinstadtlerEsa25H

/-! ## Vocabulary -/

/-- The weight of a finite set of edge indices: `W wt S = ∑_{e ∈ S} wt e`
(paper.tex:173).  This is the quantity the quality lemma bounds.  It is defined
here in the vocabulary section because the algorithm's `Phi` is also a `W`-sum;
there is no separate Mathlib definition of a hypergraph matching weight to
duplicate.  Definitionally it is `Finset.sum S wt`. -/
def W {I : Type} (wt : I → ℝ) (S : Finset I) : ℝ :=
  ∑ e ∈ S, wt e

/-- Two indexed hyperedges meet when their vertex sets share a vertex.  This is
the paper's conflict relation (paper.tex:477); it is stated on vertex sets, not
on indices, so two distinct indices with the same vertex set still meet. -/
abbrev Meets {V I : Type} [DecidableEq V] (edge : I → Finset V) (a b : I) : Prop :=
  (edge a ∩ edge b).Nonempty

/-- A finite set of edge indices is a matching when its edges are pairwise
vertex-disjoint (paper.tex:172). -/
def PairwiseDisjoint {V I : Type} (edge : I → Finset V) (M : Finset I) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (edge a) (edge b)

/-- A matching all of whose edges occur in the stream.  This is the predicate
used both for the matching returned by `SwapSet` and for the universally
quantified comparison matching `M*` of the headline. -/
def IsMatchingOfStream {V I : Type} [DecidableEq I] (edge : I → Finset V)
    (stream : List I) (M : Finset I) : Prop :=
  M ⊆ stream.toFinset ∧ PairwiseDisjoint edge M

/-- The conflict set `C` of an arriving edge `e`: the edges of the current
matching `M` that meet `e`.  It is a `Finset I`, so an edge meeting `e` in
several vertices is counted once (paper.tex:477). -/
def conflict {V I : Type} [DecidableEq V] [DecidableEq I]
    (edge : I → Finset V) (M : Finset I) (e : I) : Finset I :=
  M.filter (fun c => Meets edge c e)

/-- `Φ_e`, the total weight of the conflict set, each conflicting edge counted
once (paper.tex:475).  It is `0` when `C` is empty, encoding `W(⊥) = 0`. -/
def Phi {V I : Type} [DecidableEq V] [DecidableEq I]
    (wt : I → ℝ) (edge : I → Finset V) (M : Finset I) (e : I) : ℝ :=
  W wt (conflict edge M e)

/-- The run state of `SwapSet`: `M` is the current matching and `D` is the set
of edge indices ever removed from `M`.  The paper's per-vertex array `B` is
modelled by `M` (author decision), and `D` is run history used by the proof
invariants. -/
structure State (I : Type) where
  /-- The current matching. -/
  M : Finset I
  /-- The edge indices removed from the matching so far. -/
  D : Finset I

/-! ## The quantity -/

/-
The quantity the selected claim is about is `W wt S` for a finite set `S` of
edge indices, defined in the vocabulary section above because `Phi` is a
`W`-sum.  The headline's two quantities are `W wt Mstar` for an admissible
comparison matching `Mstar` and `W wt M` for the matching `M` returned by
`SwapSet`; the theorem states

`W wt Mstar ≤ (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) * W wt M`.

No positivity of `W wt M` is needed, so the empty stream reads `0 ≤ 0`.  The
representation is definitionally `Finset.sum S wt`; Mathlib has no named
hypergraph-matching weight, so `W` is the project's name for the paper's
`W(M)` and the cross-check against `Finset.sum` is by definitional equality.
-/

end Formalization5ReinstadtlerEsa25H
