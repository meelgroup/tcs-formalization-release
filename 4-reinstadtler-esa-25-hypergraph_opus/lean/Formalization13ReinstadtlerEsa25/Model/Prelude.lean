import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Prelude: hypergraph vocabulary for Lemma `experiment:swap`

Paper: Reinstädtler et al., ESA 2025, Appendix A ("Quality Guarantee for SwapSet"),
Lemma `experiment:swap` (target.tex:698-706), with the preliminaries at
target.tex:162-173.

## Encoding

* A vertex set `V` is a type with `[Fintype V] [DecidableEq V]` (target.tex:165,
  "a set `V` of `n` vertices"). The finiteness is supplied at the use sites.
* A hyperedge is its vertex set, `Finset V`. The hyperedge set is
  `E : Finset (Finset V)`. Since `E` is a set of subsets of `V`, there are no
  parallel copies of one vertex set (target.tex:165-166). Multi-hypergraphs are
  outside the paper's definition and outside this encoding.
* The weights are `w : Finset V → R`. Only the values on `E` are read. Positivity
  `∀ e ∈ E, 0 < w e` is a theorem hypothesis, not part of this vocabulary.
* Nonemptiness of hyperedges is not part of the vocabulary either. The theorem
  states it as a visible hypothesis; see the `Model/Theorem.lean` header for why
  it is needed. In particular, `IsMatching` deliberately *allows* `∅`, so the
  comparison domain is exactly the paper's.

## Correspondence ledger

* target.tex:167, "rank `d := max_{e∈E} |e|`" → `rank` (`E.sup Finset.card`;
  this is `0` when `E = ∅`).
* target.tex:172, "a matching is a subset `M ⊂ E` of pairwise disjoint hyperedges"
  → `IsMatching`. The paper's `⊂` is read as `⊆`.
* target.tex:173, "`W(M) := ∑_{e∈M} W(e)`" → `setWeight`. It is also used for
  `Φ_e = W(C)` in the program (target.tex:475, 478), where the convention
  `W(⊥) = 0` is realised by leaving `⊥` out of `C`.

`setWeight` is generic in the commutative monoid of weights. This lets
`Model/Program.lean` stay executable: Lean's comparison of reals is classical, so
the program is written over an arbitrary linearly ordered weight semiring and the
theorem instantiates it at `ℝ`.

Mathlib has no hypergraph matching notion (only `SimpleGraph.Subgraph.IsMatching`
for graphs), so `IsMatching` is defined here. It uses Mathlib's
`Set.PairwiseDisjoint` and `Finset` disjointness.
-/

set_option autoImplicit false

namespace Formalization13ReinstadtlerEsa25

/-! ## Vocabulary -/

section Vocabulary

variable {V : Type*}

/-- The rank `d` of the hypergraph with hyperedge set `E`: the maximum hyperedge
size, `d := max_{e ∈ E} |e|` (target.tex:167, restated at target.tex:699).
It is `0` when `E` is empty. -/
def rank (E : Finset (Finset V)) : ℕ :=
  E.sup Finset.card

/-- `M` is a matching of the hypergraph with hyperedge set `E` (target.tex:172):
`M ⊆ E`, and distinct hyperedges of `M` are vertex-disjoint. The empty hyperedge
is not excluded. Nonemptiness is a hypothesis on `E` in the theorem, not a
restriction of the comparison matchings. -/
def IsMatching (E M : Finset (Finset V)) : Prop :=
  M ⊆ E ∧ (M : Set (Finset V)).PairwiseDisjoint id

end Vocabulary

/-! ## The quantity -/

section Quantity

variable {V : Type*} {R : Type*}

/-- The weight of a set of hyperedges, `W(M) := ∑_{e ∈ M} W(e)` (target.tex:173).
The theorem compares `setWeight w M'` for an arbitrary matching `M'` with
`setWeight w` of the SwapSet output. -/
def setWeight [AddCommMonoid R] (w : Finset V → R) (M : Finset (Finset V)) : R :=
  ∑ e ∈ M, w e

end Quantity

end Formalization13ReinstadtlerEsa25
