import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# Exact distance preservation by directed acyclic graphs

Following main.tex:169–184, adjacency determines which ordered pairs count as
edges. Keeping each support separate lets us count their union while measuring
each route entirely within one member. A local quiver turns adjacency proofs
into arrows, so a route records its vertices in order and its weight adds under
concatenation. This lets the proof expand shortcuts along a shortest route.
-/

namespace Formalization48AssadiStoc25Paths

/-! ## Vocabulary -/

/-- Weights off the directed support have no effect on paths or edge counts. -/
structure WeightedDigraph (V W : Type*) where
  support : Digraph V
  w : V → V → W

variable {V W : Type*}

/-- Each adjacent pair has a unique arrow. Different graphs on the same vertex
type use their own quivers. -/
@[instance_reducible]
def WeightedDigraph.quiver (H : WeightedDigraph V W) : Quiver.{0} V where
  Hom u v := PLift (H.support.Adj u v)

/-- Read the original integer weights in the same units as the cover weights. -/
noncomputable def castWeights (G : WeightedDigraph V ℕ) : WeightedDigraph V ℝ where
  support := G.support
  w u v := G.w u v

/-- The empty walk contributes zero on the diagonal. An empty set of walks
has infimum `⊤`, giving infinite distance to an unreachable target. -/
noncomputable def dist (H : WeightedDigraph V ℝ) (s t : V) : EReal :=
  letI := H.quiver
  ⨅ p : Quiver.Path s t, ((Quiver.Path.addWeightOfEPs H.w p : ℝ) : EReal)

/-- A cycle requires at least one arc, including the case of a loop. -/
def Acyclic (H : WeightedDigraph V W) : Prop :=
  ∀ v, ¬ Relation.TransGen H.support.Adj v v

open scoped Classical

/-- Directed edges counted once per ordered pair, independently of weights. -/
noncomputable def edges [Fintype V] (H : WeightedDigraph V W) : Finset (V × V) :=
  Finset.univ.filter fun e => H.support.Adj e.1 e.2

/-- The cover pays once for each additional pair, even across multiple DAGs.
Both short and long shortcuts contribute to this same set. -/
noncomputable def extra [Fintype V] {g : ℕ} (G : WeightedDigraph V ℕ)
    (D : Fin g → WeightedDigraph V ℝ) : Finset (V × V) :=
  (Finset.univ.biUnion fun i => edges (D i)) \ edges G

/-! ## The quantity -/

/-- The size of this indexed cover is `g`, including repeated members.
Each DAG may assign its own finite real weights. The infimum is taken
separately for each ordered pair and is `⊤` when `g = 0`. -/
def IsExactDAGCover {g : ℕ} (G : WeightedDigraph V ℕ)
    (D : Fin g → WeightedDigraph V ℝ) : Prop :=
  (∀ i, Acyclic (D i)) ∧
  ∀ s t, (⨅ i : Fin g, dist (D i) s t) = dist (castWeights G) s t

end Formalization48AssadiStoc25Paths
