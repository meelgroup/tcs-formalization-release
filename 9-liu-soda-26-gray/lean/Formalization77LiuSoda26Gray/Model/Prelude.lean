import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Vocabulary for the GenS pivot Gray code theorem (`thm:GrayKN`, main.tex:499-501)

Liu–Sawada-style generation of the spanning trees of the complete graph `K_n`.
This file holds the objects the algorithm manipulates and the property the
headline theorem is about. No lemmas live here.

## Encoding decisions (and why)

* **Vertices.** The paper's vertex `i + 1` (main.tex:166, 284, 476) is
  `(i : Fin n)`; the paper's root, vertex `1`, is `0 : Fin n`. This is an
  order-preserving relabelling, so "the `j`-th smallest vertex" of the level
  encoding (main.tex:289-291) is unchanged. It matches the 0-indexed Python
  (appendix/appendix_complete.tex:102-107).
* **`K_n` and its spanning trees.** `K_n` is `(⊤ : SimpleGraph (Fin n))`. Every
  `SimpleGraph (Fin n)` is a subgraph of `⊤` on the full vertex set, so "spanning
  tree of `K_n`" (main.tex:177-178) is exactly Mathlib's `SimpleGraph.IsTree` on
  `SimpleGraph (Fin n)`. Mathlib's `Connected` includes `Nonempty (Fin n)`, which
  is why the headline needs `1 ≤ n`.
* **Parent map.** The paper keeps a global parent pointer `π` with `π(1) = 0`
  marking the root (main.tex:475-476). Here `ParentMap n := Fin n → Option (Fin n)`,
  `none` marking the root. What the algorithm *prints* is `π`; what the theorem is
  about is its undirected graph `ParentMap.toGraph π` with edges `{v, π v}`. The
  claims (tree, exactly once, pivot) are therefore all stated on undirected
  graphs, never on parent maps.
* **Pivot.** main.tex:214 (edge exchange) and main.tex:241-242 (pivot = the two
  exchanged edges share a vertex). `IsPivot` keeps the shared-vertex conjunct.
* **Case (b) sibling choice.** Algorithm 1 line 19 (main.tex:466, 492) sets
  `π(c_{δ₀}) ← c_j` for *some* `j` with `b_j > 0` and does not say which. The
  model makes the choice a parameter `sel : SiblingSelector n` that sees the
  current parent map, the ordered list `C`, and the new word `t_ℓ`; its only
  obligation is `SiblingSelectorSpec`. The headline quantifies over every such
  selector, which is the paper's "some `c_j`" read literally. The Python
  linked-list tail (appendix/appendix_complete.tex:83-85) is one admissible
  selector.
* **The level encoding** `T = (t₁,…,t_h)` (main.tex:284-300) is not a separate
  definition here: inside the algorithm it is computed from `π` by
  `Program.levelWord` (Algorithm 1 lines 7-10), and in the proof it is
  `Analysis` content (the bijection behind `lem:exhaust`). The theorem does not
  mention it, so by the surface rules it is not vocabulary.

## Cross-check of the quantity

`IsPivotGrayCode` is the paper's "pivot Gray code for the spanning trees of
`K_n`" (main.tex:157, 200-210, 241-242, 504): every listed graph is a spanning
tree, every spanning tree is listed, nothing is listed twice, and consecutive
entries differ by a pivot (`List.IsChain`, the pinned name of the former
`List.Chain'`). The paper does not require cyclicity (main.tex:200-210), so no
condition relates the last and first entries. Mathlib has no notion of a
combinatorial Gray code, so there is no library declaration to cross-check
against.
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray

/-! ## Vocabulary -/

/-- The global parent map `π` of Algorithm 1 (main.tex:475-476): `π v = some p` means
`p` is the parent of `v`; `π v = none` marks the root (the paper's `π(1) = 0`).
Paper vertex `i + 1` is `(i : Fin n)`. -/
abbrev ParentMap (n : ℕ) : Type := Fin n → Option (Fin n)

/-- The undirected graph printed for a parent map: the edges `{v, π v}` for every
non-root `v` (main.tex:478, "Print spanning tree"). `SimpleGraph.fromRel`
symmetrises the relation and drops loops. -/
def ParentMap.toGraph {n : ℕ} (π : ParentMap n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => π u = some v)

/-- `T'` is obtained from `T` by a single *pivot* (main.tex:214, 241-242): remove an
edge `e` of `T`, add an edge `f` not in `T`, and `e`, `f` share a common endpoint. -/
def IsPivot {n : ℕ} (T T' : SimpleGraph (Fin n)) : Prop :=
  ∃ e ∈ T.edgeSet, ∃ f ∉ T.edgeSet,
    T'.edgeSet = insert f (T.edgeSet \ {e}) ∧ ∃ v : Fin n, v ∈ e ∧ v ∈ f

/-- The case-(b) sibling choice of Algorithm 1 line 19 (main.tex:466, 492), left open
by the paper. Arguments: the current parent map `π` (before the update), the ordered
list `C` of vertices below level `ℓ-1`, and the new word `t_ℓ` emitted by `NextK`.
Result: the 0-based position `j` in `C`; the algorithm sets `π(c_{δ₀}) ← c_j`. -/
abbrev SiblingSelector (n : ℕ) : Type := ParentMap n → List (Fin n) → List ℕ → ℕ

/-- The only requirement Algorithm 1 places on the case-(b) choice: "`c_j ∈ C` where
`b_j > 0`". Whenever the new word has a positive entry, the selected position holds a
positive entry (an out-of-range position reads as `0`, so it is excluded). Nothing
else — in particular no ordering condition on `j` — is required. -/
def SiblingSelectorSpec {n : ℕ} (sel : SiblingSelector n) : Prop :=
  ∀ (π : ParentMap n) (C : List (Fin n)) (t : List ℕ),
    (∃ j : ℕ, 0 < t.getD j 0) → 0 < t.getD (sel π C t) 0

/-! ## The quantity -/

/-- A *pivot Gray code for the spanning trees of `K_n`* (main.tex:157, 241-242, 504):
the list consists of spanning trees of `K_n`, contains every spanning tree of `K_n`,
contains none twice, and any two consecutive entries differ by a pivot. Not required
to be cyclic. -/
def IsPivotGrayCode {n : ℕ} (L : List (SimpleGraph (Fin n))) : Prop :=
  (∀ T ∈ L, T.IsTree) ∧
  (∀ T : SimpleGraph (Fin n), T.IsTree → T ∈ L) ∧
  L.Nodup ∧
  L.IsChain IsPivot

end Formalization77LiuSoda26Gray
