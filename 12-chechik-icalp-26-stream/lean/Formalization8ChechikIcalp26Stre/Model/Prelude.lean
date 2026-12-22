import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Graph, presentation and requested output

* intro.tex 3–5 and prelim.tex 18–23,43 → `Presents`. The vertex enumeration
  is metadata. For a naming equivalence e : V ≃ Fin n use G.comap e.symm,
  map the stream by Sym2.map e in place and read the result back along e.
  The transport of degrees, edges and colorings is a proof obligation.
  We read arbitrary order as one insertion per unordered edge, replayed in
  the same order. Duplicate insertions and changing replay orders are unspecified.
* prelim.tex 20 → `palette`, using the actual SimpleGraph.maxDegree even at zero.
  No integrality or spare color is presumed.
* intro.tex 26–28 → `Success`. A stored assignment is decoded to zero-based
  natural names. Keeping its graph separate from the program permits an
  incidence proof for each scan without granting access to adjacency.
* alg.tex 19–21,55–61,76–83,101–108 → `Scalar` and `rounded`. The proposed
  slack base is the integer q. The cap uses K. Ceil the scaled cap for
  comparison with n and floor the unscaled cap for comparison with child
  cardinalities. These choices require transport from the printed real tests.
* prelim.tex 57–75 and concentration.tex 4–16 → `BinaryLaw`. Count uniform
  indices on the binary domain before grouping. The law requires distinct
  functions. Existence, small domains and the grouped law remain open.
-/

set_option autoImplicit false

namespace Formalization8ChechikIcalp26Stre

/-! ## Vocabulary -/

def Presents {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : List (Sym2 V)) : Prop :=
  σ.Nodup ∧ σ.toFinset = G.edgeFinset

noncomputable def palette (η : ℝ) (Δ : ℕ) : ℕ :=
  Δ + ⌊η * Δ⌋₊

abbrev Answer (n : ℕ) := Option (Fin n → ℕ)

/-- Finite descriptions of the scalar comparisons that need real semantics. -/
inductive Scalar where
  | extra (Δ : ℕ)
  | halfExtra (Δ : ℕ)
  | residual (n Δ : ℕ)
  | cap (K Δ M t : ℕ)
  | slack (q Δ M t : ℕ)
  | scaledCap (u K Δ M t : ℕ)

noncomputable def rounded (η : ℝ) : Scalar → ℕ
  | .extra Δ => ⌊η * Δ⌋₊
  | .halfExtra Δ => ⌈η * Δ / 2⌉₊
  | .residual n Δ => ⌊(n : ℝ) / 2 ^ (400 * Real.sqrt (Real.logb 2 Δ))⌋₊
  | .cap K Δ M t => ⌊(K : ℝ) * (1 + 1 / Real.logb 2 Δ) ^ t / (M : ℝ) ^ t⌋₊
  | .slack q Δ M t => ⌈(q : ℝ) * (1 - 1 / Real.logb 2 Δ) ^ t / (M : ℝ) ^ t⌉₊
  | .scaledCap u K Δ M t =>
      ⌈(u : ℝ) * K * (1 + 1 / Real.logb 2 Δ) ^ t / (M : ℝ) ^ t⌉₊

/-- Binary domain length, independence order and reciprocal error. -/
abbrev BinaryParams := ℕ × ℕ × ℕ

/-- Pointwise error on exactly k distinct inputs. This says nothing about
shorter marginals when the domain is too small to pad the tuple. -/
def BinaryLaw (p : BinaryParams) (size : ℕ) (readBit : ℕ → ℕ → Bool) : Prop :=
  0 < size ∧
  (∀ i j : Fin size, (∀ x : Fin p.1, readBit i x = readBit j x) → i = j) ∧
  ∀ (x : Fin p.2.1 ↪ Fin p.1) (y : Fin p.2.1 → Bool),
    let hits := Finset.univ.filter fun i : Fin size => ∀ a, readBit i (x a) = y a
    |(hits.card : ℝ) / size - 1 / (2 : ℝ) ^ p.2.1| ≤ 1 / (p.2.2 : ℝ)

/-- Scalar and binary-family read-offs. Only the two domain lengths and
the fanout exponent vary in the family calls (alg.tex 67–69). -/
def AccessSpec (η : ℝ) (scalar : Scalar → ℕ) (count : BinaryParams → ℕ)
    (bit : BinaryParams × ℕ × ℕ → Bool) : Prop :=
  scalar = rounded η ∧
  ∃ C : ℕ, 0 < C ∧ ∀ N m : ℕ, 0 < N → 0 < m →
    let p : BinaryParams := (N * m, 10 * m, (10 * (2 ^ m) ^ 5) ^ 10)
    BinaryLaw p (count p) (fun i x => bit (p, i, x)) ∧
    count p ≤ C * p.2.2 ^ 3 * 2 ^ (3 * p.2.1) * (Nat.log 2 p.1 + 1) ^ 3

/-! ## The quantity -/

/-- Success includes the particular map returned, even when some vertices are isolated. -/
def Success {n : ℕ} (G : SimpleGraph (Fin n)) (K : ℕ) (out : Answer n) : Prop :=
  ∃ a, out = some a ∧ (∀ v, a v < K) ∧ ∀ u v, G.Adj u v → a u ≠ a v

end Formalization8ChechikIcalp26Stre
