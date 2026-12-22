import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Vocabulary of the 4-pass catalytic `F_k` algorithm (Theorem `thm:calculating F_k`)

Source: `Catalytic-Streaming-Final-Version.tex`, Theorem `thm:calculating F_k`
(:204-211), its proof (:232-242), Algorithm 1 (:244-256), Definition
`def:cat streaming` (:121-146), Remark (:148-152), Appendix A / Algorithm 2
(:925-986).

This file holds the memory model the algorithm runs on and the quantity the theorem
is about. It holds no lemmas and no assumptions.

## Encoding choices (and why)

* **Stream.** A stream over `[n]` is `σ : List (Fin n)`. Items are 0-indexed, so the
  paper's item `i ∈ {1,…,n}` is `Fin n`. Its length `σ.length` is the paper's `m`.
  Typing the items as `Fin n` encodes the hypothesis "stream over `[n]`" (:205), so
  no side condition is needed.
* **Frequencies.** `f_i` (:162-163) is Mathlib's `σ.count i` (`List.count`). No new
  definition is introduced, so later proofs use Mathlib's `List.count_cons` and
  related lemmas directly.
* **Register values.** Every register holds an element of `ZMod q` (Remark :150-151).
  `q` is arbitrary: composite moduli and `q = 0` (`ZMod 0 = ℤ`) are allowed.
* **Catalytic registers.** They are indexed by `CatReg n k := Fin n × Fin (k+1)`.
  Slot `(i, 0)` is the paper's `r_i` (the role of `r` in the Powering Lemma), and
  slot `(i, j)` for `1 ≤ j ≤ k` is `r_{i,j}` (written `r_j^i` in Algorithm 1). One
  index type removes the paper's overloaded subscripts (:239, :247, :931).
  `Fintype.card (CatReg n k) = n * (k+1)` is the catalytic-register claim of :210.
* **Regular registers.** They are indexed by the three-element type `RegReg`. `out`
  is the paper's output register `r_o` and holds a `ZMod q` value. `item` and `inner`
  are the loop counters of the offline phases (item index `i` and inner index `j`).
  They are held as *control state* in `ℕ`, not as `ZMod q` values, so no hidden
  guard `q ≥ n` arises. The paper never lists its regular registers beyond `r_o`
  (:233); this fixed three-register workspace is the model's reading of
  "`O(1)` regular registers". The coefficients `c_j` are hard-wired program
  constants and are not stored. Temporaries for evaluating one ring expression such
  as `c_j · r_{i,j} · r_i^j` are not modelled separately: each such assignment is
  one paper-level operation. No register bit widths are claimed.
* **Register-level catalytic memory.** The initial catalytic contents range over all
  of `CatReg n k → ZMod q`. Definition :123 speaks of an arbitrary bit string. When
  `q` is not a power of 2, some bit strings encode no residue; those are outside the
  register model and are not covered.
-/

namespace Formalization70KaplanEsa26Cataly

/-! ## Vocabulary -/

/-- Index set of the catalytic registers. `(i, 0)` is `r_i`; `(i, j)` with
`1 ≤ j ≤ k` is `r_{i,j}`. There are `n * (k+1)` of them (:210, :233). -/
abbrev CatReg (n k : ℕ) := Fin n × Fin (k + 1)

/-- Catalytic memory: one `ZMod q` value per catalytic register. The initial
contents `τ` (the paper's `τ_i`, `τ_{i,j}`) are an arbitrary element of this type. -/
abbrev CatMem (n k q : ℕ) := CatReg n k → ZMod q

/-- Index set of the regular registers: the output register `r_o` and the two loop
counters of the offline phases. It is a fixed type that does not depend on
`n`, `m`, `k` or `q`. -/
inductive RegReg where
  /-- The output register `r_o` (:233, :247). -/
  | out
  /-- Loop counter for the item index `i ∈ [n]` of `∀ i ∈ [n], run I_t^i`. -/
  | item
  /-- Loop counter for the inner index `j ∈ [k]` of the powering programs. -/
  | inner
  deriving DecidableEq

/-- The three regular registers, enumerated. -/
instance : Fintype RegReg :=
  Fintype.ofList [.out, .item, .inner] (fun r => by cases r <;> decide)

/-- What each regular register holds. `r_o` holds a `ZMod q` value. The loop counters
hold natural numbers as control state, which avoids a hidden `q ≥ n` guard. -/
def RegVal (q : ℕ) : RegReg → Type
  | .out => ZMod q
  | .item => ℕ
  | .inner => ℕ

/-- The regular workspace: one value per regular register. The algorithm's state
carries exactly this, so the regular-register count is `Fintype.card RegReg`. -/
abbrev Workspace (q : ℕ) := (r : RegReg) → RegVal q r

/-- The complete memory of the algorithm at any point of its execution: the
catalytic memory and the regular workspace. Nothing else is retained between steps.
The stream is never stored; it is read only during a pass. -/
structure State (n k q : ℕ) where
  /-- Catalytic memory, `n * (k+1)` registers. -/
  cat : CatMem n k q
  /-- Regular workspace, `Fintype.card RegReg` registers. -/
  reg : Workspace q

/-- What one run of the algorithm returns. `out` is the final value of `r_o`
(Algorithm 1 line 8, "Return `r_o`"). `cat` is the complete final catalytic memory,
which Definition :142 requires to equal its initial contents. `passes` is the number
of forward passes over the stream that the executed phase list contains. -/
structure RunResult (n k q : ℕ) where
  /-- The returned value of `r_o`. -/
  out : ZMod q
  /-- The complete catalytic memory when the algorithm ends. -/
  cat : CatMem n k q
  /-- Number of forward sequential passes over the stream. -/
  passes : ℕ

/-! ## The quantity -/

/-- The `k`-th frequency moment `F_k(σ) = ∑_{i=1}^n f_i^k` (:208), a natural number,
with `f_i = σ.count i`. Lean's convention `0^0 = 1` gives `Fk 0 σ = n`. This is also
what Algorithm 1 returns at `k = 0`, since `I_2` adds `r_i^0 = 1` per item. It is
not the Applications' `F_0` (number of distinct items), which is out of scope.
Mathlib has no frequency-moment definition, so this one is new. -/
def Fk {n : ℕ} (k : ℕ) (σ : List (Fin n)) : ℕ :=
  ∑ i : Fin n, σ.count i ^ k

end Formalization70KaplanEsa26Cataly
