import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Prelude: vocabulary and the objective quantity

Paper correspondence ledger
----------------------------
* `neurips_2025.tex:279-303` (problem setting, stream triples, tagged presentation
  copies, equation `eq:fs_definition`) -> `StreamEntry`, `Copy`, `Placement`,
  `miss`, `topicCoverage`, `coverage`, `streamCoverage`.
* `neurips_2025.tex:298-303` and `appendix.tex:381-390` (repeated presentations are
  distinct copies; distinct copy identifiers) -> `Copy` carries an arrival index and
  a `Placement` tag (candidate-partition or visit tag).
* `appendix.tex:497-519` (`nu(f,A,e)` prefix order) and `algo/StreamAlgWhole.tex:8-18`
  -> `copyBefore` (total order refining stream arrival order, ties broken by the
  declared placement key), `prefixBefore`, `nu`.
* `neurips_2025.tex:575-579` (guess set `P = {δ, 2δ, ..., ceil(U/δ)δ}`) ->
  `guessCount`, `guessList`, `guesses`, `sumGuessSizes`.
* `neurips_2025.tex:286-303` (expected coverage `f`) and `appendix.tex:35-41`
  (marginal notation) -> `miss`, `topicCoverage`, `coverage`, `marginalGain`,
  `marginalCopy`.
* `neurips_2025.tex:276-303, 351-365` (`T = ∑ a_i`, visit positions
  `r_1 < ... < r_T`) -> `visitPositions`, `visitCount`, `visitPos`.
* `neurips_2025.tex:348-407` (visit-tagged offline solutions) and
  `neurips_2025.tex:587-592` (multiplicative competitive conclusion) ->
  `Feasible`, `offlineOPT`, `unionOutputs`, `competitiveInequality`.

The supporting-lean tree named in the planning contract is not present in this
worktree.  The closed-form expected-coverage function is therefore stated directly
from equation `eq:fs_definition`; no alternative objective or probability space is
introduced.  The monotonicity/submodularity consequences are stated as open
obligations in `Model/Theorem.lean` (the five-file ownership of this pass has no
separate `Model/ProblemSetting.lean`, so the problem-setting definitions live in
the quantity section above and the objective cross-check obligations live in
`Model/Theorem.lean`).
-/

set_option autoImplicit false

namespace Formalization24WangNeurips25Stre

/-! ## Vocabulary -/

/-- One stream record `(V_i, p_i, a_i)`.  The field order is named to remove the
`(V_i,p_i,a_i)` versus `(collect,access,p)` ambiguity in the source.  `item` is
the indicator of the covered topic subset `V_i`, `probability` is `p_i`, and
`access` is the visit flag `a_i`. -/
structure StreamEntry (Topic : Type) where
  item : Topic → Bool
  probability : ℝ
  access : Bool

/-- Identity tag of a tagged presentation copy.  Candidate-partition copies are
tagged by the STORM guess and candidate index; copies returned at a visit carry a
visit tag together with the producing guess and candidate index. -/
inductive Placement where
  | partition (guess candidate : ℕ)
  | visit (visitIdx guess candidate : ℕ)
  deriving DecidableEq, Repr

/-- A tagged presentation copy: an underlying arrival position plus a declared
tag.  Distinct tags keep repeated presentations in different candidate sets or at
different visits distinct ground elements of `f` and `nu`. -/
structure Copy (N : ℕ) where
  arrival : Fin N
  placement : Placement
  deriving DecidableEq, Repr

/-- The declared tie-breaking key of a placement tag. -/
def placementKey : Placement → ℕ × ℕ × ℕ × ℕ
  | .partition g j => (0, g, j, 0)
  | .visit t g j => (1, t, g, j)

/-- Lexicographic comparison of four naturals. -/
def lex4Lt (a b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 ||
    (a.1 = b.1 &&
      (a.2.1 < b.2.1 ||
        (a.2.1 = b.2.1 &&
          (a.2.2.1 < b.2.2.1 ||
            (a.2.2.1 = b.2.2.1 && a.2.2.2 < b.2.2.2)))))

/-- The declared total order on tagged copies refining stream arrival order.
Equal-arrival copies are ordered by `placementKey`. -/
def copyBefore {N : ℕ} (a b : Copy N) : Bool :=
  a.arrival.val < b.arrival.val ||
    (a.arrival = b.arrival &&
      lex4Lt (placementKey a.placement) (placementKey b.placement))

/-- The topics covered by the copy at arrival `e.arrival`. -/
def copyCovers {Topic : Type} {N : ℕ} (stream : Fin N → StreamEntry Topic)
    (e : Copy N) (c : Topic) : Bool :=
  (stream e.arrival).item c

/-- The click probability of the presentation copy. -/
def copyProb {Topic : Type} {N : ℕ} (stream : Fin N → StreamEntry Topic)
    (e : Copy N) : ℝ :=
  (stream e.arrival).probability

/-- Number of guesses `ceil(U / δ)` implemented as `(U + δ - 1) / δ`; for
`δ = 0` Lean's natural division yields `0`. -/
def guessCount (U δ : ℕ) : ℕ :=
  (U + δ - 1) / δ

/-- The ordered list of guesses `δ, 2δ, ..., ceil(U/δ)δ`. -/
def guessList (U δ : ℕ) : List ℕ :=
  (List.range (guessCount U δ)).map (fun i => δ * (i + 1))

/-- The guess set `P`. -/
def guesses (U δ : ℕ) : Finset ℕ :=
  (guessList U δ).toFinset

/-- The summed guess sizes `∑_{g ∈ P} g = ∑_{i=1}^{ceil(U/δ)} δ i`. -/
def sumGuessSizes (U δ : ℕ) : ℕ :=
  (guessList U δ).sum

/-! ## The quantity -/

/-- Per-topic miss probability: the product of `(1 - p_e)` over copies covering
topic `c`. -/
def miss {Topic ι : Type} (covers : ι → Topic → Bool) (prob : ι → ℝ)
    (c : Topic) (S : Finset ι) : ℝ :=
  ∏ e ∈ S.filter (fun e => covers e c = true), (1 - prob e)

/-- Per-topic coverage probability `g_c(S) = 1 - ∏ (1-p_e)`. -/
def topicCoverage {Topic ι : Type} (covers : ι → Topic → Bool) (prob : ι → ℝ)
    (c : Topic) (S : Finset ι) : ℝ :=
  1 - miss covers prob c S

/-- Expected number of covered topics `f(S) = ∑_c g_c(S)`. -/
def coverage {Topic ι : Type} [Fintype Topic] (covers : ι → Topic → Bool)
    (prob : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ c : Topic, topicCoverage covers prob c S

/-- Marginal gain `f(A | B) = f(A ∪ B) - f(B)`. -/
def marginalGain {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ)
    (A B : Finset ι) : ℝ :=
  f (A ∪ B) - f B

/-- Single-copy marginal gain `f(e | B)`. -/
def marginalCopy {ι : Type} [DecidableEq ι] (f : Finset ι → ℝ)
    (e : ι) (B : Finset ι) : ℝ :=
  f (insert e B) - f B

/-- The prefix of `A` strictly before `e` in the declared copy order. -/
def prefixBefore {N : ℕ} (A : Finset (Copy N)) (e : Copy N) : Finset (Copy N) :=
  A.filter (fun x => copyBefore x e = true)

/-- Prefix-truncated marginal `nu` for tagged copies. -/
def nu {N : ℕ} (cov : Finset (Copy N) → ℝ) (A : Finset (Copy N))
    (e : Copy N) : ℝ :=
  marginalGain cov {e} (prefixBefore A e)

/-- The paper's objective `f` instantiated at the tagged copies of a stream. -/
def streamCoverage {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (S : Finset (Copy N)) : ℝ :=
  coverage (copyCovers stream) (copyProb stream) S

/-- Prefix-truncated marginal `nu(f, A, e)` for a stream's tagged copies. -/
def streamNu {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (A : Finset (Copy N))
    (e : Copy N) : ℝ :=
  nu (streamCoverage stream) A e

/-- The positions of visits (`access = true`) in stream order. -/
def visitPositions {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) : List (Fin N) :=
  (List.finRange N).filter (fun i => (stream i).access = true)

/-- The actual number of visits `T = ∑_i a_i`. -/
def visitCount {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) : ℕ :=
  (visitPositions stream).length

/-- The `t`-th visit position `r_t`, zero-based (`t : Fin T`). -/
def visitPos {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) (t : Fin (visitCount stream)) : Fin N :=
  (visitPositions stream).get ⟨t.val, t.isLt⟩

/-- A visit-tagged offline solution: a finite set of tagged copies, at most `k`
for every visit, each copy tagged by that visit and drawn from arrivals at or
before that visit's position.  The canonical offline tag is
`Placement.visit t 0 0`, so there is one ground copy per arrival and visit. -/
def Feasible {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) (k : ℕ)
    (O : Finset (Copy N)) : Prop :=
  (∀ e ∈ O, ∃ t : Fin (visitCount stream),
    e.placement = Placement.visit t.val 0 0 ∧
      e.arrival.val ≤ (visitPos stream t).val) ∧
    (∀ t : Fin (visitCount stream),
      (O.filter (fun e => e.placement = Placement.visit t.val 0 0)).card ≤ k)

/-- The offline optimum `OPT`: the supremum of `f(O)` over all visit-tagged
feasible selections.  The feasible family is finite, so this is a finite
maximum (recorded as an open proof obligation in `Analysis/`). -/
noncomputable def offlineOPT {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (k : ℕ) : ℝ :=
  sSup { y : ℝ | ∃ O : Finset (Copy N),
    Feasible stream k O ∧ y = streamCoverage stream O }

/-- Union of a list of returned tagged sets. -/
def unionOutputs {N : ℕ} (outputs : List (Finset (Copy N))) : Finset (Copy N) :=
  outputs.foldr (fun s acc => s ∪ acc) ∅

/-- The multiplicative competitive inequality
`f(returnedUnion) ≥ OPT / (8 δ)`, stated without division by `OPT` so that
`OPT = 0` and `T = 0` are included. -/
def competitiveInequality {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (k δ : ℕ)
    (returned : Finset (Copy N)) : Prop :=
  streamCoverage stream returned ≥
    offlineOPT stream k / (8 * (δ : ℝ))

/-- Set monotonicity vocabulary for a set function on finite sets. -/
def MonotoneSet {ι : Type} (F : Finset ι → ℝ) : Prop :=
  ∀ A B : Finset ι, A ⊆ B → F A ≤ F B

/-- Set submodularity vocabulary for a set function on finite sets. -/
def SubmodularSet {ι : Type} [DecidableEq ι] (F : Finset ι → ℝ) : Prop :=
  ∀ A B : Finset ι, F (A ∪ B) + F (A ∩ B) ≤ F A + F B

end Formalization24WangNeurips25Stre
