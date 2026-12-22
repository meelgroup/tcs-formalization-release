import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Defs

/-!
# Two-Visits: vocabulary and the quantity

The objects of Def. `def:2V` (main.tex:487-489) and the property Theorem
`thrm:distinct_linear` (main.tex:770-772) is about.

## Conventions pinned here (and used everywhere downstream)

* **Input.** An instance is `n : ℕ` together with `d : Fin n → ℕ`.  Paper node
  `i ∈ [n]` (1-based) is `⟨i - 1, _⟩ : Fin n`, and its deadline `d_i` is
  `d ⟨i - 1, _⟩`.  The paper's input conditions (non-decreasing, positive, and —
  for this theorem — distinct, hence strictly increasing) are *not* bundled here:
  the theorem states them as hypotheses `StrictMono d` and `∀ i, 0 < d i`, so the
  vocabulary below is meaningful for every `d`.
* **Schedule.** A schedule is a list of entries `(node, kind)`.  The entry at
  0-based list index `k` occupies **paper position `k + 1`**; positions run from
  `1` to `2n`, and position `0` is "the beginning of the schedule"
  (main.tex:441, footnote).  `Schedule.pos` is the only place this offset is
  written down.
* **Feasibility** is Def. `def:2V` verbatim: the secondary condition keeps the
  paper's disjunction "before its primary visit, or at most `d_i` positions after
  it".  The simplification to `s ≤ p + d` is a proof-side lemma, not the
  definition.

## Correspondence ledger

* main.tex:488 "non-decreasing sequence of `n` positive integers (deadlines)" ->
  binders `n : ℕ`, `d : Fin n → ℕ`; hypotheses live in `Model/Theorem.lean`.
* main.tex:488 "a *primary* and a *secondary* visit for each `i`" -> `VisitKind`.
* main.tex:488 "a schedule of length `2n`, containing a primary and a secondary
  visit for each `i`" -> `Schedule`, `Schedule.IsWellFormed`
  (length `2n` and no entry repeated; over a type with exactly `2n` elements this
  is "each `(i, kind)` exactly once").
* main.tex:441 footnote (positions `1..nk`, beginning = `0`) -> `Schedule.pos`.
* main.tex:488 "primary visit at most `d_i` positions away from the beginning" ->
  `pos (i, primary) ≤ d i` in `IsFeasibleSchedule`.
* main.tex:488 "secondary visit either before its primary visit or at most `d_i`
  positions after its primary visit" -> the disjunction in `IsFeasibleSchedule`.
* main.tex:488 "asks whether there exists a schedule" -> `TwoVisitsFeasible`.
* Not represented: Def. `def:kV` and its claimed equivalence with Def. `def:2V`
  for `k = 2` (main.tex:491).  The target theorem speaks of a `2-Visits` instance,
  defined by Def. `def:2V`; the equivalence is asserted in the paper without proof
  and is outside this formalization (statement decision).
-/

namespace Formalization26KanellopoulosSoda

/-! ## Vocabulary -/

/-- The two kinds of visit a node receives in Def. `def:2V` (main.tex:488): its
*primary* and its *secondary* visit.  The label belongs to the schedule entry, not
to the node. -/
inductive VisitKind
  /-- The primary visit: at most `d_i` positions from the beginning. -/
  | primary
  /-- The secondary visit: before the primary, or at most `d_i` after it. -/
  | secondary
  deriving DecidableEq, Repr, Inhabited

/-- A schedule for an instance with `n` nodes (Def. `def:2V`): the sequence of
visits in order.  The entry at list index `k` is the visit made at paper position
`k + 1` (see `Schedule.pos`). -/
abbrev Schedule (n : ℕ) : Type := List (Fin n × VisitKind)

/-- A schedule *of length `2n` containing a primary and a secondary visit for each
node* (Def. `def:2V`, main.tex:488): exactly `2n` entries, none repeated.  Since
`Fin n × VisitKind` has exactly `2n` elements, this says every `(i, kind)` occurs
exactly once and nothing else does. -/
def Schedule.IsWellFormed {n : ℕ} (s : Schedule n) : Prop :=
  s.length = 2 * n ∧ s.Nodup

/-- The paper position (1-based, main.tex:441 footnote) of the visit `e` in `s`:
its list index plus one.  Meaningful when `e ∈ s`, which well-formedness
guarantees for every `e`; `IsFeasibleSchedule` always carries well-formedness.

The equality test is `instBEqOfDecidableEq`, named explicitly so that the
library's `List.idxOf` lemmas (stated under `DecidableEq`) apply verbatim. -/
def Schedule.pos {n : ℕ} (s : Schedule n) (e : Fin n × VisitKind) : ℕ :=
  @List.idxOf _ instBEqOfDecidableEq e s + 1

/-- **Feasibility** of a schedule `s` for the deadlines `d`, Def. `def:2V`
(main.tex:488) verbatim: `s` is a schedule of length `2n` containing each
primary and each secondary visit exactly once, and for every node `i`

* its primary visit is at most `d i` positions from the beginning (position `0`):
  `pos (i, primary) ≤ d i`;
* its secondary visit is either before its primary visit, or at most `d i`
  positions after it: `pos (i, secondary) < pos (i, primary)` or
  `pos (i, secondary) ≤ pos (i, primary) + d i`. -/
def IsFeasibleSchedule {n : ℕ} (d : Fin n → ℕ) (s : Schedule n) : Prop :=
  s.IsWellFormed ∧ ∀ i : Fin n,
    s.pos (i, .primary) ≤ d i ∧
    (s.pos (i, .secondary) < s.pos (i, .primary) ∨
      s.pos (i, .secondary) ≤ s.pos (i, .primary) + d i)

/-! ## The quantity -/

/-- **The property Theorem `thrm:distinct_linear` decides**: the `2-Visits`
instance with deadlines `d` is a yes-instance, i.e. it has a feasible schedule in
the sense of Def. `def:2V` (main.tex:488, "asks whether there exists a
schedule").  No library notion of pinwheel / `k-Visits` scheduling exists to
cross-check against; the cross-check is the brute-force evaluation recorded in the
project's run notes, not a library declaration. -/
def TwoVisitsFeasible {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ s : Schedule n, IsFeasibleSchedule d s

end Formalization26KanellopoulosSoda
