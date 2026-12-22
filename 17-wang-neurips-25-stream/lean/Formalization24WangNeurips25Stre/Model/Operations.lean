import Arlib.Computation.Charged
import Formalization24WangNeurips25Stre.Model.Prelude

/-!
# Operations: the abstract resource currency

The paper's bounds are stated in abstract objective/`ν` evaluations and
finite-set greedy bookkeeping operations, not in RAM words, bits, or floating
point operations (`neurips_2025.tex:590-591`, `appendix.tex:590-591`,
`algo/StreamAlgWhole.tex:9-30`, `algo/streamingparallel.tex:14-39`).

This file declares the project-local currency:

* `Op.fEval` — one exact real-valued objective/marginal-gain evaluation
  `f(A | B)` (paper `f` marginal query);
* `Op.nuEval` — one exact prefix-truncated marginal evaluation
  `ν(f, A, e)` (`appendix.tex:497-519`);
* `Op.compare` — one comparison/selection step in an argmin/argmax scan;
* `Op.bookkeeping` — one finite-set insertion/removal/cardinality/history
  bookkeeping operation during stream processing;
* `Op.initBookkeeping` — one initialization operation (building `P`, allocating
  a STORM copy's metadata or candidate/active slots).

`Cell.slot` is the single abstract storage kind: one slot is one retained
candidate/item reference (or one active-index/metadata/history slot under the
reference convention documented in `Model/Program.lean`).

The rate is the unit rate on this currency: every charged abstract operation
counts one.  No implementation rate (word cost, pointer cost, rounding) is
introduced because the source claims are at the abstract oracle level.

The resource observables and bounds are also exposed here so the theorem module
can state them without importing proof-side material:

* `candidateSlots`, `historySlots` — the storage measures used by the program;
* `spaceBound`, `initOpsBound`, `arrivalOpsBound`, `totalOpsBound` — the
  explicit full-domain ceiling bounds from the author's `big-o-parameter-regime`
  resolution;
* `paperSpaceScale`, `paperTimeScale`, `paperResponseScale` and the named
  regimes — the paper-style `O(...)` corollaries;
* `BigOOn` — the uniform Big-O predicate over an explicit parameter domain.
-/

set_option autoImplicit false

namespace Formalization24WangNeurips25Stre.Model.Operations

open Arlib.Computation

/-- Abstract operations charged by the paper's pseudocode. -/
inductive Op where
  | fEval
  | nuEval
  | compare
  | bookkeeping
  | initBookkeeping
  deriving DecidableEq, Repr, Inhabited

namespace Op

/-- Every operation, for `Fintype Op` (needed by `CostVec.steps`). -/
def all : List Op :=
  [.fEval, .nuEval, .compare, .bookkeeping, .initBookkeeping]

theorem mem_all (o : Op) : o ∈ all := by
  cases o <;> decide

instance : Fintype Op := Fintype.ofList all mem_all

end Op

/-- Abstract storage kind: one retained candidate/item reference or associated
abstract state slot. -/
inductive Cell where
  | slot
  deriving DecidableEq, Repr, Inhabited

/-- Unit rate on the project-local abstract-operation currency. -/
abbrev unitRate : Rate Op := Rate.unit Op

/-- Scalar step count of a tally under `unitRate`. -/
def steps (c : CostVec Op) : ℕ := CostVec.steps unitRate c

/-! ## Primitive charged wrappers -/

/-- Charge one objective/marginal evaluation. -/
def chargeFEval {α : Type} (x : α) : Charged Op Cell α :=
  Charged.op .fEval x

/-- Charge one `ν` evaluation. -/
def chargeNuEval {α : Type} (x : α) : Charged Op Cell α :=
  Charged.op .nuEval x

/-- Charge one comparison/selection operation. -/
def chargeCompare {α : Type} (x : α) : Charged Op Cell α :=
  Charged.op .compare x

/-- Charge one finite-set greedy/bookkeeping operation. -/
def chargeBookkeeping {α : Type} (x : α) : Charged Op Cell α :=
  Charged.op .bookkeeping x

/-- Charge one initialization operation. -/
def chargeInit {α : Type} (x : α) : Charged Op Cell α :=
  Charged.op .initBookkeeping x

/-! ## Storage measures and charged state updates -/

/-- A residency with `n` cells of the single abstract slot kind. -/
def slotResidency (n : ℕ) : Residency Cell :=
  Residency.ofFun (fun c => if c = Cell.slot then n else 0)

/-- Abstract slots retained by a STORM candidate list: one container slot per
candidate set plus one slot per resident tagged copy. -/
def candidateSlots {N : ℕ} (l : List (List (Copy N))) : ℕ :=
  (l.map (fun s => 1 + s.length)).sum

/-- Abstract slots retained by an output history: one list-entry slot per
recorded output set plus one slot per tagged copy in the set. -/
def historySlots {N : ℕ} (l : List (Finset (Copy N))) : ℕ :=
  l.length + (l.map (fun s => s.card)).sum

/-- Charged candidate-list update with storage accounting. -/
def updateCandidates {N : ℕ} (o : Op)
    (f : List (List (Copy N)) → List (List (Copy N)))
    (d : List (List (Copy N))) :
    Charged Op Cell (List (List (Copy N))) :=
  Charged.opUpdate o (fun l => slotResidency (candidateSlots l)) f d

/-- Charged active-index-set update with storage accounting. -/
def updateActive (o : Op) (f : Finset ℕ → Finset ℕ) (d : Finset ℕ) :
    Charged Op Cell (Finset ℕ) :=
  Charged.opUpdate o (fun A => slotResidency A.card) f d

/-- Charged output-history update with storage accounting. -/
def updateHistory {N : ℕ} (o : Op)
    (f : List (Finset (Copy N)) → List (Finset (Copy N)))
    (d : List (Finset (Copy N))) :
    Charged Op Cell (List (Finset (Copy N))) :=
  Charged.opUpdate o (fun h => slotResidency (historySlots h)) f d

/-- Allocate one abstract metadata slot (a STORM copy header / guess-index and
visit-counter slot), charging one initialization operation. -/
def allocateMetadata : Charged Op Cell ℕ :=
  Charged.opUpdate .initBookkeeping (fun n : ℕ => slotResidency n)
    (fun n => n + 1) 0

/-! ## Explicit full-domain bounds -/

/-- Full-domain peak-storage ceiling: `8 (k+1) ∑_g g`. -/
def spaceBound (U k δ : ℕ) : ℕ :=
  8 * (k + 1) * sumGuessSizes U δ

/-- Exact initialization operation ceiling: one operation to construct `P`,
one metadata operation per guess, and `g` candidate-slot plus `g` active-slot
initializations for each guess `g`. -/
def initOpsBound (U δ : ℕ) : ℕ :=
  1 + guessCount U δ + 2 * sumGuessSizes U δ

/-- Per-arrival (including an access visit at that arrival) operation ceiling:
candidate updates for every active candidate set of every guess, plus inner and
outer visit scans and bookkeeping. -/
def arrivalOpsBound (k U δ : ℕ) : ℕ :=
  (2 * k + 8) * sumGuessSizes U δ

/-- Full-domain total-operation ceiling: initialization plus `N` times the
per-arrival ceiling; initialization is not absorbed when `N = 0`. -/
def totalOpsBound (N k U δ : ℕ) : ℕ :=
  initOpsBound U δ + N * arrivalOpsBound k U δ

/-! ## Paper-style scales and named regimes -/

/-- The paper's space scale `U² k / δ` as a real number. -/
noncomputable def paperSpaceScale (U k δ : ℕ) : ℝ :=
  ((U : ℝ) ^ 2) * (k : ℝ) / (δ : ℝ)

/-- The paper's total-time scale `N k U² / δ` as a real number. -/
noncomputable def paperTimeScale (N k U δ : ℕ) : ℝ :=
  (N : ℝ) * (k : ℝ) * ((U : ℝ) ^ 2) / (δ : ℝ)

/-- The paper's response-time scale `U` as a real number. -/
noncomputable def paperResponseScale (U : ℕ) : ℝ :=
  (U : ℝ)

/-- Named regime for the paper-style space corollary: `1 ≤ δ ≤ U` and `1 ≤ k`. -/
def SpacePaperRegime (U k δ : ℕ) : Prop :=
  1 ≤ δ ∧ δ ≤ U ∧ 1 ≤ k

/-- Named regime for the paper-style total-time corollary: `1 ≤ δ ≤ U`,
`1 ≤ k`, and `1 ≤ N` (so the `N` factor is nonzero and initialization is
absorbed only under this explicitly named regime). -/
def TimePaperRegime (N U k δ : ℕ) : Prop :=
  1 ≤ δ ∧ δ ≤ U ∧ 1 ≤ k ∧ 1 ≤ N

/-- Named regime for the paper-style per-visit response claim; the paper states
no additional parameter restriction, so this regime records only the headline
domain `1 ≤ δ` and `1 ≤ k`. -/
def ResponsePaperRegime (_U k δ : ℕ) : Prop :=
  1 ≤ δ ∧ 1 ≤ k

/-- Uniform Big-O over an explicit parameter domain `D`: one positive constant
works for every member of `D`. -/
def BigOOn (D : Type) (cost scale : D → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : D, cost x ≤ C * scale x

/-- Parameter-domain record for space-claim instances. -/
structure SpaceDomain where
  U : ℕ
  k : ℕ
  δ : ℕ

/-- Parameter-domain record for total-time-claim instances. -/
structure TimeDomain where
  N : ℕ
  U : ℕ
  k : ℕ
  δ : ℕ

/-- Parameter-domain record for response-claim instances. -/
structure ResponseDomain where
  U : ℕ
  k : ℕ
  δ : ℕ

end Formalization24WangNeurips25Stre.Model.Operations
