import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Defs
import Formalization26KanellopoulosSoda.Model.Prelude

/-!
# Pseudocode: the distinct-deadline Two-Visits algorithm as mathematics

The algorithm of Theorem `thrm:distinct_linear` (main.tex:770-772), assembled from
the paper's prose (main.tex:551, 554-560, 634-636, 683-685, 718-732, 758-768),
written as functions of the input `d : Fin n → ℕ` whose *values* are the
algorithm's intermediate objects and its answer `Option (Schedule n)`.  Nothing
here is run and nothing here is charged; time stays on
`Model/Program.lean` (`Charged.steps Operations.rate (Program.distinctTwoVisits d)`).

## Why there are two definitions of the same algorithm

`Model/Program.lean` builds *ordered* structures by a history of charged steps: the
gap `Array` is filled by a merge-scan with a pointer, the cluster `Array` by a
boundary scan, the cluster loop advances a gap pointer `next` by `|C|`, and the
schedule `Array` is produced by `emit`s in position order.  That ordered
representation is the right object for the cost, because the algorithm's work *is*
the iteration over it.  But it is not extensional: two arrays holding the same
gaps, or two cluster loops reaching the same pointer by different routes, are
different terms, and the correctness argument (normal form, clusters, Position
Matching, Theorems `theorem:second_visits` and `theorem:reduction`) is about the
*sets* and *positions* involved, not about how they were accumulated.

So this file restates every stage by what it *is*:

* the prefix length is `Nat.findGreatest` of the stop condition (no loop state);
* the gaps are a `Finset` (`gapSet`), the `k`-th gap is `Nat.nth` of it;
* the clusters are a `Finset` of index pairs characterised by maximality;
* each cluster's targets are the gaps with the cluster's own indices `p..q`
  (no pointer: that "the next `|C|` gaps" are exactly these is the index-alignment
  obligation of the bridge);
* the schedule is defined from its *position function* (`position`): the list
  whose `t`-th entry is the visit placed at position `t`.

The bridge pass proves that `(Program.distinctTwoVisits d).val = answer d`
(expected under the headline's own input hypotheses `StrictMono d` and
`∀ i, 0 < d i`; the merge-scans of the program compute `gapSet` and the
position-ordered schedule only on such inputs).  No reachability hypothesis is
needed: every quantity below is one the program computes or tests.

## Indexing

Same as `Model/Program.lean`: node indices are **0-based** naturals (`j` is paper
node `j + 1`), positions are **1-based** (`Schedule.pos` in `Model/Prelude.lean`).
`seqA d j` reads `d ⟨j, _⟩` for `j < n` and is `0` outside, exactly the value the
program's `readDeadline` returns; every index the algorithm consults is in range.

## Correspondence ledger (transcript step → pseudocode → program)

* **S0 input** (main.tex:488, 771) → binders `n`, `d` → same binders of
  `Program.distinctTwoVisits`.
* **S1 positivity of the discretized sequence** (main.tex:551) → omitted, as in the
  program (permitted by the restatement): for strictly increasing positive input
  the discretized sequence is `D` itself (main.tex:762), so the check always
  passes.  Obligation (Analysis): `discretizedPrefix d m` equals the prefix of `D`.
* **S2 strip large deadlines** (main.tex:551, iterated) → `StripStops`,
  `prefixLength` → `Program.stripLarge` (`Interface.prefixLen`).
* **S3 discretized sequence** (Def. `def:disc`, main.tex:464-471, 762) →
  `discretize`, `discretizedPrefix` (the paper's object) and `seqA` (the `A` the
  algorithm actually uses: the prefix of `D`) → no separate program stage; the
  program reads `a_j` as `d_j` via `readDeadline`.
* **S4 gaps** (main.tex:554-560, 727) → `gapSet`, `gap` → `Program.gapScan`
  (`Interface.gapsOf`).
* **S5 clusters** (Def. `def:cluster`, main.tex:634-636) → `EndsCluster`,
  `StartsCluster`, `clusters` → `Program.clusterSplit` (`Interface.clustersOf`).
* **S5 targets** (main.tex:723, 727) → `clusterTargets` (targets of cluster
  `(p, q)` are `g_p..g_q`) → the gap pointer `next` of `Program.clusterCheck`.
* **S6 per-cluster Position Matching** (Def. `def:SM`, main.tex:683-685;
  main.tex:762-766) → `PMSolvable` (the paper's problem), `clusterDeadlines`
  (`D' = A'`), `IdentityMatchingSatisfies`, `ClusterPasses` →
  `Program.pmDistinct`.
* **S5–S6 cluster loop** (Theorem `theorem:reduction`, main.tex:718-732) →
  `AllClustersPass` → `Program.clusterCheck` (`Interface.checkOf`).
* **S7 construct schedule** (main.tex:768, 551) → `position`, `allVisits`,
  `placedAt`, `schedule` → `Program.buildSchedule` (`Interface.scheduleOf`).
* **S8 return** (main.tex:771) → `answer` → `Program.distinctTwoVisits`
  (`Interface.answer`).

## Transcript vs. program

No `MODEL:` gap was found: the program performs every transcript step that is
`requiredInModel`, omits only S1 (vacuous on the domain) and the separate S3 pass
(`A = D`), and has no sorting step.  Two differences of *form* are deliberate and
are bridge obligations, not omissions:

* the program hands cluster `(p, q)` the targets `g_next, …` through a pointer;
  here the targets are `g_p..g_q` (index alignment `next = p`);
* the program's PM loop checks only `t ≤ d_j + a_j`; the side condition
  `a_j ≤ d_j` of Def. `def:SM` holds by `a_j = d_j` and is not tested on either
  side (`IdentityMatchingSatisfies` states only the target comparison).
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda.Pseudocode

variable {n : ℕ}

/-! ## S3 (read access): the sequence `A` the algorithm uses -/

/-- **S3, `A := D`** (main.tex:762, "For its discretized sequence `A` it holds that
`A = D`").  The `j`-th (0-based) entry of the sequence the algorithm uses as its
discretized sequence: the input deadline `d_{j+1}`.  Outside `0..n-1` it is `0`;
the algorithm never consults it there. -/
def seqA (d : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then d ⟨j, h⟩ else 0

/-! ## S2: strip large deadlines -/

/-- **S2 stop condition** (main.tex:551): the strip loop `m := n; while m > 0 and
d_m > 2m do m := m - 1` stops at prefix length `m` iff `m = 0` or paper node `m`
(0-based index `m - 1`) has deadline at most the current horizon `2m`. -/
def StripStops (d : Fin n → ℕ) (m : ℕ) : Prop :=
  m = 0 ∨ seqA d (m - 1) ≤ 2 * m

open Classical in
/-- **S2, the prefix length `m`** (main.tex:551, iterated against the shrinking
horizon).  The loop counts down from `n` and stops at the first `m` satisfying
`StripStops`, i.e. at the *greatest* `m ≤ n` satisfying it (`m = 0` always does).
Paper nodes `m+1..n` are stripped. -/
noncomputable def prefixLength (d : Fin n → ℕ) : ℕ :=
  Nat.findGreatest (StripStops d) n

/-! ## S3 (the paper's object): the discretized sequence -/

/-- **Def. `def:disc`** (main.tex:464-471) on a list `⟨d_1, …, d_k⟩`, computed from
the end: `a_k = d_k` and `a_i = min (a_{i+1} - 1) d_i`.  Over `ℤ`, because in
general entries can be non-positive (main.tex:551). -/
def discretize : List ℤ → List ℤ
  | [] => []
  | x :: rest =>
    match discretize rest with
    | [] => [x]
    | a :: as => min (a - 1) x :: a :: as

/-- **S3, the discretized sequence of the stripped prefix** `⟨d_1, …, d_m⟩`.  The
algorithm does not compute it (S1/S3 omitted); it is stated so that the
obligation "`A = D` for strictly increasing positive input" (main.tex:762) has a
left-hand side. -/
def discretizedPrefix (d : Fin n → ℕ) (m : ℕ) : List ℤ :=
  discretize ((List.range m).map fun j => (seqA d j : ℤ))

/-! ## S4: gaps -/

open Classical in
/-- **S4, the gaps of the stripped prefix** (Def. Gap, main.tex:554-556): the
positions `t ∈ [1, 2m]` that are not an entry `a_j = d_j` of the prefix
(`j < m`).  The horizon is `2m`, never `2n` or `max d`. -/
noncomputable def gapSet (d : Fin n → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * m)).filter fun t => ∀ j < m, seqA d j ≠ t

/-- **S4, the `k`-th gap** (0-based; the paper's `g_{k+1}`): the gaps listed in
increasing order, `g_1 < g_2 < … `. -/
noncomputable def gap (d : Fin n → ℕ) (m k : ℕ) : ℕ :=
  Nat.nth (· ∈ gapSet d m) k

/-! ## S5: clusters -/

/-- **S5, cluster end** (Def. `def:cluster`, main.tex:634-636): index `j` of the
prefix (`j < m`) is the last index of its cluster iff it is the last index of the
prefix or the next entry is not consecutive (`a_{j+1} ≠ a_j + 1`). -/
def EndsCluster (d : Fin n → ℕ) (m j : ℕ) : Prop :=
  j < m ∧ (j + 1 < m → seqA d (j + 1) ≠ seqA d j + 1)

/-- **S5, cluster start**: index `p` begins a cluster iff `p = 0` or index `p - 1`
ends one. -/
def StartsCluster (d : Fin n → ℕ) (m p : ℕ) : Prop :=
  p = 0 ∨ EndsCluster d m (p - 1)

open Classical in
/-- **S5, the clusters of the stripped prefix** (Def. `def:cluster`): the maximal
runs `⟨a_p, …, a_q⟩` of consecutive integers, recorded as the index pair `(p, q)`
(0-based, inclusive), as a set.  Their order ("`C₁` precedes `C₂`") is the order
of `p`. -/
noncomputable def clusters (d : Fin n → ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter fun c =>
    c.1 ≤ c.2 ∧ StartsCluster d m c.1 ∧ EndsCluster d m c.2 ∧
      ∀ j, c.1 ≤ j → j < c.2 → ¬ EndsCluster d m j

/-! ## S6: Position Matching for one cluster -/

/-- **Def. `def:SM`, Position Matching** (main.tex:683-685), the question: is there
a set of triples using every `d_i`, every `a_i` and every target `t_i` exactly once
(index-level), with `d ≥ a` and `d + a ≥ t` in each triple?  Encoded by the
bijections `σ` (which `a` each `d_i` takes) and `τ` (which target it covers).  The
instance conditions of Def. `def:SM` (`D` non-decreasing positive, `A` its
discretized sequence, targets distinct positive) are hypotheses wherever this is
applied, not part of the question. -/
def PMSolvable {k : ℕ} (D A T : Fin k → ℕ) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin k), ∀ i, A (σ i) ≤ D i ∧ T (τ i) ≤ D i + A (σ i)

/-- Size `|C| = q - p + 1` of the cluster with index bounds `c = (p, q)`. -/
def clusterSize (c : ℕ × ℕ) : ℕ := c.2 - c.1 + 1

/-- **S6, `D'` (and `A'`) of cluster `c = (p, q)`** (main.tex:762):
`⟨d_p, …, d_q⟩`.  Since the algorithm uses `A = D`, the same sequence is `A'`. -/
def clusterDeadlines (d : Fin n → ℕ) (c : ℕ × ℕ) : Fin (clusterSize c) → ℕ :=
  fun i => seqA d (c.1 + i)

/-- **S5 targets of cluster `c = (p, q)`** (proof of Theorem `theorem:reduction`,
main.tex:723, 727): the secondary visits of nodes `p..q` go to the next `|C|`
gaps, which — the clusters before `c` covering exactly the indices `0..p-1` — are
`g_p, …, g_q`, in increasing order. -/
noncomputable def clusterTargets (d : Fin n → ℕ) (m : ℕ) (c : ℕ × ℕ) :
    Fin (clusterSize c) → ℕ :=
  fun i => gap d m (c.1 + i)

/-- **S6, the unique matching** (main.tex:762): matching `d_i ↔ a_i` index by
index, and the `i`-th pair `(d_i, a_i)` to the `i`-th target, satisfies every
target: `t_i ≤ d_i + a_i`.  (The side condition `a_i ≤ d_i` of Def. `def:SM` is not
part of this test; on the cluster instance it reads `d_i ≤ d_i`.) -/
def IdentityMatchingSatisfies {k : ℕ} (D A T : Fin k → ℕ) : Prop :=
  ∀ i, T i ≤ D i + A i

/-- **S6, the per-cluster check** (main.tex:762-766): the Position Matching
instance `(D' = A' = ⟨d_p..d_q⟩, T = ⟨g_p..g_q⟩)` of cluster `c` passes the unique
matching's test, i.e. `g_j ≤ 2 d_j` for `j = p..q`.  That this is equivalent to
`PMSolvable` of that instance (strictly increasing targets, consecutive
deadlines) is the sorted-pairing obligation of the analysis. -/
def ClusterPasses (d : Fin n → ℕ) (m : ℕ) (c : ℕ × ℕ) : Prop :=
  IdentityMatchingSatisfies (clusterDeadlines d c) (clusterDeadlines d c)
    (clusterTargets d m c)

/-- **S5–S6, the cluster loop** (Theorem `theorem:reduction`, main.tex:718-732,
specialised to distinct deadlines): every cluster of the stripped prefix passes
its Position Matching check. -/
def AllClustersPass (d : Fin n → ℕ) (m : ℕ) : Prop :=
  ∀ c ∈ clusters d m, ClusterPasses d m c

/-! ## S7: the schedule -/

/-- **S7, where each visit is placed** (main.tex:768, 551), 1-based.  For a node
`j` of the stripped prefix (`j < m`): primary at `a_j = d_j`, secondary at the gap
`g_j`.  For a stripped node `j ≥ m` (paper node `k = j + 1`): primary at
`2k - 1 = 2j + 1`, secondary at `2k = 2j + 2`. -/
noncomputable def position (d : Fin n → ℕ) : Fin n × VisitKind → ℕ
  | (j, .primary) =>
    if (j : ℕ) < prefixLength d then seqA d j else 2 * (j : ℕ) + 1
  | (j, .secondary) =>
    if (j : ℕ) < prefixLength d then gap d (prefixLength d) j else 2 * (j : ℕ) + 2

/-- Every visit of an `n`-node instance: a primary and a secondary visit for each
node (Def. `def:2V`, main.tex:488). -/
def allVisits (n : ℕ) : Finset (Fin n × VisitKind) :=
  Finset.univ ×ˢ {VisitKind.primary, VisitKind.secondary}

open Classical in
/-- The visits `position` places at position `t`. -/
noncomputable def placedAt (d : Fin n → ℕ) (t : ℕ) : Finset (Fin n × VisitKind) :=
  (allVisits n).filter fun e => position d e = t

/-- **S7, the constructed schedule**: for `t = 1, …, 2n` in order, the visits
placed at position `t`.  When `position` is a bijection onto `[1, 2n]` (the build
obligation of the analysis) every `placedAt d t` is a singleton and this is the
schedule with `Schedule.pos s e = position d e`.  No sorting: the list is indexed
by position (main.tex:768). -/
noncomputable def schedule (d : Fin n → ℕ) : Schedule n :=
  (List.range (2 * n)).flatMap fun r => (placedAt d (r + 1)).toList

/-! ## S8: the answer -/

open Classical in
/-- **S8, the answer of the algorithm** (main.tex:771): `some (schedule d)` if
every cluster of the stripped prefix passes its Position Matching check, `none`
otherwise.  The decision is `isSome`. -/
noncomputable def answer (d : Fin n → ℕ) : Option (Schedule n) :=
  if AllClustersPass d (prefixLength d) then some (schedule d) else none

end Formalization26KanellopoulosSoda.Pseudocode
