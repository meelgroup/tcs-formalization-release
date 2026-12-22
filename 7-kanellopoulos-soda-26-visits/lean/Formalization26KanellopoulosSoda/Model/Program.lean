import Formalization26KanellopoulosSoda.Model.Prelude
import Formalization26KanellopoulosSoda.Model.Operations
import Formalization26KanellopoulosSoda.Meta.CostSeal
import Formalization26KanellopoulosSoda.Meta.ModelClosure

/-!
# The distinct-deadline Two-Visits algorithm, as a charged program

Theorem `thrm:distinct_linear` (main.tex:770-772): "A `2-Visits` instance with
distinct deadlines can be solved in `O(n)` time.  A respective schedule (if it
exists) can be constructed in `O(n)` time as well."

The paper has **no algorithm listing**.  The procedure is assembled from prose:
main.tex:551 (strip deadlines `> 2n`), main.tex:554-560 (gaps), main.tex:634-636
(clusters), main.tex:718-732 (proof of Theorem `theorem:reduction`: one Position
Matching instance per cluster, whose targets are the next `|C|` gaps),
main.tex:762-768 (distinct case: `A = D`, the unique matching, no sorting).
`distinctTwoVisits` below is that procedure, written out loop by loop in the
currency of `Model/Operations.lean`.  One run returns the decision (`isSome`) and
the schedule together; both time claims are about this one run.

## Indexing

All indices in this file are **0-based**: index `j` is paper node `j + 1`, with
deadline `d_{j+1} = d ⟨j, _⟩`.  Paper positions are 1-based; the scans below run a
round index `r = 0, 1, …, 2m - 1` and compute the position `t = r + 1`.  The paper's
prefix length `m` (number of unstripped nodes) is the same number in both
conventions: the prefix is indices `0..m-1` = paper nodes `1..m`.

## Correspondence ledger (paper step -> Lean)

* **S0 input** (main.tex:488, 771): `d : Fin n → ℕ`, read only through
  `Operations.readDeadline`.  No sorting step exists anywhere.
* **S1 positivity of the discretized sequence** (main.tex:551): *omitted*, as the
  restatement permits.  For strictly increasing positive input the discretized
  sequence equals `D` (main.tex:762), so the check always passes.  Proof
  obligation: `A = D` for strictly increasing positive input.
* **S2 strip large deadlines** (main.tex:551) -> `stripLarge`.  The paper removes
  one node with deadline `> 2n` and says "Clearly" feasibility is preserved; the
  iteration is implicit.  Here: `m := n; while m > 0 ∧ d_m > 2m do m := m - 1`, the
  test always against the *current* horizon `2m` (e.g. `D = ⟨3, 5⟩` strips both
  nodes).  Proof obligations: loop spec (`m ≤ n`, every stripped `k` has
  `d_k > 2k`, `m = 0 ∨ d_m ≤ 2m`) and the one-step feasibility equivalence, both
  directions.
* **S3 discretized sequence** (main.tex:762, "`A = D`") -> no separate pass: the
  PM check reads `a_j` as `d_j` (a second `readDeadline` of the same index).
  Proof obligation: `A = D` for strictly increasing input (Def. `def:disc`).
* **S4 gaps** (main.tex:554-560; linear-time remark only in the commented-out
  footnote at main.tex:727) -> `gapScan`: one merge-scan over positions
  `t = 1..2m` with a pointer into `d_1..d_m`, pushing `t` when it is not a
  deadline.  The horizon is `2m` of the *stripped prefix*, never `2n` or
  `max d`.  Proof obligation: the result has length `m`, is strictly increasing,
  and with `{d_1..d_m}` partitions `[1, 2m]`.
* **S5 clusters** (Def. `def:cluster`, main.tex:634-636) -> `clusterSplit`: split
  indices `0..m-1` into maximal runs with `d_{j+1} = d_j + 1`, recorded as
  `(p, q)` (first and last 0-based index, inclusive), in increasing order.
* **S5 targets / S6 per-cluster PM** (main.tex:723, 727, 762-766) ->
  `clusterCheck` and `pmDistinct`.  The cluster loop keeps a gap pointer `next`;
  cluster `(p, q)` receives the next `q - p + 1` gaps `g_next, …` *in increasing
  order* as its PM targets, and `next` advances by `|C|`.  `pmDistinct` solves the
  PM instance `(D' = ⟨d_p..d_q⟩, A' = ⟨a_p..a_q⟩, T)` by the unique admissible
  matching `d_j ↔ a_j` (main.tex:762), checking each induced deadline
  `d_j + a_j` against its target in order.  Proof obligations: index alignment
  (`next = p` at the start of every cluster, so cluster `C` gets `g_p..g_q`);
  uniqueness of the identity `D'–A'` matching; the sorted-pairing lemma (a
  sum→target bijection with sum ≥ target exists iff the increasing pairing works,
  for strictly increasing targets); and the reduction chain (Theorems
  `theorem:second_visits`, `theorem:reduction`; Lemmas `lemma:disc_seq`,
  `lemma:auxiliary`, `lemma:gaps`, `lemma:clusters`,
  `lemma:secondary_sorted_by_cluster`) giving: the prefix is feasible iff every
  cluster check passes.
* **S7 construct schedule** (main.tex:768, "sorting … is unnecessary"; main.tex:551
  "the last two positions") -> `buildSchedule`: one merge-scan over positions
  `t = 1..2m` emits `(j, primary)` when `t = d_j` and otherwise the secondary
  visit of the next node whose secondary is still unplaced (that position is then
  the gap `g_k`, by the partition property); then for the stripped nodes
  `k = m+1..n` (paper numbering) it appends `(k, primary), (k, secondary)`, which
  land at positions `2k-1, 2k`.  Proof obligations: length `2n`, `Nodup`,
  `pos (j, primary) = d_j`, `pos (j, secondary) = g_j` for `j ≤ m`, and
  `pos (k, primary) = 2k-1`, `pos (k, secondary) = 2k` for `k > m`.
* **S8 return** (main.tex:771) -> `distinctTwoVisits`: `none` when a check failed,
  `some s` otherwise; the decision is `isSome`.

## Subroutines

There are no borrowed subroutines: every step is same-paper and is implemented
here from the primitives of `Model/Operations.lean`.

* `stripLarge` — main.tex:551.  In: `d`.  Out: `m`.  Validity: none.  Correctness:
  loop spec above.  Cost: at most `n` rounds of `≤ 5` operations, plus nothing.
* `gapScan` — main.tex:554-560, 727.  In: `d`, `m`.  Out: `g_1 < … < g_m`.
  Validity: `m` is the strip output.  Correctness: partition of `[1, 2m]`.  Cost:
  one doubling plus `2m` rounds of `≤ 5` operations.
* `clusterSplit` — main.tex:634-636.  In: `d`, `m`.  Out: cluster bounds.
  Correctness: maximal consecutive runs partitioning `0..m-1` in order.  Cost: `m`
  rounds of `≤ 7` operations.
* `pmDistinct` — main.tex:762-766 (unlabelled Lemma: PM with distinct `D` in
  `O(n)`).  In: `d`, `g`, cluster `(p, q)`, target start `next`.  Out: whether the
  PM instance is solvable.  Validity: targets strictly increasing, cluster
  deadlines consecutive (so `A' = D'`).  Correctness: sorted-pairing lemma.  Cost:
  `2` operations plus `|C|` rounds of `≤ 7` operations.  This covers the lemma
  only for sorted targets, which is the case the reduction produces; the
  lemma's standalone `O(n)` claim for unsorted targets is not covered.
* `clusterCheck` — main.tex:718-732 (Theorem `theorem:reduction`) specialised to
  distinct deadlines.  Cost: per cluster `pmDistinct` plus `3` operations; `O(m)`
  in total because clusters partition the prefix.
* `buildSchedule` — main.tex:768, 551.  Cost: one doubling, `2m` rounds of `≤ 5`
  operations, one subtraction, `n - m` rounds of `3` operations.

All cost bounds above are proof obligations (the headline's `cost ≤ C * (n + 1)`),
derived from the run's own charges; none is asserted.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda.Program

open Arlib.Computation (Charged)
open Formalization26KanellopoulosSoda.Model.Operations (Op Cell)

namespace Ops
export Formalization26KanellopoulosSoda.Model.Operations
  (readDeadline readAt le lt eq add sub double push emit)
end Ops

variable {n : ℕ}

/-- **S2, strip large deadlines** (main.tex:551), iterated against the current
horizon:

    m := n
    while m > 0 and d_m > 2m:  m := m - 1

At most `n` rounds (each strips one node).  Returns the prefix length `m`. -/
def stripLarge (d : Fin n → ℕ) : Charged Op Cell ℕ :=
  Charged.repeatWhile (fun _ m => do
    let nonempty ← Ops.lt 0 m
    if nonempty then
      let last ← Ops.sub m 1              -- 0-based index of paper node m
      let dm ← Ops.readDeadline d last    -- d_m
      let horizon ← Ops.double m          -- 2m
      let large ← Ops.lt horizon dm       -- d_m > 2m
      if large then pure (some last) else pure none
    else pure none) n n

/-- **S4, gaps** (main.tex:554-560): merge-scan of positions `t = 1..2m` against
`d_1 < … < d_m`, with pointer `i` (0-based) to the next unmatched deadline.
Position `t` is a gap iff it is not some `d_j`; gaps are pushed in increasing
order. -/
def gapScan (d : Fin n → ℕ) (m : ℕ) : Charged Op Cell (Array ℕ) := do
  let horizon ← Ops.double m
  let st ← Charged.foldl (fun (st : ℕ × Array ℕ) r => do
      let t ← Ops.add r 1                   -- position t = r + 1
      let pending ← Ops.lt st.1 m           -- deadlines d_{i+1..m} remain
      if pending then
        let di ← Ops.readDeadline d st.1
        let hit ← Ops.eq di t
        if hit then
          let i' ← Ops.add st.1 1
          pure (i', st.2)
        else
          let gs ← Ops.push st.2 t
          pure (st.1, gs)
      else
        let gs ← Ops.push st.2 t
        pure (st.1, gs))
    (List.range horizon) (0, #[])
  pure st.2

/-- **S5, clusters** (Def. `def:cluster`, main.tex:634-636): split the prefix
indices `0..m-1` into maximal runs of consecutive deadlines (`d_{j+1} = d_j + 1`).
Each cluster is recorded as `(p, q)`, its first and last 0-based index; clusters
come out in increasing order.  The state is the start `p` of the open cluster and
the closed clusters. -/
def clusterSplit (d : Fin n → ℕ) (m : ℕ) : Charged Op Cell (Array (ℕ × ℕ)) := do
  let st ← Charged.foldl (fun (st : ℕ × Array (ℕ × ℕ)) j => do
      let j1 ← Ops.add j 1
      let hasNext ← Ops.lt j1 m
      if hasNext then
        let dj ← Ops.readDeadline d j
        let dj1 ← Ops.readDeadline d j1
        let succ ← Ops.add dj 1
        let consecutive ← Ops.eq dj1 succ     -- cluster-boundary test
        if consecutive then
          pure st
        else
          let cs ← Ops.push st.2 (st.1, j)
          pure (j1, cs)
      else
        let cs ← Ops.push st.2 (st.1, j)
        pure (j1, cs))
    (List.range m) (0, #[])
  pure st.2

/-- **S6, Position Matching with distinct deadlines** (main.tex:762-766), for the
cluster with indices `p..q` and targets `g_next, g_{next+1}, …` (the next `|C|`
gaps, in increasing order).

`D' = ⟨d_p..d_q⟩` and `A' = ⟨a_p..a_q⟩` with `A' = D'` (main.tex:762), so the only
admissible matching is `d_j ↔ a_j`; the instance is solved iff each induced
deadline `d_j + a_j` covers its target, taken in order.  `a_j` is read as `d_j`
(the prefix is used as `A`).  Once a comparison fails the remaining rounds do
nothing. -/
def pmDistinct (d : Fin n → ℕ) (g : Array ℕ) (p q next : ℕ) :
    Charged Op Cell Bool := do
  let span ← Ops.sub q p
  let size ← Ops.add span 1                 -- |C| = q - p + 1
  Charged.foldl (fun ok k =>
      if ok then do
        let j ← Ops.add p k
        let dj ← Ops.readDeadline d j        -- d_j ∈ D'
        let aj ← Ops.readDeadline d j        -- a_j ∈ A' (= d_j)
        let induced ← Ops.add dj aj          -- d_j + a_j
        let ti ← Ops.add next k
        let target ← Ops.readAt g ti         -- the k-th target of this cluster
        Ops.le target induced
      else pure false)
    (List.range size) true

/-- **S5–S6, the cluster loop** (Theorem `theorem:reduction`, main.tex:718-732,
specialised to distinct deadlines): clusters in increasing order, each handed the
next `|C|` gaps as targets; the gap pointer `next` advances by `|C|`.  Returns
whether every cluster's PM instance is solvable; after a failure the remaining
clusters are skipped. -/
def clusterCheck (d : Fin n → ℕ) (g : Array ℕ) (clusters : Array (ℕ × ℕ)) :
    Charged Op Cell Bool := do
  let st ← Charged.foldl (fun (st : Bool × ℕ) c =>
      if st.1 then do
        let ok ← pmDistinct d g c.1 c.2 st.2
        let span ← Ops.sub c.2 c.1
        let size ← Ops.add span 1
        let next ← Ops.add st.2 size
        pure (ok, next)
      else pure st)
    clusters.toList (true, 0)
  pure st.1

/-- **S7, build the schedule** (main.tex:768, 551).  A merge-scan over positions
`t = 1..2m` with pointers `i` (next primary) and `k` (next secondary): position
`t` holds the primary visit of node `i` if `t = d_i`, and otherwise the secondary
visit of node `k` (then `t = g_k`).  No sorting (main.tex:768).  Then the stripped
nodes `m..n-1` (0-based) get their primary and secondary visits appended in turn,
i.e. paper node `k` at positions `2k-1, 2k`. -/
def buildSchedule (d : Fin n → ℕ) (m : ℕ) :
    Charged Op Cell (Array (Fin n × VisitKind)) := do
  let horizon ← Ops.double m
  let st ← Charged.foldl (fun (st : ℕ × ℕ × Array (Fin n × VisitKind)) r => do
      let t ← Ops.add r 1                   -- position t = r + 1
      let pending ← Ops.lt st.1 m
      if pending then
        let di ← Ops.readDeadline d st.1
        let hit ← Ops.eq di t
        if hit then
          let s ← Ops.emit st.2.2 st.1 .primary
          let i' ← Ops.add st.1 1
          pure (i', st.2.1, s)
        else
          let s ← Ops.emit st.2.2 st.2.1 .secondary
          let k' ← Ops.add st.2.1 1
          pure (st.1, k', s)
      else
        let s ← Ops.emit st.2.2 st.2.1 .secondary
        let k' ← Ops.add st.2.1 1
        pure (st.1, k', s))
    (List.range horizon) (0, 0, #[])
  let stripped ← Ops.sub n m
  Charged.foldl (fun s r => do
      let k ← Ops.add m r                   -- stripped node, 0-based
      let s ← Ops.emit s k .primary         -- paper position 2(k+1) - 1
      Ops.emit s k .secondary)              -- paper position 2(k+1)
    (List.range stripped) st.2.2

/-- **The algorithm of Theorem `thrm:distinct_linear`** (main.tex:551, 758-768):
strip, find the gaps, split into clusters, solve each cluster's Position Matching
instance against the next gaps, and, if all succeed, build the schedule.  Returns
`none` ("no feasible schedule") or `some s`. -/
def distinctTwoVisits (d : Fin n → ℕ) : Charged Op Cell (Option (Schedule n)) := do
  let m ← stripLarge d                       -- S2
  let g ← gapScan d m                        -- S3–S4 (A = prefix of D)
  let clusters ← clusterSplit d m            -- S5
  let ok ← clusterCheck d g clusters         -- S5–S6
  if ok then
    let s ← buildSchedule d m                -- S7
    pure (some s.toList)                     -- S8
  else
    pure none                                -- S8

end Formalization26KanellopoulosSoda.Program

#programSeal Formalization26KanellopoulosSoda.Program
#executableModule Formalization26KanellopoulosSoda.Model.Program
#surplusIn Formalization26KanellopoulosSoda.Model.Program from
  Formalization26KanellopoulosSoda.Program.distinctTwoVisits
