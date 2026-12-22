import Formalization26KanellopoulosSoda.Model.Program

/-!
# Interface: the specification's handles on one run of `distinctTwoVisits`

Definitional plumbing between `Model/Program.lean` (what the algorithm does) and
the correctness analysis (what its answer means).  Every lemma here is `rfl`;
nothing here charges, and nothing here is executable or mentioned by a headline.

## 1. Class indirection: there is none to collapse

`Model/Program.lean` is written directly in the project currency
`Charged Model.Operations.Op Model.Operations.Cell`; it uses no arlib operation
class (`StdOp`, `RosterOps`, …).  `Program.Ops.*` are `export` aliases of the very
same constants `Model.Operations.*`, not wrappers.  So the only rewriting a proof
needs is "what value does one primitive return", one `rfl` lemma per primitive of
`Model/Operations.lean` (`val_readDeadline`, …, `val_emit`), stated with
`Charged.val` exactly as `Charged.val_op` would produce after unfolding.

## 2. Views of a run (`noncomputable`, specification only)

The run's intermediate values, each the `Charged.val` of the corresponding stage
evaluated at the values of the previous stages:

| transcript step | program stage | view |
|---|---|---|
| S2 strip (main.tex:551) | `stripLarge d` | `prefixLen d` (the paper's `m`) |
| S3–S4 gaps (main.tex:554-560, 762) | `gapScan d m` | `gapsOf d` (`g_1 < … < g_m`, 0-based array) |
| S5 clusters (main.tex:634-636) | `clusterSplit d m` | `clustersOf d` (`(p, q)` bounds) |
| S5–S6 cluster loop + PM (main.tex:718-732, 762-766) | `clusterCheck d g cs` | `checkOf d` |
| S7 build (main.tex:768, 551) | `buildSchedule d m` | `scheduleOf d` |
| S8 return (main.tex:771) | `distinctTwoVisits d` | `answer d` |

`answer_eq` unfolds `answer d` to the S8 branch on `checkOf d`, at the level of
`Charged` values (the branch is inside `.val`, because lifting `.val` through
`ite` is a case split, not `rfl`; it belongs to the next pass).

## 3. Handles on the loop bodies

Each loop of the program is an arlib combinator (`Charged.repeatWhile`,
`Charged.foldl`) applied to an anonymous body.  The bodies are named here
(`stripStep`, `gapStep`, `clusterStep`, `pmStep`, `checkStep`, `buildStep`,
`appendStep`) and each stage is restated, by `rfl`, as the combinator applied to
its named body (`stripLarge_eq`, …).  An invariant over a loop can then be stated
about the named body instead of a copy of the lambda.

The bodies are copies of the program's lambdas, made `noncomputable` so that they
cannot be used as lines of an algorithm; the `rfl` lemmas are what guarantee the
copies are faithful.

## Transcript vs. program

The program follows the restatement's `algorithmTranscript` step for step (S1
positivity omitted with the `A = D` justification; S3 has no separate pass, `a_j`
is read as `d_j`).  No mismatch was found while writing this file.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda.Interface

open Arlib.Computation (Charged)
open Formalization26KanellopoulosSoda.Model.Operations (Op Cell)
open Formalization26KanellopoulosSoda.Program

variable {n : ℕ}

/-! ## 1. What each primitive returns -/

section Primitives

open Formalization26KanellopoulosSoda.Model.Operations

@[simp] theorem val_readDeadline (d : Fin n → ℕ) (j : ℕ) :
    (readDeadline d j).val = if h : j < n then d ⟨j, h⟩ else 0 := rfl

@[simp] theorem val_readAt (a : Array ℕ) (j : ℕ) :
    (readAt a j).val = a.getD j 0 := rfl

@[simp] theorem val_le (a b : ℕ) : (le a b).val = decide (a ≤ b) := rfl

@[simp] theorem val_lt (a b : ℕ) : (lt a b).val = decide (a < b) := rfl

@[simp] theorem val_eq (a b : ℕ) : (eq a b).val = decide (a = b) := rfl

@[simp] theorem val_add (a b : ℕ) : (add a b).val = a + b := rfl

@[simp] theorem val_sub (a b : ℕ) : (sub a b).val = a - b := rfl

@[simp] theorem val_double (a : ℕ) : (double a).val = 2 * a := rfl

@[simp] theorem val_push {α : Type} (a : Array α) (x : α) :
    (push a x).val = a.push x := rfl

@[simp] theorem val_emit (s : Array (Fin n × VisitKind)) (j : ℕ) (k : VisitKind) :
    (emit s j k).val = if h : j < n then s.push (⟨j, h⟩, k) else s := rfl

end Primitives

/-! ## 3. Named loop bodies (stated before the views, which use the stages) -/

section Bodies

open Formalization26KanellopoulosSoda.Model.Operations

/-- Body of the S2 strip loop (`stripLarge`): on the current prefix length `m`,
continue with `m - 1` iff `0 < m` and `d_m > 2m` (paper indexing). -/
noncomputable def stripStep (d : Fin n → ℕ) : ℕ → ℕ → Charged Op Cell (Option ℕ) :=
  fun _ m => do
    let nonempty ← lt 0 m
    if nonempty then
      let last ← sub m 1
      let dm ← readDeadline d last
      let horizon ← double m
      let large ← lt horizon dm
      if large then pure (some last) else pure none
    else pure none

theorem stripLarge_eq (d : Fin n → ℕ) :
    stripLarge d = Charged.repeatWhile (stripStep d) n n := rfl

/-- Body of the S4 gap merge-scan (`gapScan`), state `(i, gaps so far)`, round `r`
(position `t = r + 1`). -/
noncomputable def gapStep (d : Fin n → ℕ) (m : ℕ) :
    ℕ × Array ℕ → ℕ → Charged Op Cell (ℕ × Array ℕ) :=
  fun st r => do
    let t ← add r 1
    let pending ← lt st.1 m
    if pending then
      let di ← readDeadline d st.1
      let hit ← eq di t
      if hit then
        let i' ← add st.1 1
        pure (i', st.2)
      else
        let gs ← push st.2 t
        pure (st.1, gs)
    else
      let gs ← push st.2 t
      pure (st.1, gs)

theorem gapScan_eq (d : Fin n → ℕ) (m : ℕ) :
    gapScan d m = (do
      let horizon ← double m
      let st ← Charged.foldl (gapStep d m) (List.range horizon) (0, #[])
      pure st.2) := rfl

/-- Body of the S5 cluster split (`clusterSplit`), state `(start of open cluster,
closed clusters)`, round `j` (0-based index). -/
noncomputable def clusterStep (d : Fin n → ℕ) (m : ℕ) :
    ℕ × Array (ℕ × ℕ) → ℕ → Charged Op Cell (ℕ × Array (ℕ × ℕ)) :=
  fun st j => do
    let j1 ← add j 1
    let hasNext ← lt j1 m
    if hasNext then
      let dj ← readDeadline d j
      let dj1 ← readDeadline d j1
      let succ ← add dj 1
      let consecutive ← eq dj1 succ
      if consecutive then
        pure st
      else
        let cs ← push st.2 (st.1, j)
        pure (j1, cs)
    else
      let cs ← push st.2 (st.1, j)
      pure (j1, cs)

theorem clusterSplit_eq (d : Fin n → ℕ) (m : ℕ) :
    clusterSplit d m = (do
      let st ← Charged.foldl (clusterStep d m) (List.range m) (0, #[])
      pure st.2) := rfl

/-- Body of the S6 Position Matching check (`pmDistinct`) for the cluster
starting at index `p` with targets starting at gap index `next`; round `k`
compares `g_{next+k} ≤ d_{p+k} + a_{p+k}`. -/
noncomputable def pmStep (d : Fin n → ℕ) (g : Array ℕ) (p next : ℕ) :
    Bool → ℕ → Charged Op Cell Bool :=
  fun ok k =>
    if ok then do
      let j ← add p k
      let dj ← readDeadline d j
      let aj ← readDeadline d j
      let induced ← add dj aj
      let ti ← add next k
      let target ← readAt g ti
      le target induced
    else pure false

theorem pmDistinct_eq (d : Fin n → ℕ) (g : Array ℕ) (p q next : ℕ) :
    pmDistinct d g p q next = (do
      let span ← sub q p
      let size ← add span 1
      Charged.foldl (pmStep d g p next) (List.range size) true) := rfl

/-- Body of the S5–S6 cluster loop (`clusterCheck`), state `(all passed so far,
gap pointer)`, round = one cluster `(p, q)`. -/
noncomputable def checkStep (d : Fin n → ℕ) (g : Array ℕ) :
    Bool × ℕ → ℕ × ℕ → Charged Op Cell (Bool × ℕ) :=
  fun st c =>
    if st.1 then do
      let ok ← pmDistinct d g c.1 c.2 st.2
      let span ← sub c.2 c.1
      let size ← add span 1
      let next ← add st.2 size
      pure (ok, next)
    else pure st

theorem clusterCheck_eq (d : Fin n → ℕ) (g : Array ℕ) (cs : Array (ℕ × ℕ)) :
    clusterCheck d g cs = (do
      let st ← Charged.foldl (checkStep d g) cs.toList (true, 0)
      pure st.1) := rfl

/-- Body of the S7 merge-scan over positions `1..2m` (`buildSchedule`, first
loop), state `(next primary i, next secondary k, entries so far)`, round `r`
(position `t = r + 1`). -/
noncomputable def buildStep (d : Fin n → ℕ) (m : ℕ) :
    ℕ × ℕ × Array (Fin n × VisitKind) → ℕ →
      Charged Op Cell (ℕ × ℕ × Array (Fin n × VisitKind)) :=
  fun st r => do
    let t ← add r 1
    let pending ← lt st.1 m
    if pending then
      let di ← readDeadline d st.1
      let hit ← eq di t
      if hit then
        let s ← emit st.2.2 st.1 .primary
        let i' ← add st.1 1
        pure (i', st.2.1, s)
      else
        let s ← emit st.2.2 st.2.1 .secondary
        let k' ← add st.2.1 1
        pure (st.1, k', s)
    else
      let s ← emit st.2.2 st.2.1 .secondary
      let k' ← add st.2.1 1
      pure (st.1, k', s)

/-- Body of the S7 append loop for the stripped nodes (`buildSchedule`, second
loop): round `r` appends the primary and then the secondary visit of 0-based node
`m + r`. -/
noncomputable def appendStep (m : ℕ) :
    Array (Fin n × VisitKind) → ℕ → Charged Op Cell (Array (Fin n × VisitKind)) :=
  fun s r => do
    let k ← add m r
    let s ← emit s k .primary
    emit s k .secondary

theorem buildSchedule_eq (d : Fin n → ℕ) (m : ℕ) :
    buildSchedule d m = (do
      let horizon ← double m
      let st ← Charged.foldl (buildStep d m) (List.range horizon) (0, 0, #[])
      let stripped ← sub n m
      Charged.foldl (appendStep m) (List.range stripped) st.2.2) := rfl

end Bodies

/-! ## 2. Views of a run -/

/-- S2: the prefix length `m` the strip loop stops at (paper nodes `1..m` remain). -/
noncomputable def prefixLen (d : Fin n → ℕ) : ℕ := (stripLarge d).val

/-- S3–S4: the gap array the merge-scan produces on the stripped prefix. -/
noncomputable def gapsOf (d : Fin n → ℕ) : Array ℕ := (gapScan d (prefixLen d)).val

/-- S5: the cluster bounds `(p, q)` (0-based, inclusive) of the stripped prefix. -/
noncomputable def clustersOf (d : Fin n → ℕ) : Array (ℕ × ℕ) :=
  (clusterSplit d (prefixLen d)).val

/-- S5–S6: whether every cluster's Position Matching check passed. -/
noncomputable def checkOf (d : Fin n → ℕ) : Bool :=
  (clusterCheck d (gapsOf d) (clustersOf d)).val

/-- S7: the schedule the build stage writes (whether or not the run reaches it). -/
noncomputable def scheduleOf (d : Fin n → ℕ) : Schedule n :=
  (buildSchedule d (prefixLen d)).val.toList

/-- S8: the answer object of the run, `none` or `some` schedule. -/
noncomputable def answer (d : Fin n → ℕ) : Option (Schedule n) :=
  (distinctTwoVisits d).val

theorem answer_def (d : Fin n → ℕ) : (distinctTwoVisits d).val = answer d := rfl

/-- The S8 branch, in terms of the views: the answer is the value of the
program's final `if` on `checkOf d`. -/
theorem answer_eq (d : Fin n → ℕ) :
    answer d =
      (if checkOf d then
        (buildSchedule d (prefixLen d) >>= fun s => pure (some s.toList))
      else pure none : Charged Op Cell (Option (Schedule n))).val := rfl

/-- The value of the then-branch of S8 is `some (scheduleOf d)`. -/
@[simp] theorem val_build_some (d : Fin n → ℕ) :
    (buildSchedule d (prefixLen d) >>= fun s =>
        (pure (some s.toList) : Charged Op Cell (Option (Schedule n)))).val =
      some (scheduleOf d) := rfl

end Formalization26KanellopoulosSoda.Interface
