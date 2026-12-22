import Formalization24WangNeurips25Stre.Model.Prelude
import Formalization24WangNeurips25Stre.Model.Operations
import Formalization24WangNeurips25Stre.Meta.CostSeal
import Formalization24WangNeurips25Stre.Meta.ModelClosure

/-!
# Program: STORM++ transcribed as a charged program

Paper correspondence ledger
----------------------------
* `algo/streamingparallel.tex:14-20` (initialize `presentSetGreedy[0]`,
  `presentSetParallel[0]`, `i ← 0`, `P ← {δ,2δ,...,ceil(U/δ)δ}`) ->
  `initParallel`, `initStorm`.
* `algo/streamingparallel.tex:18` (for every guess `g ∈ P`, initialize
  `STORM(g,k)` with `g` candidate sets, not `U`) -> `initStorm g` creates
  `g` candidate sets and active indices `0,...,g-1`.
* `algo/streamingparallel.tex:25-30` and `algo/StreamAlgWhole.tex:9-21`
  (arrival loop updates every active candidate set of every guess; insert when
  `|S_j| < k`, else argmin `ν` over residents of `union_q S_q` and replace when
  `f(collect | union_q S_q) ≥ 2ν`) -> `stormArrival`, `argminNu`.
* `algo/StreamAlgWhole.tex:22-27` (inner visit argmax over active indices,
  deactivation, internal output history) -> `stormVisit`, `argmaxIndex`.
* `algo/streamingparallel.tex:32-39` (outer visit argmax over producing guesses
  relative to previous STORM++ outputs, append and return) -> `parallelStep`,
  `argmaxOutput`.
* `algo/streamingparallel.tex:14-41` (sequential stream loop) -> `runStormPP`.
* `neurips_2025.tex:298-303` (tagged presentation copies) -> `Copy` tags
  `.partition guess j` for candidates and `.visit t guess j` for returned sets.
* `neurips_2025.tex:575-585` and `appendix.tex:568-588` (guess set and
  closest-guess handling) -> `guessList U δ`; exhausted copies return `none`
  and are skipped by the outer argmax.

Model and fidelity decisions
----------------------------
* Candidate sets are stored as lists of tagged copies.  The list is maintained
  without duplicates by construction (each arrival is inserted once per
  candidate partition; replacement erases the resident before inserting the new
  tagged copy); the objective is evaluated on the `Finset` union through
  `List.toFinset`, so set semantics match the paper.
* Deactivated candidate sets remain in `StormState.candidates` and in the union
  context `candidatesUnion`; only `StormState.active` loses the index.
* `stormVisit` returns `Option (Finset (Copy N))`; an exhausted copy returns
  `none` and never invokes argmax on an empty active set.  The replacement
  branch also guards `S.length = 0`; under the headline domain `1 ≤ k` the
  guard is unreachable, but it prevents an empty argmin when `k = 0`.
* The paper's objective `f` and prefix-truncated `ν` are abstract oracle
  queries over tagged copies (`Query.marginal`, `Query.nu`).  In
  `Model/Run.lean` the oracle is instantiated with `streamCoverage` and
  `streamNu`, and every query is charged exactly one `fEval` or `nuEval`.
* Ties in argmin/argmax keep the first extremum in the scan order (candidate
  index ascending, resident list order or guess-list order for the others).
  The guarantee is intended uniformly over all allowed tie outcomes; this is a
  deterministic admissible tie rule.
* Storage reference convention: one slot per candidate-set container plus one
  per resident tagged copy, one slot per active index, one slot per STORM copy
  metadata record, one slot per output-history entry, and one slot per copy
  stored in an internal or outer output history.  Shared references are not
  deduplicated; this is conservative and covered by `spaceBound`.
* The response observable `visitResponseWork` counts every inner per-copy
  argmax candidate scan (`active.card` evaluations and comparisons) plus the
  outer scan over producing guesses, plus deactivation/history bookkeeping.
  It is computed from the actual pre-visit state and returned with each visit's
  trace; audit instrumentation is not part of algorithm storage.
* The stream fields `item` and `probability` of `StreamEntry` are consumed by
  the oracle through the tagged arrival index; the program reads the `access`
  flag to schedule visits.

Subroutine contract ledger
--------------------------
* `argminNu` — inputs: oracle, context `Finset`, resident list; output:
  `Option (Copy × Score)`; guard: called in `stormArrival` only after the
  nonempty check; correctness obligation: minimizes `ν` over residents;
  cost: one `nuEval` per resident plus one `compare` per comparison.
* `argmaxIndex` — inputs: oracle, STORM state; output:
  `Option (Nat × Score)` maximizing `f(S_j | internal union)`;
  guard: called only when active indices are present; cost: one `fEval` per
  active candidate plus comparisons.
* `stormArrival`, `stormVisit`, `argmaxOutput`, `parallelStep`, `runStormPP`
  are composed directly in this file from the charged primitives; their
  correctness and cost bounds are open proof obligations for `Analysis/`.
-/

set_option autoImplicit false

namespace Formalization24WangNeurips25Stre.Program

open Formalization24WangNeurips25Stre
open Formalization24WangNeurips25Stre.Model
open Arlib.Computation

/-- The project-local currency, named once for this file. -/
abbrev CostOp := Operations.Op

/-- The project-local abstract storage kind. -/
abbrev StoreCell := Operations.Cell

/-- Pure objective/`ν` query passed to the abstract oracle. -/
inductive Query (N : ℕ) where
  | marginal (A B : Finset (Copy N))
  | nu (context : Finset (Copy N)) (e : Copy N)

/-- Charge one oracle query according to whether it is a marginal objective
evaluation or a prefix-truncated `ν` evaluation. -/
def evalQuery {N : ℕ} {Score : Type} (oracle : Query N → Score)
    (q : Query N) : Charged CostOp StoreCell Score :=
  match q with
  | Query.marginal _ _ => Operations.chargeFEval (oracle q)
  | Query.nu _ _ => Operations.chargeNuEval (oracle q)

/-- STORM(g,k) state: `g` candidate sets (lists of tagged copies), the active
index set, the internal output history, and its local visit counter. -/
structure StormState (N : ℕ) where
  guess : ℕ
  candidates : List (List (Copy N))
  active : Finset ℕ
  outputs : List (Finset (Copy N))
  visits : ℕ

/-- STORM++ state: one STORM copy per guess, the global output history, and the
global visit counter. -/
structure ParallelState (N : ℕ) where
  copies : List (StormState N)
  outputs : List (Finset (Copy N))
  visits : ℕ

/-- Result of a full stream run: final STORM++ state plus the per-visit
response-work trace. -/
structure StormPPResult (N : ℕ) where
  state : ParallelState N
  responses : List ℕ

/-- Union over all candidate sets of a STORM copy, active and deactivated. -/
def candidatesUnion {N : ℕ} (cands : List (List (Copy N))) : Finset (Copy N) :=
  cands.flatten.toFinset

/-- The active candidate indices in ascending order. -/
def activeIndices {N : ℕ} (s : StormState N) : List ℕ :=
  (List.range s.candidates.length).filter (fun j => decide (j ∈ s.active))

/-- Remove one tagged copy from a resident list. -/
def removeCopy {N : ℕ} (x : Copy N) (l : List (Copy N)) : List (Copy N) :=
  l.filter (fun y => decide (y ≠ x))

/-- Re-tag every copy of a selected candidate set with the global visit tag
and the producing guess/candidate indices, returning a finite set. -/
def tagOutputList {N : ℕ} (visitIdx guess candidate : ℕ)
    (S : List (Copy N)) : Finset (Copy N) :=
  (S.map (fun e => { e with placement := Placement.visit visitIdx guess candidate })).toFinset

/-- Argmin of `ν(f, context, x)` over a nonempty resident list, implemented as
a charged fold returning `none` only on an empty list. -/
def argminNu {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (context : Finset (Copy N))
    (residents : List (Copy N)) :
    Charged CostOp StoreCell (Option (Copy N × Score)) :=
  Charged.foldl
    (fun best x =>
      evalQuery oracle (Query.nu context x) >>= fun sx =>
        match best with
        | none => pure (some (x, sx))
        | some (bx, sbx) =>
            let takeNew := !(decide (sbx ≤ sx))
            Operations.chargeCompare takeNew >>= fun _ =>
              pure (if takeNew then some (x, sx) else some (bx, sbx)))
    residents none

/-- Inner visit argmax: choose an active candidate index maximizing
`f(S_j | union of previous internal outputs)`. -/
def argmaxIndex {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (s : StormState N) :
    Charged CostOp StoreCell (Option (ℕ × Score)) :=
  let prevUnion := unionOutputs s.outputs
  Charged.foldl
    (fun best j =>
      let Sj := (s.candidates.getD j []).toFinset
      evalQuery oracle (Query.marginal Sj prevUnion) >>= fun score =>
        match best with
        | none => pure (some (j, score))
        | some (jb, sb) =>
            let takeNew := !(decide (score ≤ sb))
            Operations.chargeCompare takeNew >>= fun _ =>
              pure (if takeNew then some (j, score) else some (jb, sb)))
    (activeIndices s) none

/-- Outer STORM++ argmax over the current-visit outputs produced by
non-exhausted copies. -/
def argmaxOutput {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (prevUnion : Finset (Copy N))
    (currentOutputs : List (Finset (Copy N))) :
    Charged CostOp StoreCell (Option (Finset (Copy N) × Score)) :=
  Charged.foldl
    (fun best S =>
      evalQuery oracle (Query.marginal S prevUnion) >>= fun score =>
        match best with
        | none => pure (some (S, score))
        | some (B, sb) =>
            let takeNew := !(decide (score ≤ sb))
            Operations.chargeCompare takeNew >>= fun _ =>
              pure (if takeNew then some (S, score) else some (B, sb)))
    currentOutputs none

/-- Initialize one STORM(g,k) copy: one metadata slot, `g` empty candidate
containers, and `g` active indices `{0,...,g-1}`. -/
def initStorm {N : ℕ} (g : ℕ) : Charged CostOp StoreCell (StormState N) := do
  let _ ← Operations.allocateMetadata
  let emptyCandidate : List (Copy N) := []
  let cands ← Charged.repeatFor
    (fun _ cs =>
      Operations.updateCandidates .initBookkeeping (fun l => l ++ [emptyCandidate]) cs)
    g []
  let active ← Charged.repeatFor
    (fun i A => Operations.updateActive .initBookkeeping (fun A' => insert i A') A)
    g (∅ : Finset ℕ)
  pure { guess := g, candidates := cands, active := active, outputs := [], visits := 0 }

/-- STORM++ initialization: build the guess set `P`, then initialize one
STORM(g,k) copy for every `g ∈ P`. -/
def initParallel {N : ℕ} (U : ℕ) (_k : ℕ) (δ : ℕ) :
    Charged CostOp StoreCell (ParallelState N) := do
  let _ ← Operations.chargeInit ()
  let copies ← Charged.foldl
    (fun acc g => initStorm (N := N) g >>= fun s => pure (acc ++ [s]))
    (guessList U δ) []
  pure { copies := copies, outputs := [], visits := 0 }

/-- STORM arrival update on an arrival at index `i`: update each active
candidate set `j` by insertion or the `ν` replacement test. -/
def stormArrival {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (s : StormState N) : Charged CostOp StoreCell (StormState N) :=
  Charged.foldl
    (fun s j =>
      let S := s.candidates.getD j []
      Operations.chargeBookkeeping () >>= fun _ =>
        if S.length < k then do
          let e : Copy N := { arrival := i, placement := Placement.partition s.guess j }
          let cands ← Operations.updateCandidates .bookkeeping
            (fun cs => cs.set j ((cs.getD j []) ++ [e])) s.candidates
          pure { s with candidates := cands }
        else if S.length = 0 then
          pure s
        else do
          let context := candidatesUnion s.candidates
          let bestNu ← argminNu oracle context S
          match bestNu with
          | none => pure s
          | some (xmin, nuMin) =>
              let e : Copy N := { arrival := i, placement := Placement.partition s.guess j }
              let gainNew ← evalQuery oracle (Query.marginal ({e} : Finset (Copy N)) context)
              let replace := decide (nuMin + nuMin ≤ gainNew)
              Operations.chargeCompare replace >>= fun _ =>
                if replace then do
                  let cands ← Operations.updateCandidates .bookkeeping
                    (fun cs => cs.set j
                      (insert e (removeCopy xmin (cs.getD j [])))) s.candidates
                  pure { s with candidates := cands }
                else pure s)
    (activeIndices s) s

/-- STORM inner visit step: if active indices remain, choose one by argmax,
deactivate it, record the tagged output in the internal history, and return
it; if exhausted, return `none`. -/
def stormVisit {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)]
    (oracle : Query N → Score) (visitIdx : ℕ) (s : StormState N) :
    Charged CostOp StoreCell (StormState N × Option (Finset (Copy N))) :=
  if s.active.card = 0 then pure (s, none) else do
    let best ← argmaxIndex oracle s
    match best with
    | none => pure (s, none)
    | some (jstar, _) =>
        let active ← Operations.updateActive .bookkeeping (fun A => A.erase jstar) s.active
        let chosenCand := s.candidates.getD jstar []
        let outSet := tagOutputList visitIdx s.guess jstar chosenCand
        let outputs ← Operations.updateHistory .bookkeeping (fun h => h ++ [outSet]) s.outputs
        pure ({ s with active := active, outputs := outputs, visits := s.visits + 1 },
          some outSet)

/-- Per-visit response-work observable under the all-scans convention: for every
non-exhausted STORM copy, `active.card` inner argmax evaluations and comparisons
plus deactivation/internal-history bookkeeping, and for the STORM++ outer
argmax one evaluation/comparison per producing copy plus global history
bookkeeping. -/
def visitResponseWork {N : ℕ} (state : ParallelState N) : ℕ :=
  let perCopy := (state.copies.map (fun s =>
      if s.active.card = 0 then 0 else 2 * s.active.card + 1)).sum
  let producing := (state.copies.filter (fun s => s.active.card != 0)).length
  perCopy + (if producing = 0 then 0 else 2 * producing)

/-- One stream-record step of STORM++: update every STORM copy on the arrival,
then if `access = true` serve a visit by the inner and outer selections. -/
def parallelStep {Topic : Type} {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (k : ℕ) (i : Fin N)
    (entry : StreamEntry Topic) (state : ParallelState N) :
    Charged CostOp StoreCell (ParallelState N × Option (Finset (Copy N)) × ℕ) := do
  let work := if entry.access then visitResponseWork state else 0
  let res ← Charged.foldl
    (fun acc s =>
      stormArrival oracle k i s >>= fun s' =>
        if entry.access then do
          let (s'', outOpt) ← stormVisit oracle (state.visits + 1) s'
          pure (acc.1 ++ [s''],
            match outOpt with
            | some out => acc.2 ++ [out]
            | none => acc.2)
        else pure (acc.1 ++ [s'], acc.2))
    state.copies ([], [])
  if !entry.access then
    pure ({ state with copies := res.1 }, none, 0)
  else do
    let prevUnion := unionOutputs state.outputs
    let best ← argmaxOutput oracle prevUnion res.2
    match best with
    | none =>
        pure ({ state with copies := res.1, visits := state.visits + 1 }, none, work)
    | some (chosen, _) =>
        let outputs ← Operations.updateHistory .bookkeeping
          (fun h => h ++ [chosen]) state.outputs
        pure ({ state with copies := res.1, outputs := outputs, visits := state.visits + 1 },
          some chosen, work)

/-- The online sequential fold of STORM++ over the entire stream. -/
def runStormPP {Topic : Type} {N : ℕ} {Score : Type} [LinearOrder Score]
    [DecidableRel (fun a b : Score => a ≤ b)] [Add Score]
    (oracle : Query N → Score) (U k δ : ℕ)
    (entries : List (Fin N × StreamEntry Topic)) :
    Charged CostOp StoreCell (StormPPResult N) := do
  let st0 ← initParallel (N := N) U k δ
  let acc ← Charged.foldl
    (fun acc item =>
      parallelStep oracle k item.1 item.2 acc.1 >>= fun stepRes =>
        let responses :=
          if item.2.access then acc.2 ++ [stepRes.2.2] else acc.2
        pure (stepRes.1, responses))
    entries (st0, ([] : List ℕ))
  pure { state := acc.1, responses := acc.2 }

end Formalization24WangNeurips25Stre.Program

#programSeal Formalization24WangNeurips25Stre.Program
#executableModule Formalization24WangNeurips25Stre.Model.Program
#modelClosure Formalization24WangNeurips25Stre.Program.runStormPP
#surplusIn Formalization24WangNeurips25Stre.Model.Program from Formalization24WangNeurips25Stre.Program.runStormPP
