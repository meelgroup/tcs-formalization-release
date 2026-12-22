import Formalization24WangNeurips25Stre.Model.Program
import Formalization24WangNeurips25Stre.Meta.ModelClosure
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Run: the deterministic execution law

STORM++ makes no random choices (`algorithmTranscript.randomness = []`; the
paper's objective `f` already is the closed-form expected coverage
`neurips_2025.tex:286-303`).  This file instantiates the abstract oracle of
`Model/Program.lean` with the exact real-valued coverage objective and the
prefix-truncated marginal `ν`, runs the charged program on the stream in
arrival order, and exposes the resulting deterministic law as the point mass
on that run.

Paper correspondence ledger
----------------------------
* `neurips_2025.tex:286-303` (closed-form `f`) and `appendix.tex:497-519`
  (`ν`) -> `oracle`.
* `algo/streamingparallel.tex:14-41` (stream loop) -> `runStormPP` instantiated
  in `stormppCharged`.
* `neurips_2025.tex:298-303` (tagged returned sets; repeated presentations
  distinct) -> `stormppReturned`, `returnedUnion`.
* `algo/streamingparallel.tex:32-39` (immediate per-visit return) ->
  `stormppResponses`.
* No probability monad is asserted for correctness; `stormppLaw` is only the
  deterministic point-mass law of the single run.
-/

set_option autoImplicit false

namespace Formalization24WangNeurips25Stre

open Formalization24WangNeurips25Stre.Program
open Formalization24WangNeurips25Stre.Model.Operations

/-- Exact real-valued oracle for the paper's objective `f` and prefix-truncated
`ν`, built from the stream data and tagged copies. -/
noncomputable def oracle {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) : Program.Query N → ℝ
  | Program.Query.marginal A B => marginalGain (streamCoverage stream) A B
  | Program.Query.nu context e => streamNu stream context e

/-- Stream entries paired with their arrival indices in stream order. -/
def streamEntries {Topic : Type} {N : ℕ}
    (stream : Fin N → StreamEntry Topic) : List (Fin N × StreamEntry Topic) :=
  (List.finRange N).map (fun i => (i, stream i))

/-- The charged STORM++ computation on a concrete stream, with the exact
real-valued objective and `ν` oracle and the deterministic tie rule fixed in
`Model/Program.lean`. -/
noncomputable def stormppCharged {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    Arlib.Computation.Charged Op Cell (Program.StormPPResult N) := by
  classical
  exact Program.runStormPP (Score := ℝ) (oracle stream) U k δ (streamEntries stream)

/-- The result of the deterministic run. -/
noncomputable def stormppResult {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    Program.StormPPResult N :=
  (stormppCharged stream U k δ).val

/-- The sequence of returned tagged visit sets, in stream order. -/
noncomputable def stormppReturned {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    List (Finset (Copy N)) :=
  (stormppResult stream U k δ).state.outputs

/-- The union of all returned tagged sets: the object compared with `OPT`. -/
noncomputable def returnedUnion {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) : Finset (Copy N) :=
  unionOutputs (stormppReturned stream U k δ)

/-- Per-visit response-work trace (one entry per `access = true` position). -/
noncomputable def stormppResponses {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) : List ℕ :=
  (stormppResult stream U k δ).responses

/-- Peak retained abstract storage slots of the charged run, read from the
`Cell.slot` component of the program's `Profile`. -/
noncomputable def stormppPeakSlots {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) : ℕ :=
  ((stormppCharged stream U k δ).peakAt Cell.slot).toNat

/-- Total abstract operation count of the charged run under the unit rate. -/
noncomputable def stormppTotalOps {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) : ℕ :=
  steps (stormppCharged stream U k δ).cost

/-- The literal paper-stated per-visit response claim `O(U)`: for fixed
parameters `k, δ` there is a positive constant uniform over streams and over
`U`, such that every visit response count is at most `C * U`.  Under the
all-scans convention this is the separately refuted conjunct; it is preserved
here unchanged rather than replaced by `O(U²/δ)`. -/
noncomputable def PaperResponseBound : Prop :=
  ∀ (k δ : ℕ), 1 ≤ k → 1 ≤ δ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Topic : Type) [Fintype Topic] (N : ℕ)
        (stream : Fin N → StreamEntry Topic) (U : ℕ),
        visitCount stream ≤ U →
        (∀ i : Fin N, 0 ≤ (stream i).probability ∧
          (stream i).probability ≤ 1) →
        ∀ r ∈ stormppResponses stream U k δ,
          (r : ℝ) ≤ C * (U : ℝ)

/-- The deterministic law: point mass on the single STORM++ run. -/
noncomputable def stormppLaw {Topic : Type} {N : ℕ} [Fintype Topic]
    (stream : Fin N → StreamEntry Topic) (U k δ : ℕ) :
    PMF (Program.StormPPResult N) :=
  PMF.pure (stormppResult stream U k δ)

end Formalization24WangNeurips25Stre

#modelClosure Formalization24WangNeurips25Stre.oracle
#modelClosure Formalization24WangNeurips25Stre.streamEntries
#modelClosure Formalization24WangNeurips25Stre.stormppCharged
#modelClosure Formalization24WangNeurips25Stre.stormppResult
#modelClosure Formalization24WangNeurips25Stre.stormppReturned
#modelClosure Formalization24WangNeurips25Stre.returnedUnion
#modelClosure Formalization24WangNeurips25Stre.stormppResponses
#modelClosure Formalization24WangNeurips25Stre.stormppPeakSlots
#modelClosure Formalization24WangNeurips25Stre.stormppTotalOps
#modelClosure Formalization24WangNeurips25Stre.PaperResponseBound
#modelClosure Formalization24WangNeurips25Stre.stormppLaw
