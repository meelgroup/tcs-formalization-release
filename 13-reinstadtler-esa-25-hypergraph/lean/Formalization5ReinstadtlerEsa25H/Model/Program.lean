import Formalization5ReinstadtlerEsa25H.Model.Prelude
import Formalization5ReinstadtlerEsa25H.Meta.CostSeal
import Formalization5ReinstadtlerEsa25H.Meta.ModelClosure

/-!
# `Formalization5ReinstadtlerEsa25H.Model.Program`

The paper's `SwapSet` algorithm (Algorithm `alg:simple:stackless`,
paper.tex:467-494; prose paper.tex:498-517), transcribed as a deterministic
left fold over the duplicate-free stream.  This module is executable and
proof-free: every declaration below computes, no declaration is a
specification, and no cost currency is introduced because the selected claim is
the correctness/quality lemma, not the paper's space or work bounds.

## Correspondence ledger

| Paper | Lean |
| --- | --- |
| lines 1, 12-13: initialise/match, collect `M = ⋃_v B_v` | `State.M`, `SwapSet` |
| line 2: `W(⊥) := 0` | `Phi` is the empty sum when `conflict` is empty |
| line 3: `for e in E in arbitrary order` | `List.foldl` of `step` over `stream` |
| line 4: `C ← ⋃_{v ∈ e} B_v` | `conflict edge s.M e` (a `Finset I`, deduplicated) |
| line 5: `Φ_e ← W(C)` | `Phi wt edge s.M e` |
| line 6: `if W(e) ≥ (1 + α) Φ_e` | the `if` in `step` (non-strict `≥`) |
| lines 7-10: clear every conflicting edge at all its vertices | `s.M \ conflict edge s.M e` |
| line 11: `B_v ← e` | `(s.M \ conflict edge s.M e) ∪ {e}` |
| line 14: `return M` | `SwapSet edge wt alpha stream` |
| (run history, author decision) | `State.D` records every removed edge index |

`State.D` is not part of the paper's returned value: it is the run history the
proof invariants use, and the headline claim is about `M` only.

## Subroutine ledger

There are no named external subroutines: lines 4-11 are the conflict-set
construction, its weight, the acceptance comparison, and the two set updates,
all composed below.

| Paper operation | Inputs / outputs | Validity conditions | Lean declaration | Correctness obligation | Cost obligation |
| --- | --- | --- | --- | --- | --- |
| line 4 conflict set | `edge`, current `M`, arriving `e` → `Finset I` | `[DecidableEq V] [DecidableEq I]` | `conflict` | equals `{c ∈ M : edge c ∩ edge e ≠ ∅}` | none (no cost claim) |
| line 5 `Φ_e` | `wt`, `edge`, `M`, `e` → `ℝ` | as line 4 | `Phi` | equals `W wt (conflict edge M e)`; `0` on empty `C` | none |
| line 6 acceptance | `wt e`, `Φ_e`, `alpha` → branch | a `Decidable` order on `ℝ` (see below) | `step` | `≥` is non-strict; rejection is the strict complement | none |
| lines 7-11 update | `s`, `e` → new `(M, D)` | as lines 4 and 6 | `step` | `M := (M \ C) ∪ {e}`, `D := D ∪ C` on acceptance, unchanged otherwise | none |
| line 3 fold | `p : List I`, start `(∅, ∅)` | arbitrary prefix `p` of the stream | `runPrefix`, `run` | one pass, no reordering, no buffering | none |
| line 14 return | final state → `Finset I` | as line 3 | `SwapSet` | the `M` component of `run` | none |

Every operation is defined concretely: there is no implementation parameter,
oracle, or assumed subroutine.  The correctness column is the specification
that later proof-side files must establish for the concrete definitions; none
of those certificates is asserted in this file.  Likewise every cost entry is
`none` because the selected target makes no resource claim.

## Transcript indices

A transcript index is a prefix of the stream, not a loop counter:
`runPrefix edge wt alpha p` is the state **after** all elements of `p` have
been processed.  Thus `runPrefix edge wt alpha [] = ⟨∅, ∅⟩` is the initial
state before the first loop iteration (paper.tex:467-470), the first transition
is `step` applied to `⟨∅, ∅⟩` and the head of the stream, and
`SwapSet edge wt alpha stream` is the final observation (paper.tex:490-494).
`State.D` is the extra run history needed by the invariants and is not part of
the paper's returned value.

The proof obligations attached to these operations are deferred to
`Analysis/`; they are not asserted here.  In particular:

* `conflict edge M e ⊆ M`, and `M ∩ D = ∅` on every reachable state;
* for every prefix `p` of the stream, `s.M ∪ s.D ⊆ p.toFinset`, hence an
  arriving `e` satisfies `e ∉ s.M ∪ s.D` when `stream.Nodup`;
* invariant `I1`: `alpha * W wt s.D ≤ W wt s.M` at every prefix;
* invariant `I2`: for every stream matching `Mstar` and every prefix `p`, with
  `A_p = ⋃_{f ∈ p.toFinset ∩ Mstar} edge f`,
  `W wt (Mstar ∩ p.toFinset) ≤
     (1 + alpha) * (∑_{c ∈ s.M} (edge c ∩ A_p).card * wt c + ((d : ℝ) - 1) * W wt s.D)`;
* the final `M` is a matching of stream edges and the final weight bound holds.

## Design notes

* The paper's per-vertex array `B` is modelled by the matching `M` it encodes
  (author decision).  No array appears in the algorithm: `conflict` is exactly
  the deduplicated union `⋃_{v ∈ e} B_v`, and `State.M` is `⋃_v B_v`.
* Comparison of real numbers is not computable in Lean.  `step` therefore takes
  the order decision as an instance argument `[DecidableRel (· ≤ · : ℝ → ℝ → Prop)]`.
  This is an implementation detail, not a mathematical hypothesis: any two
  `Decidable` instances for the same proposition give the same branch by proof
  irrelevance, and at `ℝ` instance resolution uses the classical
  `Real.decidableLE`.  The instance is synthesised in the theorem statement and
  does not appear as a headline binder.
* The paper's `O(n)` space and `O(d |E|)` work statements (paper.tex:510-513)
  and the choice `alpha = √((d-1)/d)` (paper.tex:758) are outside the selected
  target.  No charge, cost monad, machine model or randomness is introduced.
-/

set_option autoImplicit false

namespace Formalization5ReinstadtlerEsa25H.Program

open Formalization5ReinstadtlerEsa25H

/-- One stream step of `SwapSet` (paper.tex:471-488).  For the arriving edge
`e`, `C := conflict edge s.M e` and `Φ := Phi wt edge s.M e`.  If
`wt e ≥ (1 + alpha) * Φ` the state becomes
`⟨(s.M \ C) ∪ {e}, s.D ∪ C⟩`; otherwise it is unchanged.  The acceptance test
is non-strict, so the rejection branch is the strict complement. -/
def step {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (s : State I) (e : I) :
    State I :=
  if wt e ≥ (1 + alpha) * Phi wt edge s.M e then
    { M := (s.M \ conflict edge s.M e) ∪ {e},
      D := s.D ∪ conflict edge s.M e }
  else s

/-- The state after the prefix `p` of the stream, starting from the empty
state.  Exposing this partial fold is what lets the proof state invariant `I2`
for every prefix, not only for the whole stream. -/
def runPrefix {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (p : List I) : State I :=
  p.foldl (step edge wt alpha) ⟨∅, ∅⟩

/-- The full run of `SwapSet` on the stream: the left fold of `step` from the
empty state. -/
def run {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (stream : List I) : State I :=
  runPrefix edge wt alpha stream

/-- The value the paper returns (line 14): the `M` component of the final
state, i.e. `⋃_v B_v` in the paper's representation.  Definitionally this is
`(run edge wt alpha stream).M`. -/
def SwapSet {V I : Type} [DecidableEq V] [DecidableEq I]
    [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (stream : List I) : Finset I :=
  (run edge wt alpha stream).M

end Formalization5ReinstadtlerEsa25H.Program

-- The program seal: every declaration in this file is executable and lies in
-- the canonical program namespace.
#programSeal Formalization5ReinstadtlerEsa25H.Program

-- The algorithm's own closure stays inside `Model/`.
#modelClosure Formalization5ReinstadtlerEsa25H.Program.SwapSet

-- Every executable declaration in this module computes and is under the
-- canonical namespace.
#executableModule Formalization5ReinstadtlerEsa25H.Model.Program
