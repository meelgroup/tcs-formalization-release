import Formalization60HalldorssonEsa25D.Meta.CostSeal
import Formalization60HalldorssonEsa25D.Model.Operations
import Formalization60HalldorssonEsa25D.Meta.ModelClosure

/-!
# Model/Program — the Guarded Ball Cover as an explicit fold

This file transcribes the paper's `alg:2prime` (arxiv.tex:152–169) together
with the initialization fixed by the section prose and the author scope
(arxiv.tex:136–138; AGENTS.md).  It is the only description of the algorithm:
`Model/Theorem.lean` states its claims about `Formalization60HalldorssonEsa25D.Program.run`,
not about a second copy.

## Level of abstraction

The selected claim (`th:main`) is a bound on the number of stored balls plus a
coverage statement.  It carries **no time, instruction, word or bit-space
currency** (binding resource contract, `arxiv.tex:254`).  Accordingly the
program is written at the paper's own mathematical level: the cover is a
`Finset` of guarded ball triplets, the coreset is derived by line 4, and the
exact `MEB` routine is the oracle parameter `meb`.

Exact real arithmetic, however, is not computable in Lean: the order on `ℝ`,
division on `ℝ`, and classical `DecidableEq` are noncomputable.  So that the
paper's exact comparisons do not turn the whole algorithm into a `noncomputable`
definition (which the module's executable/cost seals reject), this file carries
them in the small structure `Dispatch` and threads it as an ordinary argument.
This is an implementation device, not a mathematical hypothesis: a value of
`Decidable P` contains a proof of `P` or of `¬P`, so the branch it selects is
forced by `P` alone and every `Dispatch` produces the same run.  `run` supplies
the classical realization as a **default argument**, so its public call
`run meb ε l hl` is unchanged; defaults live in the declaration type, not in the
program body, and `run` itself stays executable.  The seals at the end of the
file therefore pass on this file.

`Dispatch.thin` uses the paper's literal threshold `ε² r / 80`
(`Model.deletionThreshold`), so the non-strict keep test of line 3 is unchanged.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| initialization `𝓑 = {(p₁,0,p₁)}`, `Q = {p₁}` (136–138; AGENTS.md) | `run` applied to the first point (`Model.initialState`) |
| line 1: discard `p` if `p ∈ (1+ε)𝓑` (141, 155) | the `if` branch of `processOne`; the in-branch is the identity |
| line 2: `(c,r) ← MEB(Q ∪ {p})` (156) | `meb.ball (Qpre ∪ {p})` |
| line 3: insert `(c,r,p)`, keep `r' ≥ ε²r/80` (159) | `kept`, `newCover` in `processOne` |
| line 4: `Q ← {p₁} ∪ guards of 𝓑` (161) | `coresetOf p₁ newCover` |
| implicit else: a covered point leaves no trace (141) | in-branch returns `s` unchanged |
| ghost `D` with `lastBall = MEB(Q ∪ D)` (210–211, 226) | `State.ghost`, updated to `guards(deleted) \ Q_new` |
| creation history (203) | `State.history`, appended in the creation branch |
| exact real comparison and set equality (110, 141, 159) | `Dispatch`, `processOne` arguments |

The update is a single one-pass `List.foldl` over the stream after the first
point.  It is deterministic: no randomness, no passes over discarded points.

## Subroutines and open obligations

* **MEB oracle** (arxiv.tex:110, 148, 174–176).  A model parameter of type
  `MEB E`; not implemented here.  Its contract is containment plus
  `lm:halfspace`, exactly as `Model/Prelude.lean` records it.  The proof that
  the folded ball has the paper's radius growth (`lm:expon`) is a proof-side
  obligation, not a field of this program.
* **Line-1 membership test.**  `Dispatch.inside` is the exact closed
  `(1+ε)`-membership test of `p` in the current cover.  It is a `Decidable`
  value, hence semantically forced; the paper's cost currency has no time line,
  so nothing is charged.
* **Line-2 split into `Q_pre`.**  The coreset `Qpre` is computed before the
  MEB query, exactly the paper's line 2; line 4 then recomputes `Qnew`.
* **Line-3 thinning.**  `Dispatch.thin` decides the literal
  `Model.deletionThreshold ε r ≤ r'`, a `Finset.filter` with the non-strict
  keep test; the deleted balls are the strict complement.
* **Ghost maintenance.**  `D` is set to the guards of the balls deleted at this
  creation that are not already in `Q_new`, so `Q_new ∪ D = Q_pre ∪ {p}` and
  `p₁ ∉ D`.  This is the ghost bridge used by `lm:expon`; it is proof-only and
  never enters the count.
* **`coresetOf`.**  A computable twin of `Model.coreset` (the same expression
  `insert p₁ (cover.image Ball.guard)`).  It is used because `Model.coreset` is
  marked `noncomputable`; identifying the two is a proof-side bridge, not a
  change to the algorithm.

No randomness, approximation parameter, extra pass, or resource currency is
introduced: the count is literally `cover.card` and this file claims nothing
about time or space beyond the retained cover.
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D
namespace Program

open Formalization60HalldorssonEsa25D.Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Computable realization of the paper's exact tests -/

/-- The exact `Decidable` data the paper's algorithm uses: equality on points
and balls (for `Finset` deduplication), the line-3 keep test, and the line-1
closed `(1+ε)`-membership test.

This is the computational substrate of the transcription, not an assumption
about the input.  `Decidable P` is proof-relevant, so the branch it selects is
determined by `P`; any two values give the same run. -/
class Dispatch (ε : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Equality on the ambient space. -/
  eqE : DecidableEq E
  /-- Equality on guarded ball triplets. -/
  eqBall : DecidableEq (Ball E)
  /-- The line-3 keep test `ε² r / 80 ≤ r'`, decided exactly. -/
  thin : ∀ (r : ℝ) (B : Ball E), Decidable (deletionThreshold ε r ≤ B.radius)
  /-- The line-1 membership test `p ∈ (1+ε)𝔅`, decided exactly. -/
  inside : ∀ (cover : Finset (Ball E)) (p : E),
    Decidable (∃ B ∈ cover, dist p B.center ≤ (1 + ε) * B.radius)

/-- A computable twin of `Model.coreset`: the first stream point together with
the guards of the balls currently held (arxiv.tex:137–138, 161).  It is the same
expression as `Model.coreset`, with the equality test supplied explicitly
because the surface version is noncomputable. -/
def coresetOf [DecidableEq E] (p1 : E) (cover : Finset (Ball E)) : Finset E :=
  insert p1 (cover.image Ball.guard)

/-! ## The per-point update -/

/-- One update of `alg:2prime` for an arriving point `p` after the first point
`p₁`.

The four lines are in the paper's order: line 1 is the closed
`(1+ε)`-membership test against the whole current cover; if it succeeds the
state is returned unchanged.  Otherwise line 2 queries the exact MEB on the
**pre-update** coreset together with `p`, line 3 inserts the new ball and keeps
pre-existing balls with radius at least `ε² r / 80`, and line 4 recomputes the
coreset from the surviving cover.  The ghost set and the history are updated in
the same creation branch. -/
def processOne (meb : MEB E) (ε : ℝ) (disp : Dispatch ε E) (p1 : E)
    (s : State E) (p : E) : State E :=
  letI : DecidableEq E := disp.eqE
  letI : DecidableEq (Ball E) := disp.eqBall
  letI : Decidable (∃ B ∈ s.cover, dist p B.center ≤ (1 + ε) * B.radius) :=
    disp.inside s.cover p
  if _h : ∃ B ∈ s.cover, dist p B.center ≤ (1 + ε) * B.radius then
    s
  else
    let Qpre : Finset E := coresetOf p1 s.cover
    let cr : E × ℝ := meb.ball (Qpre ∪ {p})
    let newBall : Ball E := ⟨cr.1, cr.2, p⟩
    letI : DecidablePred (fun B : Ball E => deletionThreshold ε cr.2 ≤ B.radius) :=
      fun B => disp.thin cr.2 B
    let kept : Finset (Ball E) :=
      s.cover.filter (fun B => deletionThreshold ε cr.2 ≤ B.radius)
    let newCover : Finset (Ball E) := insert newBall kept
    let Qnew : Finset E := coresetOf p1 newCover
    let deleted : Finset (Ball E) := s.cover \ newCover
    { cover := newCover
      ghost := (deleted.image Ball.guard) \ Qnew
      lastBall := newBall
      history := s.history ++ [newBall] }

/-! ## The run over the stream -/

/-- Run the one-pass fold over a nonempty stream.

The first point `p₁` initializes the state to `{(p₁,0,p₁)}` with `Q = {p₁}`,
`D = ∅`, last ball `(p₁,0,p₁)` and history `[(p₁,0,p₁)]`; the remaining points
are processed in order by `processOne`.  The empty stream is outside the
paper's domain and is excluded by the nonemptiness argument.

The final `Dispatch` argument has a default classical value, so the paper's
public call `run meb ε l hl` needs nothing else and the theorem reads the same
program. -/
def run (meb : MEB E) (ε : ℝ) (l : List E) (hl : l ≠ [])
    (disp : Dispatch ε E :=
      { eqE := Classical.decEq E
        eqBall := Classical.decEq (Ball E)
        thin := fun _ _ => Classical.propDecidable _
        inside := fun _ _ => Classical.propDecidable _ }) : State E :=
  match l with
  | [] => absurd rfl hl
  | p1 :: rest => rest.foldl (processOne meb ε disp p1) (initialState p1)

end Program
end Formalization60HalldorssonEsa25D

namespace Formalization60HalldorssonEsa25D

-- The algorithm's own closure stays under `Model/`.
#modelClosure Formalization60HalldorssonEsa25D.Program.run

-- Every declaration in `Model/Program.lean` is reached by the fold's entry
-- points.
#surplusIn Formalization60HalldorssonEsa25D.Model.Program
  from Formalization60HalldorssonEsa25D.Program.run
       Formalization60HalldorssonEsa25D.Program.processOne

end Formalization60HalldorssonEsa25D

#programSeal Formalization60HalldorssonEsa25D.Program
#executableModule Formalization60HalldorssonEsa25D.Model.Program
