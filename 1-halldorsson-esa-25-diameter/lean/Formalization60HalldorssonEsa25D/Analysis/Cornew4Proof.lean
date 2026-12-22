import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Program
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Encloses
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Radius

/-!
# Analysis/Cornew4Proof — the moved proof of `cor:new4`

`Model/Theorem.lean` states `formalization60halldorssonesa25d_cornew4` (the audit
surface) and, since this module exists, closes it by a single application of
`cornew4_proof` below.  The surface therefore carries the statement and its
assembly but none of the working.

The two halves are the proof-side owners `cornew4_encloses_proof`
(`Analysis/Cornew4Encloses.lean`) and `cornew4_radius_proof`
(`Analysis/Cornew4Radius.lean`).  This file joins them into the single
conjunction the surface theorem states; it adds no mathematics of its own.

(The plan named this module `Analysis/TheoremProof.lean`, but that path already
existed as an unowned stub at the start of the dispatch and this agent could not
overwrite it.  The proof is kept here under a fresh name instead, so no
development file was replaced.)
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D.Analysis

open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Program

/-- Proof-side owner for `Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4`;
its statement is fixed by the proof charter.

This is the conjunction of the two halves of `cor:new4` (arxiv.tex:392–394):

1. every stream point lies within `√2 + 2ε` times the radius of the last created
   ball, measured from that ball's center;
2. in a nontrivial ambient space, that radius is at most the radius `r'` of any
   closed ball containing the whole stream.

The enclosure half is unconditional; `Nontrivial E` guards only the radius half.
Both halves are delegated to their proof-side owners, so this declaration is the
same argument the audit surface previously carried inline. -/
theorem cornew4_proof
    (_hprior : Formalization60HalldorssonEsa25D.Prior)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (meb : MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    (∀ y ∈ l, dist y (Program.run meb ε l hl).lastBall.center ≤
        (Real.sqrt 2 + 2 * ε) * (Program.run meb ε l hl).lastBall.radius) ∧
      (Nontrivial E → ∀ (c' : E) (r' : ℝ),
        (∀ y ∈ l, dist y c' ≤ r') →
          (Program.run meb ε l hl).lastBall.radius ≤ r') := by
  refine ⟨?_, ?_⟩
  · exact cornew4_encloses_proof _hprior (E := E) meb ε hε0 hε1 l hl
  · exact fun hE =>
      @cornew4_radius_proof _hprior E _ _ _ hE meb ε hε0 hε1 l hl

end Formalization60HalldorssonEsa25D.Analysis
