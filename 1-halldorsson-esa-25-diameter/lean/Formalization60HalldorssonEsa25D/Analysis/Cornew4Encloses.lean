import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Program
import Formalization60HalldorssonEsa25D.Meta.ModelClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalization60HalldorssonEsa25D.Analysis.CoverageProof
import Formalization60HalldorssonEsa25D.Analysis.SpaceProof
import Formalization60HalldorssonEsa25D.Analysis.EnclosesInv

/-- Proof-side owner for `Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_encloses`; its statement is fixed by the proof charter.

PAPER: arxiv.tex:392, arxiv.tex:352-375 — the `(√2+ε)`-coreset claim; this file
proves the enclosing-ball form `√2 + 2ε` established by the live argument. -/
theorem Formalization60HalldorssonEsa25D.Analysis.cornew4_encloses_proof (_hprior : Formalization60HalldorssonEsa25D.Prior) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (meb : Formalization60HalldorssonEsa25D.Model.MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (l : List E) (hl : l ≠ []) : ∀ y ∈ l, dist y (Formalization60HalldorssonEsa25D.Program.run meb ε l hl).lastBall.center ≤ (Real.sqrt 2 + 2 * ε) * (Formalization60HalldorssonEsa25D.Program.run meb ε l hl).lastBall.radius := by
  exact Formalization60HalldorssonEsa25D.Analysis.sc_encloses_run meb hε0 hε1 l hl
