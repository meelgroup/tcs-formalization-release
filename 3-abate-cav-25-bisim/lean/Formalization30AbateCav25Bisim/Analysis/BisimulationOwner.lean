import Formalization30AbateCav25Bisim.Model.Prelude
import Formalization30AbateCav25Bisim.Model.Program
import Formalization30AbateCav25Bisim.Model.Prior
import Formalization30AbateCav25Bisim.Meta.ModelClosure
import Formalization30AbateCav25Bisim.Analysis.PsiStutterBisim

namespace Formalization30AbateCav25Bisim.Analysis

/-- A single CEGIS step preserves label preservation of the active template.
INTERNAL: proof-side invariant needed to transfer `TemplateLabelPreserving`
from the initial template to the final template. -/
theorem cegisStep_templateLabelPreserving {S Pi : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {obs : S -> Set Pi}
    {a b : Program.CEGISState S}
    (step : Program.CEGISStep sigma obs a b)
    (hLP : TemplateLabelPreserving obs a.template) :
    TemplateLabelPreserving obs b.template := by
  cases step with
  | refine T T' D hFail hLP' => exact hLP'
  | counterexample T D theta eta hSample s t hCex hD' => exact hLP

/-- Every CEGIS run preserves label preservation of the active template.
INTERNAL: induction on the run using the step invariant. -/
theorem cegisRun_templateLabelPreserving {S Pi : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {obs : S -> Set Pi}
    {c0 cfin : Program.CEGISState S}
    (run : Program.CEGISRun sigma obs c0 cfin) :
    TemplateLabelPreserving obs c0.template ->
    TemplateLabelPreserving obs cfin.template := by
  induction run with
  | nil c => intro h; exact h
  | cons step rest ih =>
      intro h
      exact ih (cegisStep_templateLabelPreserving step h)

/-- The exact verifier UNSAT endpoint yields the global `Psi` implication on
the kernel of the final classifier.
INTERNAL: direct unpacking of `RunEndsUnsat`, `VerifierUnsat`,
`VerifierSat`, and `VerifierCounterexample`. -/
theorem runEndsUnsat_psi {S Pi : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {obs : S -> Set Pi}
    {c0 cfin : Program.CEGISState S}
    (run : Program.CEGISRun sigma obs c0 cfin)
    (theta_hat : cfin.template.Theta)
    (eta_hat : cfin.template.C -> cfin.template.H)
    (hrun : Program.RunEndsUnsat run theta_hat eta_hat) :
    ∀ s t : S, Kernel (cfin.template.f theta_hat) s t ->
      Psi sigma (cfin.template.f theta_hat) cfin.template.r eta_hat s t := by
  intro s t hst
  unfold Program.RunEndsUnsat at hrun
  have hunsat : VerifierUnsat sigma cfin.template theta_hat eta_hat := hrun.down
  unfold VerifierUnsat VerifierSat VerifierCounterexample at hunsat
  by_contra hnot
  exact hunsat ⟨s, t, hst, hnot⟩

end Formalization30AbateCav25Bisim.Analysis

/-- Proof-side owner for `Formalization30AbateCav25Bisim.formalization30abatecav25bisim_bisimulation`; its statement is fixed by the proof charter. -/
theorem Formalization30AbateCav25Bisim.Analysis.bisimulationOwner (hprior : Prior) {S Pi : Type} (M : LabelledTS S Pi) (c0 cfin : Program.CEGISState S) (hLP0 : TemplateLabelPreserving M.obs c0.template) (run : Program.CEGISRun M.sigma M.obs c0 cfin) (theta_hat : cfin.template.Theta) (eta_hat : cfin.template.C -> cfin.template.H) (hrun : Program.RunEndsUnsat run theta_hat eta_hat) : StutterInsensitiveBisimulation (Trans M.sigma) M.obs (Kernel (cfin.template.f theta_hat)) := by
  obtain ⟨⟩ := hprior
  have hLP : TemplateLabelPreserving M.obs cfin.template :=
    Formalization30AbateCav25Bisim.Analysis.cegisRun_templateLabelPreserving run hLP0
  have hpsi : ∀ s t : S, Kernel (cfin.template.f theta_hat) s t ->
      Psi M.sigma (cfin.template.f theta_hat) cfin.template.r eta_hat s t :=
    Formalization30AbateCav25Bisim.Analysis.runEndsUnsat_psi run theta_hat eta_hat hrun
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun s => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  · intro s t hst
    exact hLP theta_hat s t hst
  · exact Formalization30AbateCav25Bisim.Analysis.psi_stutterBisim M.sigma
      (cfin.template.f theta_hat) cfin.template.r eta_hat hpsi

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed `bisimulationOwner` via run-invariant label preservation, verifier-UNSAT-to-`Psi`, and the ported class-indexed path-splitting theorem in `PsiStutterBisim.lean`
-/
