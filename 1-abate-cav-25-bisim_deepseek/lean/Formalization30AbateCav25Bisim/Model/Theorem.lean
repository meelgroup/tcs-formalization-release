import Formalization30AbateCav25Bisim.Model.Prelude
import Formalization30AbateCav25Bisim.Model.Program
import Formalization30AbateCav25Bisim.Model.Prior
import Formalization30AbateCav25Bisim.Meta.ModelClosure
import Formalization30AbateCav25Bisim.Analysis.BisimulationOwner
import Formalization30AbateCav25Bisim.Analysis.CTLStarQuotientOwner

/-!
# Theorem: bounded-branching CEGIS synthesis and quotient preservation

This file states the result `batch:quotient` (`batch-root.tex:323-326`,
restating `text/ndbl.tex:209-229` with `text/prelims.tex:331-334`) over the
vocabulary of `Model/Prelude.lean` and the CEGIS program of
`Model/Program.lean`.

The header quantifies over an arbitrary type `S` (no countability assumption),
an arbitrary `LabelledTS S Pi` (with its non-blocking positive branching guard
`hk : Nonempty S -> 0 < k` and total indexed successor maps), an initial
template/sample state `c0` whose template is label-preserving, and a run
`run : CEGISRun` ending in a state `cfin`.  Successful termination is expressed
by `RunEndsUnsat run theta_hat eta_hat`, which carries the exact terminal
verifier UNSAT predicate `VerifierUnsat`; no global `Psi` implication is
assumed separately.

The two headline claims are stated as separate part theorems, and the capstone
assembles them for the same successful run:

* `formalization30abatecav25bisim_bisimulation`: the final classifier's kernel
  is a label-preserving stutter-insensitive bisimulation;
* `formalization30abatecav25bisim_ctlstar`: the quotient extracted from the
  same final classifier preserves every CTL*-without-next state formula at the
  initial region.

Proof obligations intentionally remain open here (`sorry`); their proofs live
in `Analysis/` and include the local `Psi`-to-stutter-bisimulation argument,
exactness of quotient extraction, quotient non-blockingness and
CTL*-without-next preservation.
-/

set_option autoImplicit false

namespace Formalization30AbateCav25Bisim

/-- The first headline claim: a successful CEGIS run returns a label-preserving
stutter-insensitive bisimulation induced by the final classifier kernel. -/
theorem formalization30abatecav25bisim_bisimulation
    (hprior : Prior)
    {S Pi : Type} (M : LabelledTS S Pi)
    (c0 cfin : Program.CEGISState S)
    (hLP0 : TemplateLabelPreserving M.obs c0.template)
    (run : Program.CEGISRun M.sigma M.obs c0 cfin)
    (theta_hat : cfin.template.Theta)
    (eta_hat : cfin.template.C -> cfin.template.H)
    (hrun : Program.RunEndsUnsat run theta_hat eta_hat) :
    StutterInsensitiveBisimulation (Trans M.sigma) M.obs
      (Kernel (cfin.template.f theta_hat)) := by
    exact Formalization30AbateCav25Bisim.Analysis.bisimulationOwner hprior (S := S) (Pi := Pi) M c0 cfin hLP0 run theta_hat eta_hat hrun

/-- The second headline claim: the finite quotient extracted from the same
final classifier preserves every CTL*-without-next state formula at the
initial region. -/
theorem formalization30abatecav25bisim_ctlstar
    (hprior : Prior)
    {S Pi : Type} (M : LabelledTS S Pi)
    (c0 cfin : Program.CEGISState S)
    (hLP0 : TemplateLabelPreserving M.obs c0.template)
    (run : Program.CEGISRun M.sigma M.obs c0 cfin)
    (theta_hat : cfin.template.Theta)
    (eta_hat : cfin.template.C -> cfin.template.H)
    (hrun : Program.RunEndsUnsat run theta_hat eta_hat) :
    QuotientPreservesCTLStar M.sigma M.I M.obs
      (cfin.template.f theta_hat) := by
    exact Formalization30AbateCav25Bisim.Analysis.ctlstarQuotientOwner hprior (S := S) (Pi := Pi) M c0 cfin hLP0 run theta_hat eta_hat hrun

/-- The capstone `batch:quotient`: both conclusions hold for the same
successful terminating run.  It is assembled from the two part theorems. -/
theorem formalization30abatecav25bisim_main
    (hprior : Prior)
    {S Pi : Type} (M : LabelledTS S Pi)
    (c0 cfin : Program.CEGISState S)
    (hLP0 : TemplateLabelPreserving M.obs c0.template)
    (run : Program.CEGISRun M.sigma M.obs c0 cfin)
    (theta_hat : cfin.template.Theta)
    (eta_hat : cfin.template.C -> cfin.template.H)
    (hrun : Program.RunEndsUnsat run theta_hat eta_hat) :
    QuotientTheoremProperty M.sigma M.I M.obs
      (cfin.template.f theta_hat) :=
  ⟨formalization30abatecav25bisim_bisimulation hprior M c0 cfin hLP0 run theta_hat eta_hat hrun,
    formalization30abatecav25bisim_ctlstar hprior M c0 cfin hLP0 run theta_hat eta_hat hrun⟩

end Formalization30AbateCav25Bisim

#modelClosureOfType Formalization30AbateCav25Bisim.formalization30abatecav25bisim_main
#print axioms Formalization30AbateCav25Bisim.formalization30abatecav25bisim_main

#surplusIn Formalization30AbateCav25Bisim.Model from Formalization30AbateCav25Bisim.formalization30abatecav25bisim_main
