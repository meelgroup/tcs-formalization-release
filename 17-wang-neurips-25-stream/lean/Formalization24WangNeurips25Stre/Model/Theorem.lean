import Formalization24WangNeurips25Stre.Meta.ModelClosure
import Formalization24WangNeurips25Stre.Model.Prior
import Formalization24WangNeurips25Stre.Model.Run
import Formalization24WangNeurips25Stre.Analysis.Response
import Formalization24WangNeurips25Stre.Analysis.Scaling

/-!
# The first visit in STORM++

The fourth clause of the conjunction at neurips_2025.tex 587–592
charges all printed scans. Its failure suffices to refute that conjunction.
The other three clauses are retained as propositions. The separate
scaling calculation in Analysis/Scaling concerns the proposed ceilings.
-/

set_option autoImplicit false

namespace Formalization24WangNeurips25Stre

open Formalization24WangNeurips25Stre.Model
open Formalization24WangNeurips25Stre.Model.Operations

/-- The literal paper-stated per-visit response bound `O(U)` under the
all-scans response convention.  This is preserved as the paper's claim; its
refutation is the separate theorem below. -/
def formalization24wangneurips25stre_response : Prop := PaperResponseBound

/-- Refutation of the literal paper-stated response bound `O(U)` under the
all-scans convention: at `δ = 1`, `k = 1`, a single visit with estimate `U`
already incurs `Θ(U²)` inner/outer scan operations, exceeding any `C·U`. -/
theorem formalization24wangneurips25stre_response_refuted (hprior : Prior) :
    ¬ PaperResponseBound :=
  WangCheck.noPaperResponseBound

/-! ## Capstone -/

/-- The deterministic STORM++ guarantee profile: competitive coverage,
explicit full-domain peak storage, explicit full-domain total operations
including initialization, and the literal paper-stated per-visit response
claim. -/
def formalization24wangneurips25stre_main : Prop :=
    (∀ {Topic : Type} [Fintype Topic] {N : ℕ}
      (stream : Fin N → StreamEntry Topic) (U k δ : ℕ),
      (∀ i : Fin N, 0 ≤ (stream i).probability ∧
        (stream i).probability ≤ 1) →
      visitCount stream ≤ U → 1 ≤ k → 1 ≤ δ →
      competitiveInequality stream k δ (returnedUnion stream U k δ) ∧
      stormppPeakSlots stream U k δ ≤ spaceBound U k δ ∧
      stormppTotalOps stream U k δ ≤ totalOpsBound N k U δ) ∧
    PaperResponseBound

/-- The fourth conjunct fails independently of the first three. -/
theorem formalization24wangneurips25stre_main_refuted :
    ¬ formalization24wangneurips25stre_main :=
  fun h => WangCheck.noPaperResponseBound h.2

end Formalization24WangNeurips25Stre

#modelClosureOfType Formalization24WangNeurips25Stre.formalization24wangneurips25stre_main_refuted
#print axioms Formalization24WangNeurips25Stre.formalization24wangneurips25stre_main_refuted

#modelClosureOfType Formalization24WangNeurips25Stre.formalization24wangneurips25stre_response_refuted
