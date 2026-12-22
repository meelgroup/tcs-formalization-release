import Formalization44ErgenEsa25Makespa.Model.Prior
import Formalization44ErgenEsa25Makespa.Meta.ModelClosure
import Formalization44ErgenEsa25Makespa.Analysis.Upper

namespace Formalization44ErgenEsa25Makespa

/-- Theorem thm:53ub. A single online policy for all sequences has makespan
at most 5/3 of every feasible offline makespan, hence also of the optimum. -/
theorem formalization44ergenesa25makespa_upper (_hprior : Prior) :
    ∃ f : Policy, ∀ js t, Offline js t → 3 * span (run f js) ≤ 5 * span t := upper

#modelClosureOfType formalization44ergenesa25makespa_upper
#print axioms formalization44ergenesa25makespa_upper
end Formalization44ErgenEsa25Makespa
#surplusIn Formalization44ErgenEsa25Makespa.Model from Formalization44ErgenEsa25Makespa.formalization44ergenesa25makespa_upper
