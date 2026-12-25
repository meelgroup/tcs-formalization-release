import Formalization13ReinstadtlerEsa25.Model.Program
import Formalization13ReinstadtlerEsa25.Meta.ModelClosure

/-!
# Run: execution semantics of SwapSet

SwapSet (Algorithm `alg:simple:stackless`, target.tex:467-494) is deterministic.
Given the stream `σ`, the weights `w`, the parameter `α` and the inner-loop
enumeration, its run is the single value
`Program.swapSet enum α w σ`. It draws no random bits.

The only nondeterminism in the paper is the arrival order ("for `e ∈ E` in
arbitrary order", target.tex:476; adversarial order, target.tex:186-187) and the
unspecified order of the inner loops. Neither is sampled. The theorem quantifies
universally over the arrival order `σ`, and it fixes the inner enumeration as
`Finset.toList` (see `Model/Program.lean`).

So this file defines no probability law. There is no PMF, no tape and no failure
event. Defining a point-mass law would add vocabulary that no claim reads: both
headline claims are pathwise and stated directly about `Program.swapSet`.
-/

#modelClosure Formalization13ReinstadtlerEsa25.Program.swapSet
