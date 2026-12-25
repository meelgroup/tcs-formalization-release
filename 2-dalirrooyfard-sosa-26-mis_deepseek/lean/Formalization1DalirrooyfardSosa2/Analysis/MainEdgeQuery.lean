import Formalization1DalirrooyfardSosa2.Model.Prior
import Formalization1DalirrooyfardSosa2.Model.Run
import Formalization1DalirrooyfardSosa2.Meta.ModelClosure
import Formalization1DalirrooyfardSosa2.Analysis.ExpectationTelescope

/-- Proof-side owner for `Formalization1DalirrooyfardSosa2.formalization1dalirrooyfardsosa2_main`; its statement is fixed by the proof charter. -/
theorem Formalization1DalirrooyfardSosa2.Analysis.MainEdgeQuery.proof (hprior : Formalization1DalirrooyfardSosa2.Prior) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) : Formalization1DalirrooyfardSosa2.expectedDirectCallCount G a b ≤ (1 / 2 : ℝ) := by
  exact Formalization1DalirrooyfardSosa2.Analysis.Greedy.expectedDirectCallCount_le_half G a b hab
