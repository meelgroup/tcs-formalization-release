import Formalization11PertsevaCav25Smt.Model.Prelude
import Formalization11PertsevaCav25Smt.Model.Prior
import Formalization11PertsevaCav25Smt.Meta.ModelClosure
import Formalization11PertsevaCav25Smt.Analysis.Soundness

/-!
# Soundness of the refutation calculus (`thm:soundness`)

> **Theorem (Soundness).** If `T` is a closed derivation tree with root node `C`,
> then `C` is unsatisfiable in `T_Int`. (correctness.tex:13; proof in
> apendix_material/soundness_and_termination.tex:3-29.)

The statement ranges over every number of variables `k`, every finite tree `T`
whose internal nodes are expanded by the eleven rules of Figure `fig:calculus`
(`DTree.IsDerivation`, built on `Step`), and every closed such tree
(`DTree.IsClosed`): the root node is not satisfiable (`Node.Satisfiable`). When
the root is a configuration `C`, this says no integer assignment satisfies `C`;
when the root is `unsat`, it holds trivially.

Scope, relative to the paper:

* **Configurations, not literal sets.** The root is a configuration. The paper
  also uses `C` for the original literal set (dp.tex:220); the literal-level
  corollary through the `Split` encoding (Figure `fig:split`) is proved for normalized literals
  in Analysis.Split.literal_soundness via forward preservation of solutions.
* **Non-redundancy dropped.** The paper requires each rule application in a
  derivation tree to be non-redundant (dp.tex:343-348). Soundness does not use
  it, so it is omitted; the theorem therefore covers every paper tree and more.
* **No further hypotheses.** Moduli `≥ 2` are part of what a configuration is
  (`Config.mods_ge_two`, dp.tex:214). The soundness of `calcBds` is not assumed:
  `calcBds` is a concrete function and its soundness is proved. The headline includes both
  structural trees and trees for every enclosing interval operator,
  including exact extrema when defined. It applies to derivations constructed
  using that operator, even when their rule premises or children differ
  from those produced by the concrete interval evaluator.
-/

namespace Formalization11PertsevaCav25Smt

/-- **Soundness** (`thm:soundness`). The root of a closed derivation tree of the
refutation calculus is unsatisfiable in `T_Int`. -/
theorem soundness (hprior : Prior) {k : ℕ} (T : DTree k) (hT : T.IsDerivation)
    (hc : T.IsClosed) : ¬ T.root.Satisfiable := by
    exact Formalization11PertsevaCav25Smt.Analysis.soundness_of_closed hprior (k := k) T hT hc

end Formalization11PertsevaCav25Smt

#modelClosureOfType Formalization11PertsevaCav25Smt.soundness
#print axioms Formalization11PertsevaCav25Smt.soundness

#surplusIn Formalization11PertsevaCav25Smt.Model from Formalization11PertsevaCav25Smt.soundness
