import Formalization60HalldorssonEsa25D.Model.Program
import Formalization60HalldorssonEsa25D.Interface.Pseudocode
import Formalization60HalldorssonEsa25D.Interface.Encoding
import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Prelude
import Formalization60HalldorssonEsa25D.Model.Operations
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The program and the model are the same algorithm

`Formalization60HalldorssonEsa25D.Model.Program` is what the paper's claims are about: a charged
computation whose state is sealed and whose cost is an operator applied to it.
`Formalization60HalldorssonEsa25D.Interface.Pseudocode` is the same algorithm as mathematics for the
answer/output object the correctness theorem measures. Time and space stay over
`Formalization60HalldorssonEsa25D.Model.Program`; this file is only the transport for correctness.

It is a ladder. Each theorem below is proved from the ones above it, and
`run_cover_eq_pseudocode_output` is the top: it is the one lemma the analysis rewrites
through, and the only one anything outside this file should need.

Every rung was `sorry` until it was climbed; all five are proved below.
INTERNAL: this module is formalization bookkeeping — object equivalence between the
program and the pseudocode transcript, not a paper claim.
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D

/-- The model's initial state and the pseudocode's `init` are the same radius-0 ball `(p₁,0,p₁)`, with empty ghost set, itself as last ball, and singleton history.

INTERNAL: definitional equality of the two initial states. -/
theorem initialState_eq_pseudocode_init {E : Type*} (p1 : E) : Model.initialState p1 = Interface.Pseudocode.init p1 := by
  rfl

/-- At the program's classical `Dispatch`, one program update and one pseudocode step make the same four-line branch: line 1 identity, otherwise MEB on the pre-update coreset, line 3 non-strict thinning, line 4 coreset, and the same ghost/history update.

INTERNAL: the two one-step bodies are definitionally equal. -/
theorem processOne_eq_pseudocode_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (meb : Model.MEB E) (ε : ℝ) (p1 : E) (s : Model.State E) (p : E) : Program.processOne meb ε (Interface.classicalDispatch (E := E) ε) p1 s p = Interface.Pseudocode.step meb ε p1 s p := by
  rfl

/-- The two folds over the remaining stream are definitionally equal because each step and the initial states agree.

INTERNAL: fold-level object equivalence. -/
theorem foldl_eq_pseudocode_foldl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (meb : Model.MEB E) (ε : ℝ) (p1 : E) (rest : List E) : rest.foldl (Program.processOne meb ε (Interface.classicalDispatch (E := E) ε) p1) (Model.initialState p1) = rest.foldl (Interface.Pseudocode.step meb ε p1) (Interface.Pseudocode.init p1) := by
  rfl

/-- Unfolding both runs on a nonempty stream reduces them to the two folds compared above; the program's default `Dispatch` is the classical one.

INTERNAL: run-level object equivalence. -/
theorem run_eq_pseudocode_run {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (meb : Model.MEB E) (ε : ℝ) (l : List E) (hl : l ≠ []) : Program.run meb ε l hl = Interface.Pseudocode.run meb ε l hl := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons p1 rest => rfl

/-- The answer object observed by `th:main`, the program's final cover, is exactly the pseudocode's `output`, obtained by projecting the state equality of the previous rung.

INTERNAL: projects the `.cover` field of `run_eq_pseudocode_run`; it is the bridge the
downstream analysis rewrites through, not itself a paper claim. -/
theorem run_cover_eq_pseudocode_output {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (meb : Model.MEB E) (ε : ℝ) (l : List E) (hl : l ≠ []) : (Program.run meb ε l hl).cover = Interface.Pseudocode.output meb ε l hl := by
  rw [run_eq_pseudocode_run meb ε l hl]
  rfl

end Formalization60HalldorssonEsa25D

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed `run_cover_eq_pseudocode_output` and all four supporting rungs; each is a `rfl`/`cases` definitional identity, no new lemmas
-/

