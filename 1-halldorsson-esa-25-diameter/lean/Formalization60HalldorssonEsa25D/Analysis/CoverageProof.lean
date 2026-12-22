import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Program
import Formalization60HalldorssonEsa25D.Meta.ModelClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalization60HalldorssonEsa25D.Interface.Encoding
import Formalization60HalldorssonEsa25D.Interface.Pseudocode
import Formalization60HalldorssonEsa25D.Interface.ProgramModel

/-!
# Analysis/CoverageProof — the coverage half of `th:main`

This file proves the second claim of the paper's main theorem
(`th:main`, arxiv.tex:253-258): after every processed prefix, every stream point
lies in the `(1+ε)`-expansion of some ball of the current cover.

The proof follows the paper's proof at arxiv.tex:258.  The construction already
places every point in the expansion of a created ball at the moment it is
processed.  When that ball is later deleted, the deletion radius bound
(`ε² r / 80`, line 3 at arxiv.tex:159) together with the fact that every ball of
the cover contains `p₁` shows that the deleted ball's expansion is contained in
the expansion of the newly created ball (`lm:small`, arxiv.tex:241-249).  Thus
each processed point remains covered by the current surviving cover.

The induction keeps the extra invariant that `p₁` lies in every ball of the
current cover.  This is what lets `expand_subset_of_deleted` place a deleted
ball around `p₁`; coverage alone does not provide it.

The newly created ball is obtained from the oracle on the pre-update coreset and
contains both `p₁` and `p`, so `MEB.contains` supplies the two membership facts
the geometric step needs.  `MEB.halfspace` (the oracle's `lm:halfspace` clause)
is *not* used by the coverage argument; it belongs to `lm:expon`.

No resource currency is introduced here: this file only proves a `Prop` about
`State.cover`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Formalization60HalldorssonEsa25D.Analysis

open Formalization60HalldorssonEsa25D
open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Program
open Formalization60HalldorssonEsa25D.Interface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a ball `Bdel` that contains `p₁` is deleted when a ball `Bnew` of radius
`R` is created (so `Bdel.radius ≤ ε² R / 80`), and `Bnew` also contains `p₁`,
then the `(1+ε)`-expansion of `Bdel` is contained in the `(1+ε)`-expansion of
`Bnew`.

This is the triangle-inequality core of `lm:small` (arxiv.tex:241-249): a point
`x` of `(1+ε)Bdel` satisfies
`dist x Bnew.center ≤ (1+ε)·Bdel.radius + Bdel.radius + Bnew.radius`, and the
deletion bound upgrades the middle two terms to `Bnew.radius·ε`, giving
`dist x Bnew.center ≤ (1+ε)·Bnew.radius`.  Only the closed expansion and the
`p₁`-membership of the two balls are used, not the oracle's half-space clause.

PAPER: arxiv.tex:241-249 — this is the triangle-inequality core of `lm:small`.
TEXLINE: arxiv.tex:245-248 -/
theorem expand_subset_of_deleted {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {Bdel Bnew : Ball E}
    (hdel : p1 ∈ Bdel.carrier) (hnew : p1 ∈ Bnew.carrier)
    (hrad : Bdel.radius ≤ ε ^ 2 * Bnew.radius / 80) :
    (Bdel.expand ε).carrier ⊆ (Bnew.expand ε).carrier := by
  intro x hx
  simp only [ball_mem_carrier, ball_expand_center, ball_expand_radius] at hdel hnew hx ⊢
  have hR : 0 ≤ Bnew.radius := le_trans dist_nonneg hnew
  have htri : dist x Bnew.center ≤
      dist x Bdel.center + dist Bdel.center p1 + dist p1 Bnew.center := by
    nlinarith [dist_triangle x Bdel.center Bnew.center,
      dist_triangle Bdel.center p1 Bnew.center]
  have hconst : (2 + ε) * ε ^ 2 / 80 ≤ ε := by nlinarith [hε0, hε1, sq_nonneg ε]
  have hρR : (2 + ε) * Bdel.radius ≤ ε * Bnew.radius := by
    calc (2 + ε) * Bdel.radius ≤ (2 + ε) * (ε ^ 2 * Bnew.radius / 80) := by
          gcongr
      _ = ((2 + ε) * ε ^ 2 / 80) * Bnew.radius := by ring
      _ ≤ ε * Bnew.radius := mul_le_mul_of_nonneg_right hconst hR
  have hsum : (1 + ε) * Bdel.radius + Bdel.radius + Bnew.radius ≤
      (1 + ε) * Bnew.radius := by nlinarith
  nlinarith [htri, hx, hdel, hnew, hsum, dist_comm Bdel.center p1]

/-- Base case of the coverage induction: the initial cover `{(p₁,0,p₁)}` covers
the singleton prefix `[p₁]` and every ball in it contains `p₁`.

INTERNAL: invented as the base case of the coverage fold; the paper fixes the
initialization but does not state this invariant.
TEXLINE: arxiv.tex:136-138 -/
theorem initial_invariant (ε : ℝ) (p1 : E) :
    Coverage ε [p1] (initialState p1).cover ∧
      ∀ B ∈ (initialState p1).cover, p1 ∈ B.carrier := by
  constructor
  · intro q hq
    rw [List.mem_singleton] at hq
    rw [hq]
    refine ⟨⟨p1, 0, p1⟩, ?_, ?_⟩
    · simp
    · rw [ball_mem_expand_carrier]
      simp
  · intro B hB
    rw [initialState_cover] at hB
    rw [Finset.mem_singleton] at hB
    rw [hB]
    rw [ball_mem_carrier]
    simp

/-- One step of the coverage induction.  Processing a point `p` against a state
whose cover covers the prefix `pre` and contains `p₁` in every ball yields a
state whose cover covers `pre ++ [p]` and still contains `p₁` in every ball.

The two branches are the paper's lines 1 and 2-4 (arxiv.tex:155-159).  In the
discard branch the state is unchanged and `p` itself is covered by the line-1
test.  In the creation branch the new ball contains `p` (so `p` is covered) and
every pre-existing ball either survives into the new cover or is deleted, in
which case `expand_subset_of_deleted` transfers its expansion to the new ball.

INTERNAL: the one-step invariant of the coverage induction; the paper does not
state it separately.
TEXLINE: arxiv.tex:152-169, arxiv.tex:253-258 -/
theorem processOne_invariant (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (disp : Dispatch ε E) (p1 : E) (s : State E) (p : E) (pre : List E)
    (hpre : Coverage ε pre s.cover) (hp1 : ∀ B ∈ s.cover, p1 ∈ B.carrier) :
    Coverage ε (pre ++ [p]) (processOne meb ε disp p1 s p).cover ∧
      ∀ B ∈ (processOne meb ε disp p1 s p).cover, p1 ∈ B.carrier := by
  letI : DecidableEq E := disp.eqE
  letI : DecidableEq (Ball E) := disp.eqBall
  by_cases hcov : ∃ B ∈ s.cover, dist p B.center ≤ (1 + ε) * B.radius
  · -- Line 1: the arriving point is already covered; the state is unchanged.
    have hstep : processOne meb ε disp p1 s p = s := by
      simp only [processOne]
      rw [dite_eq_left hcov]
    rw [hstep]
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hpre q hq
      · rw [List.mem_singleton] at hq
        rw [hq]
        rcases hcov with ⟨B, hB, hd⟩
        exact ⟨B, hB, by rwa [ball_mem_expand_carrier]⟩
    · exact hp1
  · -- Lines 2-4: a new ball is created and the cover is thinned.
    simp only [processOne]
    rw [dite_eq_right hcov]
    dsimp only
    set Q : Finset E := coresetOf p1 s.cover ∪ {p} with hQ
    set cr : E × ℝ := meb.ball Q with hcr
    set newBall : Ball E := ⟨cr.1, cr.2, p⟩ with hnewBall
    letI : DecidablePred (fun B : Ball E => deletionThreshold ε cr.2 ≤ B.radius) :=
      fun B => disp.thin cr.2 B
    set kept : Finset (Ball E) :=
      s.cover.filter (fun B => deletionThreshold ε cr.2 ≤ B.radius) with hkept
    have hnon : Q.Nonempty := ⟨p1, by rw [hQ]; simp [Program.coresetOf]⟩
    have hmem1 : p1 ∈ Q := by rw [hQ]; simp [Program.coresetOf]
    have hmemP : p ∈ Q := by rw [hQ]; simp [Program.coresetOf]
    have hcont1 := meb.contains Q hnon (x := p1) hmem1
    have hcontP := meb.contains Q hnon (x := p) hmemP
    -- The new ball contains its own guard `p₁`.
    have hnewmem : p1 ∈ newBall.carrier := by
      rw [ball_mem_carrier, hnewBall]
      simpa using hcont1
    -- The new ball contains the arriving point `p`, hence covers it.
    have hpmem : p ∈ (newBall.expand ε).carrier := by
      rw [ball_mem_expand_carrier, hnewBall]
      simp only
      have hR : 0 ≤ cr.2 := le_trans dist_nonneg hcontP
      nlinarith [hε0.le]
    have hself : newBall ∈ insert newBall kept := by
      rw [Finset.mem_insert]
      exact Or.inl rfl
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rcases hpre q hq with ⟨B, hB, hx⟩
        by_cases hBnew : B ∈ insert newBall kept
        · -- The old ball survives, so its expansion is still present.
          exact ⟨B, hBnew, hx⟩
        · -- The old ball is deleted: its expansion moves to the new ball.
          have hBcov : B ∈ s.cover := hB
          have hnotP : ¬ deletionThreshold ε cr.2 ≤ B.radius := by
            intro hP
            apply hBnew
            rw [Finset.mem_insert]
            exact Or.inr (by rw [hkept]; exact Finset.mem_filter.mpr ⟨hBcov, hP⟩)
          have hlt : B.radius < deletionThreshold ε cr.2 := not_le.mp hnotP
          have hrad : B.radius ≤ ε ^ 2 * newBall.radius / 80 := by
            rw [hnewBall]
            rw [deletionThreshold_eq] at hlt
            simp only
            linarith
          exact ⟨newBall, hself,
            expand_subset_of_deleted hε0 hε1 (hp1 B hBcov) hnewmem hrad hx⟩
      · -- The arriving point `p` is covered by the new ball itself.
        rw [List.mem_singleton] at hq
        rw [hq]
        exact ⟨newBall, hself, hpmem⟩
    · intro B hB
      rw [Finset.mem_insert] at hB
      rcases hB with rfl | hBkept
      · exact hnewmem
      · exact hp1 B (by rw [hkept] at hBkept; exact (Finset.mem_filter.mp hBkept).1)

/-- The fold invariant: if `pre` is covered by `s.cover` and every ball of
`s.cover` contains `p₁`, then folding `processOne` over `rest` produces a cover
that covers `pre ++ rest` and still contains `p₁` in every ball.

INTERNAL: the induction over the remaining stream for the coverage proof.
TEXLINE: arxiv.tex:253-258 -/
theorem fold_invariant (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (disp : Dispatch ε E) (p1 : E) (pre : List E) (s : State E) (rest : List E)
    (hpre : Coverage ε pre s.cover) (hp1 : ∀ B ∈ s.cover, p1 ∈ B.carrier) :
    Coverage ε (pre ++ rest) (rest.foldl (processOne meb ε disp p1) s).cover ∧
      ∀ B ∈ (rest.foldl (processOne meb ε disp p1) s).cover, p1 ∈ B.carrier := by
  induction rest generalizing pre s with
  | nil =>
      simpa using (⟨hpre, hp1⟩ : Coverage ε pre s.cover ∧
        ∀ B ∈ s.cover, p1 ∈ B.carrier)
  | cons q qs ih =>
      rw [List.foldl_cons]
      have hstep := processOne_invariant meb hε0 hε1 disp p1 s q pre hpre hp1
      have hrec := ih (pre ++ [q]) (processOne meb ε disp p1 s q) hstep.1 hstep.2
      simpa [List.append_assoc] using hrec

/-- Coverage of the whole run: every point of a nonempty stream lies in the
`(1+ε)`-expansion of a ball of the final cover.  This is the second claim of
`th:main` (arxiv.tex:254, proof at 258).

PAPER: arxiv.tex:253-258 — the coverage conclusion `S ⊂ (1+ε)𝓑` of `th:main`. -/
theorem coverage_run (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    Coverage ε l (Program.run meb ε l hl).cover := by
  match l with
  | [] => exact absurd rfl hl
  | p1 :: rest =>
      rw [Interface.run_eq_run_classical]
      rw [Interface.run_cons]
      have hbase := initial_invariant (E := E) ε p1
      have hfold := fold_invariant (E := E) meb hε0 hε1
        (Interface.classicalDispatch (E := E) ε) p1 [p1] (initialState p1) rest
        hbase.1 hbase.2
      simpa using hfold.1

end Formalization60HalldorssonEsa25D.Analysis

/-- Proof-side owner for `Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_correct`; its statement is fixed by the proof charter.

This is the coverage half of `th:main` (arxiv.tex:253-258): after the run over
the nonempty stream, the current surviving cover `(1+ε)`-covers the whole
stream.  The proof is `Analysis.coverage_run`, which folds the one-step
invariant over the stream. -/
theorem Formalization60HalldorssonEsa25D.Analysis.coverageProof.{u_1} : ∀ (_hprior : Formalization60HalldorssonEsa25D.Prior) {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 :
    @InnerProductSpace.{0, u_1} Real E Real.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
        (@InnerProductSpace.toNormedSpace.{0, u_1} Real E Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))]
  (meb : @Formalization60HalldorssonEsa25D.Model.MEB.{u_1} E inst inst_1) (ε : Real)
  (hε0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε)
  (hε1 : @LE.le.{0} Real Real.instLE ε (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (l : List.{u_1} E) (hl : @Ne.{u_1 + 1} (List.{u_1} E) l (@List.nil.{u_1} E)),
  @Formalization60HalldorssonEsa25D.Model.Coverage.{u_1} E
    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)) ε
    l
    (@Formalization60HalldorssonEsa25D.Model.State.cover.{u_1} E
      (@Formalization60HalldorssonEsa25D.Program.run.{u_1} E inst inst_1 meb ε l hl
        (@Formalization60HalldorssonEsa25D.Program.Dispatch.mk.{u_1} ε E inst inst_1 (Classical.decEq.{u_1 + 1} E)
          (Classical.decEq.{u_1 + 1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E))
          (fun (x : Real) (x_1 : Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E) =>
            Classical.propDecidable
              (@LE.le.{0} Real Real.instLE (Formalization60HalldorssonEsa25D.Model.deletionThreshold ε x)
                (@Formalization60HalldorssonEsa25D.Model.Ball.radius.{u_1} E x_1)))
          fun (x : Finset.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)) (x_1 : E) =>
          Classical.propDecidable
            (@Exists.{u_1 + 1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)
              fun (B : Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E) =>
              And
                (@Membership.mem.{u_1, u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)
                  (Finset.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E))
                  (@SetLike.instMembership.{u_1, u_1}
                    (Finset.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E))
                    (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)
                    (@Finset.instSetLike.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)))
                  x B)
                (@LE.le.{0} Real Real.instLE
                  (@Dist.dist.{u_1} E
                    (@PseudoMetricSpace.toDist.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))
                    x_1 (@Formalization60HalldorssonEsa25D.Model.Ball.center.{u_1} E B))
                  (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) ε)
                    (@Formalization60HalldorssonEsa25D.Model.Ball.radius.{u_1} E B))))))) := by
  intro _hprior E inst inst1 inst2 meb ε hε0 hε1 l hl
  exact Formalization60HalldorssonEsa25D.Analysis.coverage_run meb hε0 hε1 l hl

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed `coverageProof` via the fold invariant
  (`expand_subset_of_deleted`, `initial_invariant`, `processOne_invariant`,
  `fold_invariant`, `coverage_run`); no new assumptions, no use of
  `MEB.halfspace`.
-/
