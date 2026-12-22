import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Program
import Formalization60HalldorssonEsa25D.Meta.ModelClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalization60HalldorssonEsa25D.Analysis.CoverageProof
import Formalization60HalldorssonEsa25D.Analysis.SpaceProof

/-!
# Analysis/Cornew4Radius — the radius half of `cor:new4`

This file proves the second part of `cor:new4` (arxiv.tex:392): for a nonempty
stream, the radius `r_m` of the last created ball `B = (c, r_m)` is at most the
radius `r'` of any closed ball that contains the whole stream.

The paper justifies this by the minimality of the exact MEB ("The MEB(S) has
radius at least `r_m`", arxiv.tex:355).  `Model.MEB` deliberately does **not**
carry a minimality field: it has only containment (`MEB.contains`) and the
`lm:halfspace` clause (`MEB.halfspace`, arxiv.tex:174–176).  We therefore prove
radius optimality from `lm:halfspace` in a nontrivial ambient space: if a ball
`(c', r')` contains a nonempty input set `Q`, then the oracle radius on `Q` is
at most `r'`.  In the zero space the `halfspace` clause is vacuous and this is
false, which is why the theorem carries `[Nontrivial E]`.

The last ball of the run is either the initial radius-0 ball or the oracle ball
on `Q_pre ∪ {p}`, where `Q_pre = {p₁} ∪ guards` and `p` is the arriving stream
point.  Every element of that input is a point of the processed stream, so it
lies in `(c', r')`; the minimality lemma then bounds the new radius.  Keeping
also the invariant that every guard of the current cover lies in `(c', r')`
makes the argument a one-line fold induction.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| `r_m ≤ r'` for any ball containing `S` (355, 392) | `cornew4_radius_proof` |
| exact-MEB minimality used by the paper (355) | `cornew4_meb_radius_min` (from `MEB.halfspace`) |
| line-2 oracle input `Q_pre ∪ {p}` (156) | `cornew4_processOne_radius` |
| one-pass fold (152–169) | `cornew4_fold_radius`, `Program.run` |

No resource currency is introduced: this is a pure geometric correctness bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Formalization60HalldorssonEsa25D.Analysis

open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Program
open Formalization60HalldorssonEsa25D.Interface

attribute [local instance] Classical.decEq Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radius optimality of the exact-MEB oracle, proved from `MEB.halfspace`.

If every point of a nonempty finite set `Q` lies in the closed ball `(c', r')`,
then the oracle's radius on `Q` is at most `r'`.

When `c' = center` the half-space normal vanishes; `[Nontrivial E]` supplies a
nonzero vector, the boundary witness lies on the sphere, and containment in
`(c', r')` gives the bound.  When `c' ≠ center`, the half-space witness `x` on
the sphere with `⟪c' - center, x - center⟫ ≤ 0` makes `center` at least as far
from `x` as `c'` is, and the squared-distance comparison finishes.

INTERNAL: the paper justifies part 2 by exact-MEB minimality, which `Model.MEB`
does not assume; this is the replacement proved from `lm:halfspace`.
TEXLINE: arxiv.tex:355, arxiv.tex:174-176 -/
theorem cornew4_meb_radius_min [Nontrivial E]
    (meb : MEB E) {Q : Finset E} (hQ : Q.Nonempty)
    {c' : E} {r' : ℝ} (h : ∀ x ∈ Q, dist x c' ≤ r') :
    (meb.ball Q).2 ≤ r' := by
  have hRnn : 0 ≤ (meb.ball Q).2 := by
    obtain ⟨x0, hx0⟩ := hQ
    exact le_trans dist_nonneg (meb.contains Q ⟨x0, hx0⟩ hx0)
  by_cases hc' : c' = (meb.ball Q).1
  · -- Degenerate case: the half-space normal vanishes, pick any `v ≠ 0`.
    subst hc'
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨x, hxQ, hxbd, _⟩ := meb.halfspace Q hQ (v := v) hv
    have hxle : dist x (meb.ball Q).1 ≤ r' := h x hxQ
    rw [hxbd] at hxle
    exact hxle
  · -- Nondegenerate case: use `c' - center` as the half-space normal.
    have hv : c' - (meb.ball Q).1 ≠ 0 := by
      intro hzero
      exact hc' (sub_eq_zero.mp hzero)
    obtain ⟨x, hxQ, hxbd, hin⟩ :=
      meb.halfspace Q hQ (v := c' - (meb.ball Q).1) hv
    have hxle : dist x c' ≤ r' := h x hxQ
    -- Squared cosine law: `r ^ 2 ≤ dist x c' ^ 2`.
    have hsq : (meb.ball Q).2 ^ 2 ≤ (dist x c') ^ 2 := by
      have e := norm_sub_sq_real (x - (meb.ball Q).1) (c' - (meb.ball Q).1)
      have hid : (x - (meb.ball Q).1) - (c' - (meb.ball Q).1) = x - c' := by abel
      rw [hid] at e
      have e2 : inner ℝ (x - (meb.ball Q).1) (c' - (meb.ball Q).1) =
          inner ℝ (c' - (meb.ball Q).1) (x - (meb.ball Q).1) :=
        real_inner_comm _ _
      have ha : ‖x - (meb.ball Q).1‖ ^ 2 = (meb.ball Q).2 ^ 2 := by
        rw [← dist_eq_norm, hxbd]
      have hb : ‖c' - (meb.ball Q).1‖ ^ 2 = (dist (meb.ball Q).1 c') ^ 2 := by
        rw [dist_eq_norm, norm_sub_rev]
      have hd : ‖x - c'‖ ^ 2 = (dist x c') ^ 2 := by rw [dist_eq_norm]
      nlinarith [e, e2, ha, hb, hd, hin]
    have hr'nn : 0 ≤ r' := le_trans dist_nonneg hxle
    have hsqr : (meb.ball Q).2 ^ 2 ≤ r' ^ 2 := by
      have hdnn : 0 ≤ dist x c' := dist_nonneg
      nlinarith [hsq, hxle, hr'nn, hdnn, sq_nonneg (r' - dist x c'),
        sq_nonneg (r' + dist x c')]
    nlinarith [hRnn, hr'nn, hsqr]

/-- One update preserves the pair of radius bounds along the argument.

If `p₁` and the arriving point `p` lie in `(c', r')`, every guard of the current
cover lies in `(c', r')`, and the current last ball's radius is at most `r'`,
then after `processOne` the new last ball's radius is at most `r'` and every
guard of the new cover lies in `(c', r')`.

In the discard branch the state is unchanged.  In the creation branch the new
last ball is the oracle ball on `Q_pre ∪ {p}`; its whole input is `{p₁} ∪
guards ∪ {p}`, hence inside `(c', r')`, and `cornew4_meb_radius_min` bounds its
radius.  The new cover is the new ball (guarded by `p`) together with the
retained old balls, so the guard bound is inherited.

INTERNAL: the one-step invariant of the fold induction for the radius half.
TEXLINE: arxiv.tex:152-169, arxiv.tex:355-376 -/
theorem cornew4_processOne_radius [Nontrivial E]
    (meb : MEB E) (ε : ℝ) (p1 p : E) (s : State E)
    {c' : E} {r' : ℝ}
    (hp1 : dist p1 c' ≤ r') (hp : dist p c' ≤ r')
    (hguard : ∀ B ∈ s.cover, dist B.guard c' ≤ r')
    (hlast : s.lastBall.radius ≤ r') :
    (processOne meb ε (classicalDispatch (E := E) ε) p1 s p).lastBall.radius ≤ r' ∧
      ∀ B ∈ (processOne meb ε (classicalDispatch (E := E) ε) p1 s p).cover,
        dist B.guard c' ≤ r' := by
  rw [processOne_eq_pseudocode_step]
  by_cases hcov : Pseudocode.covered ε s.cover p
  · -- Line 1: the arriving point is covered, the state is unchanged.
    have hstep : Pseudocode.step meb ε p1 s p = s := by
      simp only [Pseudocode.step, Pseudocode.discard]
      rw [if_pos hcov]
    rw [hstep]
    exact ⟨hlast, hguard⟩
  · -- Lines 2–4: a new ball is created and the cover is thinned.
    set B : Ball E := Pseudocode.newBall meb p1 s.cover p with hBdef
    set NC : Finset (Ball E) := Pseudocode.nextCover ε B s.cover with hNCdef
    have hstep : Pseudocode.step meb ε p1 s p =
        { cover := NC
          ghost := Pseudocode.nextGhost p1 s.cover NC
          lastBall := B
          history := s.history ++ [B] } := by
      simp only [Pseudocode.step, Pseudocode.discard, Pseudocode.nextHistory]
      rw [if_neg hcov]
    rw [hstep]
    have hQne : (Model.coreset p1 s.cover ∪ {p}).Nonempty :=
      ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self p)⟩
    constructor
    · -- The new radius is the oracle radius on `Q_pre ∪ {p}`.
      rw [hBdef, sc_newBall_radius]
      exact cornew4_meb_radius_min (E := E) meb hQne (c' := c') (r' := r') (by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hx | hx
        · rw [sc_coreset_eq, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hp1
          · rw [Finset.mem_image] at hx
            obtain ⟨C, hC, rfl⟩ := hx
            exact hguard C hC
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hp)
    · -- The new cover is the new ball plus the retained old balls.
      intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · rw [hBdef, sc_newBall_guard]
        exact hp
      · exact hguard C (Finset.mem_filter.mp hC).1

/-- Fold induction for the radius half: processing any list `pre` preserves the
last-ball radius bound and the guard bound, provided every point of `pre` lies
in `(c', r')` and the starting state satisfies both bounds.

INTERNAL: the induction over the remaining stream for the radius half.
TEXLINE: arxiv.tex:152-169, arxiv.tex:355-376 -/
theorem cornew4_fold_radius [Nontrivial E]
    (meb : MEB E) (ε : ℝ) (p1 : E) {c' : E} {r' : ℝ}
    (hp1 : dist p1 c' ≤ r') :
    ∀ (pre : List E) (s : State E),
      (∀ q ∈ pre, dist q c' ≤ r') →
      (∀ B ∈ s.cover, dist B.guard c' ≤ r') →
      s.lastBall.radius ≤ r' →
      (pre.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) s).lastBall.radius ≤ r' ∧
      ∀ B ∈ (pre.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) s).cover,
        dist B.guard c' ≤ r' := by
  intro pre
  induction pre with
  | nil =>
      intro s hpre hguard hlast
      exact ⟨hlast, hguard⟩
  | cons q qs ih =>
      intro s hpre hguard hlast
      rw [List.foldl_cons]
      have hq : dist q c' ≤ r' := hpre q (by simp)
      have hqs : ∀ x ∈ qs, dist x c' ≤ r' := fun x hx => hpre x (by simp [hx])
      have hstep := cornew4_processOne_radius meb ε p1 q s hp1 hq hguard hlast
      exact ih (processOne meb ε (classicalDispatch (E := E) ε) p1 s q)
        hqs hstep.2 hstep.1

end Formalization60HalldorssonEsa25D.Analysis

open Formalization60HalldorssonEsa25D
open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Program
open Formalization60HalldorssonEsa25D.Interface
open Formalization60HalldorssonEsa25D.Analysis

/-- Proof-side owner for `Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_cornew4_radius`; its statement is fixed by the proof charter.

Radius half of `cor:new4` (arxiv.tex:392): the last created ball's radius is at
most the radius of every closed ball containing the whole stream.  The paper
justifies this by exact-MEB minimality (arxiv.tex:355); since `Model.MEB` has no
minimality field, the proof below uses `MEB.halfspace` and requires
`[Nontrivial E]` (in the zero space the half-space clause is vacuous). -/
theorem Formalization60HalldorssonEsa25D.Analysis.cornew4_radius_proof (_hprior : Formalization60HalldorssonEsa25D.Prior) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (meb : Formalization60HalldorssonEsa25D.Model.MEB E) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (l : List E) (hl : l ≠ []) : ∀ (c' : E) (r' : ℝ), (∀ y ∈ l, dist y c' ≤ r') → (Formalization60HalldorssonEsa25D.Program.run meb ε l hl).lastBall.radius ≤ r' := by
  intro c' r' hencl
  match l with
  | [] => exact absurd rfl hl
  | p1 :: rest =>
    have hrun : Program.run meb ε (p1 :: rest) hl =
        rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1)
          (initialState p1) := by
      rw [run_eq_run_classical, run_cons]
    rw [hrun]
    have hp1 : dist p1 c' ≤ r' := hencl p1 (by simp)
    have hpre : ∀ q ∈ rest, dist q c' ≤ r' := fun q hq => hencl q (by simp [hq])
    have hr'nn : 0 ≤ r' := le_trans dist_nonneg hp1
    have hlast0 : (initialState p1).lastBall.radius ≤ r' := by
      rw [initialState_lastBall]
      simpa using hr'nn
    have hguard0 : ∀ B ∈ (initialState p1).cover, dist B.guard c' ≤ r' := by
      intro B hB
      rw [initialState_cover, Finset.mem_singleton] at hB
      rw [hB]
      simpa using hp1
    exact (cornew4_fold_radius (E := E) meb ε p1 (c' := c') (r' := r') hp1
      rest (initialState p1) hpre hguard0 hlast0).1

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed `cornew4_radius_proof` via `cornew4_meb_radius_min`
  (radius optimality from `MEB.halfspace` under `[Nontrivial E]`),
  `cornew4_processOne_radius` and `cornew4_fold_radius`; no new assumptions.
-/
