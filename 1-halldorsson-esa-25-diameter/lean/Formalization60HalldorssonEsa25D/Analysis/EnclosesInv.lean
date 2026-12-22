import Formalization60HalldorssonEsa25D.Analysis.CoverageProof
import Formalization60HalldorssonEsa25D.Analysis.SpaceProof

/-!
# Analysis/EnclosesInv — the coreset (enclosure) half of `cor:new4`

This file proves the enclosure claim of the paper's `cor:new4` (arxiv.tex:392,
proof at arxiv.tex:352–375): for a nonempty stream `l` and the last created ball
`B = (c, r_m)` of the run, every stream point `y` satisfies
`dist y c ≤ (√2 + 2ε) · r_m`.

The paper argues this from the `lm:halfspace` property of every live ball.  The
oracle ball of a surviving ball `B_i` is the exact MEB of a set `X_i` of stream
points, so `lm:halfspace` gives a boundary witness `x ∈ X_i`.  The point `x` is
either a current coreset point (hence inside the last ball) or a deleted guard
(hence within `ε² r_m / 40` of `p₁` by `lm:close`).  The cosine law at `x` and
the Cauchy–Schwarz inequality then give `√2 + ε`, and the `lm:close` slack is
absorbed by `ε ≤ 1`, yielding `√2 + 2ε`.

The per-ball input set `X_i` is not part of `State`.  We carry it in the new
state invariant `EnclosesInv`: every live ball comes with a nonempty witness set
that is contained in the ball, satisfies `lm:halfspace`, and whose points are
either current coreset points or within `ε² r_m / 40` of `p₁`.  The invariant
also records that current coreset points lie in the last ball.  Preservation of
`EnclosesInv` is the fold induction `sc_encloses_cons`, and `sc_encloses_run`
assembles the enclosure bound from it and the existing coverage invariant.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| `lm:halfspace` witness for a live ball (365–367) | `EnclosesInv` field, `sc_single_bound` |
| cosine law at the witness (366–367) | `sc_cosine_law` |
| `a + (1+ε)b ≤ (√2+ε)√(a²+b²)` (368–369) | `sc_add_le_sqrt` |
| `lm:close` slack (372–373) | `EnclosesInv` close clause, `hghost` |
| `(√2+ε)(1+ε²/40) ≤ (√2+2ε)` (374) | `sc_final_const` |
| enclosure `√2+2ε` (352–375, 392) | `sc_encloses_run` |

The paper states `√2 + ε` in the corollary and only scales `ε` down by 2 inside
the `\iffalse` block (arxiv.tex:388).  The live argument proves `√2 + 2ε`, which
is the statement formalized here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Formalization60HalldorssonEsa25D.Analysis

open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Program
open Formalization60HalldorssonEsa25D.Interface

attribute [local instance] Classical.decEq Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The invariant -/

/-- The per-live-ball input-set invariant of the enclosure proof.

For every ball `B` of the current cover there is a nonempty finite set `X` of
points with:

* every `x ∈ X` lies in `B` (`dist x B.center ≤ B.radius`);
* `X` satisfies the `lm:halfspace` clause: for every nonzero `v` some boundary
  point of `X` lies in the negative half-space of `v` at `B.center`;
* every `x ∈ X` is either a current coreset point or within
  `ε² · B.radius(last) / 40` of `p₁` (the `lm:close` slack).

The last conjunct says every current coreset point lies in the last ball.

INTERNAL: the per-ball input witnesses are not part of `State`; they are the
state invariant the paper's `lm:halfspace` step needs.  TEXLINE: arxiv.tex:352-375 -/
def EnclosesInv (ε : ℝ) (p1 : E) (s : State E) : Prop :=
  (∀ B ∈ s.cover, ∃ X : Finset E, X.Nonempty ∧
    (∀ x ∈ X, dist x B.center ≤ B.radius) ∧
    (∀ v : E, v ≠ 0 → ∃ x ∈ X, dist x B.center = B.radius ∧
      inner ℝ v (x - B.center) ≤ 0) ∧
    (∀ x ∈ X, x ∈ Model.coreset p1 s.cover ∨
      dist x p1 ≤ ε ^ 2 * s.lastBall.radius / 40)) ∧
  (∀ q ∈ Model.coreset p1 s.cover, dist q s.lastBall.center ≤ s.lastBall.radius)

/-- The initial state satisfies the invariant with the singleton witness `{p₁}`
for the radius-zero ball.

INTERNAL: base case of the enclosure fold.  TEXLINE: arxiv.tex:136-138 -/
theorem sc_encloses_initial (ε : ℝ) (p1 : E) :
    EnclosesInv ε p1 (initialState p1) := by
  constructor
  · intro B hB
    rw [initialState_cover, Finset.mem_singleton] at hB
    rw [hB]
    refine ⟨{p1}, ⟨p1, Finset.mem_singleton_self p1⟩, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      simp
    · intro v hv
      refine ⟨p1, Finset.mem_singleton_self p1, ?_, ?_⟩
      · simp
      · simp
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Or.inl (sc_p1_mem_coreset p1 (initialState p1).cover)
  · intro q hq
    rw [sc_coreset_eq, initialState_cover] at hq
    have hq' : q = p1 := by simpa using hq
    rw [hq', initialState_lastBall]
    simp

/-! ## Elementary geometric and numerical lemmas -/

/-- The cosine law at a boundary witness: if `x` lies on the sphere of `(ci, r)`
and the inner product of `c - ci` with `x - ci` is nonpositive, then `x` is at
squared distance at least `dist c ci ^ 2 + r ^ 2` from `c`.

INTERNAL: elementary form of the paper's cosine-law step.
TEXLINE: arxiv.tex:366-367 -/
theorem sc_cosine_law {x c ci : E} {r : ℝ}
    (hxd : dist x ci = r)
    (hxi : inner ℝ (c - ci) (x - ci) ≤ 0) :
    (dist c ci) ^ 2 + r ^ 2 ≤ (dist x c) ^ 2 := by
  have e := norm_sub_sq_real (x - ci) (c - ci)
  have hid : (x - ci) - (c - ci) = x - c := by abel
  rw [hid] at e
  have e2 : inner ℝ (x - ci) (c - ci) = inner ℝ (c - ci) (x - ci) :=
    real_inner_comm _ _
  have ha : ‖x - ci‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hxd]
  have hb : ‖c - ci‖ ^ 2 = (dist c ci) ^ 2 := by rw [dist_eq_norm]
  have hd : ‖x - c‖ ^ 2 = (dist x c) ^ 2 := by rw [dist_eq_norm]
  nlinarith [e, e2, ha, hb, hd, hxi]

/-- The paper's scalar inequality `a + (1+ε)b ≤ (√2+ε)√(a²+b²)` for `a,b ≥ 0`
and `ε > 0` (arxiv.tex:368–369; the paper writes `√(2(a²+b²))`).

INTERNAL: the scalar inequality of the paper's estimate, proved by Cauchy–Schwarz.
TEXLINE: arxiv.tex:368-369 -/
theorem sc_add_le_sqrt {ε a b : ℝ} (hε0 : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + (1 + ε) * b ≤ (Real.sqrt 2 + ε) * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [hs, hs2]
  have hS : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
  have hlhs : 0 ≤ a + (1 + ε) * b := by positivity
  have key : (a + (1 + ε) * b) ^ 2 ≤ (1 + (1 + ε) ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg ((1 + ε) * a - b)]
  have hsqrt : a + (1 + ε) * b ≤
      Real.sqrt ((1 + (1 + ε) ^ 2) * (a ^ 2 + b ^ 2)) := by
    rw [← Real.sqrt_sq hlhs]
    exact Real.sqrt_le_sqrt key
  have hone : (0 : ℝ) ≤ 1 + (1 + ε) ^ 2 := by positivity
  have hfac : Real.sqrt ((1 + (1 + ε) ^ 2) * (a ^ 2 + b ^ 2)) =
      Real.sqrt (1 + (1 + ε) ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.sqrt_mul hone _
  have hroot : Real.sqrt (1 + (1 + ε) ^ 2) ≤ Real.sqrt 2 + ε := by
    have h2 : 1 + (1 + ε) ^ 2 ≤ (Real.sqrt 2 + ε) ^ 2 := by nlinarith [hs1, hε0]
    calc Real.sqrt (1 + (1 + ε) ^ 2) ≤ Real.sqrt ((Real.sqrt 2 + ε) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = Real.sqrt 2 + ε := Real.sqrt_sq (by nlinarith [hs, hε0])
  calc a + (1 + ε) * b ≤ Real.sqrt ((1 + (1 + ε) ^ 2) * (a ^ 2 + b ^ 2)) := hsqrt
    _ = Real.sqrt (1 + (1 + ε) ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := hfac
    _ ≤ (Real.sqrt 2 + ε) * Real.sqrt (a ^ 2 + b ^ 2) :=
        mul_le_mul_of_nonneg_right hroot hS

/-- The final numerical absorption `(√2+ε)(1+ε²/40) ≤ √2+2ε` for `0 < ε ≤ 1`
(arxiv.tex:374).

INTERNAL: the arithmetic end of the paper's estimate.
TEXLINE: arxiv.tex:374 -/
theorem sc_final_const {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Real.sqrt 2 + ε) * (1 + ε ^ 2 / 40) ≤ Real.sqrt 2 + 2 * ε := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
  have hs_le : Real.sqrt 2 ≤ 2 := by nlinarith [hs, hs2]
  have h1 : Real.sqrt 2 * ε / 40 ≤ 2 * 1 / 40 := by
    have hm := mul_le_mul hs_le hε1 hε0.le (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [hm]
  have h2 : ε ^ 2 / 40 ≤ 1 / 40 := by nlinarith [hε2]
  have hsub : Real.sqrt 2 * ε / 40 + ε ^ 2 / 40 ≤ 1 := by nlinarith [h1, h2]
  have hmul : 0 ≤ ε * (1 - Real.sqrt 2 * ε / 40 - ε ^ 2 / 40) :=
    mul_nonneg hε0.le (by nlinarith [hsub])
  nlinarith [hmul]

/-! ## Radius domination of live balls -/

/-- Every live ball has radius at most the last created ball's radius.  This is
`growDown_head_ge` applied to the reversed creation history.

INTERNAL: the radius domination `r_i ≤ r_m` that the paper uses silently.
TEXLINE: arxiv.tex:202-231, 355 -/
theorem sc_radius_le_last (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {s : State E} (hcs : CardSpaceInv meb ε p1 s) :
    ∀ B ∈ s.cover, B.radius ≤ s.lastBall.radius := by
  have hq : (1 : ℝ) ≤ 1 + ε ^ 2 / 8 := by nlinarith [sq_nonneg ε]
  have hnn : ∀ B ∈ s.history.reverse, 0 ≤ B.radius := by
    intro B hB
    rw [List.mem_reverse] at hB
    exact hcs.hrad_nonneg B hB
  intro B hB
  have hmem : B ∈ s.history.reverse := by
    rw [List.mem_reverse]
    exact hcs.hcover_hist B hB
  exact growDown_head_ge hq hcs.hgrow hnn hcs.hrev_head B hmem

/-! ## Single-step preservation of the invariant -/

/-- One creation step preserves `EnclosesInv`, using `CardSpaceInv` for the
ghost closeness and the radius growth.

INTERNAL: the one-step invariant of the enclosure fold.  TEXLINE: arxiv.tex:152-169, 352-375 -/
theorem sc_encloses_step (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {s : State E} {p : E}
    (hcs : CardSpaceInv meb ε p1 s) (h : EnclosesInv ε p1 s) :
    EnclosesInv ε p1 (processOne meb ε (classicalDispatch (E := E) ε) p1 s p) := by
  obtain ⟨hper, hcore⟩ := h
  rw [processOne_eq_pseudocode_step]
  by_cases hcov : ∃ B ∈ s.cover, dist p B.center ≤ (1 + ε) * B.radius
  · -- Line 1: the arriving point is covered; the state is unchanged.
    have hstep : Pseudocode.step meb ε p1 s p = s := by
      simp only [Pseudocode.step, Pseudocode.discard]
      rw [if_pos (show Pseudocode.covered ε s.cover p from hcov)]
    rw [hstep]
    exact ⟨hper, hcore⟩
  · -- Lines 2-4: a new ball is created and the cover is thinned.
    set B : Ball E := Pseudocode.newBall meb p1 s.cover p with hBdef
    set NC : Finset (Ball E) := Pseudocode.nextCover ε B s.cover with hNCdef
    set DG : Finset E := Pseudocode.nextGhost p1 s.cover NC with hDGdef
    have hstep : Pseudocode.step meb ε p1 s p =
        { cover := NC, ghost := DG, lastBall := B, history := s.history ++ [B] } := by
      simp only [Pseudocode.step, Pseudocode.discard, Pseudocode.nextHistory]
      rw [if_neg (show ¬ Pseudocode.covered ε s.cover p from hcov)]
    have hcs_raw : CardSpaceInv meb ε p1
        ({ cover := NC, ghost := DG, lastBall := B, history := s.history ++ [B] } : State E) := by
      have h0 := sc_spaceInv_step (E := E) (p := p) meb hε0 hε1 hcs
      rw [processOne_eq_pseudocode_step, hstep] at h0
      exact h0
    rw [hstep]
    -- Definitional handles on the new ball.
    have hBc : B.center = (meb.ball (Model.coreset p1 s.cover ∪ {p})).1 := by
      rw [hBdef]; exact sc_newBall_center meb p1 s.cover p
    have hBr : B.radius = (meb.ball (Model.coreset p1 s.cover ∪ {p})).2 := by
      rw [hBdef]; exact sc_newBall_radius meb p1 s.cover p
    have hBguard : B.guard = p := by
      rw [hBdef]; exact sc_newBall_guard meb p1 s.cover p
    have hQne : (Model.coreset p1 s.cover ∪ {p}).Nonempty :=
      ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self p)⟩
    -- The ghost bridge: `Q_new ∪ D = Q_old ∪ {p}`.
    have hgb : Model.coreset p1 NC ∪ DG = Model.coreset p1 s.cover ∪ {p} := by
      have h1 := sc_ghost_bridge (E := E) p1 B ε s.cover
      rw [← hNCdef, ← hDGdef] at h1
      rw [hBguard] at h1
      exact h1
    have hmem_old_to_new : ∀ x ∈ Model.coreset p1 s.cover,
        x ∈ Model.coreset p1 NC ∪ DG := by
      intro x hx
      rw [hgb]
      exact Finset.mem_union_left _ hx
    have hDGclose : ∀ x ∈ DG, dist x p1 ≤ ε ^ 2 * B.radius / 40 := by
      intro x hx
      simpa using hcs_raw.hghost x hx
    -- Radius growth: the new last radius dominates the old one.
    have hpair : (1 + ε ^ 2 / 8) * s.lastBall.radius ≤ B.radius := by
      rw [hBdef]
      exact sc_pair_growth meb hε0 hε1 hcs hcov
    have hlast_nonneg : 0 ≤ s.lastBall.radius :=
      hcs.hrad_nonneg s.lastBall (hcs.hcover_hist s.lastBall hcs.hlast_cover)
    have hone : (1 : ℝ) ≤ 1 + ε ^ 2 / 8 := by nlinarith [sq_nonneg ε]
    have hgrowth : s.lastBall.radius ≤ B.radius := by
      calc s.lastBall.radius = 1 * s.lastBall.radius := (one_mul _).symm
        _ ≤ (1 + ε ^ 2 / 8) * s.lastBall.radius :=
            mul_le_mul_of_nonneg_right hone hlast_nonneg
        _ ≤ B.radius := hpair
    have hclose_mono : ε ^ 2 * s.lastBall.radius / 40 ≤ ε ^ 2 * B.radius / 40 := by
      have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      nlinarith [hgrowth, hε2]
    refine ⟨?_, ?_⟩
    · -- Per-ball witnesses.
      intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rcases hC with rfl | hCkept
      · -- The new ball: witness is its oracle input `Q_old ∪ {p}`.
        refine ⟨Model.coreset p1 s.cover ∪ {p}, hQne, ?_, ?_, ?_⟩
        · intro x hx
          rw [hBc, hBr]
          exact meb.contains _ hQne hx
        · intro v hv
          obtain ⟨x, hxX, hxd, hxi⟩ :=
            meb.halfspace (Model.coreset p1 s.cover ∪ {p}) hQne (v := v) hv
          refine ⟨x, hxX, ?_, ?_⟩
          · rw [hBc, hBr]; exact hxd
          · rw [hBc]; exact hxi
        · intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hxold | hxp
          · have hxnew := hmem_old_to_new x hxold
            rw [Finset.mem_union] at hxnew
            rcases hxnew with hxnew | hxghost
            · exact Or.inl hxnew
            · exact Or.inr (hDGclose x hxghost)
          · rw [Finset.mem_singleton] at hxp
            subst hxp
            refine Or.inl ?_
            have hBmem : B ∈ NC := by
              rw [hNCdef, sc_nextCover_eq]
              exact Finset.mem_insert_self _ _
            rw [sc_coreset_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B, hBmem, hBguard⟩)
      · -- A retained old ball keeps its old witness.
        obtain ⟨hCcover, _⟩ := Finset.mem_filter.mp hCkept
        obtain ⟨X, hXne, hXcont, hXhalf, hXclose⟩ := hper C hCcover
        refine ⟨X, hXne, hXcont, hXhalf, ?_⟩
        intro x hx
        rcases hXclose x hx with hxold | hxcl
        · have hxnew := hmem_old_to_new x hxold
          rw [Finset.mem_union] at hxnew
          rcases hxnew with hxnew | hxghost
          · exact Or.inl hxnew
          · exact Or.inr (hDGclose x hxghost)
        · exact Or.inr (le_trans hxcl hclose_mono)
    · -- Current coreset points lie in the new last ball.
      intro q hq
      have hq' : q ∈ Model.coreset p1 s.cover ∪ {p} := by
        rw [← hgb]
        exact Finset.mem_union_left _ hq
      rw [hBc, hBr]
      exact meb.contains _ hQne hq'

/-! ## Fold induction and run-level invariant -/

/-- Folding the enclosure step over the remaining stream preserves the
invariant.

INTERNAL: the induction over the remaining stream.  TEXLINE: arxiv.tex:152-169 -/
theorem sc_encloses_fold (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (s : State E) (rest : List E)
    (hcs : CardSpaceInv meb ε p1 s) (h : EnclosesInv ε p1 s) :
    EnclosesInv ε p1
      (rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) s) := by
  induction rest generalizing s with
  | nil => simpa using h
  | cons q qs ih =>
      rw [List.foldl_cons]
      exact ih (processOne meb ε (classicalDispatch (E := E) ε) p1 s q)
        (sc_spaceInv_step (p := q) meb hε0 hε1 hcs)
        (sc_encloses_step meb hε0 hε1 hcs h)

/-- The invariant at the end of the fold over `rest` from the initial state.

INTERNAL: assembly of the fold from the base case.  TEXLINE: arxiv.tex:136-138, 152-169 -/
theorem sc_encloses_cons (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    EnclosesInv ε p1
      (rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1)
        (initialState p1)) :=
  sc_encloses_fold meb hε0 hε1 p1 (initialState p1) rest
    (sc_spaceInv_initial meb ε p1)
    (sc_encloses_initial ε p1)

/-! ## The enclosure bound -/

/-- The single-ball estimate: a point covered by a live ball of the current
cover is within `(√2+2ε)` times the last radius of the last ball's center.

This is the paper's arxiv.tex:359–374 step, with the `c = c_i` case (not treated
by the paper) handled by radius domination.

INTERNAL: the geometric heart of the enclosure half.  TEXLINE: arxiv.tex:352-375 -/
theorem sc_single_bound (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {s : State E} (hcs : CardSpaceInv meb ε p1 s) (h : EnclosesInv ε p1 s)
    {y : E} {B : Ball E} (hB : B ∈ s.cover)
    (hy : dist y B.center ≤ (1 + ε) * B.radius) :
    dist y s.lastBall.center ≤ (Real.sqrt 2 + 2 * ε) * s.lastBall.radius := by
  obtain ⟨hper, hcore⟩ := h
  have hp1B : dist p1 B.center ≤ B.radius := by
    have hc := hcs.hp1_ball B hB
    simpa [Ball.carrier] using hc
  have hrB : 0 ≤ B.radius := le_trans dist_nonneg hp1B
  have hrlast : 0 ≤ s.lastBall.radius :=
    hcs.hrad_nonneg s.lastBall (hcs.hcover_hist s.lastBall hcs.hlast_cover)
  have hp1last : dist p1 s.lastBall.center ≤ s.lastBall.radius := by
    have hc := hcs.hp1_ball s.lastBall hcs.hlast_cover
    simpa [Ball.carrier] using hc
  by_cases hcenter : B.center = s.lastBall.center
  · -- Degenerate case: the half-space normal vanishes.
    rw [hcenter] at hy
    have hle : B.radius ≤ s.lastBall.radius := sc_radius_le_last meb hε0 hε1 hcs B hB
    have h1 : dist y s.lastBall.center ≤ (1 + ε) * s.lastBall.radius := by
      calc dist y s.lastBall.center ≤ (1 + ε) * B.radius := hy
        _ ≤ (1 + ε) * s.lastBall.radius := by
            exact mul_le_mul_of_nonneg_left hle (by nlinarith [hε0])
    have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hcoef : (1 + ε) ≤ Real.sqrt 2 + 2 * ε := by nlinarith [hs1]
    calc dist y s.lastBall.center ≤ (1 + ε) * s.lastBall.radius := h1
      _ ≤ (Real.sqrt 2 + 2 * ε) * s.lastBall.radius :=
          mul_le_mul_of_nonneg_right hcoef hrlast
  · -- Nondegenerate case: apply `lm:halfspace` to the witness set of `B`.
    obtain ⟨X, hXne, hXcont, hXhalf, hXclose⟩ := hper B hB
    have hv : s.lastBall.center - B.center ≠ 0 := by
      intro hzero
      apply hcenter
      exact (sub_eq_zero.mp hzero).symm
    obtain ⟨x, hxX, hxd, hxi⟩ :=
      hXhalf (s.lastBall.center - B.center) hv
    have hcos := sc_cosine_law (E := E) (x := x) (c := s.lastBall.center)
      (ci := B.center) (r := B.radius) hxd hxi
    have hcos' : (dist B.center s.lastBall.center) ^ 2 + B.radius ^ 2 ≤
        (dist x s.lastBall.center) ^ 2 := by
      have h := hcos
      rwa [dist_comm (s.lastBall.center) B.center] at h
    have hS_le : Real.sqrt ((dist B.center s.lastBall.center) ^ 2 + B.radius ^ 2) ≤
        dist x s.lastBall.center := by
      calc Real.sqrt ((dist B.center s.lastBall.center) ^ 2 + B.radius ^ 2)
          ≤ Real.sqrt ((dist x s.lastBall.center) ^ 2) := Real.sqrt_le_sqrt hcos'
        _ = dist x s.lastBall.center := Real.sqrt_sq (dist_nonneg)
    have hnum := sc_add_le_sqrt (ε := ε) (a := dist B.center s.lastBall.center)
      (b := B.radius) hε0 (dist_nonneg) hrB
    have htri : dist y s.lastBall.center ≤
        dist y B.center + dist B.center s.lastBall.center := dist_triangle _ _ _
    have hstep1 : dist y s.lastBall.center ≤
        (1 + ε) * B.radius + dist B.center s.lastBall.center := by
      nlinarith [htri, hy]
    have hstep2 : (1 + ε) * B.radius + dist B.center s.lastBall.center ≤
        (Real.sqrt 2 + ε) *
          Real.sqrt ((dist B.center s.lastBall.center) ^ 2 + B.radius ^ 2) := by
      nlinarith [hnum]
    have hcoefSqrt : 0 ≤ Real.sqrt 2 + ε := by
      nlinarith [Real.sqrt_nonneg 2, hε0]
    have hstep3 : dist y s.lastBall.center ≤
        (Real.sqrt 2 + ε) * dist x s.lastBall.center := by
      calc dist y s.lastBall.center
          ≤ (Real.sqrt 2 + ε) *
              Real.sqrt ((dist B.center s.lastBall.center) ^ 2 + B.radius ^ 2) :=
            le_trans hstep1 hstep2
        _ ≤ (Real.sqrt 2 + ε) * dist x s.lastBall.center :=
            mul_le_mul_of_nonneg_left hS_le hcoefSqrt
    -- The witness `x` is within `(1+ε²/40) r_m` of the last center.
    have hxc : dist x s.lastBall.center ≤ (1 + ε ^ 2 / 40) * s.lastBall.radius := by
      rcases hXclose x hxX with hmem | hclose
      · have hb := hcore x hmem
        nlinarith [hb, hrlast, sq_nonneg ε]
      · have htri2 : dist x s.lastBall.center ≤ dist x p1 + dist p1 s.lastBall.center :=
          dist_triangle _ _ _
        nlinarith [htri2, hclose, hp1last]
    have hdistx : dist y s.lastBall.center ≤
        (Real.sqrt 2 + ε) * ((1 + ε ^ 2 / 40) * s.lastBall.radius) := by
      calc dist y s.lastBall.center ≤ (Real.sqrt 2 + ε) * dist x s.lastBall.center := hstep3
        _ ≤ (Real.sqrt 2 + ε) * ((1 + ε ^ 2 / 40) * s.lastBall.radius) :=
            mul_le_mul_of_nonneg_left hxc hcoefSqrt
    have hfinal := sc_final_const hε0 hε1
    calc dist y s.lastBall.center
        ≤ (Real.sqrt 2 + ε) * ((1 + ε ^ 2 / 40) * s.lastBall.radius) := hdistx
      _ = ((Real.sqrt 2 + ε) * (1 + ε ^ 2 / 40)) * s.lastBall.radius := by ring
      _ ≤ (Real.sqrt 2 + 2 * ε) * s.lastBall.radius :=
          mul_le_mul_of_nonneg_right hfinal hrlast

/-- The enclosure half of `cor:new4` (arxiv.tex:392, proof at arxiv.tex:352–375):
every point of a nonempty stream is within `(√2+2ε)` times the radius of the last
created ball, measured from its center.

PAPER: arxiv.tex:392, arxiv.tex:352-375. -/
theorem sc_encloses_run (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    ∀ y ∈ l, dist y (Program.run meb ε l hl).lastBall.center ≤
      (Real.sqrt 2 + 2 * ε) * (Program.run meb ε l hl).lastBall.radius := by
  match l with
  | [] => exact absurd rfl hl
  | p1 :: rest =>
      set s : State E :=
        rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) (initialState p1) with hs
      have hrun : Program.run meb ε (p1 :: rest) hl = s := by
        rw [run_eq_run_classical, run_cons, hs]
      have hcov0 : Coverage ε (p1 :: rest) (Program.run meb ε (p1 :: rest) hl).cover :=
        coverage_run meb hε0 hε1 (p1 :: rest) hl
      rw [hrun] at hcov0
      have hcs : CardSpaceInv meb ε p1 s :=
        sc_spaceInv_cons meb hε0 hε1 p1 rest
      have henc : EnclosesInv ε p1 s := sc_encloses_cons meb hε0 hε1 p1 rest
      rw [hrun]
      intro y hy
      rcases hcov0 y hy with ⟨B, hB, hyB⟩
      have hyB' : dist y B.center ≤ (1 + ε) * B.radius := by
        rwa [ball_mem_expand_carrier] at hyB
      exact sc_single_bound meb hε0 hε1 hcs henc hB hyB'

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed the enclosure half via the new per-ball input invariant
  `EnclosesInv`: initial case `sc_encloses_initial`, one step `sc_encloses_step`
  (using `CardSpaceInv.hghost` and `sc_pair_growth`), fold `sc_encloses_fold`,
  assembly `sc_encloses_cons`, and the estimate
  (`sc_cosine_law`, `sc_add_le_sqrt`, `sc_final_const`, `sc_single_bound`,
  `sc_encloses_run`).  No new assumptions.
-/

end Formalization60HalldorssonEsa25D.Analysis
