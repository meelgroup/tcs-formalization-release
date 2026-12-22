import Formalization60HalldorssonEsa25D.Analysis.Cornew4Encloses
import Formalization60HalldorssonEsa25D.Analysis.Cornew4Radius
import Formalization60HalldorssonEsa25D.Analysis.EnclosesInv
import Formalization60HalldorssonEsa25D.Analysis.SpaceProof

/-!
# Analysis/Cornew4Coreset — the source-coreset form of `cor:new4`

The paper's corollary (`cor:new4`, arxiv.tex:392) is stated about the stored
coreset `Q`: the set of guards of the current cover together with `p₁`
(arxiv.tex:112, 137–138).  `Analysis/Cornew4Encloses` proves the enclosure
about the proof-only last ball `B = (c, r_m)`, i.e. the oracle ball on the
line-2 input `Q_pre ∪ {p}`.  This file connects the two objects and turns the
enclosure into the paper's `(√2+ε)`-coreset statement about `Q`.

The bridge is the ghost decomposition of `B`: at a creation the last ball is
the exact MEB of `Q ∪ D`, where `D = State.ghost` consists of the deleted guards
not in `Q` (`lm:close`, arxiv.tex:182–197).  Every point of `D` is within
`ε² r_m / 40` of `p₁`, and `p₁ ∈ Q`, so `Q` is a `(1+ε²/40)`-dense subset of the
input of `B`.  Consequently the radii of `MEB(Q)` and `B` differ by at most
`ε² r_m / 40`, and the cosine-law comparison between the two centers gives
`dist c_Q c ≤ sqrt(r_m² - r_Q²)`.

The paper runs the algorithm at the displayed `ε` and reaches `√2+2ε`
(arxiv.tex:357) and then rescales (`ε' = ε/2`, arxiv.tex:388) to state the
`√2+ε` constant.  For the coreset comparison we need a little more slack: we use
the internal parameter `ε/4`, leaving `ε/2` of headroom for the center shift and
the radius perturbation, so the final constant is `√2+ε` with `0 < ε ≤ 1`.
The space bound at `ε/4` is still `O((1/ε)² log(1/ε))`.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| ghost set `D`, last ball `B = MEB(Q ∪ D)` (182–197, 210–211) | `sc_run_lastBall_bridge` |
| `dist c_Q c ≤ sqrt(r_m² - r_Q²)` (355–367) | `sc_meb_center_sq_le` |
| `r_m ≤ r_Q + ε² r_m/40` (`lm:close`) | used in `sc_coreset_run` |
| `(√2+ε)`-coreset(S) (112, 392) | `sc_coreset_run` |
| rescaling `ε → ε/2` (388) | `sc_encloses_run_rescaled` |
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

/-- Two balls returned by the oracle for nested sets `X ⊆ ball(c', r')` satisfy
`r_X² + dist c_X c' ² ≤ r'²`: the `lm:halfspace` point of `X` in the direction
`c' - c_X` lies on the boundary of `X`'s ball, so the cosine law bounds the
center distance.  This is the center-shift counterpart of
`cornew4_meb_radius_min`. -/
theorem sc_meb_center_sq_le [Nontrivial E]
    (meb : MEB E) {X : Finset E} (hX : X.Nonempty)
    {c' : E} {r' : ℝ} (h : ∀ x ∈ X, dist x c' ≤ r') :
    (dist (meb.ball X).1 c') ^ 2 + (meb.ball X).2 ^ 2 ≤ r' ^ 2 := by
  have hr'nn : 0 ≤ r' := hX.elim (fun x0 hx0 => le_trans dist_nonneg (h x0 hx0))
  by_cases hcc : c' = (meb.ball X).1
  · have hmin : (meb.ball X).2 ≤ r' :=
      cornew4_meb_radius_min (E := E) meb hX (c' := c') (r' := r') h
    have hrnn : 0 ≤ (meb.ball X).2 :=
      hX.elim (fun x0 hx0 => le_trans dist_nonneg (meb.contains X hX hx0))
    rw [hcc, dist_self]
    have hsq : (meb.ball X).2 ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ hrnn hmin 2
    linarith
  · have hv : c' - (meb.ball X).1 ≠ 0 := by
      intro hzero
      exact hcc (sub_eq_zero.mp hzero)
    obtain ⟨x, hxX, hxd, hxi⟩ := meb.halfspace X hX (v := c' - (meb.ball X).1) hv
    have hxle : dist x c' ≤ r' := h x hxX
    have hsq : (meb.ball X).2 ^ 2 + (dist (meb.ball X).1 c') ^ 2 ≤ (dist x c') ^ 2 := by
      have e := norm_sub_sq_real (x - (meb.ball X).1) (c' - (meb.ball X).1)
      have hid : (x - (meb.ball X).1) - (c' - (meb.ball X).1) = x - c' := by abel
      rw [hid] at e
      have e2 : inner ℝ (x - (meb.ball X).1) (c' - (meb.ball X).1) =
          inner ℝ (c' - (meb.ball X).1) (x - (meb.ball X).1) :=
        real_inner_comm _ _
      have ha : ‖x - (meb.ball X).1‖ ^ 2 = (meb.ball X).2 ^ 2 := by
        rw [← dist_eq_norm, hxd]
      have hb : ‖c' - (meb.ball X).1‖ ^ 2 = (dist (meb.ball X).1 c') ^ 2 := by
        rw [dist_eq_norm, norm_sub_rev]
      have hd : ‖x - c'‖ ^ 2 = (dist x c') ^ 2 := by rw [dist_eq_norm]
      nlinarith [e, e2, ha, hb, hd, hxi]
    have hsq2 : (dist x c') ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ dist_nonneg hxle 2
    linarith [hsq, hsq2]

/-- The slice of a ball between the two radii: if `r_Q ≤ r_m` and
`r_m ≤ r_Q + η² r_m / 40`, then `sqrt(r_m² - r_Q²) ≤ (η/4) r_m`.  This is the
quantitative form of the `lm:close` perturbation used in `sc_coreset_run`. -/
theorem sc_slice_sqrt_le {η rQ rM : ℝ} (hη0 : 0 ≤ η) (hrQ : 0 ≤ rQ) (hrM : 0 ≤ rM)
    (hle : rQ ≤ rM) (hδ : rM ≤ rQ + η ^ 2 * rM / 40) :
    Real.sqrt (rM ^ 2 - rQ ^ 2) ≤ (η / 4) * rM := by
  have hdiff : rM - rQ ≤ η ^ 2 * rM / 40 := by linarith
  have hsum_le : rM + rQ ≤ 2 * rM := by linarith
  have hprod : (rM - rQ) * (rM + rQ) ≤ (η ^ 2 * rM / 40) * (2 * rM) := by
    apply mul_le_mul hdiff hsum_le (by linarith) (by positivity)
  have hfac : rM ^ 2 - rQ ^ 2 = (rM - rQ) * (rM + rQ) := by ring
  have hsquares : rM ^ 2 - rQ ^ 2 ≤ (η / 4 * rM) ^ 2 := by
    rw [hfac]
    nlinarith [hprod, sq_nonneg η, sq_nonneg rM]
  calc Real.sqrt (rM ^ 2 - rQ ^ 2) ≤ Real.sqrt ((η / 4 * rM) ^ 2) :=
        Real.sqrt_le_sqrt hsquares
    _ = η / 4 * rM := Real.sqrt_sq (by positivity)

/-- The final numerical absorption for the coreset form:
`(√2 + 9η/4)/(1 - η²/40) ≤ √2 + ε` at `η = ε/4`, for `0 < ε ≤ 1`. -/
theorem sc_coreset_const {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Real.sqrt 2 + 9 * ε / 16) / (1 - ε ^ 2 / 640) ≤ Real.sqrt 2 + ε := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_le : Real.sqrt 2 ≤ 2 := by nlinarith [hs, hs2]
  have hden : 0 < 1 - ε ^ 2 / 640 := by nlinarith [hε0, hε1, sq_nonneg ε]
  rw [div_le_iff₀ hden]
  have hkey : (Real.sqrt 2 + ε) * (ε ^ 2 / 640) ≤ 7 * ε / 16 := by
    have hε2le : ε ^ 2 ≤ ε := by nlinarith [hε0, hε1]
    have hb : (Real.sqrt 2 + ε) * ε ≤ 3 := by
      have h1 : (Real.sqrt 2 + ε) * ε ≤ (2 + ε) * ε := by
        apply mul_le_mul_of_nonneg_right (by linarith) hε0.le
      nlinarith [h1, hε1]
    nlinarith [hb, hε0, hε2le, hden]
  nlinarith [hkey, hε0, hε1]

/-- The paper's rescaling `ε → ε/2` (arxiv.tex:388) on the last-ball enclosure:
running at `ε/2` gives the `(√2+ε)` enclosure, with the boundary condition
`0 < ε ≤ 1` ensuring `0 < ε/2 ≤ 1`. -/
theorem sc_encloses_run_rescaled (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (l : List E) (hl : l ≠ []) :
    ∀ y ∈ l, dist y (Program.run meb (ε / 2) l hl).lastBall.center ≤
      (Real.sqrt 2 + ε) * (Program.run meb (ε / 2) l hl).lastBall.radius := by
  intro y hy
  have h := sc_encloses_run (E := E) meb (show 0 < ε / 2 by positivity)
    (show ε / 2 ≤ 1 by nlinarith) l hl y hy
  convert h using 2
  all_goals ring

/-- The source-coreset bridge: the last created ball of the run is the oracle's
exact MEB of the stored coreset together with the proof-only ghost set, every
stored coreset point lies in the last ball, and every ghost point is within
`ε² r_m / 40` of `p₁` (`lm:close`, arxiv.tex:182–197, 210–211). -/
theorem sc_run_lastBall_bridge (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    let s : State E := Program.run meb ε (p1 :: rest) (List.cons_ne_nil p1 rest)
    (s.lastBall.radius = 0 ∨
      (s.lastBall.center, s.lastBall.radius) =
        meb.ball (Model.coreset p1 s.cover ∪ s.ghost)) ∧
    (∀ q ∈ Model.coreset p1 s.cover, dist q s.lastBall.center ≤ s.lastBall.radius) ∧
    (∀ x ∈ s.ghost, dist x p1 ≤ ε ^ 2 * s.lastBall.radius / 40) := by
  dsimp only
  set η : ℝ := ε with hη
  set s : State E :=
    rest.foldl (processOne meb η (classicalDispatch (E := E) η) p1) (initialState p1) with hs
  have hrun : Program.run meb η (p1 :: rest) (List.cons_ne_nil p1 rest) = s := by
    rw [run_eq_run_classical, run_cons]
  have hcs := sc_spaceInv_cons (E := E) meb hε0 hε1 p1 rest
  have henc := sc_encloses_cons (E := E) meb hε0 hε1 p1 rest
  rw [hrun]
  exact ⟨hcs.hbridge, henc.2, hcs.hghost⟩

/-- `cor:new4` as a statement about the stored coreset: running at internal
parameter `ε/4`, every stream point lies in the `(√2+ε)`-expansion of the
oracle MEB of `Q = Model.coreset p₁ 𝓑`.  This is the paper's `(√2+ε)`-coreset
conclusion (arxiv.tex:112, 392), with the last-ball enclosure, the ghost bridge
and the `MEB(Q)` comparison composed.

The internal parameter is `ε/4` rather than the paper's displayed `ε`: the
enclosure is `√2+2η`, and the extra factor `η/4` from the center shift plus the
`(1-η²/40)⁻¹` from the radius perturbation must still fit in `√2+ε`.  The choice
`η = ε/4` leaves the required `O(ε)` of slack and keeps `0 < η ≤ 1`.  The exact
closed-form space bound becomes `CardBound (ε/4)`, still
`O((1/ε)² log(1/ε))`. -/
theorem sc_coreset_run [Nontrivial E]
    (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    ∀ y ∈ (p1 :: rest),
      dist y (meb.ball (Model.coreset p1
        (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover)).1 ≤
        (Real.sqrt 2 + ε) *
          (meb.ball (Model.coreset p1
            (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover)).2 := by
  intro y hy
  rw [run_eq_run_classical, run_cons]
  set η : ℝ := ε / 4 with hη
  set s : State E :=
    rest.foldl (processOne meb η (classicalDispatch (E := E) η) p1) (initialState p1) with hs
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith [hε1]
  have hcs := sc_spaceInv_cons (E := E) meb hη0 hη1 p1 rest
  have henc := sc_encloses_cons (E := E) meb hη0 hη1 p1 rest
  have hbridge := hcs.hbridge
  have hcore : ∀ q ∈ Model.coreset p1 s.cover, dist q s.lastBall.center ≤ s.lastBall.radius :=
    henc.2
  have hghost := hcs.hghost
  have hrun : Program.run meb η (p1 :: rest) (List.cons_ne_nil p1 rest) = s := by
    rw [run_eq_run_classical, run_cons]
  have hencl : ∀ y ∈ (p1 :: rest),
      dist y s.lastBall.center ≤ (Real.sqrt 2 + 2 * η) * s.lastBall.radius := by
    intro z hz
    have h := sc_encloses_run (E := E) meb hη0 hη1 (p1 :: rest) (List.cons_ne_nil p1 rest) z hz
    rwa [hrun] at h
  set Q : Finset E := Model.coreset p1 s.cover with hQ
  set cQ : E := (meb.ball Q).1 with hcQ
  set rQ : ℝ := (meb.ball Q).2 with hrQ
  have hQne : Q.Nonempty := ⟨p1, by rw [hQ]; exact sc_p1_mem_coreset p1 s.cover⟩
  have hrQnn : 0 ≤ rQ := by
    rw [hrQ]
    exact le_trans dist_nonneg
      (meb.contains Q hQne (by rw [hQ]; exact sc_p1_mem_coreset p1 s.cover))
  have hrMnn : 0 ≤ s.lastBall.radius :=
    hcs.hrad_nonneg s.lastBall (hcs.hcover_hist s.lastBall hcs.hlast_cover)
  have hcore' : ∀ q ∈ Q, dist q s.lastBall.center ≤ s.lastBall.radius := by
    intro q hq; rw [hQ] at hq; exact hcore q hq
  by_cases hzero : s.lastBall.radius = 0
  · have hyC : y = s.lastBall.center := by
      have h := hencl y hy
      rw [hzero, mul_zero] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hQne0 := hQne
    obtain ⟨q, hqQ⟩ := hQne0
    have hqC : q = s.lastBall.center := by
      have h := hcore' q hqQ
      rw [hzero] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hyQ : y ∈ Q := by rw [hyC, ← hqC]; exact hqQ
    have hyb : dist y cQ ≤ rQ := by
      have h := meb.contains Q hQne hyQ
      simpa [hcQ, hrQ] using h
    have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hcoef : (1 : ℝ) ≤ Real.sqrt 2 + ε := by nlinarith [hs1, hε0]
    calc dist y (meb.ball Q).1 = dist y cQ := by rw [hcQ]
      _ ≤ rQ := hyb
      _ = 1 * rQ := (one_mul _).symm
      _ ≤ (Real.sqrt 2 + ε) * rQ := mul_le_mul_of_nonneg_right hcoef hrQnn
      _ = (Real.sqrt 2 + ε) * (meb.ball Q).2 := by rw [hrQ]
  · have hpos : 0 < s.lastBall.radius := lt_of_le_of_ne hrMnn (Ne.symm hzero)
    have hbr := hbridge.resolve_left hzero
    set Y : Finset E := Q ∪ s.ghost with hY
    have hbr' : (s.lastBall.center, s.lastBall.radius) = meb.ball Y := by
      rw [hY, hQ]; exact hbr
    have hp1Q : p1 ∈ Q := by rw [hQ]; exact sc_p1_mem_coreset p1 s.cover
    have hYne : Y.Nonempty := ⟨p1, by rw [hY]; exact Finset.mem_union_left _ hp1Q⟩
    have hcenter := sc_meb_center_sq_le (E := E) meb hQne
      (c' := s.lastBall.center) (r' := s.lastBall.radius) hcore'
    rw [← hcQ, ← hrQ] at hcenter
    have hrQ_le_rM : rQ ≤ s.lastBall.radius :=
      cornew4_meb_radius_min (E := E) meb hQne
        (c' := s.lastBall.center) (r' := s.lastBall.radius) hcore'
    have hYsub : ∀ x ∈ Y, dist x cQ ≤ rQ + η ^ 2 * s.lastBall.radius / 40 := by
      intro x hx
      rw [hY] at hx
      have hδnn : 0 ≤ η ^ 2 * s.lastBall.radius / 40 := by positivity
      rcases Finset.mem_union.mp hx with hxQ | hxG
      · have hxle : dist x cQ ≤ rQ := by
          have h := meb.contains Q hQne hxQ
          simpa [hcQ, hrQ] using h
        linarith
      · have hxclose : dist x p1 ≤ η ^ 2 * s.lastBall.radius / 40 := hghost x hxG
        have hp1Q : p1 ∈ Q := by rw [hQ]; exact sc_p1_mem_coreset p1 s.cover
        have hp1le : dist p1 cQ ≤ rQ := by
          have h := meb.contains Q hQne hp1Q
          simpa [hcQ, hrQ] using h
        calc dist x cQ ≤ dist x p1 + dist p1 cQ := dist_triangle ..
          _ ≤ η ^ 2 * s.lastBall.radius / 40 + rQ := by linarith
          _ = rQ + η ^ 2 * s.lastBall.radius / 40 := by ring
    have hrm_le : (meb.ball Y).2 ≤ rQ + η ^ 2 * s.lastBall.radius / 40 :=
      cornew4_meb_radius_min (E := E) meb hYne (c' := cQ)
        (r' := rQ + η ^ 2 * s.lastBall.radius / 40) hYsub
    have hrm_le' : s.lastBall.radius ≤ rQ + η ^ 2 * s.lastBall.radius / 40 := by
      have h := hrm_le
      rw [← hbr'] at h
      simpa using h
    have hslice : Real.sqrt ((s.lastBall.radius) ^ 2 - rQ ^ 2) ≤
        (η / 4) * s.lastBall.radius :=
      sc_slice_sqrt_le (le_of_lt hη0) hrQnn hrMnn hrQ_le_rM hrm_le'
    have hd_nonneg : 0 ≤ dist cQ s.lastBall.center := dist_nonneg
    have hD_nonneg : 0 ≤ (s.lastBall.radius) ^ 2 - rQ ^ 2 := by nlinarith [hcenter]
    have hd_center : dist cQ s.lastBall.center ≤
        Real.sqrt ((s.lastBall.radius) ^ 2 - rQ ^ 2) := by
      rw [Real.le_sqrt hd_nonneg hD_nonneg]
      nlinarith [hcenter]
    have hdy : dist y s.lastBall.center ≤ (Real.sqrt 2 + 2 * η) * s.lastBall.radius :=
      hencl y hy
    have hfin : dist y cQ ≤ (Real.sqrt 2 + 9 * η / 4) * s.lastBall.radius := by
      have htri : dist y cQ ≤ dist y s.lastBall.center + dist s.lastBall.center cQ :=
        dist_triangle ..
      have hdc : dist s.lastBall.center cQ = dist cQ s.lastBall.center := dist_comm _ _
      nlinarith [htri, hdy, hd_center, hslice, hdc]
    have hden : 0 < 1 - η ^ 2 / 40 := by nlinarith [hη1, sq_nonneg η, hη0]
    have hrM_le : s.lastBall.radius ≤ rQ / (1 - η ^ 2 / 40) := by
      rw [le_div_iff₀ hden]
      nlinarith [hrm_le']
    have hstep : dist y cQ ≤ ((Real.sqrt 2 + 9 * η / 4) / (1 - η ^ 2 / 40)) * rQ := by
      calc dist y cQ ≤ (Real.sqrt 2 + 9 * η / 4) * s.lastBall.radius := hfin
        _ ≤ (Real.sqrt 2 + 9 * η / 4) * (rQ / (1 - η ^ 2 / 40)) := by
            apply mul_le_mul_of_nonneg_left hrM_le
            nlinarith [Real.sqrt_nonneg 2, hη0]
        _ = ((Real.sqrt 2 + 9 * η / 4) / (1 - η ^ 2 / 40)) * rQ := by ring
    have hconst : (Real.sqrt 2 + 9 * η / 4) / (1 - η ^ 2 / 40) ≤ Real.sqrt 2 + ε := by
      rw [hη]
      convert sc_coreset_const (ε := ε) hε0 hε1 using 2 <;> ring
    calc dist y (meb.ball Q).1 = dist y cQ := by rw [hcQ]
      _ ≤ ((Real.sqrt 2 + 9 * η / 4) / (1 - η ^ 2 / 40)) * rQ := hstep
      _ ≤ (Real.sqrt 2 + ε) * rQ := mul_le_mul_of_nonneg_right hconst hrQnn
      _ = (Real.sqrt 2 + ε) * (meb.ball Q).2 := by rw [hrQ]

/-! ## The coreset is a subset of the stream

The paper's `α`-coreset is a subset of `S` (arxiv.tex:112).  Every guard is a
point of the stream that created its ball, so the stored coreset lies in the
stream; this is the structural half of the definition. -/

/-- The guards of the cover and ghost of a state stay in a stream `l` after one
update, provided the arriving point `q` is in `l` and the current guards are. -/
theorem sc_processOne_guards_mem
    (meb : MEB E) (ε : ℝ) (p1 : E) (l : List E) (q : E) (s : State E)
    (hq : q ∈ l)
    (hcov : ∀ B ∈ s.cover, B.guard ∈ l)
    (hghost : ∀ x ∈ s.ghost, x ∈ l) :
    (∀ B ∈ (processOne meb ε (classicalDispatch (E := E) ε) p1 s q).cover, B.guard ∈ l) ∧
    (∀ x ∈ (processOne meb ε (classicalDispatch (E := E) ε) p1 s q).ghost, x ∈ l) := by
  rw [processOne_eq_pseudocode_step]
  by_cases hcovp : Pseudocode.covered ε s.cover q
  · have hstep : Pseudocode.step meb ε p1 s q = s := by
      simp only [Pseudocode.step, Pseudocode.discard]; rw [if_pos hcovp]
    rw [hstep]; exact ⟨hcov, hghost⟩
  · set B := Pseudocode.newBall meb p1 s.cover q with hBdef
    set NC := Pseudocode.nextCover ε B s.cover with hNCdef
    set DG := Pseudocode.nextGhost p1 s.cover NC with hDGdef
    have hstep : Pseudocode.step meb ε p1 s q =
        { cover := NC, ghost := DG, lastBall := B, history := s.history ++ [B] } := by
      simp only [Pseudocode.step, Pseudocode.discard, Pseudocode.nextHistory]
      rw [if_neg hcovp]
    rw [hstep]
    constructor
    · intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · rw [hBdef, sc_newBall_guard]; exact hq
      · exact hcov C (Finset.mem_filter.mp hC).1
    · intro x hx
      rw [hDGdef, sc_nextGhost_eq] at hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨hximg, _⟩ := hx
      rw [Finset.mem_image] at hximg
      obtain ⟨C, hCdel, rfl⟩ := hximg
      rw [Finset.mem_sdiff] at hCdel
      exact hcov C hCdel.1

/-- Folding `processOne` over a suffix `rest` of a stream `l` keeps every
current guard in `l`. -/
theorem sc_fold_guards_mem
    (meb : MEB E) (ε : ℝ) (p1 : E) (l : List E) :
    ∀ (rest : List E), (∀ x ∈ rest, x ∈ l) →
    ∀ (s : State E), (∀ B ∈ s.cover, B.guard ∈ l) →
      (∀ x ∈ s.ghost, x ∈ l) →
      (∀ B ∈ (rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) s).cover,
          B.guard ∈ l) ∧
      (∀ x ∈ (rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) s).ghost, x ∈ l) := by
  intro rest
  induction rest with
  | nil => intro _ s hc hg; exact ⟨hc, hg⟩
  | cons q qs ih =>
      intro hrest s hc hg
      rw [List.foldl_cons]
      have hq : q ∈ l := hrest q (by simp)
      have hqs : ∀ x ∈ qs, x ∈ l := fun x hx => hrest x (by simp [hx])
      have hstep := sc_processOne_guards_mem meb ε p1 l q s hq hc hg
      exact ih hqs _ hstep.1 hstep.2

/-- The stored coreset `Model.coreset p₁ 𝓑` of a run on `p₁ :: rest` is a
subset of the stream: it is the guards of the current cover together with
`p₁`, and every guard is a point of the stream. -/
theorem sc_coreset_subset_run (meb : MEB E) (ε : ℝ) (p1 : E) (rest : List E) :
    ∀ x ∈ Model.coreset p1
      (Program.run meb ε (p1 :: rest) (List.cons_ne_nil p1 rest)).cover, x ∈ (p1 :: rest) := by
  rw [run_eq_run_classical, run_cons]
  intro x hx
  rw [sc_coreset_eq] at hx
  rw [Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · simp
  · rw [Finset.mem_image] at hx
    obtain ⟨B, hB, rfl⟩ := hx
    have hcov0 : ∀ C ∈ (initialState p1).cover, C.guard ∈ (p1 :: rest) := by
      intro C hC
      rw [initialState_cover, Finset.mem_singleton] at hC
      subst hC
      simp
    have hghost0 : ∀ x ∈ (initialState p1).ghost, x ∈ (p1 :: rest) := by simp
    exact (sc_fold_guards_mem (E := E) meb ε p1 (p1 :: rest) rest
      (by intro x hx; simp [hx]) (initialState p1) hcov0 hghost0).1 B hB

/-- Space bound at the internal parameter used by the stored coreset. -/
theorem sc_card_bound_run [FiniteDimensional ℝ E] (hprior : Prior) (meb : MEB E) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p1 : E) (rest : List E) :
    CardBound (ε / 4)
      (Program.run meb (ε / 4) (p1 :: rest) (List.cons_ne_nil p1 rest)).cover :=
  spaceProof hprior (E := E) meb (ε / 4)
    (show 0 < ε / 4 by positivity) (show ε / 4 ≤ 1 by nlinarith)
    (p1 :: rest) (List.cons_ne_nil p1 rest)

end Formalization60HalldorssonEsa25D.Analysis
