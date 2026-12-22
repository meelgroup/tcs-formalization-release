import Formalization60HalldorssonEsa25D.Model.Prelude
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analysis/ExponGrowth — `lm:expon`, the radius-growth lemma

This file proves the geometric core of the paper's `lm:expon` (arxiv.tex:202–231):
if the old ball `B_i` is the exact minimum enclosing ball of `Q ∪ D` with radius `r`,
the new ball `B_{i+1}` is the exact minimum enclosing ball of `Q ∪ {p}`, and the point
`p` is not covered by `(1+ε)B_i`, then the new radius is at least `(1+ε²/8) r`.

The proof is the paper's two-case estimate.  The only oracle facts used are the two
fields of `Model.MEB`: containment of every input point and the `lm:halfspace`
property.  No radius minimality is used (the `Q`-point in the second case comes from
containment of `q` in the *new* ball, not minimality).

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| `lm:expon`, the two-case radius estimate (202–231) | `meb_radius_growth` |
| `lm:close` used as `dist q q' ≤ ε²r/40` (241–249) | hypothesis `hD` in `meb_radius_growth` |
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D
namespace Analysis

open Formalization60HalldorssonEsa25D.Model

/-- `lm:expon` in the local form the algorithm needs (arxiv.tex:202–231).

Let `B = MEB(Q ∪ D)` have radius `r > 0`, where `p₁ ∈ Q` and every point of the ghost
set `D` is within `ε²r/40` of `p₁` (the `lm:close` conclusion about deleted guards).
Let `p` be strictly outside `(1+ε)B`.  Then `MEB(Q ∪ {p})` has radius at least
`(1+ε²/8) r`.

PAPER: arxiv.tex:202-231 (lm:expon).  The paper's proof reduces the second case to
`lm:close`; here that reduction is exposed as the hypothesis `hD`. -/
theorem meb_radius_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E]
    (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Q D : Finset E} {p1 p : E} {r : ℝ}
    (hQ : Q.Nonempty) (hp1 : p1 ∈ Q)
    (hD : ∀ x ∈ D, dist x p1 ≤ ε ^ 2 * r / 40)
    (hr : 0 < r)
    (hB : (meb.ball (Q ∪ D)).2 = r)
    (hp : (1 + ε) * r < dist p (meb.ball (Q ∪ D)).1) :
    (1 + ε ^ 2 / 8) * r ≤ (meb.ball (Q ∪ {p})).2 := by
  set c : E := (meb.ball (Q ∪ D)).1 with hc
  set c' : E := (meb.ball (Q ∪ {p})).1 with hc'
  set r' : ℝ := (meb.ball (Q ∪ {p})).2 with hr'
  have hQne : (Q ∪ {p}).Nonempty := hQ.mono (Finset.subset_union_left)
  have hQDne : (Q ∪ D).Nonempty := hQ.mono (Finset.subset_union_left)
  have hp_mem : p ∈ Q ∪ ({p} : Finset E) :=
    Finset.mem_union_right _ (Finset.mem_singleton_self p)
  have hcont_p : dist p c' ≤ r' := meb.contains (Q ∪ {p}) hQne hp_mem
  have hp' : (1 + ε) * r < dist p c := hp
  by_cases hcase : dist c c' ≤ 5 * ε * r / 6
  · -- Case 1: centers close.
    have htri : dist p c ≤ dist p c' + dist c' c := dist_triangle ..
    rw [dist_comm c' c] at htri
    have hkey : r * (1 + ε / 6) < dist p c' := by nlinarith [hp', htri, hcase]
    have hstep : r * (1 + ε / 6) ≤ r' := le_trans (le_of_lt hkey) hcont_p
    have hcoef : 1 + ε ^ 2 / 8 ≤ 1 + ε / 6 := by nlinarith [hε0, hε1]
    have hmm : r * (1 + ε ^ 2 / 8) ≤ r * (1 + ε / 6) :=
      mul_le_mul_of_nonneg_left hcoef hr.le
    linarith [hmm, hstep]
  · -- Case 2: halfspace argument.
    have hpos : 5 * ε * r / 6 < dist c c' := not_le.mp hcase
    have hv : c' - c ≠ 0 := by
      intro h
      have hc'c : c' = c := sub_eq_zero.mp h
      rw [hc'c, dist_self] at hpos
      nlinarith [hε0, hr]
    obtain ⟨q', hq'mem, hq'dist0, hq'inner⟩ :=
      meb.halfspace (Q ∪ D) hQDne (v := c' - c) hv
    have hq'dist : dist q' c = r := by
      have hcenter : (meb.ball (Q ∪ D)).1 = c := hc.symm
      rw [hcenter, hB] at hq'dist0
      exact hq'dist0
    -- cosine law: ‖q'-c‖² + ‖c'-c‖² ≤ ‖q'-c'‖²
    have hcos : r ^ 2 + (dist c c') ^ 2 ≤ (dist q' c') ^ 2 := by
      have e := norm_sub_sq_real (q' - c) (c' - c)
      have hid : (q' - c) - (c' - c) = q' - c' := by abel
      rw [hid] at e
      have e2 : inner ℝ (q' - c) (c' - c) = inner ℝ (c' - c) (q' - c) :=
        real_inner_comm _ _
      have ha : ‖q' - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm]; rw [hq'dist]
      have hb : ‖c' - c‖ ^ 2 = (dist c c') ^ 2 := by
        rw [dist_eq_norm, norm_sub_rev]
      have hc2 : ‖q' - c'‖ ^ 2 = (dist q' c') ^ 2 := by rw [dist_eq_norm]
      nlinarith [e, e2, ha, hb, hc2, hq'inner]
    have hnn : 0 ≤ 5 * ε * r / 6 := by positivity
    have hsq_mono : (5 * ε * r / 6) ^ 2 ≤ (dist c c') ^ 2 := by
      nlinarith [hnn, le_of_lt hpos]
    have hsqrt_mono :
        Real.sqrt (r ^ 2 + (5 * ε * r / 6) ^ 2) ≤
          Real.sqrt (r ^ 2 + (dist c c') ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [hsq_mono]
    have hsqrt_bound : Real.sqrt (r ^ 2 + (dist c c') ^ 2) ≤ dist q' c' := by
      calc Real.sqrt (r ^ 2 + (dist c c') ^ 2) ≤ Real.sqrt ((dist q' c') ^ 2) :=
            Real.sqrt_le_sqrt hcos
        _ = dist q' c' := Real.sqrt_sq (dist_nonneg)
    -- factor the small square
    have hx3 : (5 * ε / 6) ^ 2 ≤ 3 := by nlinarith [hε0, hε1]
    have hx0 : 0 ≤ (5 * ε / 6) ^ 2 := by positivity
    have hsqrtsq : 1 + (5 * ε / 6) ^ 2 / 3 ≤ Real.sqrt (1 + (5 * ε / 6) ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [hx0, hx3]
    have hsq_eq :
        Real.sqrt (r ^ 2 + (5 * ε * r / 6) ^ 2) =
          r * Real.sqrt (1 + (5 * ε / 6) ^ 2) := by
      have hfac : r ^ 2 + (5 * ε * r / 6) ^ 2 = r ^ 2 * (1 + (5 * ε / 6) ^ 2) := by ring
      rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
    have hsqrt_lb :
        r * (1 + (5 * ε / 6) ^ 2 / 3) ≤ Real.sqrt (r ^ 2 + (5 * ε * r / 6) ^ 2) := by
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_left hsqrtsq hr.le
    have hdist_q'_lb : r * (1 + (5 * ε / 6) ^ 2 / 3) ≤ dist q' c' :=
      le_trans hsqrt_lb (le_trans hsqrt_mono hsqrt_bound)
    -- replace q' by a point q ∈ Q within ε²r/40
    have hq_ex : ∃ q ∈ Q, dist q q' ≤ ε ^ 2 * r / 40 := by
      rcases Finset.mem_union.mp hq'mem with hqQ | hqD
      · exact ⟨q', hqQ, by rw [dist_self]; positivity⟩
      · exact ⟨p1, hp1, by rw [dist_comm]; exact hD q' hqD⟩
    obtain ⟨q, hqQ, hqq'⟩ := hq_ex
    have hcont_q : dist q c' ≤ r' :=
      meb.contains (Q ∪ {p}) hQne (Finset.mem_union_left _ hqQ)
    have htri : dist q' c' ≤ dist q' q + dist q c' := dist_triangle ..
    have hstep : r * (1 + (5 * ε / 6) ^ 2 / 3) - ε ^ 2 * r / 40 ≤ r' := by
      have hqdist : dist q' q ≤ ε ^ 2 * r / 40 := by rw [dist_comm]; exact hqq'
      nlinarith [hdist_q'_lb, htri, hqdist, hcont_q]
    nlinarith [hstep, hr, hε0, hε1]

end Analysis
end Formalization60HalldorssonEsa25D
