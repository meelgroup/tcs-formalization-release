import Formalization3KonradEsa26Matchin.Analysis.MainApproxProof
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The approximation guarantee at an arbitrary real error `0 < ε < 1`

This file extends `runMatching_card_approx_proof` from the reciprocal-integer
error `1/n` to an arbitrary real error `0 < ε < 1`.

The extension passes through the integer specialization at
`n = ⌈1/ε⌉`: since `n ≥ 1/ε`, the integer guarantee
`(n - 1)·|OPT| ≤ n·|M_out|` implies
`(1 - ε)·|OPT| ≤ |M_out|`, and the required list length is `49 n²`.

## Budget

The round budget is `49 · ⌈1/ε⌉²`, not the paper's `49/ε²`.  The printed
constant is retained exactly when `1/ε` is an integer (then `⌈1/ε⌉ = 1/ε`).
For a non-integral reciprocal the ceiling inflates the budget.  This is the
rounding obstruction of the reciprocal-integer specialization; the direct
real-threshold analysis would instead have to round the threshold caps `2/ε`
and `6/ε` up to integers for the `ℕ`-valued counters, which turns the potential
bounds into `48/ε² + 12/ε` before the `49/ε²` slack can absorb the rounding.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin

set_option autoImplicit false

/-- Proof-side owner for
`Formalization3KonradEsa26Matchin.runMatching_card_approx_real`.

The real-error theorem is the reciprocal-integer guarantee at
`n = ⌈1/ε⌉`, which gives `1/n ≤ ε` and therefore the weaker error `ε`. -/
-- PAPER: main.tex:242-269
theorem runMatching_card_approx_real_proof {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B)))
    (hlen : 49 * (Nat.ceil (1 / ε)) ^ 2 ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (1 - ε) * (OPT.card : ℝ) ≤
        (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
  classical
  let n : ℕ := Nat.ceil (1 / ε)
  have hxn : (1 : ℝ) / ε ≤ (n : ℝ) := by
    dsimp [n]
    exact Nat.le_ceil _
  have hxlt : (1 : ℝ) < 1 / ε := by
    rw [one_lt_div hε0]
    exact hε1
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hxlt hxn
    exact_mod_cast this
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn2
  have hmain := runMatching_card_approx_proof hprior E OPT hOPT n hn1 Ns
    (by simpa [n] using hlen) hmax
  refine ⟨?_, hmain.2⟩
  have hnatR : ((n - 1 : ℕ) : ℝ) * (OPT.card : ℝ) ≤
      (n : ℝ) * ((Program.runMatching Program.initialState Ns).card : ℝ) := by
    exact_mod_cast hmain.1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    norm_num
  have hstep : ((n : ℝ) - 1) * (OPT.card : ℝ) ≤
      (n : ℝ) * ((Program.runMatching Program.initialState Ns).card : ℝ) := by
    rwa [hnm1] at hnatR
  have hε_ge : (1 : ℝ) / (n : ℝ) ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left hxn (le_of_lt hε0)
    have hone : (1 : ℝ) ≤ ε * (n : ℝ) := by
      simpa [div_mul_cancel₀, ne_of_gt hε0, mul_comm] using hmul
    rw [div_le_iff₀ hnR]
    linarith [hone]
  have hcoef : (1 : ℝ) - ε ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have hsub := sub_le_sub_left hε_ge (1 : ℝ)
    have heq : (1 : ℝ) - (1 : ℝ) / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
      field_simp
    rwa [heq] at hsub
  have hMnonneg : (0 : ℝ) ≤ (OPT.card : ℝ) := Nat.cast_nonneg _
  have hcoefMul : (1 - ε) * (OPT.card : ℝ) ≤
      ((n : ℝ) - 1) / (n : ℝ) * (OPT.card : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef hMnonneg
  have hdiv : ((n : ℝ) - 1) / (n : ℝ) * (OPT.card : ℝ) ≤
      ((Program.runMatching Program.initialState Ns).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
    linarith [hstep]
  exact le_trans hcoefMul hdiv

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `runMatching_card_approx_real_proof`: reduce the real error
  `ε` to the reciprocal-integer theorem at `n = ⌈1/ε⌉`, using `1/n ≤ ε` and
  the list-length budget `49·⌈1/ε⌉²`. The paper's `49/ε²` is retained only
  when `1/ε` is an integer; the ceiling is the recorded rounding obstruction.
-/
