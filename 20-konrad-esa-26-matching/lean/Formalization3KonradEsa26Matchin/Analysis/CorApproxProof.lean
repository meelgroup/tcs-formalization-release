import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Model.Prior
import Formalization3KonradEsa26Matchin.Meta.ModelClosure
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthPathBound
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.OptCardStarts
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# `cor:approx` (main.tex:231-239)

This file closes `Formalization3KonradEsa26Matchin.Analysis.corApprox`, the paper's
corollary `cor:approx`: before an iteration whose `S_r`-vertices of minimum
neighbourhood cost below `2/ε` number at most `ε/2 · |OPT|`, the current matching
is a `(1-ε)`-approximation.

Two departures from the paper text are needed and are recorded as defects:

* The paper's final step `|M| + |𝒜| = |OPT|` (main.tex:238) is asserted without
  proof and is false when `OPT` is not maximum. It is replaced by the inequality
  `optCardLeCardAddStartsCard`, `|OPT| ≤ |M| + |Starts OPT M|`, which holds for
  any two matchings and is all the arithmetic needs.
* The paper applies the counting clause of `lem:aug-path-length` at the real
  threshold `2/ε`, but `lem_aug_path_length_count_bound` is indexed by a natural.
  The bound is applied at `k = ⌈2/ε⌉`, using that a natural `cmin ≥ 2/ε` also
  satisfies `⌈2/ε⌉ ≤ cmin`.

The target quantifies over every matching `OPT` (main.tex:177 fixes a maximum
one); the maximum-`OPT` version is the specialization that reads as the
approximation guarantee. No perfect matching is used. The main theorem
(main.tex:242), P3 (main.tex:170), the `49/ε²` round bound and Section 4's lower
bound remain outside this file.
-/

/-- Proof-side owner for `Formalization3KonradEsa26Matchin.cor_approx`; its statement is fixed by the proof charter. -/
-- PAPER: main.tex:231-239
theorem Formalization3KonradEsa26Matchin.Analysis.corApprox {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B)) (hOPT : IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ) (hReach : Reachable E M c) (ε : ℝ) (hε : 0 < ε) (hcount : (((Starts OPT M).filter (fun a => (cmin c E a : ℝ) < 2 / ε)).card : ℝ) ≤ ε / 2 * (OPT.card : ℝ)) : (1 - ε) * (OPT.card : ℝ) ≤ (M.card : ℝ) := by
  classical
  set k : ℕ := Nat.ceil (2 / ε) with hk
  -- The cardinal split of `S_r` into the low-cost (`hcount`) side and its complement.
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Starts OPT M) (fun a => (cmin c E a : ℝ) < 2 / ε)
  have hcomp :
      (Starts OPT M).filter (fun a => ¬ ((cmin c E a : ℝ) < 2 / ε))
        = (Starts OPT M).filter (fun a => 2 / ε ≤ (cmin c E a : ℝ)) := by
    apply Finset.filter_congr
    intro a _
    rw [not_lt]
  -- The high-cost filter is the one the counting clause bounds, at `k = ⌈2/ε⌉`.
  have hhigh_eq :
      (Starts OPT M).filter (fun a => 2 / ε ≤ (cmin c E a : ℝ))
        = (Starts OPT M).filter (fun a => k ≤ cmin c E a) := by
    apply Finset.filter_congr
    intro a _
    rw [hk]
    exact Nat.ceil_le.symm
  -- Paper's `|S_r^+| ≤ ε/2 · |OPT|` (main.tex:236).
  have hH :
      (((Starts OPT M).filter (fun a => 2 / ε ≤ (cmin c E a : ℝ))).card : ℝ)
        ≤ ε / 2 * (OPT.card : ℝ) := by
    have hcnt := lem_aug_path_length_count_bound hprior E OPT hOPT M c hReach k
    have hc :
        ((k : ℝ) + 1) *
          (((Starts OPT M).filter (fun a => k ≤ cmin c E a)).card : ℝ)
          ≤ (OPT.card : ℝ) := by
      exact_mod_cast hcnt
    rw [← hhigh_eq] at hc
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkge : (2 : ℝ) / ε ≤ (k : ℝ) := by
      rw [hk]
      exact Nat.le_ceil _
    have hmul : (2 : ℝ) ≤ ε * (k : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hkge (le_of_lt hε)
      rwa [mul_div_cancel₀ (2 : ℝ) (ne_of_gt hε)] at h
    have hcoef : (2 : ℝ) ≤ ε * ((k : ℝ) + 1) := by nlinarith
    have hstep :
        (((Starts OPT M).filter (fun a => 2 / ε ≤ (cmin c E a : ℝ))).card : ℝ)
          ≤ (OPT.card : ℝ) / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hkpos]
      linarith [hc]
    calc
      (((Starts OPT M).filter (fun a => 2 / ε ≤ (cmin c E a : ℝ))).card : ℝ)
          ≤ (OPT.card : ℝ) / ((k : ℝ) + 1) := hstep
      _ ≤ ε / 2 * (OPT.card : ℝ) := by
        rw [div_le_iff₀ hkpos]
        nlinarith [hcoef, Nat.cast_nonneg (α := ℝ) OPT.card]
  -- Paper's `|S_r| ≤ ε · |OPT|` (main.tex:237).
  have hS : ((Starts OPT M).card : ℝ) ≤ ε * (OPT.card : ℝ) := by
    have hsR :
        (((Starts OPT M).filter (fun a => (cmin c E a : ℝ) < 2 / ε)).card : ℝ) +
          (((Starts OPT M).filter (fun a => ¬ ((cmin c E a : ℝ) < 2 / ε))).card : ℝ)
          = ((Starts OPT M).card : ℝ) := by
      exact_mod_cast hsplit
    rw [hcomp] at hsR
    calc
      ((Starts OPT M).card : ℝ)
          = (((Starts OPT M).filter (fun a => (cmin c E a : ℝ) < 2 / ε)).card : ℝ) +
              (((Starts OPT M).filter (fun a => 2 / ε ≤ (cmin c E a : ℝ))).card : ℝ) :=
            hsR.symm
      _ ≤ ε / 2 * (OPT.card : ℝ) + ε / 2 * (OPT.card : ℝ) := by
            linarith [hcount, hH]
      _ = ε * (OPT.card : ℝ) := by ring
  -- Paper's final step, replaced by the cardinal inequality for arbitrary matchings.
  have hM : IsMatching E M := reachable_isMatching hReach
  have hopt := optCardLeCardAddStartsCard hprior E OPT hOPT M hM
  have hoptR : (OPT.card : ℝ) ≤ (M.card : ℝ) + ((Starts OPT M).card : ℝ) := by
    exact_mod_cast hopt
  nlinarith [hoptR, hS]

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `corApprox` closed by `hcount` plus the high-cost counting clause of
  `lem_aug_path_length_count_bound` at `k = ⌈2/ε⌉` and the matching-cardinality
  inequality `optCardLeCardAddStartsCard`; added the ℝ-floor import for `Nat.ceil`.
-/
