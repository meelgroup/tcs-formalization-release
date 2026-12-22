import Formalization24WangNeurips25Stre.Model.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Passing from the exact ceilings to the paper's scales.
   These implications do not assume bounds on the physical execution. -/
namespace WangScaling
open Formalization24WangNeurips25Stre
open Formalization24WangNeurips25Stre.Model.Operations

theorem ceilings (U δ : ℕ) (hd : 1 ≤ δ) (hu : δ ≤ U) :
    δ * sumGuessSizes U δ ≤ 4 * U ^ 2 ∧
    δ * guessCount U δ ≤ 2 * U := by
  have h : δ * guessCount U δ ≤ 2 * U := by
    unfold guessCount
    exact (Nat.mul_div_le (U + δ - 1) δ).trans (by omega)
  refine ⟨?_, h⟩
  have hh : ∀ m : ℕ, ((List.range m).map (fun i => δ * (i + 1))).sum ≤ m * (δ * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      nlinarith
  refine (Nat.mul_le_mul_left δ (hh (guessCount U δ))).trans ?_
  have hx := Nat.mul_le_mul h h
  nlinarith

theorem spaceScale (U k δ : ℕ) (h : SpacePaperRegime U k δ) :
    (spaceBound U k δ : ℝ) ≤ 64 * paperSpaceScale U k δ := by
  obtain ⟨hd,hu,hk⟩ := h
  have hs := (ceilings U δ hd hu).1
  have hnat : spaceBound U k δ * δ ≤ 64 * (U^2 * k) := by
    unfold spaceBound
    have hx := Nat.mul_le_mul (show 8 * (k + 1) ≤ 16 * k by omega) hs
    nlinarith
  unfold paperSpaceScale
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

theorem timeScale (N U k δ : ℕ) (h : TimePaperRegime N U k δ) :
    (totalOpsBound N k U δ : ℝ) ≤ 64 * paperTimeScale N k U δ := by
  obtain ⟨hd,hu,hk,hn⟩ := h
  obtain ⟨hs,hc⟩ := ceilings U δ hd hu
  have hi : initOpsBound U δ * δ ≤ 11 * U ^ 2 := by
    unfold initOpsBound
    nlinarith
  have ha : arrivalOpsBound k U δ * δ ≤ 40 * (k * U ^ 2) := by
    unfold arrivalOpsBound
    have hx := Nat.mul_le_mul (show 2 * k + 8 ≤ 10 * k by omega) hs
    nlinarith
  have hnat : totalOpsBound N k U δ * δ ≤ 64 * (N * k * U ^ 2) := by
    have hx := Nat.mul_le_mul_left N ha
    have hy := Nat.mul_le_mul_right (U ^ 2) (show 1 ≤ N*k from Nat.mul_pos hn hk)
    unfold totalOpsBound
    nlinarith
  unfold paperTimeScale
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

#print axioms spaceScale
#print axioms timeScale
end WangScaling
