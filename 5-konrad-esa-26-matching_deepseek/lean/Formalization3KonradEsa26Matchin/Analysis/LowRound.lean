import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.OptCardStarts
import Formalization3KonradEsa26Matchin.Analysis.RunPrefix
import Formalization3KonradEsa26Matchin.Analysis.P3
import Formalization3KonradEsa26Matchin.Analysis.CorApproxProof

/-!
# The small-round counting estimate (main.tex:262-264)

This file proves the per-round estimate behind `eqn:555`. Suppose the final
matching fails the approximation (`M` is not `(1 - 1/n)`-approximate) and the
number `\hat N` of `N`-edges from a start vertex is small (`3n·\hat N < |OPT|`,
the integral form of `|\hat N| < |OPT|/(3n)`). Then more than `|OPT|/(6n)`
start vertices remain unmatched by `N` with `cmin < 2n`, in the integral form
`|OPT| ≤ 6n·|D|` with `D` the set of low-cost starts not covered by `N`.

The proof applies `cor:approx` contrapositively at `ε = 1/n`: failing the
approximation yields `|OPT| < 2n·C` low-cost starts. Subtracting the at most
`\hat N` starts covered by `N` leaves `|OPT| ≤ 6n·|D|`.

No maximality of `N` is used here; only the matching structure for the identity
`\hat N = |Starts ∩ A(N)|`. P3 is needed in the surrounding sum over rounds to
turn the count of `D`-vertices into increments of `cmin`.

PAPER: main.tex:262-264 (with `cor:approx` at main.tex:231-239).
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin

set_option autoImplicit false

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The start-filtered edges of a matching `N` have the same cardinality as the
start vertices covered by `N`. INTERNAL: uses injectivity of the `A`-endpoint
of a matching. -/
theorem card_filter_starts_N_eq (OPT M N : Finset (A × B))
    (hNfun : ∀ a b b', (a, b) ∈ N → (a, b') ∈ N → b = b') :
    (N.filter (fun e => e.1 ∈ Starts OPT M)).card =
      ((Starts OPT M).filter (fun a => a ∈ Averts N)).card := by
  classical
  set Hl := N.filter (fun e => e.1 ∈ Starts OPT M) with hHl
  have hinj : Set.InjOn Prod.fst (Hl : Set (A × B)) := by
    intro e1 he1 e2 he2 h
    obtain ⟨a1, b1⟩ := e1
    obtain ⟨a2, b2⟩ := e2
    simp only [Prod.fst] at h
    subst h
    have hb : b1 = b2 :=
      hNfun a1 b1 b2 (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1
    rw [hb]
  have hcard : (Hl.image Prod.fst).card = Hl.card :=
    Finset.card_image_of_injOn hinj
  have himg : Hl.image Prod.fst =
      (Starts OPT M).filter (fun a => a ∈ Averts N) := by
    ext a
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, heHl, he1⟩
      rw [hHl, Finset.mem_filter] at heHl
      obtain ⟨heN, heS⟩ := heHl
      refine ⟨?_, ?_⟩
      · have hae : a = e.1 := he1.symm
        rw [hae]; exact heS
      · rw [Averts, Finset.mem_image]
        exact ⟨e, heN, he1⟩
    · rintro ⟨haS, haAv⟩
      rw [Averts, Finset.mem_image] at haAv
      obtain ⟨e, heN, he1⟩ := haAv
      refine ⟨e, ?_, he1⟩
      rw [hHl, Finset.mem_filter]
      refine ⟨heN, ?_⟩
      have hae : a = e.1 := he1.symm
      rw [← hae]; exact haS
  rw [← hcard, himg]

/-- The per-small-round estimate. If `M` is not a `(1 - 1/n)`-approximation and
`|N|` restricted to starts is small, then the low-cost starts not matched by
`N` number at least `|OPT|/(6n)`. PAPER: main.tex:262-264. -/
theorem low_round_bad_lower
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (n : ℕ) (hn : 1 ≤ n) (M : Finset (A × B)) (c : B → ℕ)
    (hReach : Reachable E M c) (N : Finset (A × B))
    (hN : IsMatching (Demand E M c) N)
    (hnotApprox : ¬ ((1 - (1 : ℝ) / (n : ℝ)) * (OPT.card : ℝ) ≤ (M.card : ℝ)))
    (hlow : 3 * n * ((N.filter (fun e => e.1 ∈ Starts OPT M)).card) < OPT.card) :
    OPT.card ≤
      6 * n *
        (((Starts OPT M).filter
          (fun a => cmin c E a < 2 * n ∧ a ∉ Averts N)).card) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  set C := ((Starts OPT M).filter (fun a => cmin c E a < 2 * n)).card with hC
  set D := ((Starts OPT M).filter
    (fun a => cmin c E a < 2 * n ∧ a ∉ Averts N)).card with hD
  set Eset := ((Starts OPT M).filter
    (fun a => cmin c E a < 2 * n ∧ a ∈ Averts N)).card with hEset
  set H := (N.filter (fun e => e.1 ∈ Starts OPT M)).card with hH
  -- `cor:approx` at `ε = 1/n`, expressed on the natural filter.
  have hflt : (Starts OPT M).filter (fun a => (cmin c E a : ℝ) < 2 / (1 / (n : ℝ)))
      = (Starts OPT M).filter (fun a => cmin c E a < 2 * n) := by
    apply Finset.filter_congr
    intro a _
    have h2 : (2 : ℝ) / (1 / (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [h2, Nat.cast_lt]
  have hCreal : (1 / (n : ℝ)) / 2 * (OPT.card : ℝ) < (C : ℝ) := by
    by_contra hle
    have hle' : (C : ℝ) ≤ (1 / (n : ℝ)) / 2 * (OPT.card : ℝ) := le_of_not_gt hle
    have hcount :
        (((Starts OPT M).filter
          (fun a => (cmin c E a : ℝ) < 2 / (1 / (n : ℝ)))).card : ℝ)
          ≤ (1 / (n : ℝ)) / 2 * (OPT.card : ℝ) := by
      rw [hflt, ← hC]
      exact hle'
    exact hnotApprox (corApprox hprior E OPT hOPT M c hReach (1 / (n : ℝ)) hε hcount)
  have hnat : OPT.card < 2 * n * C := by
    have hpos : (OPT.card : ℝ) < (((2 * n * C : ℕ)) : ℝ) := by
      have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hCreal h2n
      have heq : 2 * (n : ℝ) * ((1 / (n : ℝ)) / 2 * (OPT.card : ℝ)) = (OPT.card : ℝ) := by
        field_simp
      rw [heq] at hmul
      have hcast : (((2 * n * C : ℕ)) : ℝ) = 2 * (n : ℝ) * (C : ℝ) := by
        push_cast
        ring
      rwa [hcast]
    exact_mod_cast hpos
  -- Split `C` into the starts covered and not covered by `N`.
  have hCsplit : C = D + Eset := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Starts OPT M).filter (fun a => cmin c E a < 2 * n))
      (fun a => a ∉ Averts N)
    have h1 : ((Starts OPT M).filter (fun a => cmin c E a < 2 * n)).filter
          (fun a => a ∉ Averts N)
        = (Starts OPT M).filter (fun a => cmin c E a < 2 * n ∧ a ∉ Averts N) := by
      rw [Finset.filter_filter]
    have h2 : ((Starts OPT M).filter (fun a => cmin c E a < 2 * n)).filter
          (fun a => ¬ a ∉ Averts N)
        = (Starts OPT M).filter (fun a => cmin c E a < 2 * n ∧ a ∈ Averts N) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro a _
      simp
    rw [h1, h2, ← hD, ← hEset, ← hC] at h
    exact h.symm
  -- The starts covered by `N` are exactly the start-filtered edges of `N`.
  have hId : H = ((Starts OPT M).filter (fun a => a ∈ Averts N)).card := by
    rw [hH]
    exact card_filter_starts_N_eq OPT M N hN.2.1
  have hEset_le_H : Eset ≤ H := by
    have hsub : (Starts OPT M).filter
          (fun a => cmin c E a < 2 * n ∧ a ∈ Averts N)
        ⊆ (Starts OPT M).filter (fun a => a ∈ Averts N) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.2⟩
    have hle := Finset.card_le_card hsub
    rw [← hEset, ← hId] at hle
    exact hle
  have hlowH : 3 * n * H < OPT.card := by
    rw [hH]; exact hlow
  have hDge : C - H ≤ D := by
    rw [Nat.sub_le_iff_le_add]
    calc C = D + Eset := hCsplit
      _ ≤ D + H := Nat.add_le_add_left hEset_le_H D
  have hHC : H ≤ C := by nlinarith [hnat, hlowH]
  have hhc : C = (C - H) + H := (Nat.sub_add_cancel hHC).symm
  have hfinal : OPT.card ≤ 6 * n * D := by
    nlinarith [hnat, hlowH, hhc, hDge]
  exact hfinal

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `card_filter_starts_N_eq` and `low_round_bad_lower`: contrapositive
  of `cor:approx` at `ε = 1/n` gives `|OPT| < 2n·C`, the start-covered count `H`
  is subtracted on the natural filter, and `nlinarith` yields `|OPT| ≤ 6n·|D|`.
-/
