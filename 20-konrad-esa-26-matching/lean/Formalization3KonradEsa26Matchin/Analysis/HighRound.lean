import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.OptCardStarts
import Formalization3KonradEsa26Matchin.Analysis.RunPrefix
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The large-round counting estimate (main.tex:251-260)

This file proves the per-round estimate behind `eqn:391`: in a round where the
number `\hat N_r` of `N_r`-edges incident to a start vertex is large
(`|OPT| ≤ 3n·\hat N_r`, the integral form of `|\hat N_r| ≥ |OPT|/(3n)`), the
number of `N_r`-edges whose `B`-endpoint has current cost below `6n` is at least
`|OPT|/(6n)`.

The proof partitions the `B`-endpoints of the start-filtered `N_r` into
`B_{<}` (cost below `6n`) and `B_{≥}` (cost at least `6n`). Counting-clause
(`lem:aug_path_length_count_bound`) at `k = 6n` bounds `B_{≥}` by the number of
starts with `cmin ≥ 6n`, hence `6n·|B_{≥}| ≤ |OPT|`. Combining with the large
round hypothesis gives `|OPT| ≤ 6n·|B_{<}|`.

The paper's real-`ε` thresholds `6/ε` are replaced by the integer `6n` as the
surface fixes `ε = 1/n`. No maximum-`OPT` assumption is used; only `IsMatching`.

PAPER: main.tex:251-260.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin

set_option autoImplicit false

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The per-large-round estimate: if `|OPT| ≤ 3n·\hat N` where `\hat N` is the
number of `N`-edges from a start vertex, then at least `|OPT|/(6n)` of their
`B`-endpoints have cost `< 6n`, in the integral form `|OPT| ≤ 6n·|B_{<}|`.
PAPER: main.tex:251-260. -/
theorem high_round_B_lt_lower
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (n : ℕ) (hn : 1 ≤ n) (M : Finset (A × B)) (c : B → ℕ)
    (hReach : Reachable E M c) (N : Finset (A × B))
    (hN : IsMatching (Demand E M c) N)
    (hhigh : OPT.card ≤ 3 * n * ((N.filter (fun e => e.1 ∈ Starts OPT M)).card)) :
    OPT.card ≤
      6 * n *
        (((Bverts (N.filter (fun e => e.1 ∈ Starts OPT M))).filter
          (fun b => c b < 6 * n)).card) := by
  classical
  set Nf := N.filter (fun e => e.1 ∈ Starts OPT M) with hNfdef
  set Bhat := Bverts Nf with hBhat
  set Bge := Bhat.filter (fun b => 6 * n ≤ c b) with hBge
  set Blt := Bhat.filter (fun b => c b < 6 * n) with hBlt
  set Cheight := (Starts OPT M).filter (fun a => 6 * n ≤ cmin c E a) with hCheight
  -- `Nf` inherits the matching structure of `N`.
  have hNf_sub_N : Nf ⊆ N := Finset.filter_subset _ _
  have hNf_funA : ∀ a b b', (a, b) ∈ Nf → (a, b') ∈ Nf → b = b' :=
    fun a b b' h1 h2 => hN.2.1 a b b' (hNf_sub_N h1) (hNf_sub_N h2)
  have hNf_injB : ∀ a a' b, (a, b) ∈ Nf → (a', b) ∈ Nf → a = a' :=
    fun a a' b h1 h2 => hN.2.2 a a' b (hNf_sub_N h1) (hNf_sub_N h2)
  have hBhat_card : Bhat.card = Nf.card := Bverts_card hNf_injB
  have hhigh' : OPT.card ≤ 3 * n * Bhat.card := by
    rw [← hBhat_card] at hhigh; exact hhigh
  -- Partition `Bhat` at the threshold `6n`.
  have hsplit : Bhat.card = Bge.card + Blt.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Bhat) (fun b => 6 * n ≤ c b)
    have hnot : Bhat.filter (fun b => ¬ 6 * n ≤ c b) = Blt := by
      rw [hBlt]
      apply Finset.filter_congr
      intro b _
      rw [not_le]
    rw [hnot, ← hBge] at h
    exact h.symm
  -- The counting clause at `k = 6n`.
  have hcnt := lem_aug_path_length_count_bound hprior E OPT hOPT M c hReach (6 * n)
  have hcnt' : (6 * n + 1) * Cheight.card ≤ OPT.card := by
    simpa [hCheight] using hcnt
  have hcnt6 : 6 * n * Cheight.card ≤ OPT.card := by
    have hle : 6 * n ≤ 6 * n + 1 := Nat.le_succ _
    exact le_trans (Nat.mul_le_mul_right Cheight.card hle) hcnt'
  -- `Bge` injects into the high-cost starts.
  set Nge := Nf.filter (fun e => 6 * n ≤ c e.2) with hNge
  have hNge_sub_Nf : Nge ⊆ Nf := Finset.filter_subset _ _
  have hNge_funA : ∀ a b b', (a, b) ∈ Nge → (a, b') ∈ Nge → b = b' :=
    fun a b b' h1 h2 => hNf_funA a b b' (hNge_sub_Nf h1) (hNge_sub_Nf h2)
  have hNge_injB : ∀ a a' b, (a, b) ∈ Nge → (a', b) ∈ Nge → a = a' :=
    fun a a' b h1 h2 => hNf_injB a a' b (hNge_sub_Nf h1) (hNge_sub_Nf h2)
  have hBverts_Nge : Bverts Nge = Bge := by
    rw [hBge, hBhat, hNge]
    ext b
    simp only [Bverts, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨e, ⟨heNf, hce⟩, he2⟩
      exact ⟨⟨e, heNf, he2⟩, by rw [← he2]; exact hce⟩
    · rintro ⟨⟨e, heNf, he2⟩, hcb⟩
      exact ⟨e, ⟨heNf, by rw [he2]; exact hcb⟩, he2⟩
  have hNge_card_eq : Nge.card = Bge.card := by
    rw [← hBverts_Nge]
    exact (Bverts_card hNge_injB).symm
  have hBge_le_Cheight : Bge.card ≤ Cheight.card := by
    have hAv_sub : Averts Nge ⊆ Cheight := by
      intro a ha
      rw [Averts, Finset.mem_image] at ha
      obtain ⟨e, heNge, he1⟩ := ha
      rw [hCheight, Finset.mem_filter]
      have heNf : e ∈ Nf := hNge_sub_Nf heNge
      have heStart : e.1 ∈ Starts OPT M := (Finset.mem_filter.mp heNf).2
      have heN : e ∈ N := hNf_sub_N heNf
      have hdem : e ∈ Demand E M c := hN.1 heN
      have hcmeq : c e.2 = cmin c E e.1 :=
        Formalization3KonradEsa26Matchin.Analysis.PathBound.demand_c_eq_cmin hdem
      have hge : 6 * n ≤ c e.2 := (Finset.mem_filter.mp heNge).2
      refine ⟨?_, ?_⟩
      · rw [← he1]; exact heStart
      · rw [← he1, ← hcmeq]; exact hge
    have hAv_card : (Averts Nge).card = Nge.card := Averts_card hNge_funA
    calc Bge.card = Nge.card := hNge_card_eq.symm
      _ = (Averts Nge).card := hAv_card.symm
      _ ≤ Cheight.card := Finset.card_le_card hAv_sub
  have hBge_bound : 6 * n * Bge.card ≤ OPT.card := by
    have hle : 6 * n * Bge.card ≤ 6 * n * Cheight.card :=
      Nat.mul_le_mul_left (6 * n) hBge_le_Cheight
    exact le_trans hle hcnt6
  have harith : OPT.card ≤ 6 * n * Blt.card := by
    nlinarith [hhigh', hBge_bound, hsplit]
  rw [hBlt, hBhat, hNfdef] at harith
  exact harith

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `high_round_B_lt_lower`: split the start-incident `N`-edges at
  `6n`, bound the high-cost half by the counting clause at `k = 6n`, and finish
  with `nlinarith` after the `Bverts`/`Averts` cardinal identities.
-/
