import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.OptCardStarts
import Formalization3KonradEsa26Matchin.Analysis.RunPrefix
import Formalization3KonradEsa26Matchin.Analysis.P3
import Formalization3KonradEsa26Matchin.Analysis.HighRound
import Formalization3KonradEsa26Matchin.Analysis.LowRound
import Formalization3KonradEsa26Matchin.Analysis.TerminalWalk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Global double counting for the main approximation proof (main.tex:245-269)

This file assembles the two global counting estimates of the paper.

`gcState Ns r` is the state at the beginning of round `r`
(`Program.run Program.initialState (Ns.take r)`), `gcN Ns r` is the `r`-th
round matching (`Ns.getD r ∅`, equal to `Ns[r]` in range), and the two round
sets `gcHigh`/`gcLow` partition `Finset.range (49n²)` by whether the number of
start-incident edges of `N_r` is large (`|OPT| ≤ 3n·\hat N_r`) or small.

* `high_global` (main.tex:251-260): the number of large rounds is at most
  `36n²`. A truncated potential on `B_out = B(M_out)` grows by at least
  `|OPT|/(6n)` per large round and by at most `6n` per `B_out`-vertex.
* `low_global` (main.tex:262-266): the number of small rounds is at most
  `12n²`. A truncated potential on `A_OPT` (the `cmin` of starts) grows by at
  least `|OPT|/(6n)` per small round (by P3) and by at most `2n` per
  `A_OPT`-vertex.

Both use the contradiction hypothesis `n·|M_out| < (n-1)·|OPT|`, which gives
`|M_out| < |OPT|` (so the paper's `|B_out| ≤ |OPT|` is available for the
arbitrary matching `OPT` of the surface) and makes every prefix fail the
approximation (by cardinal monotonicity, for `cor:approx`).

PAPER: main.tex:245-269.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin
open Formalization3KonradEsa26Matchin.Analysis.PathBound
open scoped BigOperators

set_option autoImplicit false

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The state at the beginning of round `r`: `Program.run Program.initialState (Ns.take r)`.
INTERNAL: names the paper's `(M_r, c_r)` (main.tex:201). -/
noncomputable def gcState (Ns : List (Finset (A × B))) (r : ℕ) :
    Finset (A × B) × (B → ℕ) :=
  Program.run Program.initialState (Ns.take r)

/-- The `r`-th round matching, with `∅` outside the list (equal to `Ns[r]` in
range). INTERNAL: avoids proof arguments in the round sets. -/
noncomputable def gcN (Ns : List (Finset (A × B))) (r : ℕ) : Finset (A × B) :=
  Ns.getD r ∅

/-- `\hat N_r`: the number of `N_r`-edges incident to a start vertex.
INTERNAL: the paper's `|\hat N_r|` (main.tex:250). -/
noncomputable def gcH (OPT : Finset (A × B)) (Ns : List (Finset (A × B))) (r : ℕ) : ℕ :=
  ((gcN Ns r).filter (fun e => e.1 ∈ Starts OPT (gcState Ns r).1)).card

/-- `|B_{<}(\hat N_r)|`: the start-incident `N_r`-edges whose `B`-endpoint has
current cost below `6n`. INTERNAL: main.tex:254. -/
noncomputable def gcBlt (n : ℕ) (OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) : ℕ :=
  (((Bverts ((gcN Ns r).filter (fun e => e.1 ∈ Starts OPT (gcState Ns r).1))).filter
      (fun b => (gcState Ns r).2 b < 6 * n)).card)

/-- `|D_r|`: the low-cost starts (`cmin < 2n`) not matched by `N_r`.
INTERNAL: main.tex:264. -/
noncomputable def gcD (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) : ℕ :=
  (((Starts OPT (gcState Ns r).1).filter
      (fun a => cmin (gcState Ns r).2 E a < 2 * n ∧ a ∉ Averts (gcN Ns r))).card)

/-- The large rounds `r < 49n²` with `|OPT| ≤ 3n·\hat N_r`.
INTERNAL: the formal counterpart of the paper's `X` (main.tex:251). -/
noncomputable def gcHigh (n : ℕ) (OPT : Finset (A × B)) (Ns : List (Finset (A × B))) :
    Finset ℕ :=
  (Finset.range (49 * n ^ 2)).filter (fun r => OPT.card ≤ 3 * n * gcH OPT Ns r)

/-- The small rounds `r < 49n²`, the complement of `gcHigh`.
INTERNAL: the paper's remaining rounds (main.tex:263). -/
noncomputable def gcLow (n : ℕ) (OPT : Finset (A × B)) (Ns : List (Finset (A × B))) :
    Finset ℕ :=
  (Finset.range (49 * n ^ 2)).filter (fun r => ¬ OPT.card ≤ 3 * n * gcH OPT Ns r)

/-- The truncated `B`-potential `Σ_{b ∈ B_out} min(c_r b, 6n)` over `B(M_out)`.
INTERNAL: the potential for `high_global` (main.tex:257). -/
noncomputable def gcP (n : ℕ) (Ns : List (Finset (A × B))) (r : ℕ) : ℤ :=
  Finset.sum (Bverts (Program.runMatching Program.initialState Ns))
    (fun b => (min ((gcState Ns r).2 b) (6 * n) : ℤ))

/-- The truncated `cmin`-potential `Σ_{a ∈ A_OPT} min(cmin_r a, 2n)`.
INTERNAL: the potential for `low_global` (main.tex:265). -/
noncomputable def gcQ (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) : ℤ :=
  Finset.sum (Averts OPT) (fun a => (min (cmin (gcState Ns r).2 E a) (2 * n) : ℤ))

/-- Initial state of the round trace. INTERNAL. -/
theorem gcState_zero (Ns : List (Finset (A × B))) :
    gcState Ns 0 = Program.initialState := by
  simp [gcState, Program.run]

/-- One-round transition of the state trace. INTERNAL. -/
theorem gcState_succ (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    gcState Ns (r + 1) = Program.step (gcState Ns r) Ns[r] :=
  run_take_succ Program.initialState Ns r hr

/-- The round matching equals `Ns[r]` in range. INTERNAL. -/
theorem gcN_eq (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    gcN Ns r = Ns[r] := by
  unfold gcN
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  rfl

/-- Prefix states are reachable. INTERNAL. -/
theorem gcState_reachable (E : Finset (A × B)) (Ns : List (Finset (A × B)))
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r])
    (r : ℕ) (hr : r ≤ Ns.length) :
    Reachable E (gcState Ns r).1 (gcState Ns r).2 :=
  run_reachable_prefix E Ns hmax r hr

/-- The `B`-potential starts at `0`. INTERNAL. -/
theorem gcP_zero (n : ℕ) (Ns : List (Finset (A × B))) : gcP n Ns 0 = 0 := by
  unfold gcP
  apply Finset.sum_eq_zero
  intro b _
  rw [gcState_zero]
  simp [Program.initialState]

/-- One-round expansion of the `B`-potential. INTERNAL. -/
theorem gcP_succ (n : ℕ) (Ns : List (Finset (A × B))) (r : ℕ)
    (hr : r < Ns.length) :
    gcP n Ns (r + 1) =
      Finset.sum (Bverts (Program.runMatching Program.initialState Ns))
        (fun b => (min (stepC (gcState Ns r).2 Ns[r] b) (6 * n) : ℤ)) := by
  unfold gcP
  rw [gcState_succ Ns r hr]
  rfl

/-- The `B`-potential is nondecreasing over a round. INTERNAL. -/
theorem gcP_mono (n : ℕ) (Ns : List (Finset (A × B))) (r : ℕ)
    (hr : r < Ns.length) : gcP n Ns r ≤ gcP n Ns (r + 1) := by
  rw [gcP_succ n Ns r hr]
  unfold gcP
  apply Finset.sum_le_sum
  intro b _
  have h : min ((gcState Ns r).2 b) (6 * n) ≤
      min (stepC (gcState Ns r).2 Ns[r] b) (6 * n) :=
    le_min (le_trans (min_le_left _ _) (stepC_mono _ _ b)) (min_le_right _ _)
  exact_mod_cast h

/-- The `B`-potential is at most `6n` per `B_out`-vertex. INTERNAL. -/
theorem gcP_le (n : ℕ) (Ns : List (Finset (A × B))) (r : ℕ) :
    gcP n Ns r ≤ 6 * (n : ℤ) * ((Bverts (Program.runMatching
      Program.initialState Ns)).card : ℤ) := by
  unfold gcP
  calc Finset.sum (Bverts (Program.runMatching Program.initialState Ns))
        (fun b => (min ((gcState Ns r).2 b) (6 * n) : ℤ))
      ≤ Finset.sum (Bverts (Program.runMatching Program.initialState Ns))
        (fun _ => (6 * (n : ℤ))) := by
        apply Finset.sum_le_sum
        intro b _
        have h : min ((gcState Ns r).2 b) (6 * n) ≤ 6 * n := min_le_right _ _
        exact_mod_cast h
    _ = ((Bverts (Program.runMatching Program.initialState Ns)).card : ℤ) *
          (6 * (n : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 6 * (n : ℤ) * ((Bverts (Program.runMatching
          Program.initialState Ns)).card : ℤ) := by ring

/-- Per-round growth of the `B`-potential is at least `|B_{<}(\hat N_r)|`.
INTERNAL: the high-round potential increment (main.tex:257). -/
theorem gcBlt_le_gcP_step (n : ℕ) (OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    (gcBlt n OPT Ns r : ℤ) ≤ gcP n Ns (r + 1) - gcP n Ns r := by
  classical
  set c := (gcState Ns r).2 with hc
  set Nf := (gcN Ns r).filter (fun e => e.1 ∈ Starts OPT (gcState Ns r).1) with hNf
  set Bhat := Bverts Nf with hBhat
  set Blt := Bhat.filter (fun b => c b < 6 * n) with hBlt
  set Bout := Bverts (Program.runMatching Program.initialState Ns) with hBout
  have hBlteq : gcBlt n OPT Ns r = Blt.card := by
    rw [gcBlt, ← hNf, ← hBhat, ← hBlt]
  -- `Blt ⊆ Bout`.
  have hsub : Blt ⊆ Bout := by
    intro b hb
    rw [hBlt, hBhat, Finset.mem_filter] at hb
    obtain ⟨hbBhat, _⟩ := hb
    rw [Bverts, Finset.mem_image] at hbBhat
    obtain ⟨e, heNf, he2⟩ := hbBhat
    rw [hNf, Finset.mem_filter] at heNf
    obtain ⟨heN, _⟩ := heNf
    have hBgcN : b ∈ Bverts (gcN Ns r) := by
      rw [Bverts, Finset.mem_image]; exact ⟨e, heN, he2⟩
    rw [gcN_eq Ns r hr] at hBgcN
    have hstep : gcState Ns (r + 1) = Program.step (gcState Ns r) Ns[r] :=
      gcState_succ Ns r hr
    have hNsub : (Ns[r] : Finset (A × B)) ⊆ (gcState Ns (r + 1)).1 := by
      rw [hstep]
      intro e' he'
      change e' ∈ stepM (gcState Ns r).1 Ns[r]
      rw [mem_stepM]
      exact Or.inr he'
    have hBsub1 : Bverts (Ns[r]) ⊆ Bverts (gcState Ns (r + 1)).1 := by
      intro x hx
      rw [Bverts, Finset.mem_image] at hx ⊢
      obtain ⟨e', he', he2'⟩ := hx
      exact ⟨e', hNsub he', he2'⟩
    have hBsub2 : Bverts (gcState Ns (r + 1)).1 ⊆ Bout := by
      have hp := Bverts_take_subset_final Ns (r + 1) (Nat.succ_le_of_lt hr)
      simpa [gcState, Program.runMatching, hBout] using hp
    exact hBsub2 (hBsub1 hBgcN)
  -- Every `Blt`-vertex contributes exactly `1`.
  have hinc_one : ∀ b ∈ Blt,
      (min (stepC c Ns[r] b) (6 * n) : ℤ) - (min (c b) (6 * n) : ℤ) = 1 := by
    intro b hb
    rw [hBlt, hBhat, Finset.mem_filter] at hb
    obtain ⟨hbBhat, hclt⟩ := hb
    rw [Bverts, Finset.mem_image] at hbBhat
    obtain ⟨e, heNf, he2⟩ := hbBhat
    rw [hNf, Finset.mem_filter] at heNf
    obtain ⟨heN, _⟩ := heNf
    have hBgcN : b ∈ Bverts (gcN Ns r) := by
      rw [Bverts, Finset.mem_image]; exact ⟨e, heN, he2⟩
    rw [gcN_eq Ns r hr] at hBgcN
    have hstepC : stepC c Ns[r] b = c b + 1 := stepC_eq_of_mem hBgcN
    have hstepCz : ((stepC c Ns[r] b : ℕ) : ℤ) = (c b : ℤ) + 1 := by
      rw [hstepC]; push_cast; ring
    have hcltz : ((c b : ℕ) : ℤ) < 6 * (n : ℤ) := by
      have h := (show ((c b : ℕ) : ℤ) < ((6 * n : ℕ) : ℤ) by exact_mod_cast hclt)
      rwa [show ((6 * n : ℕ) : ℤ) = 6 * (n : ℤ) by push_cast; ring] at h
    rw [hstepCz]
    have h1 : min ((c b : ℤ) + 1) (6 * (n : ℤ)) = (c b : ℤ) + 1 :=
      min_eq_left (by linarith)
    have h0 : min ((c b : ℕ) : ℤ) (6 * (n : ℤ)) = (c b : ℤ) :=
      min_eq_left (le_of_lt hcltz)
    rw [h1, h0]
    ring
  have hsum_eq : gcP n Ns (r + 1) - gcP n Ns r =
      Finset.sum Bout
        (fun b => ((min (stepC c Ns[r] b) (6 * n) : ℤ) - (min (c b) (6 * n) : ℤ))) := by
    rw [gcP_succ n Ns r hr]
    have hcs : (gcState Ns r).2 = c := hc.symm
    rw [hcs]
    unfold gcP
    rw [hcs, ← Finset.sum_sub_distrib]
  have hBltsum : (gcBlt n OPT Ns r : ℤ) = Finset.sum Blt (fun _ => (1 : ℤ)) := by
    rw [hBlteq, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hBltsum, hsum_eq]
  calc Finset.sum Blt (fun _ => (1 : ℤ))
      = Finset.sum Blt
          (fun b => ((min (stepC c Ns[r] b) (6 * n) : ℤ) - (min (c b) (6 * n) : ℤ))) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact (hinc_one b hb).symm
    _ ≤ Finset.sum Bout
          (fun b => ((min (stepC c Ns[r] b) (6 * n) : ℤ) - (min (c b) (6 * n) : ℤ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro b _ _
        have hb' : min (c b) (6 * n) ≤ min (stepC c Ns[r] b) (6 * n) :=
          le_min (le_trans (min_le_left _ _) (stepC_mono c Ns[r] b)) (min_le_right _ _)
        have hcast : (min (c b) (6 * n) : ℤ) ≤ (min (stepC c Ns[r] b) (6 * n) : ℤ) := by
          exact_mod_cast hb'
        linarith

/-- **Large-round bound** (main.tex:251-260): at most `36n²` rounds satisfy
`|OPT| ≤ 3n·\hat N_r`. PAPER: main.tex:251-260. -/
theorem high_global
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (n : ℕ) (hn : 1 ≤ n) (Ns : List (Finset (A × B))) (hlen : 49 * n ^ 2 ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r])
    (hbad : n * (Program.runMatching Program.initialState Ns).card <
      (n - 1) * OPT.card) :
    (gcHigh n OPT Ns).card ≤ 36 * n ^ 2 := by
  classical
  set Bout := Bverts (Program.runMatching Program.initialState Ns) with hBout
  -- Per-large-round bound from the start-counting argument.
  have hper : ∀ r ∈ gcHigh n OPT Ns, OPT.card ≤ 6 * n * gcBlt n OPT Ns r := by
    intro r hr
    simp only [gcHigh, Finset.mem_filter] at hr
    obtain ⟨hrL, hhigh⟩ := hr
    have hrlen : r < Ns.length := lt_of_lt_of_le (Finset.mem_range.mp hrL) hlen
    have hreach : Reachable E (gcState Ns r).1 (gcState Ns r).2 :=
      gcState_reachable E Ns hmax r (le_of_lt hrlen)
    have hNmat : IsMatching (Demand E (gcState Ns r).1 (gcState Ns r).2) (gcN Ns r) := by
      rw [gcN_eq Ns r hrlen]
      exact (hmax r hrlen).1
    have hres := high_round_B_lt_lower hprior E OPT hOPT n hn
      (gcState Ns r).1 (gcState Ns r).2 hreach (gcN Ns r) hNmat hhigh
    simpa [gcBlt] using hres
  have hHighsub : gcHigh n OPT Ns ⊆ Finset.range (49 * n ^ 2) := by
    intro r hr
    simp only [gcHigh, Finset.mem_filter] at hr
    exact hr.1
  -- Telescope the `B`-potential over the large rounds.
  have htelescope : Finset.sum (gcHigh n OPT Ns) (fun r => (gcBlt n OPT Ns r : ℤ))
      ≤ 6 * (n : ℤ) * (Bout.card : ℤ) := by
    have hstep : ∀ r ∈ gcHigh n OPT Ns,
        (gcBlt n OPT Ns r : ℤ) ≤ gcP n Ns (r + 1) - gcP n Ns r := by
      intro r hr
      exact gcBlt_le_gcP_step n OPT Ns r
        (lt_of_lt_of_le (Finset.mem_range.mp (hHighsub hr)) hlen)
    have h1 : Finset.sum (gcHigh n OPT Ns) (fun r => (gcBlt n OPT Ns r : ℤ))
        ≤ Finset.sum (gcHigh n OPT Ns) (fun r => (gcP n Ns (r + 1) - gcP n Ns r)) :=
      Finset.sum_le_sum hstep
    have h2 : Finset.sum (gcHigh n OPT Ns) (fun r => (gcP n Ns (r + 1) - gcP n Ns r))
        ≤ Finset.sum (Finset.range (49 * n ^ 2))
            (fun r => (gcP n Ns (r + 1) - gcP n Ns r)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hHighsub
      intro r hrL _
      exact sub_nonneg.mpr
        (gcP_mono n Ns r (lt_of_lt_of_le (Finset.mem_range.mp hrL) hlen))
    have h3 : Finset.sum (Finset.range (49 * n ^ 2))
          (fun r => (gcP n Ns (r + 1) - gcP n Ns r))
        = gcP n Ns (49 * n ^ 2) - gcP n Ns 0 :=
      Finset.sum_range_sub (gcP n Ns) (49 * n ^ 2)
    rw [h3, gcP_zero, sub_zero] at h2
    have h4 : gcP n Ns (49 * n ^ 2) ≤ 6 * (n : ℤ) * (Bout.card : ℤ) := by
      simpa [hBout] using gcP_le n Ns (49 * n ^ 2)
    exact le_trans h1 (le_trans h2 h4)
  -- Turn the per-round lower bound into `|High| · |OPT| ≤ 6n · Σ|B_lt|`.
  have hsum_le : Finset.sum (gcHigh n OPT Ns) (fun _ => (OPT.card : ℤ))
      ≤ Finset.sum (gcHigh n OPT Ns) (fun r => 6 * (n : ℤ) * (gcBlt n OPT Ns r : ℤ)) := by
    apply Finset.sum_le_sum
    intro r hr
    have hpr := hper r hr
    have hc : ((6 * n * gcBlt n OPT Ns r : ℕ) : ℤ) =
        6 * (n : ℤ) * (gcBlt n OPT Ns r : ℤ) := by push_cast; ring
    rw [← hc]
    exact_mod_cast hpr
  have hsum_const : Finset.sum (gcHigh n OPT Ns) (fun _ => (OPT.card : ℤ)) =
      ((gcHigh n OPT Ns).card : ℤ) * (OPT.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_factor : Finset.sum (gcHigh n OPT Ns)
        (fun r => 6 * (n : ℤ) * (gcBlt n OPT Ns r : ℤ)) =
      6 * (n : ℤ) * Finset.sum (gcHigh n OPT Ns) (fun r => (gcBlt n OPT Ns r : ℤ)) := by
    rw [Finset.mul_sum]
  have hXbound : ((gcHigh n OPT Ns).card : ℤ) * (OPT.card : ℤ) ≤
      36 * (n : ℤ) ^ 2 * (Bout.card : ℤ) := by
    have h1 : ((gcHigh n OPT Ns).card : ℤ) * (OPT.card : ℤ)
        ≤ 6 * (n : ℤ) *
            Finset.sum (gcHigh n OPT Ns) (fun r => (gcBlt n OPT Ns r : ℤ)) := by
      rw [← hsum_const]
      exact le_trans hsum_le (le_of_eq hsum_factor)
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
    have h2 : 6 * (n : ℤ) *
          Finset.sum (gcHigh n OPT Ns) (fun r => (gcBlt n OPT Ns r : ℤ))
        ≤ 6 * (n : ℤ) * (6 * (n : ℤ) * (Bout.card : ℤ)) := by
      apply mul_le_mul_of_nonneg_left htelescope
      nlinarith [hn0]
    have h3 : 6 * (n : ℤ) * (6 * (n : ℤ) * (Bout.card : ℤ))
        = 36 * (n : ℤ) ^ 2 * (Bout.card : ℤ) := by ring
    linarith [h1, h2, h3]
  -- `|B_out| = |M_out| < |OPT|`.
  have hBout_card : (Bout.card : ℤ) =
      ((Program.runMatching Program.initialState Ns).card : ℤ) := by
    have hreachEnd : Reachable E (Program.runMatching Program.initialState Ns)
        (Program.run Program.initialState Ns).2 := by
      have h := run_reachable_prefix E Ns hmax Ns.length (le_refl _)
      rwa [List.take_length] at h
    have hMmatch : IsMatching E (Program.runMatching Program.initialState Ns) :=
      reachable_isMatching hreachEnd
    have hbc := Bverts_card hMmatch.2.2
    rw [hBout]
    exact_mod_cast hbc
  have hMltOPT : (Program.runMatching Program.initialState Ns).card < OPT.card := by
    have hle : (n - 1) * OPT.card ≤ n * OPT.card :=
      Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbad hle)
  have hOPTpos : 0 < OPT.card := by
    by_contra h
    have h0 : OPT.card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hbad
    simp only [Nat.mul_zero] at hbad
    exact absurd hbad (Nat.not_lt_zero _)
  -- Cancellation.
  have hbound : ((gcHigh n OPT Ns).card : ℤ) < 36 * (n : ℤ) ^ 2 := by
    have h1 : ((gcHigh n OPT Ns).card : ℤ) * (OPT.card : ℤ) <
        36 * (n : ℤ) ^ 2 * (OPT.card : ℤ) := by
      calc ((gcHigh n OPT Ns).card : ℤ) * (OPT.card : ℤ)
          ≤ 36 * (n : ℤ) ^ 2 * (Bout.card : ℤ) := hXbound
        _ = 36 * (n : ℤ) ^ 2 *
              ((Program.runMatching Program.initialState Ns).card : ℤ) := by rw [hBout_card]
        _ < 36 * (n : ℤ) ^ 2 * (OPT.card : ℤ) := by
            apply mul_lt_mul_of_pos_left ?_ ?_
            · exact_mod_cast hMltOPT
            · have hn1 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
              positivity
    have hoptz : (0 : ℤ) < (OPT.card : ℤ) := by exact_mod_cast hOPTpos
    nlinarith [h1, hoptz]
  have : (gcHigh n OPT Ns).card < 36 * n ^ 2 := by
    have hcast : ((36 * n ^ 2 : ℕ) : ℤ) = 36 * (n : ℤ) ^ 2 := by push_cast; ring
    rw [← hcast] at hbound
    exact_mod_cast hbound
  exact le_of_lt this

/-- `cmin` of the zero counter is `0`. INTERNAL. -/
theorem cmin_zero (E : Finset (A × B)) (a : A) :
    cmin (fun _ => (0 : ℕ)) E a = 0 := by
  unfold cmin
  split
  · rename_i h
    exact le_antisymm (Finset.inf'_le (fun _ => (0 : ℕ)) h.choose_spec)
      (Finset.le_inf' h _ (fun b _ => le_refl 0))
  · rfl

/-- The `cmin`-potential starts at `0`. INTERNAL. -/
theorem gcQ_zero (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B))) :
    gcQ n E OPT Ns 0 = 0 := by
  unfold gcQ
  apply Finset.sum_eq_zero
  intro a _
  rw [gcState_zero]
  show (min (cmin (fun _ => (0 : ℕ)) E a) (2 * n) : ℤ) = 0
  rw [cmin_zero]
  simp

/-- One-round expansion of the `cmin`-potential. INTERNAL. -/
theorem gcQ_succ (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) (hr : r < Ns.length) :
    gcQ n E OPT Ns (r + 1) =
      Finset.sum (Averts OPT)
        (fun a => (min (cmin (stepC (gcState Ns r).2 Ns[r]) E a) (2 * n) : ℤ)) := by
  unfold gcQ
  rw [gcState_succ Ns r hr]
  rfl

/-- The `cmin`-potential is nondecreasing over a round. INTERNAL. -/
theorem gcQ_mono (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) (hr : r < Ns.length) : gcQ n E OPT Ns r ≤ gcQ n E OPT Ns (r + 1) := by
  rw [gcQ_succ n E OPT Ns r hr]
  unfold gcQ
  apply Finset.sum_le_sum
  intro a _
  have h : min (cmin (gcState Ns r).2 E a) (2 * n) ≤
      min (cmin (stepC (gcState Ns r).2 Ns[r]) E a) (2 * n) :=
    le_min (le_trans (min_le_left _ _)
      (cmin_mono (fun b => stepC_mono (gcState Ns r).2 Ns[r] b) E a)) (min_le_right _ _)
  exact_mod_cast h

/-- The `cmin`-potential is at most `2n` per `A_OPT`-vertex. INTERNAL. -/
theorem gcQ_le (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) (hOPT : IsMatching E OPT) :
    gcQ n E OPT Ns r ≤ 2 * (n : ℤ) * (OPT.card : ℤ) := by
  unfold gcQ
  have hcard : (Averts OPT).card = OPT.card := Averts_card hOPT.2.1
  calc Finset.sum (Averts OPT)
        (fun a => (min (cmin (gcState Ns r).2 E a) (2 * n) : ℤ))
      ≤ Finset.sum (Averts OPT) (fun _ => (2 * (n : ℤ))) := by
        apply Finset.sum_le_sum
        intro a _
        have h : min (cmin (gcState Ns r).2 E a) (2 * n) ≤ 2 * n := min_le_right _ _
        exact_mod_cast h
    _ = ((Averts OPT).card : ℤ) * (2 * (n : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (n : ℤ) * (OPT.card : ℤ) := by rw [hcard]; ring

/-- Per-round growth of the `cmin`-potential is at least `|D_r|`. INTERNAL:
the small-round potential increment, using P3 (main.tex:264-265). -/
theorem gcD_le_gcQ_step (n : ℕ) (E OPT : Finset (A × B)) (Ns : List (Finset (A × B)))
    (r : ℕ) (hr : r < Ns.length) (hOPT : IsMatching E OPT)
    (hmax : ∀ (s : ℕ) (hs : s < Ns.length),
      IsMaximalIn (Demand E (gcState Ns s).1 (gcState Ns s).2) Ns[s]) :
    (gcD n E OPT Ns r : ℤ) ≤ gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r := by
  classical
  set c := (gcState Ns r).2 with hc
  set M := (gcState Ns r).1 with hM
  set Dset := (Starts OPT M).filter
    (fun a => cmin c E a < 2 * n ∧ a ∉ Averts (gcN Ns r)) with hDset
  set Aopt := Averts OPT with hAopt
  have hDeq : gcD n E OPT Ns r = Dset.card := by
    rw [gcD, ← hDset]
  have hDsub : Dset ⊆ Aopt := by
    intro a ha
    rw [hDset, Finset.mem_filter] at ha
    obtain ⟨haStarts, _⟩ := ha
    rw [hAopt]
    exact (Finset.mem_sdiff.mp
      (starts_subset_Averts_sdiff (OPT := OPT) (M := M) haStarts)).1
  have hinc_one : ∀ a ∈ Dset, (1 : ℤ) ≤
      (min ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) (2 * (n : ℤ))) -
        (min ((cmin c E a : ℕ) : ℤ) (2 * (n : ℤ))) := by
    intro a ha
    rw [hDset, Finset.mem_filter] at ha
    obtain ⟨haStarts, hrest⟩ := ha
    obtain ⟨hclt, haN⟩ := hrest
    have hmem := Finset.mem_sdiff.mp
      (starts_subset_Averts_sdiff (OPT := OPT) (M := M) haStarts)
    have haM : a ∉ Averts M := hmem.2
    have haA : a ∈ Averts OPT := hmem.1
    rw [Averts, Finset.mem_image] at haA
    obtain ⟨e, heOPT, he1⟩ := haA
    obtain ⟨a', b'⟩ := e
    simp only [Prod.fst] at he1
    have hne : ∃ b, (a, b) ∈ E := by
      refine ⟨b', ?_⟩
      rw [← he1]
      exact hOPT.1 heOPT
    have haN' : a ∉ Averts Ns[r] := by
      rw [← gcN_eq Ns r hr]; exact haN
    have hp3 := cmin_stepC_ge_of_maximal_unmatched (hmax r hr) haM haN' hne
    have hcltz : ((cmin c E a : ℕ) : ℤ) < 2 * (n : ℤ) := by
      have h := (show ((cmin c E a : ℕ) : ℤ) < ((2 * n : ℕ) : ℤ) by exact_mod_cast hclt)
      rwa [show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring] at h
    have hmin0 : min ((cmin c E a : ℕ) : ℤ) (2 * (n : ℤ)) = (cmin c E a : ℤ) :=
      min_eq_left (le_of_lt hcltz)
    have hmin1 : (cmin c E a : ℤ) + 1 ≤
        min ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) (2 * (n : ℤ)) := by
      apply le_min
      · have := hp3
        push_cast
        linarith
      · have h2 : (cmin c E a : ℤ) + 1 ≤ 2 * (n : ℤ) := by
          have : cmin c E a + 1 ≤ 2 * n := by omega
          exact_mod_cast this
        linarith
    rw [hmin0]
    linarith
  have hsum_eq : gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r =
      Finset.sum Aopt (fun a =>
        ((min ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) (2 * (n : ℤ))) -
          (min ((cmin c E a : ℕ) : ℤ) (2 * (n : ℤ))))) := by
    rw [gcQ_succ n E OPT Ns r hr]
    have hcs : (gcState Ns r).2 = c := hc.symm
    unfold gcQ
    rw [hcs, hAopt, ← Finset.sum_sub_distrib]
  have hDsum : (gcD n E OPT Ns r : ℤ) = Finset.sum Dset (fun _ => (1 : ℤ)) := by
    rw [hDeq, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hDsum, hsum_eq]
  calc Finset.sum Dset (fun _ => (1 : ℤ))
      ≤ Finset.sum Dset (fun a =>
          ((min ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) (2 * (n : ℤ))) -
            (min ((cmin c E a : ℕ) : ℤ) (2 * (n : ℤ))))) :=
        Finset.sum_le_sum (fun a ha => hinc_one a ha)
    _ ≤ Finset.sum Aopt (fun a =>
          ((min ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) (2 * (n : ℤ))) -
            (min ((cmin c E a : ℕ) : ℤ) (2 * (n : ℤ))))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hDsub
        intro a _ _
        have hmono : cmin c E a ≤ cmin (stepC c Ns[r]) E a :=
          cmin_mono (fun b => stepC_mono c Ns[r] b) E a
        have hcast : ((cmin c E a : ℕ) : ℤ) ≤ ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) := by
          exact_mod_cast hmono
        have hmin : min ((cmin c E a : ℕ) : ℤ) (2 * (n : ℤ)) ≤
            min ((cmin (stepC c Ns[r]) E a : ℕ) : ℤ) (2 * (n : ℤ)) :=
          le_min (le_trans (min_le_left _ _) hcast) (min_le_right _ _)
        linarith

/-- From the contradiction hypothesis, the final matching and every smaller
prefix fail the approximation. INTERNAL: turns `n·|M_out| < (n-1)·|OPT|` into
the real negation used by `cor:approx`. -/
theorem notApprox_of_hbad (n : ℕ) (hn : 1 ≤ n) (o mOut m r : ℕ)
    (hbad : n * mOut < (n - 1) * o) (hle : m ≤ mOut) :
    ¬ ((1 - (1 : ℝ) / (n : ℝ)) * (o : ℝ) ≤ (m : ℝ)) := by
  intro happ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    norm_num
  have hbadR : (n : ℝ) * (mOut : ℝ) < (((n - 1 : ℕ) : ℝ)) * (o : ℝ) := by
    exact_mod_cast hbad
  rw [hnm1] at hbadR
  have hleR : (m : ℝ) ≤ (mOut : ℝ) := by exact_mod_cast hle
  have h1 : (n : ℝ) * ((1 - 1 / (n : ℝ)) * (o : ℝ)) ≤ (n : ℝ) * (mOut : ℝ) :=
    mul_le_mul_of_nonneg_left (le_trans happ hleR) (le_of_lt hnR)
  have hcoef : (n : ℝ) * (1 - 1 / (n : ℝ)) = (n : ℝ) - 1 := by
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp
  have hkey : ((n : ℝ) - 1) * (o : ℝ) ≤ (n : ℝ) * (mOut : ℝ) := by
    nlinarith [h1, hcoef]
  linarith [hbadR, hkey]

/-- **Small-round bound** (main.tex:262-266): at most `12n²` rounds satisfy
`3n·\hat N_r < |OPT|`. PAPER: main.tex:262-266. -/
theorem low_global
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (n : ℕ) (hn : 1 ≤ n) (Ns : List (Finset (A × B))) (hlen : 49 * n ^ 2 ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r])
    (hbad : n * (Program.runMatching Program.initialState Ns).card <
      (n - 1) * OPT.card) :
    (gcLow n OPT Ns).card ≤ 12 * n ^ 2 := by
  classical
  have hmax' : ∀ (s : ℕ) (hs : s < Ns.length),
      IsMaximalIn (Demand E (gcState Ns s).1 (gcState Ns s).2) Ns[s] := by
    intro s hs
    simpa [gcState] using hmax s hs
  have hOPTpos : 0 < OPT.card := by
    by_contra h
    have h0 : OPT.card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hbad
    simp only [Nat.mul_zero] at hbad
    exact absurd hbad (Nat.not_lt_zero _)
  -- Per-small-round bound from `cor:approx`.
  have hper : ∀ r ∈ gcLow n OPT Ns, OPT.card ≤ 6 * n * gcD n E OPT Ns r := by
    intro r hr
    simp only [gcLow, Finset.mem_filter] at hr
    obtain ⟨hrL, hlow⟩ := hr
    have hrlen : r < Ns.length := lt_of_lt_of_le (Finset.mem_range.mp hrL) hlen
    have hreach : Reachable E (gcState Ns r).1 (gcState Ns r).2 :=
      gcState_reachable E Ns hmax r (le_of_lt hrlen)
    have hNmax : IsMaximalIn (Demand E (gcState Ns r).1 (gcState Ns r).2) (gcN Ns r) := by
      rw [gcN_eq Ns r hrlen]
      exact hmax' r hrlen
    have hle : (gcState Ns r).1.card ≤
        (Program.runMatching Program.initialState Ns).card := by
      rw [show (gcState Ns r).1 =
        Program.runMatching Program.initialState (Ns.take r) from rfl]
      exact runMatching_card_mono_take E Ns hmax r (le_of_lt hrlen)
    have hnotApprox : ¬ ((1 - (1 : ℝ) / (n : ℝ)) * (OPT.card : ℝ) ≤
        ((gcState Ns r).1.card : ℝ)) :=
      notApprox_of_hbad n hn OPT.card
        (Program.runMatching Program.initialState Ns).card (gcState Ns r).1.card r hbad hle
    have hlowlt : 3 * n * ((gcN Ns r).filter
        (fun e => e.1 ∈ Starts OPT (gcState Ns r).1)).card < OPT.card := by
      have h := Nat.lt_of_not_le hlow
      simpa [gcH] using h
    have hres := low_round_bad_lower hprior E OPT hOPT n hn
      (gcState Ns r).1 (gcState Ns r).2 hreach (gcN Ns r) hNmax.1 hnotApprox hlowlt
    simpa [gcD] using hres
  have hLowsub : gcLow n OPT Ns ⊆ Finset.range (49 * n ^ 2) := by
    intro r hr
    simp only [gcLow, Finset.mem_filter] at hr
    exact hr.1
  -- Telescope the `cmin`-potential over the small rounds.
  have htelescope : Finset.sum (gcLow n OPT Ns) (fun r => (gcD n E OPT Ns r : ℤ))
      ≤ 2 * (n : ℤ) * (OPT.card : ℤ) := by
    have hstep : ∀ r ∈ gcLow n OPT Ns,
        (gcD n E OPT Ns r : ℤ) ≤ gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r := by
      intro r hr
      exact gcD_le_gcQ_step n E OPT Ns r
        (lt_of_lt_of_le (Finset.mem_range.mp (hLowsub hr)) hlen) hOPT hmax'
    have h1 : Finset.sum (gcLow n OPT Ns) (fun r => (gcD n E OPT Ns r : ℤ))
        ≤ Finset.sum (gcLow n OPT Ns) (fun r => (gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r)) :=
      Finset.sum_le_sum hstep
    have h2 : Finset.sum (gcLow n OPT Ns) (fun r => (gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r))
        ≤ Finset.sum (Finset.range (49 * n ^ 2))
            (fun r => (gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hLowsub
      intro r hrL _
      exact sub_nonneg.mpr
        (gcQ_mono n E OPT Ns r (lt_of_lt_of_le (Finset.mem_range.mp hrL) hlen))
    have h3 : Finset.sum (Finset.range (49 * n ^ 2))
          (fun r => (gcQ n E OPT Ns (r + 1) - gcQ n E OPT Ns r))
        = gcQ n E OPT Ns (49 * n ^ 2) - gcQ n E OPT Ns 0 :=
      Finset.sum_range_sub (gcQ n E OPT Ns) (49 * n ^ 2)
    rw [h3, gcQ_zero, sub_zero] at h2
    exact le_trans h1 (le_trans h2 (gcQ_le n E OPT Ns (49 * n ^ 2) hOPT))
  -- Turn the per-round bound into `|Low| · |OPT| ≤ 6n · Σ|D_r|`.
  have hsum_le : Finset.sum (gcLow n OPT Ns) (fun _ => (OPT.card : ℤ))
      ≤ Finset.sum (gcLow n OPT Ns) (fun r => 6 * (n : ℤ) * (gcD n E OPT Ns r : ℤ)) := by
    apply Finset.sum_le_sum
    intro r hr
    have hpr := hper r hr
    have hc : ((6 * n * gcD n E OPT Ns r : ℕ) : ℤ) =
        6 * (n : ℤ) * (gcD n E OPT Ns r : ℤ) := by push_cast; ring
    rw [← hc]
    exact_mod_cast hpr
  have hsum_const : Finset.sum (gcLow n OPT Ns) (fun _ => (OPT.card : ℤ)) =
      ((gcLow n OPT Ns).card : ℤ) * (OPT.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_factor : Finset.sum (gcLow n OPT Ns)
        (fun r => 6 * (n : ℤ) * (gcD n E OPT Ns r : ℤ)) =
      6 * (n : ℤ) * Finset.sum (gcLow n OPT Ns) (fun r => (gcD n E OPT Ns r : ℤ)) := by
    rw [Finset.mul_sum]
  have hYbound : ((gcLow n OPT Ns).card : ℤ) * (OPT.card : ℤ) ≤
      12 * (n : ℤ) ^ 2 * (OPT.card : ℤ) := by
    have h1 : ((gcLow n OPT Ns).card : ℤ) * (OPT.card : ℤ)
        ≤ 6 * (n : ℤ) *
            Finset.sum (gcLow n OPT Ns) (fun r => (gcD n E OPT Ns r : ℤ)) := by
      rw [← hsum_const]
      exact le_trans hsum_le (le_of_eq hsum_factor)
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
    have h2 : 6 * (n : ℤ) *
          Finset.sum (gcLow n OPT Ns) (fun r => (gcD n E OPT Ns r : ℤ))
        ≤ 6 * (n : ℤ) * (2 * (n : ℤ) * (OPT.card : ℤ)) := by
      apply mul_le_mul_of_nonneg_left htelescope
      nlinarith [hn0]
    have h3 : 6 * (n : ℤ) * (2 * (n : ℤ) * (OPT.card : ℤ))
        = 12 * (n : ℤ) ^ 2 * (OPT.card : ℤ) := by ring
    linarith [h1, h2, h3]
  have hbound : ((gcLow n OPT Ns).card : ℤ) ≤ 12 * (n : ℤ) ^ 2 := by
    have hoptz : (0 : ℤ) < (OPT.card : ℤ) := by exact_mod_cast hOPTpos
    nlinarith [hYbound, hoptz]
  have : (gcLow n OPT Ns).card ≤ 12 * n ^ 2 := by
    have hcast : ((12 * n ^ 2 : ℕ) : ℤ) = 12 * (n : ℤ) ^ 2 := by push_cast; ring
    rw [← hcast] at hbound
    exact_mod_cast hbound
  exact this

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `high_global` and `low_global` by the two truncated potentials
  `gcP` (on `B(M_out)`) and `gcQ` (on `A_OPT`), telescoped over
  `Finset.range (49n²)`; the per-round increments come from
  `gcBlt_le_gcP_step` and `gcD_le_gcQ_step` (P3), and the contradiction splits
  the `49n²` rounds into `≤36n²` large and `≤12n²` small ones.
-/
