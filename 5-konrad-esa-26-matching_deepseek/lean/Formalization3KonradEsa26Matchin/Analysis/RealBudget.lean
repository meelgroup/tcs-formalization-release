import Formalization3KonradEsa26Matchin.Analysis.GlobalCount
import Formalization3KonradEsa26Matchin.Analysis.CorApproxProof
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The exact `49/ε²` round budget

The reciprocal-integer theorem `runMatching_card_approx` and its real
specialization `runMatching_card_approx_real` use the integer thresholds
`2n`, `6n`.  Here the phase-growth estimates are redone directly at the real
thresholds `2/ε` and `6/ε`, so the paper's budget `49/ε²` is not inflated by a
global rounding of `1/ε`.

The only rounding left is local: the counters are `ℕ`-valued, so the high
threshold is `⌈6/ε⌉` and the low threshold is `⌈2/ε⌉`.  Using the strict
contradiction hypothesis `|M_out| < (1-ε)·|OPT|` in the high potential gives

`#high < (6/ε)·⌈6/ε⌉·(1-ε)`,

and the low potential gives

`#low < (6/ε)·⌈2/ε⌉`.

Since `⌈6/ε⌉ ≤ 6/ε + 1` and `⌈2/ε⌉ ≤ 2/ε + 1`, the two bounds sum to at most
`48/ε² - 24/ε - 6 < 49/ε²`.  Thus `⌊49/ε²⌋` rounds already force the
approximation, and any list of length at least `49/ε²` can be truncated to its
`⌊49/ε²⌋`-round prefix.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin
open Formalization3KonradEsa26Matchin.Analysis.PathBound

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-! ## A generic truncated potential -/

/-- The truncated sum `Σ_{i ∈ S} min(g i, cap)`, valued in `ℤ`. -/
noncomputable def rbTrunc {ι : Type*} (S : Finset ι) (g : ι → ℕ) (cap : ℕ) : ℤ :=
  Finset.sum S (fun i => (min (g i) cap : ℤ))

/-- The truncated potential is at most `cap` per vertex of `S`. -/
theorem rbTrunc_le {ι : Type*} (S : Finset ι) (g : ι → ℕ) (cap : ℕ) :
    rbTrunc S g cap ≤ (cap : ℤ) * (S.card : ℤ) := by
  unfold rbTrunc
  calc Finset.sum S (fun i => (min (g i) cap : ℤ))
      ≤ Finset.sum S (fun _ => (cap : ℤ)) := by
        apply Finset.sum_le_sum
        intro i _
        have h : min (g i) cap ≤ cap := min_le_right _ _
        exact_mod_cast h
    _ = (S.card : ℤ) * (cap : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (cap : ℤ) * (S.card : ℤ) := by ring

/-- The truncated potential is monotone in the underlying function. -/
theorem rbTrunc_mono {ι : Type*} (S : Finset ι) (g g' : ι → ℕ) (cap : ℕ)
    (h : ∀ i, g i ≤ g' i) : rbTrunc S g cap ≤ rbTrunc S g' cap := by
  unfold rbTrunc
  apply Finset.sum_le_sum
  intro i _
  have hm : min (g i) cap ≤ min (g' i) cap := min_le_min (h i) le_rfl
  exact_mod_cast hm

/-- One step of the truncated potential: if every vertex of `T ⊆ S` is below
`cap` and grows by at least one, the potential grows by at least `|T|`. -/
theorem rbTrunc_step {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (g g' : ι → ℕ) (cap : ℕ)
    (hsub : T ⊆ S) (hmono : ∀ i, g i ≤ g' i)
    (hinc : ∀ i ∈ T, g i < cap ∧ g i + 1 ≤ g' i) :
    (T.card : ℤ) ≤ rbTrunc S g' cap - rbTrunc S g cap := by
  have hstep : ∀ i ∈ T, (1 : ℤ) ≤ (min (g' i) cap : ℤ) - (min (g i) cap : ℤ) := by
    intro i hi
    obtain ⟨hlt, hle⟩ := hinc i hi
    have hnat : min (g i) cap + 1 ≤ min (g' i) cap := by
      have h1 : min (g i) cap = g i := min_eq_left (le_of_lt hlt)
      have h2 : g i + 1 ≤ min (g' i) cap := le_min hle (by omega)
      omega
    have hcast : ((min (g i) cap : ℕ) : ℤ) + 1 ≤ ((min (g' i) cap : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hnonneg : ∀ i ∈ S, i ∉ T →
      (0 : ℤ) ≤ (min (g' i) cap : ℤ) - (min (g i) cap : ℤ) := by
    intro i _ _
    have hm : min (g i) cap ≤ min (g' i) cap := min_le_min (hmono i) le_rfl
    have hcast : ((min (g i) cap : ℕ) : ℤ) ≤ ((min (g' i) cap : ℕ) : ℤ) := by
      exact_mod_cast hm
    linarith
  calc (T.card : ℤ) = Finset.sum T (fun _ => (1 : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ Finset.sum T (fun i =>
          (min (g' i) cap : ℤ) - (min (g i) cap : ℤ)) :=
        Finset.sum_le_sum hstep
    _ ≤ Finset.sum S (fun i =>
          (min (g' i) cap : ℤ) - (min (g i) cap : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = rbTrunc S g' cap - rbTrunc S g cap := by
        unfold rbTrunc
        rw [Finset.sum_sub_distrib]

/-- Telescoping a nondecreasing integer potential over a subset of the rounds. -/
theorem rb_sum_diff_le {P : ℕ → ℤ} {R : ℕ} (hmono : ∀ r < R, P r ≤ P (r + 1))
    {A : Finset ℕ} (hA : A ⊆ Finset.range R) :
    Finset.sum A (fun r => P (r + 1) - P r) ≤ P R - P 0 := by
  have h1 : Finset.sum A (fun r => P (r + 1) - P r)
      ≤ Finset.sum (Finset.range R) (fun r => P (r + 1) - P r) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hA
    intro r hr _
    exact sub_nonneg.mpr (hmono r (Finset.mem_range.mp hr))
  have h2 : Finset.sum (Finset.range R) (fun r => P (r + 1) - P r) = P R - P 0 :=
    Finset.sum_range_sub P R
  linarith

/-! ## Real-threshold round sets and potentials -/

/-- The analysed prefix length `⌊49/ε²⌋`. -/
noncomputable def rbR (ε : ℝ) : ℕ := Nat.floor (49 / ε ^ 2)

/-- The large rounds of the analysed prefix: `|OPT| ≤ (3/ε)·\hat N_r`. -/
noncomputable def rbHigh (ε : ℝ) (OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) : Finset ℕ :=
  (Finset.range (rbR ε)).filter
    (fun r => (OPT.card : ℝ) ≤ (3 / ε) * (gcH OPT Ns r : ℝ))

/-- The small rounds of the analysed prefix: `(3/ε)·\hat N_r < |OPT|`. -/
noncomputable def rbLow (ε : ℝ) (OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) : Finset ℕ :=
  (Finset.range (rbR ε)).filter
    (fun r => ¬ (OPT.card : ℝ) ≤ (3 / ε) * (gcH OPT Ns r : ℝ))

/-- The start-incident `N_r`-edges whose `B`-endpoint has cost below `cap`. -/
noncomputable def rbBlt (cap : ℕ) (OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) : ℕ :=
  (((Bverts ((gcN Ns r).filter
      (fun e => e.1 ∈ Starts OPT (gcState Ns r).1))).filter
      (fun b => (gcState Ns r).2 b < cap)).card)

/-- The low-cost starts below `cap` that are not covered by `N_r`. -/
noncomputable def rbD (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) : ℕ :=
  (((Starts OPT (gcState Ns r).1).filter
      (fun a => cmin (gcState Ns r).2 E a < cap ∧
        a ∉ Averts (gcN Ns r))).card)

/-- The `B`-potential `Σ_{b ∈ B(M_out)} min(c_r b, cap)`. -/
noncomputable def rbP (cap : ℕ) (Ns : List (Finset (A × B))) (r : ℕ) : ℤ :=
  rbTrunc (Bverts (Program.runMatching Program.initialState Ns))
    (fun b => (gcState Ns r).2 b) cap

/-- The `cmin`-potential `Σ_{a ∈ A_OPT} min(cmin_r a, cap)`. -/
noncomputable def rbQ (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) : ℤ :=
  rbTrunc (Averts OPT) (fun a => cmin (gcState Ns r).2 E a) cap

/-! ## Basic potential identities and bounds -/

theorem rbP_zero (cap : ℕ) (Ns : List (Finset (A × B))) : rbP cap Ns 0 = 0 := by
  unfold rbP rbTrunc
  apply Finset.sum_eq_zero
  intro b _
  rw [gcState_zero]
  simp [Program.initialState]

theorem rbP_succ (cap : ℕ) (Ns : List (Finset (A × B))) (r : ℕ)
    (hr : r < Ns.length) :
    rbP cap Ns (r + 1) =
      rbTrunc (Bverts (Program.runMatching Program.initialState Ns))
        (fun b => stepC (gcState Ns r).2 Ns[r] b) cap := by
  unfold rbP rbTrunc
  rw [gcState_succ Ns r hr]
  rfl

theorem rbP_mono (cap : ℕ) (Ns : List (Finset (A × B))) (r : ℕ)
    (hr : r < Ns.length) : rbP cap Ns r ≤ rbP cap Ns (r + 1) := by
  unfold rbP
  rw [gcState_succ Ns r hr]
  apply rbTrunc_mono
  intro b
  exact stepC_mono (gcState Ns r).2 Ns[r] b

theorem rbP_le (cap : ℕ) (Ns : List (Finset (A × B))) (r : ℕ) :
    rbP cap Ns r ≤ (cap : ℤ) *
      ((Bverts (Program.runMatching Program.initialState Ns)).card : ℤ) := by
  unfold rbP
  exact rbTrunc_le _ _ _

theorem rbQ_zero (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) : rbQ cap E OPT Ns 0 = 0 := by
  unfold rbQ rbTrunc
  apply Finset.sum_eq_zero
  intro a _
  rw [gcState_zero]
  show (min (cmin (fun _ => (0 : ℕ)) E a) cap : ℤ) = 0
  rw [cmin_zero]
  simp

theorem rbQ_succ (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    rbQ cap E OPT Ns (r + 1) =
      rbTrunc (Averts OPT)
        (fun a => cmin (stepC (gcState Ns r).2 Ns[r]) E a) cap := by
  unfold rbQ rbTrunc
  rw [gcState_succ Ns r hr]
  rfl

theorem rbQ_mono (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    rbQ cap E OPT Ns r ≤ rbQ cap E OPT Ns (r + 1) := by
  unfold rbQ
  rw [gcState_succ Ns r hr]
  apply rbTrunc_mono
  intro a
  exact cmin_mono (fun b => stepC_mono (gcState Ns r).2 Ns[r] b) E a

theorem rbQ_le (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) (hOPT : IsMatching E OPT) :
    rbQ cap E OPT Ns r ≤ (cap : ℤ) * (OPT.card : ℤ) := by
  unfold rbQ
  calc rbTrunc (Averts OPT) (fun a => cmin (gcState Ns r).2 E a) cap
      ≤ (cap : ℤ) * ((Averts OPT).card : ℤ) := rbTrunc_le _ _ _
    _ = (cap : ℤ) * (OPT.card : ℤ) := by rw [Averts_card hOPT.2.1]

/-! ## Per-round potential increments -/

/-- The `B`-potential grows by at least `|B_{<}(\hat N_r)|`. -/
theorem rbBlt_le_rbP_step (cap : ℕ) (OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    (rbBlt cap OPT Ns r : ℤ) ≤ rbP cap Ns (r + 1) - rbP cap Ns r := by
  classical
  set c := (gcState Ns r).2 with hc
  set Nf := (gcN Ns r).filter (fun e => e.1 ∈ Starts OPT (gcState Ns r).1) with hNf
  set Bhat := Bverts Nf with hBhat
  set Blt := Bhat.filter (fun b => c b < cap) with hBlt
  set Bout := Bverts (Program.runMatching Program.initialState Ns) with hBout
  have hBlteq : rbBlt cap OPT Ns r = Blt.card := by
    rw [rbBlt, ← hNf, ← hBhat, ← hBlt]
  have hsub : Blt ⊆ Bout := by
    intro b hb
    rw [hBlt, hBhat, Finset.mem_filter] at hb
    obtain ⟨hbBhat, _⟩ := hb
    rw [Bverts, Finset.mem_image] at hbBhat
    obtain ⟨e, heNf, he2⟩ := hbBhat
    rw [hNf, Finset.mem_filter] at heNf
    obtain ⟨heN, _⟩ := heNf
    have hBgcN : b ∈ Bverts (gcN Ns r) := by
      rw [Bverts, Finset.mem_image]
      exact ⟨e, heN, he2⟩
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
  have hinc : ∀ b ∈ Blt, c b < cap ∧ c b + 1 ≤ stepC c Ns[r] b := by
    intro b hb
    rw [hBlt, hBhat, Finset.mem_filter] at hb
    obtain ⟨hbBhat, hclt⟩ := hb
    rw [Bverts, Finset.mem_image] at hbBhat
    obtain ⟨e, heNf, he2⟩ := hbBhat
    rw [hNf, Finset.mem_filter] at heNf
    obtain ⟨heN, _⟩ := heNf
    have hBgcN : b ∈ Bverts (gcN Ns r) := by
      rw [Bverts, Finset.mem_image]
      exact ⟨e, heN, he2⟩
    rw [gcN_eq Ns r hr] at hBgcN
    have hstepC : stepC c Ns[r] b = c b + 1 := stepC_eq_of_mem hBgcN
    exact ⟨hclt, by rw [hstepC]⟩
  have h := rbTrunc_step Bout Blt c (fun b => stepC c Ns[r] b) cap hsub
      (fun b => stepC_mono c Ns[r] b) hinc
  have hb : (rbBlt cap OPT Ns r : ℤ) = (Blt.card : ℤ) := by rw [hBlteq]
  have hleft : rbTrunc Bout c cap = rbP cap Ns r := rfl
  have hright : rbTrunc Bout (fun b => stepC c Ns[r] b) cap = rbP cap Ns (r + 1) := by
    rw [rbP_succ cap Ns r hr]
  rw [hb]
  calc (Blt.card : ℤ)
      ≤ rbTrunc Bout (fun b => stepC c Ns[r] b) cap - rbTrunc Bout c cap := h
    _ = rbP cap Ns (r + 1) - rbP cap Ns r := by rw [hleft, hright]

/-- The `cmin`-potential grows by at least `|D_r|`. -/
theorem rbD_le_rbQ_step (cap : ℕ) (E OPT : Finset (A × B))
    (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length)
    (hOPT : IsMatching E OPT)
    (hmax : ∀ (s : ℕ) (hs : s < Ns.length),
      IsMaximalIn (Demand E (gcState Ns s).1 (gcState Ns s).2) Ns[s]) :
    (rbD cap E OPT Ns r : ℤ) ≤ rbQ cap E OPT Ns (r + 1) - rbQ cap E OPT Ns r := by
  classical
  set c := (gcState Ns r).2 with hc
  set M := (gcState Ns r).1 with hM
  set Dset := (Starts OPT M).filter
    (fun a => cmin c E a < cap ∧ a ∉ Averts (gcN Ns r)) with hDset
  set Aopt := Averts OPT with hAopt
  have hDeq : rbD cap E OPT Ns r = Dset.card := by
    rw [rbD, ← hDset]
  have hDsub : Dset ⊆ Aopt := by
    intro a ha
    rw [hDset, Finset.mem_filter] at ha
    obtain ⟨haStarts, _⟩ := ha
    rw [hAopt]
    exact (Finset.mem_sdiff.mp
      (starts_subset_Averts_sdiff (OPT := OPT) (M := M) haStarts)).1
  have hinc : ∀ a ∈ Dset, cmin c E a < cap ∧
      cmin c E a + 1 ≤ cmin (stepC c Ns[r]) E a := by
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
      rw [← gcN_eq Ns r hr]
      exact haN
    have hp3 := cmin_stepC_ge_of_maximal_unmatched (hmax r hr) haM haN' hne
    exact ⟨hclt, hp3⟩
  have h := rbTrunc_step Aopt Dset (fun a => cmin c E a)
      (fun a => cmin (stepC c Ns[r]) E a) cap hDsub
      (fun a => cmin_mono (fun b => stepC_mono c Ns[r] b) E a) hinc
  have hb : (rbD cap E OPT Ns r : ℤ) = (Dset.card : ℤ) := by rw [hDeq]
  have hleft : rbTrunc Aopt (fun a => cmin c E a) cap = rbQ cap E OPT Ns r := rfl
  have hright : rbTrunc Aopt (fun a => cmin (stepC c Ns[r]) E a) cap
      = rbQ cap E OPT Ns (r + 1) := by
    rw [rbQ_succ cap E OPT Ns r hr]
  rw [hb]
  calc (Dset.card : ℤ)
      ≤ rbTrunc Aopt (fun a => cmin (stepC c Ns[r]) E a) cap
          - rbTrunc Aopt (fun a => cmin c E a) cap := h
    _ = rbQ cap E OPT Ns (r + 1) - rbQ cap E OPT Ns r := by rw [hleft, hright]

/-! ## The real-threshold per-round estimates -/

/-- Real-threshold form of the large-round estimate. -/
theorem rb_high_round
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (ε : ℝ) (hε : 0 < ε)
    (M : Finset (A × B)) (c : B → ℕ) (hReach : Reachable E M c)
    (N : Finset (A × B)) (hN : IsMatching (Demand E M c) N)
    (hhigh : (OPT.card : ℝ) ≤ (3 / ε) *
      ((N.filter (fun e => e.1 ∈ Starts OPT M)).card : ℝ)) :
    (OPT.card : ℝ) ≤
      (6 / ε) * (((Bverts (N.filter (fun e => e.1 ∈ Starts OPT M))).filter
        (fun b => c b < Nat.ceil (6 / ε))).card : ℝ) := by
  classical
  set Nf := N.filter (fun e => e.1 ∈ Starts OPT M) with hNfdef
  set Bhat := Bverts Nf with hBhat
  set Bge := Bhat.filter (fun b => Nat.ceil (6 / ε) ≤ c b) with hBge
  set Blt := Bhat.filter (fun b => c b < Nat.ceil (6 / ε)) with hBlt
  set Cheight := (Starts OPT M).filter
    (fun a => Nat.ceil (6 / ε) ≤ cmin c E a) with hCheight
  have hNf_sub_N : Nf ⊆ N := Finset.filter_subset _ _
  have hNf_funA : ∀ a b b', (a, b) ∈ Nf → (a, b') ∈ Nf → b = b' :=
    fun a b b' h1 h2 => hN.2.1 a b b' (hNf_sub_N h1) (hNf_sub_N h2)
  have hNf_injB : ∀ a a' b, (a, b) ∈ Nf → (a', b) ∈ Nf → a = a' :=
    fun a a' b h1 h2 => hN.2.2 a a' b (hNf_sub_N h1) (hNf_sub_N h2)
  have hBhat_card : Bhat.card = Nf.card := Bverts_card hNf_injB
  have hhigh' : (OPT.card : ℝ) ≤ (3 / ε) * (Bhat.card : ℝ) := by
    rw [hBhat_card]
    simpa [hNfdef] using hhigh
  have hsplit : Bhat.card = Bge.card + Blt.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Bhat) (fun b => Nat.ceil (6 / ε) ≤ c b)
    have hnot : Bhat.filter (fun b => ¬ Nat.ceil (6 / ε) ≤ c b) = Blt := by
      rw [hBlt]
      apply Finset.filter_congr
      intro b _
      rw [not_le]
    rw [hnot, ← hBge] at h
    exact h.symm
  have hcnt := lem_aug_path_length_count_bound hprior E OPT hOPT M c hReach
    (Nat.ceil (6 / ε))
  have hcnt' : (Nat.ceil (6 / ε) + 1) * Cheight.card ≤ OPT.card := by
    simpa [hCheight] using hcnt
  have hcntcap : Nat.ceil (6 / ε) * Cheight.card ≤ OPT.card := by
    have hle : Nat.ceil (6 / ε) ≤ Nat.ceil (6 / ε) + 1 := Nat.le_succ _
    exact le_trans (Nat.mul_le_mul_right Cheight.card hle) hcnt'
  set Nge := Nf.filter (fun e => Nat.ceil (6 / ε) ≤ c e.2) with hNge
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
      have hcmeq : c e.2 = cmin c E e.1 := demand_c_eq_cmin hdem
      have hge : Nat.ceil (6 / ε) ≤ c e.2 := (Finset.mem_filter.mp heNge).2
      refine ⟨?_, ?_⟩
      · rw [← he1]; exact heStart
      · rw [← he1, ← hcmeq]; exact hge
    have hAv_card : (Averts Nge).card = Nge.card := Averts_card hNge_funA
    calc Bge.card = Nge.card := hNge_card_eq.symm
      _ = (Averts Nge).card := hAv_card.symm
      _ ≤ Cheight.card := Finset.card_le_card hAv_sub
  have hBge_bound : (Nat.ceil (6 / ε) : ℝ) * (Bge.card : ℝ) ≤ (OPT.card : ℝ) := by
    have hle : (Nat.ceil (6 / ε) : ℝ) * (Bge.card : ℝ)
        ≤ (Nat.ceil (6 / ε) : ℝ) * (Cheight.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hBge_le_Cheight) (by positivity)
    have hcast : ((Nat.ceil (6 / ε) * Cheight.card : ℕ) : ℝ)
        = (Nat.ceil (6 / ε) : ℝ) * (Cheight.card : ℝ) := by push_cast; ring
    calc (Nat.ceil (6 / ε) : ℝ) * (Bge.card : ℝ)
        ≤ (Nat.ceil (6 / ε) : ℝ) * (Cheight.card : ℝ) := hle
      _ = ((Nat.ceil (6 / ε) * Cheight.card : ℕ) : ℝ) := hcast.symm
      _ ≤ (OPT.card : ℝ) := by exact_mod_cast hcntcap
  have hBhat_splitR : (Bhat.card : ℝ) = (Bge.card : ℝ) + (Blt.card : ℝ) := by
    exact_mod_cast hsplit
  have hmain : (OPT.card : ℝ) ≤
      (3 / ε) * (Bge.card : ℝ) + (3 / ε) * (Blt.card : ℝ) := by
    calc (OPT.card : ℝ) ≤ (3 / ε) * (Bhat.card : ℝ) := hhigh'
      _ = (3 / ε) * ((Bge.card : ℝ) + (Blt.card : ℝ)) := by rw [hBhat_splitR]
      _ = (3 / ε) * (Bge.card : ℝ) + (3 / ε) * (Blt.card : ℝ) := by ring
  have hcappos : (0 : ℝ) < (Nat.ceil (6 / ε) : ℝ) := by
    have h : 0 < Nat.ceil (6 / ε) := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast h
  have hcoef : (3 / ε) / (Nat.ceil (6 / ε) : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hcappos]
    rw [div_le_iff₀ hε]
    have h := Nat.le_ceil (6 / ε)
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt hε)
    have heq : (6 / ε) * ε = (6 : ℝ) := by field_simp
    have hcomm : ε * (6 / ε) = (6 / ε) * ε := by ring
    nlinarith [hm, heq, hcomm]
  have hbg' : (3 / ε) * (Bge.card : ℝ) ≤ (1 / 2) * (OPT.card : ℝ) := by
    have hcoefpos : (0 : ℝ) ≤ (3 / ε) / (Nat.ceil (6 / ε) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hBge_bound hcoefpos
    have hcoefmul : ((3 / ε) / (Nat.ceil (6 / ε) : ℝ)) * (OPT.card : ℝ)
        ≤ (1 / 2) * (OPT.card : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    have hcapne : (Nat.ceil (6 / ε) : ℝ) ≠ 0 := ne_of_gt hcappos
    have hcancel : (3 / ε) / (Nat.ceil (6 / ε) : ℝ) * (Nat.ceil (6 / ε) : ℝ)
        = 3 / ε := by
      field_simp [hcapne]
    have heq : ((3 / ε) / (Nat.ceil (6 / ε) : ℝ))
        * ((Nat.ceil (6 / ε) : ℝ) * (Bge.card : ℝ))
        = (3 / ε) * (Bge.card : ℝ) := by
      calc ((3 / ε) / (Nat.ceil (6 / ε) : ℝ))
            * ((Nat.ceil (6 / ε) : ℝ) * (Bge.card : ℝ))
          = (((3 / ε) / (Nat.ceil (6 / ε) : ℝ)) * (Nat.ceil (6 / ε) : ℝ))
              * (Bge.card : ℝ) := by ring
        _ = (3 / ε) * (Bge.card : ℝ) := by rw [hcancel]
    linarith [hmul, hcoefmul, heq]
  have hfinal : (OPT.card : ℝ) ≤ (6 / ε) * (Blt.card : ℝ) := by
    have hhalf : (OPT.card : ℝ) ≤ 2 * ((3 / ε) * (Blt.card : ℝ)) := by
      nlinarith [hmain, hbg']
    calc (OPT.card : ℝ) ≤ 2 * ((3 / ε) * (Blt.card : ℝ)) := hhalf
      _ = (6 / ε) * (Blt.card : ℝ) := by ring
  simpa [hBlt, hBhat, hNfdef] using hfinal

/-- Real-threshold form of the small-round estimate. -/
theorem rb_low_round
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (ε : ℝ) (hε : 0 < ε)
    (M : Finset (A × B)) (c : B → ℕ) (hReach : Reachable E M c)
    (N : Finset (A × B)) (hN : IsMatching (Demand E M c) N)
    (hnotApprox : ¬ ((1 - ε) * (OPT.card : ℝ) ≤ (M.card : ℝ)))
    (hlow : (3 / ε) *
      ((N.filter (fun e => e.1 ∈ Starts OPT M)).card : ℝ) < (OPT.card : ℝ)) :
    (OPT.card : ℝ) <
      (6 / ε) * (((Starts OPT M).filter
        (fun a => cmin c E a < Nat.ceil (2 / ε) ∧
          a ∉ Averts N)).card : ℝ) := by
  classical
  set C := ((Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε))).card with hC
  set D := ((Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε) ∧
    a ∉ Averts N)).card with hD
  set Eset := ((Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε) ∧
    a ∈ Averts N)).card with hEset
  set H := (N.filter (fun e => e.1 ∈ Starts OPT M)).card with hH
  have hflt : (Starts OPT M).filter (fun a => (cmin c E a : ℝ) < 2 / ε)
      = (Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε)) := by
    apply Finset.filter_congr
    intro a _
    exact Nat.lt_ceil.symm
  have hCreal : (ε / 2) * (OPT.card : ℝ) < (C : ℝ) := by
    by_contra hle
    have hle' : (C : ℝ) ≤ ε / 2 * (OPT.card : ℝ) := le_of_not_gt hle
    have hcount : (((Starts OPT M).filter
        (fun a => (cmin c E a : ℝ) < 2 / ε)).card : ℝ) ≤
        ε / 2 * (OPT.card : ℝ) := by
      rw [hflt, ← hC]
      exact hle'
    exact hnotApprox (corApprox hprior E OPT hOPT M c hReach ε hε hcount)
  have hCsplit : C = D + Eset := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε)))
      (fun a => a ∉ Averts N)
    have h1 : ((Starts OPT M).filter
          (fun a => cmin c E a < Nat.ceil (2 / ε))).filter
          (fun a => a ∉ Averts N)
        = (Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε) ∧
            a ∉ Averts N) := by
      rw [Finset.filter_filter]
    have h2 : ((Starts OPT M).filter
          (fun a => cmin c E a < Nat.ceil (2 / ε))).filter
          (fun a => ¬ a ∉ Averts N)
        = (Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε) ∧
            a ∈ Averts N) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro a _
      simp
    rw [h1, h2, ← hD, ← hEset, ← hC] at h
    exact h.symm
  have hId : H = ((Starts OPT M).filter (fun a => a ∈ Averts N)).card := by
    rw [hH]
    exact card_filter_starts_N_eq OPT M N hN.2.1
  have hEset_le_H : Eset ≤ H := by
    have hsub : (Starts OPT M).filter (fun a => cmin c E a < Nat.ceil (2 / ε) ∧
          a ∈ Averts N)
        ⊆ (Starts OPT M).filter (fun a => a ∈ Averts N) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.2⟩
    have hle := Finset.card_le_card hsub
    rw [← hEset, ← hId] at hle
    exact hle
  have hHlt : (H : ℝ) < (ε / 3) * (OPT.card : ℝ) := by
    have hpos : (0 : ℝ) < ε / 3 := by positivity
    have hm := mul_lt_mul_of_pos_left hlow hpos
    have heq : (ε / 3) * ((3 / ε) * (H : ℝ)) = (H : ℝ) := by
      field_simp
    rwa [heq] at hm
  have hDreal : (ε / 6) * (OPT.card : ℝ) < (D : ℝ) := by
    have hCsplitR : (C : ℝ) = (D : ℝ) + (Eset : ℝ) := by exact_mod_cast hCsplit
    have hEsetR : (Eset : ℝ) ≤ (H : ℝ) := by exact_mod_cast hEset_le_H
    nlinarith [hCreal, hHlt, hCsplitR, hEsetR]
  have hfinal : (OPT.card : ℝ) < (6 / ε) * (D : ℝ) := by
    have hpos : (0 : ℝ) < 6 / ε := by positivity
    have hm := mul_lt_mul_of_pos_left hDreal hpos
    have heq : (6 / ε) * ((ε / 6) * (OPT.card : ℝ)) = (OPT.card : ℝ) := by
      field_simp
    rwa [heq] at hm
  simpa [hD] using hfinal

/-! ## The global real-threshold counts -/

/-- **Large rounds** with the real threshold: `#high < (6/ε)·⌈6/ε⌉·(1-ε)`. -/
theorem rb_high_global
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B))) (hRle : rbR ε ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r])
    (hbad : ((Program.runMatching Program.initialState Ns).card : ℝ) <
      (1 - ε) * (OPT.card : ℝ)) :
    ((rbHigh ε OPT Ns).card : ℝ) <
      (6 / ε) * ((Nat.ceil (6 / ε) : ℕ) : ℝ) * (1 - ε) := by
  classical
  set capH : ℕ := Nat.ceil (6 / ε) with hcapH
  set Bout := Bverts (Program.runMatching Program.initialState Ns) with hBout
  have hper : ∀ r ∈ rbHigh ε OPT Ns,
      (OPT.card : ℝ) ≤ (6 / ε) * ((rbBlt capH OPT Ns r : ℕ) : ℝ) := by
    intro r hr
    simp only [rbHigh, Finset.mem_filter] at hr
    obtain ⟨hrL, hhigh⟩ := hr
    have hrlen : r < Ns.length := lt_of_lt_of_le (Finset.mem_range.mp hrL) hRle
    have hreach : Reachable E (gcState Ns r).1 (gcState Ns r).2 :=
      gcState_reachable E Ns hmax r (le_of_lt hrlen)
    have hNmat : IsMatching (Demand E (gcState Ns r).1 (gcState Ns r).2) (gcN Ns r) := by
      rw [gcN_eq Ns r hrlen]
      exact (hmax r hrlen).1
    have hres := rb_high_round hprior E OPT hOPT ε hε
      (gcState Ns r).1 (gcState Ns r).2 hreach (gcN Ns r) hNmat
      (by simpa [gcH] using hhigh)
    simpa [rbBlt, hcapH] using hres
  have hHighsub : rbHigh ε OPT Ns ⊆ Finset.range (rbR ε) := by
    intro r hr
    simp only [rbHigh, Finset.mem_filter] at hr
    exact hr.1
  have htelescope : Finset.sum (rbHigh ε OPT Ns) (fun r => (rbBlt capH OPT Ns r : ℤ))
      ≤ (capH : ℤ) * (Bout.card : ℤ) := by
    have hstep : ∀ r ∈ rbHigh ε OPT Ns,
        (rbBlt capH OPT Ns r : ℤ) ≤ rbP capH Ns (r + 1) - rbP capH Ns r := by
      intro r hr
      exact rbBlt_le_rbP_step capH OPT Ns r
        (lt_of_lt_of_le (Finset.mem_range.mp (hHighsub hr)) hRle)
    have h1 : Finset.sum (rbHigh ε OPT Ns) (fun r => (rbBlt capH OPT Ns r : ℤ))
        ≤ Finset.sum (rbHigh ε OPT Ns)
            (fun r => rbP capH Ns (r + 1) - rbP capH Ns r) :=
      Finset.sum_le_sum hstep
    have h2 : Finset.sum (rbHigh ε OPT Ns)
          (fun r => rbP capH Ns (r + 1) - rbP capH Ns r)
        ≤ rbP capH Ns (rbR ε) - rbP capH Ns 0 :=
      rb_sum_diff_le (P := rbP capH Ns) (R := rbR ε)
        (fun r hr => rbP_mono capH Ns r (lt_of_lt_of_le hr hRle)) hHighsub
    rw [rbP_zero] at h2
    have h3 : rbP capH Ns (rbR ε) ≤ (capH : ℤ) * (Bout.card : ℤ) := by
      simpa [hBout] using rbP_le capH Ns (rbR ε)
    linarith [h1, h2, h3]
  have htelescopeR : Finset.sum (rbHigh ε OPT Ns)
        (fun r => ((rbBlt capH OPT Ns r : ℕ) : ℝ))
      ≤ (capH : ℝ) * (Bout.card : ℝ) := by
    exact_mod_cast htelescope
  have hsum_le : Finset.sum (rbHigh ε OPT Ns) (fun _ => (OPT.card : ℝ))
      ≤ (6 / ε) * Finset.sum (rbHigh ε OPT Ns)
          (fun r => ((rbBlt capH OPT Ns r : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hper
  have hsum_const : Finset.sum (rbHigh ε OPT Ns) (fun _ => (OPT.card : ℝ))
      = ((rbHigh ε OPT Ns).card : ℝ) * (OPT.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hBout_card : (Bout.card : ℝ) =
      ((Program.runMatching Program.initialState Ns).card : ℝ) := by
    have hreachEnd : Reachable E (Program.runMatching Program.initialState Ns)
        (Program.run Program.initialState Ns).2 := by
      have h := run_reachable_prefix E Ns hmax Ns.length (le_refl _)
      rwa [List.take_length] at h
    have hMmatch : IsMatching E (Program.runMatching Program.initialState Ns) :=
      reachable_isMatching hreachEnd
    have hbc := Bverts_card hMmatch.2.2
    rw [hBout]
    exact_mod_cast hbc
  have hchain : ((rbHigh ε OPT Ns).card : ℝ) * (OPT.card : ℝ)
      ≤ (6 / ε) * ((capH : ℝ) * (Bout.card : ℝ)) := by
    calc ((rbHigh ε OPT Ns).card : ℝ) * (OPT.card : ℝ)
        = Finset.sum (rbHigh ε OPT Ns) (fun _ => (OPT.card : ℝ)) := hsum_const.symm
      _ ≤ (6 / ε) * Finset.sum (rbHigh ε OPT Ns)
            (fun r => ((rbBlt capH OPT Ns r : ℕ) : ℝ)) := hsum_le
      _ ≤ (6 / ε) * ((capH : ℝ) * (Bout.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left htelescopeR (by positivity)
  have hstrict : ((rbHigh ε OPT Ns).card : ℝ) * (OPT.card : ℝ)
      < (6 / ε) * ((capH : ℝ) * (1 - ε) * (OPT.card : ℝ)) := by
    have hMlt : ((Program.runMatching Program.initialState Ns).card : ℝ)
        < (1 - ε) * (OPT.card : ℝ) := hbad
    calc ((rbHigh ε OPT Ns).card : ℝ) * (OPT.card : ℝ)
        ≤ (6 / ε) * ((capH : ℝ) * (Bout.card : ℝ)) := hchain
      _ = (6 / ε) * (capH : ℝ) *
            ((Program.runMatching Program.initialState Ns).card : ℝ) := by
          rw [hBout_card]; ring
      _ < (6 / ε) * (capH : ℝ) * ((1 - ε) * (OPT.card : ℝ)) := by
          apply mul_lt_mul_of_pos_left hMlt
          exact by positivity
      _ = (6 / ε) * ((capH : ℝ) * (1 - ε) * (OPT.card : ℝ)) := by ring
  have hOPTpos : 0 < OPT.card := by
    by_contra h
    have h0 : OPT.card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hbad
    have hnonneg : (0 : ℝ) ≤
        ((Program.runMatching Program.initialState Ns).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, mul_zero] at hbad
    linarith
  have hOPTposR : (0 : ℝ) < (OPT.card : ℝ) := by exact_mod_cast hOPTpos
  have hfinal : ((rbHigh ε OPT Ns).card : ℝ)
      < (6 / ε) * (capH : ℝ) * (1 - ε) := by
    by_contra hle
    push_neg at hle
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hOPTposR)
    nlinarith [hstrict, hm]
  simpa [hcapH] using hfinal

/-- **Small rounds** with the real threshold: `#low < (6/ε)·⌈2/ε⌉`. -/
theorem rb_low_global
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B))) (hRle : rbR ε ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r])
    (hbad : ((Program.runMatching Program.initialState Ns).card : ℝ) <
      (1 - ε) * (OPT.card : ℝ)) :
    ((rbLow ε OPT Ns).card : ℝ) <
      (6 / ε) * ((Nat.ceil (2 / ε) : ℕ) : ℝ) := by
  classical
  set capL : ℕ := Nat.ceil (2 / ε) with hcapL
  have hmax' : ∀ (s : ℕ) (hs : s < Ns.length),
      IsMaximalIn (Demand E (gcState Ns s).1 (gcState Ns s).2) Ns[s] := by
    intro s hs
    simpa [gcState] using hmax s hs
  have hper : ∀ r ∈ rbLow ε OPT Ns,
      (OPT.card : ℝ) < (6 / ε) * ((rbD capL E OPT Ns r : ℕ) : ℝ) := by
    intro r hr
    simp only [rbLow, Finset.mem_filter] at hr
    obtain ⟨hrL, hlow⟩ := hr
    have hrlen : r < Ns.length := lt_of_lt_of_le (Finset.mem_range.mp hrL) hRle
    have hreach : Reachable E (gcState Ns r).1 (gcState Ns r).2 :=
      gcState_reachable E Ns hmax r (le_of_lt hrlen)
    have hNmat : IsMatching (Demand E (gcState Ns r).1 (gcState Ns r).2) (gcN Ns r) := by
      rw [gcN_eq Ns r hrlen]
      exact (hmax r hrlen).1
    have hle : ((gcState Ns r).1.card : ℕ) ≤
        (Program.runMatching Program.initialState Ns).card := by
      rw [show (gcState Ns r).1 =
        Program.runMatching Program.initialState (Ns.take r) from rfl]
      exact runMatching_card_mono_take E Ns hmax r (le_of_lt hrlen)
    have hleR : ((gcState Ns r).1.card : ℝ) ≤
        ((Program.runMatching Program.initialState Ns).card : ℝ) := by
      exact_mod_cast hle
    have hnotApprox : ¬ ((1 - ε) * (OPT.card : ℝ) ≤ ((gcState Ns r).1.card : ℝ)) := by
      intro happ
      linarith
    have hlowR : (3 / ε) * ((gcH OPT Ns r : ℕ) : ℝ) < (OPT.card : ℝ) :=
      not_le.mp hlow
    have hlowlt : (3 / ε) *
        (((gcN Ns r).filter
          (fun e => e.1 ∈ Starts OPT (gcState Ns r).1)).card : ℝ) < (OPT.card : ℝ) := by
      simpa [gcH] using hlowR
    have hres := rb_low_round hprior E OPT hOPT ε hε
      (gcState Ns r).1 (gcState Ns r).2 hreach (gcN Ns r) hNmat hnotApprox hlowlt
    simpa [rbD, hcapL] using hres
  have hLowsub : rbLow ε OPT Ns ⊆ Finset.range (rbR ε) := by
    intro r hr
    simp only [rbLow, Finset.mem_filter] at hr
    exact hr.1
  have htelescope : Finset.sum (rbLow ε OPT Ns) (fun r => (rbD capL E OPT Ns r : ℤ))
      ≤ (capL : ℤ) * (OPT.card : ℤ) := by
    have hstep : ∀ r ∈ rbLow ε OPT Ns,
        (rbD capL E OPT Ns r : ℤ) ≤
          rbQ capL E OPT Ns (r + 1) - rbQ capL E OPT Ns r := by
      intro r hr
      exact rbD_le_rbQ_step capL E OPT Ns r
        (lt_of_lt_of_le (Finset.mem_range.mp (hLowsub hr)) hRle) hOPT hmax'
    have h1 : Finset.sum (rbLow ε OPT Ns) (fun r => (rbD capL E OPT Ns r : ℤ))
        ≤ Finset.sum (rbLow ε OPT Ns)
            (fun r => rbQ capL E OPT Ns (r + 1) - rbQ capL E OPT Ns r) :=
      Finset.sum_le_sum hstep
    have h2 : Finset.sum (rbLow ε OPT Ns)
          (fun r => rbQ capL E OPT Ns (r + 1) - rbQ capL E OPT Ns r)
        ≤ rbQ capL E OPT Ns (rbR ε) - rbQ capL E OPT Ns 0 :=
      rb_sum_diff_le (P := rbQ capL E OPT Ns) (R := rbR ε)
        (fun r hr => rbQ_mono capL E OPT Ns r (lt_of_lt_of_le hr hRle)) hLowsub
    rw [rbQ_zero] at h2
    have h3 : rbQ capL E OPT Ns (rbR ε) ≤ (capL : ℤ) * (OPT.card : ℤ) :=
      rbQ_le capL E OPT Ns (rbR ε) hOPT
    linarith [h1, h2, h3]
  have hOPTpos : 0 < OPT.card := by
    by_contra h
    have h0 : OPT.card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hbad
    have hnonneg : (0 : ℝ) ≤
        ((Program.runMatching Program.initialState Ns).card : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, mul_zero] at hbad
    linarith
  have hOPTposR : (0 : ℝ) < (OPT.card : ℝ) := by exact_mod_cast hOPTpos
  by_cases hne : (rbLow ε OPT Ns).Nonempty
  · have hsum_strict : Finset.sum (rbLow ε OPT Ns) (fun _ => (OPT.card : ℝ))
        < Finset.sum (rbLow ε OPT Ns)
            (fun r => (6 / ε) * ((rbD capL E OPT Ns r : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne hper
    have hsum_const : Finset.sum (rbLow ε OPT Ns) (fun _ => (OPT.card : ℝ))
        = ((rbLow ε OPT Ns).card : ℝ) * (OPT.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have htelescopeR : Finset.sum (rbLow ε OPT Ns)
          (fun r => ((rbD capL E OPT Ns r : ℕ) : ℝ))
        ≤ (capL : ℝ) * (OPT.card : ℝ) := by
      exact_mod_cast htelescope
    have hchain : ((rbLow ε OPT Ns).card : ℝ) * (OPT.card : ℝ)
        < (6 / ε) * ((capL : ℝ) * (OPT.card : ℝ)) := by
      calc ((rbLow ε OPT Ns).card : ℝ) * (OPT.card : ℝ)
          = Finset.sum (rbLow ε OPT Ns) (fun _ => (OPT.card : ℝ)) := hsum_const.symm
        _ < Finset.sum (rbLow ε OPT Ns)
              (fun r => (6 / ε) * ((rbD capL E OPT Ns r : ℕ) : ℝ)) := hsum_strict
        _ = (6 / ε) * Finset.sum (rbLow ε OPT Ns)
              (fun r => ((rbD capL E OPT Ns r : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (6 / ε) * ((capL : ℝ) * (OPT.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left htelescopeR (by positivity)
    have hfinal : ((rbLow ε OPT Ns).card : ℝ) < (6 / ε) * (capL : ℝ) := by
      by_contra hle
      push_neg at hle
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hOPTposR)
      nlinarith [hchain, hm]
    simpa [hcapL] using hfinal
  · have hempty : rbLow ε OPT Ns = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : ((rbLow ε OPT Ns).card : ℝ) = 0 := by rw [hempty]; simp
    rw [hzero]
    have hpos : (0 : ℝ) < (6 / ε) * ((Nat.ceil (2 / ε) : ℕ) : ℝ) := by positivity
    linarith

/-! ## The exact-budget theorem -/

/-- Proof of the exact `49/ε²` real-error guarantee. -/
theorem runMatching_card_approx_floor_proof
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B)))
    (hlen : ⌊(49 : ℝ) / ε ^ 2⌋₊ ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (1 - ε) * (OPT.card : ℝ) ≤
        (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
  classical
  refine ⟨?_, runMatching_isMatching E Ns hmax⟩
  by_contra hgoal
  push_neg at hgoal
  have hRle : rbR ε ≤ Ns.length := hlen
  have hhigh := rb_high_global hprior E OPT hOPT ε hε0 hε1 Ns hRle hmax hgoal
  have hlow := rb_low_global hprior E OPT hOPT ε hε0 hε1 Ns hRle hmax hgoal
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (rbR ε))
    (fun r => (OPT.card : ℝ) ≤ (3 / ε) * (gcH OPT Ns r : ℝ))
  have hcardrange : (Finset.range (rbR ε)).card = rbR ε := Finset.card_range _
  rw [hcardrange] at hpart
  have hpart' : ((rbHigh ε OPT Ns).card + (rbLow ε OPT Ns).card : ℕ) = rbR ε := by
    simpa [rbHigh, rbLow] using hpart
  have hpartR : ((rbHigh ε OPT Ns).card : ℝ) + ((rbLow ε OPT Ns).card : ℝ)
      = (rbR ε : ℝ) := by
    exact_mod_cast hpart'
  have hcapH_le : ((Nat.ceil (6 / ε) : ℕ) : ℝ) ≤ 6 / ε + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hcapL_le : ((Nat.ceil (2 / ε) : ℕ) : ℝ) ≤ 2 / ε + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hmul1 : (6 / ε) * ((Nat.ceil (6 / ε) : ℕ) : ℝ) * (1 - ε)
      ≤ (6 / ε) * (6 / ε + 1) * (1 - ε) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ 1 - ε)
    exact mul_le_mul_of_nonneg_left hcapH_le (by positivity)
  have hmul2 : (6 / ε) * ((Nat.ceil (2 / ε) : ℕ) : ℝ)
      ≤ (6 / ε) * (2 / ε + 1) :=
    mul_le_mul_of_nonneg_left hcapL_le (by positivity)
  have hgap : (6 / ε) * (6 / ε + 1) * (1 - ε) + (6 / ε) * (2 / ε + 1)
      < (49 : ℝ) / ε ^ 2 - 1 := by
    have heq : (49 : ℝ) / ε ^ 2
        - ((6 / ε) * (6 / ε + 1) * (1 - ε) + (6 / ε) * (2 / ε + 1))
        = 1 / ε ^ 2 + 24 / ε + 6 := by
      field_simp
      ring
    have hpos : (0 : ℝ) < 1 / ε ^ 2 + 24 / ε := by positivity
    linarith
  have hsumlt : ((rbHigh ε OPT Ns).card : ℝ) + ((rbLow ε OPT Ns).card : ℝ)
      < (49 : ℝ) / ε ^ 2 - 1 := by
    linarith [hhigh, hlow, hmul1, hmul2, hgap]
  have hRge : ((49 : ℝ) / ε ^ 2) < (rbR ε : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith [hpartR, hsumlt, hRge]

theorem runMatching_card_approx_exact_proof
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E OPT : Finset (A × B)) (hOPT : IsMatching E OPT)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B)))
    (hlen : (49 : ℝ) / ε ^ 2 ≤ (Ns.length : ℝ))
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (1 - ε) * (OPT.card : ℝ) ≤
        (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
  apply runMatching_card_approx_floor_proof hprior E OPT hOPT ε hε0 hε1 Ns _ hmax
  exact_mod_cast (Nat.floor_le (by positivity : (0 : ℝ) ≤ 49 / ε ^ 2)).trans hlen

end Formalization3KonradEsa26Matchin.Analysis
