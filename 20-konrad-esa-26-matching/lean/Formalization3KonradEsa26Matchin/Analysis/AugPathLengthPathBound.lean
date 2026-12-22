import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Model.Prior
import Formalization3KonradEsa26Matchin.Meta.ModelClosure

/-!
# `lem:aug-path-length`, part 1: the path-length bound (main.tex:200-202)

This module proves the first conclusion of `lem:aug-path-length`: for every state
`(M,c)` reachable from `(∅,0)` by finitely many ALT rounds, every explicit
simple augmenting path of length `2k+1` in `M_r ⊕ OPT` starts at an `A`-vertex
`a_0` with `cmin(a_0) ≤ k` (main.tex:200-202, proved at main.tex:205-214).

The paper carries three facts across rounds, none of them stated as a lemma:

* P1 (main.tex:168): a `B`-vertex unmatched in `M` has counter `0`
  (`reachable_c_eq_zero_of_unmatched`);
* P2 (main.tex:169): `c` and `cmin` never decrease
  (`stepC_mono`, `cmin_mono`);
* the "most recently matched" step (main.tex:211), formalized as the invariant
  `c(b) ≤ cmin(a) + 1` on every `M`-edge `(a,b)`
  (`reachable_matched_counter_le_cmin_add_one`).

The paper's chain `cmin(a_i) - 1 ≤ cmin(a_{i+1})` is kept in the additive form
`cmin(a_i) ≤ cmin(a_{i+1}) + 1`, telescoped along `Fin (k+1)` (`telescope`), and
the terminal `c(b_{k+1}) = 0` comes from P1 and the fact that `b_{k+1}` is
unmatched in `M_r`. The `cmin` fallback on an isolated vertex is handled
explicitly in `cmin_le`/`cmin_mono` and is never load-bearing: every `cmin`
application in the path argument is paired with an `OPT ⊆ E` edge, so the
neighbourhood is nonempty.

The counting bound, `cor:approx`, P3 and the Section 4 lower bound are outside
this file.
-/

namespace Formalization3KonradEsa26Matchin.Analysis.PathBound

open Formalization3KonradEsa26Matchin

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-! ## Definitional facts about `Nbrs`, `cmin`, `stepC`, `Demand`, `stepM` -/

/-- `b` is a neighbour of `a` in `E` exactly when the edge `(a,b)` is in `E`.
INTERNAL: unfolds `Nbrs`. -/
theorem mem_nbrs {E : Finset (A × B)} {a : A} {b : B} : b ∈ Nbrs E a ↔ (a, b) ∈ E := by
  unfold Nbrs
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, he1⟩, he2⟩
    obtain ⟨a', b'⟩ := e
    simp only at he1 he2
    subst he1 he2
    exact he
  · intro h
    exact ⟨(a, b), ⟨h, rfl⟩, rfl⟩

/-- The element-minimum bound: `cmin c E a ≤ c b` for every neighbour `b` of `a`.
PAPER: main.tex:206-207. -/
theorem cmin_le {c : B → ℕ} {E : Finset (A × B)} {a : A} {b : B} (h : (a, b) ∈ E) :
    cmin c E a ≤ c b := by
  unfold cmin
  split
  · rename_i hne
    exact Finset.inf'_le c (mem_nbrs.mpr h)
  · rename_i hne
    exact absurd ⟨b, mem_nbrs.mpr h⟩ hne

/-- Pointwise monotonicity of `cmin` in the counter: `c ≤ c'` implies
`cmin c E a ≤ cmin c' E a`. This is the `cmin` half of P2 (main.tex:169) in the
form the round induction needs. PAPER: main.tex:169. -/
theorem cmin_mono {c c' : B → ℕ} (h : ∀ b, c b ≤ c' b) (E : Finset (A × B)) (a : A) :
    cmin c E a ≤ cmin c' E a := by
  unfold cmin
  by_cases hne : (Nbrs E a).Nonempty
  · simp only [hne, dite_true]
    exact Finset.le_inf' hne c' (fun b hb => le_trans (Finset.inf'_le c hb) (h b))
  · simp only [hne, dite_false]
    exact le_refl 0

/-- The counter of a `B`-vertex in `B(N)` is incremented. INTERNAL: unfolds
`stepC` (main.tex:139). -/
theorem stepC_eq_of_mem {c : B → ℕ} {N : Finset (A × B)} {b : B} (hb : b ∈ Bverts N) :
    stepC c N b = c b + 1 := by
  unfold stepC
  simp [hb]

/-- The counter of a `B`-vertex outside `B(N)` is unchanged. INTERNAL: unfolds
`stepC` (main.tex:139). -/
theorem stepC_eq_of_not_mem {c : B → ℕ} {N : Finset (A × B)} {b : B} (hb : b ∉ Bverts N) :
    stepC c N b = c b := by
  unfold stepC
  simp [hb]

/-- The counter never decreases in a round. This is the `c` half of P2
(main.tex:169). PAPER: main.tex:169. -/
theorem stepC_mono (c : B → ℕ) (N : Finset (A × B)) (b : B) : c b ≤ stepC c N b := by
  unfold stepC
  split <;> omega

/-- Membership in the updated matching `stepM M N`: an edge either survives from
`M` with its `B`-endpoint outside `B(N)`, or is newly added from `N`.
INTERNAL: unfolds `stepM` (main.tex:138). -/
theorem mem_stepM {M N : Finset (A × B)} {a : A} {b : B} :
    (a, b) ∈ stepM M N ↔ ((a, b) ∈ M ∧ b ∉ Bverts N) ∨ (a, b) ∈ N := by
  unfold stepM
  simp only [Finset.mem_union, Finset.mem_filter]

/-- On a demand edge, the counter equals `cmin` at the `A`-endpoint.
INTERNAL: unfolds `Demand` (main.tex:136). -/
theorem demand_c_eq_cmin {E M : Finset (A × B)} {c : B → ℕ} {a : A} {b : B}
    (h : (a, b) ∈ Demand E M c) : c b = cmin c E a := by
  unfold Demand at h
  simp only [Finset.mem_filter] at h
  exact h.2.2

/-- A matched `B`-vertex lies in `B(M)`. INTERNAL: unfolds `Bverts` (main.tex:138). -/
theorem mem_Bverts {M : Finset (A × B)} {a : A} {b : B} (h : (a, b) ∈ M) : b ∈ Bverts M := by
  unfold Bverts
  exact Finset.mem_image.mpr ⟨(a, b), h, rfl⟩

/-! ## The last-match invariant, P1, and the round induction -/

/-- One round preserves the last-match bound `c(b) ≤ cmin(a) + 1` on every
`M`-edge. A retained edge keeps its counter and gains monotonicity of `cmin`; a
new edge comes from `N ⊆ Demand`, so its counter was already `cmin(a)` before
being incremented. INTERNAL: the induction step of main.tex:211. -/
theorem step_matched_bound {E : Finset (A × B)} {M : Finset (A × B)} {c : B → ℕ}
    {N : Finset (A × B)} (hN : IsMatching (Demand E M c) N)
    (ih : ∀ {a : A} {b : B}, (a, b) ∈ M → c b ≤ cmin c E a + 1) :
    ∀ {a : A} {b : B}, (a, b) ∈ stepM M N → stepC c N b ≤ cmin (stepC c N) E a + 1 := by
  intro a b hab
  rw [mem_stepM] at hab
  rcases hab with ⟨hM, hbN⟩ | hNmem
  · rw [stepC_eq_of_not_mem hbN]
    have h1 := ih hM
    have h2 := cmin_mono (fun x => stepC_mono c N x) E a
    omega
  · have hd : (a, b) ∈ Demand E M c := hN.1 hNmem
    have hcb : c b = cmin c E a := demand_c_eq_cmin hd
    have hbN : b ∈ Bverts N := mem_Bverts hNmem
    rw [stepC_eq_of_mem hbN, hcb]
    have h2 := cmin_mono (fun x => stepC_mono c N x) E a
    omega

/-- **Last-match invariant.** In every reachable state, `c(b) ≤ cmin(a) + 1` for
every matched edge `(a,b) ∈ M`. This is the form of the paper's "most recently
matched" step (main.tex:211) that survives a reachability induction.
PAPER: main.tex:211. -/
theorem reachable_matched_counter_le_cmin_add_one {E : Finset (A × B)}
    {M : Finset (A × B)} {c : B → ℕ} (hReach : Reachable E M c) :
    ∀ {a : A} {b : B}, (a, b) ∈ M → c b ≤ cmin c E a + 1 := by
  induction hReach with
  | init =>
      intro a b hab
      simp at hab
  | step hr hN ih => exact step_matched_bound hN ih

/-- One round preserves P1: a `B`-vertex unmatched after the round was already
unmatched before it, so its counter was already `0`. If `b ∈ B(N)` it would be
matched by `N ⊆ stepM M N`; otherwise `stepC` leaves it unchanged and an old
`M`-edge at it would survive. INTERNAL: the induction step of P1
(main.tex:168). -/
theorem step_unmatched_zero {M : Finset (A × B)} {c : B → ℕ}
    {N : Finset (A × B)} {b : B}
    (ih : (∀ a : A, (a, b) ∉ M) → c b = 0)
    (hb : ∀ a : A, (a, b) ∉ stepM M N) : stepC c N b = 0 := by
  by_cases hbN : b ∈ Bverts N
  · obtain ⟨⟨a', b'⟩, heN, he2⟩ := Finset.mem_image.mp hbN
    simp only at he2
    subst he2
    have hsub : N ⊆ stepM M N := by
      intro x hx
      rw [mem_stepM]
      exact Or.inr hx
    exact absurd (hsub heN) (hb a')
  · rw [stepC_eq_of_not_mem hbN]
    apply ih
    intro a ha
    exact hb a (by rw [mem_stepM]; exact Or.inl ⟨ha, hbN⟩)

/-- **P1.** In every reachable state, a `B`-vertex unmatched in `M` has counter
`0`; equivalently, it has never received a mate (main.tex:168, used at
main.tex:213). PAPER: main.tex:168. -/
theorem reachable_c_eq_zero_of_unmatched {E : Finset (A × B)} {M : Finset (A × B)}
    {c : B → ℕ} (hReach : Reachable E M c) {b : B} (hb : ∀ a : A, (a, b) ∉ M) :
    c b = 0 := by
  induction hReach with
  | init => rfl
  | step hr hN ih => exact step_unmatched_zero ih hb

/-! ## Telescoping the local bound along the path -/

/-- If consecutive values of `g : Fin (k+1) → ℕ` grow by at most one, then
`g 0 ≤ g (Fin.last k) + k`. This is the paper's `cmin(a_k) ≥ cmin(a_0) - k`
(main.tex:213), stated without subtraction. INTERNAL arithmetic, TEXLINE:
main.tex:209-213. -/
theorem telescope {k : ℕ} (g : Fin (k + 1) → ℕ)
    (hstep : ∀ i : Fin k, g i.castSucc ≤ g i.succ + 1) :
    g 0 ≤ g (Fin.last k) + k := by
  have key : ∀ i : Fin (k + 1), g 0 ≤ g i + i.val := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ n ih =>
        have h1 := hstep n
        have hv1 : (n.castSucc : Fin (k + 1)).val = n.val := Fin.val_castSucc n
        have hv2 : (n.succ : Fin (k + 1)).val = n.val + 1 := Fin.val_succ n
        omega
  have hlast : (Fin.last k : Fin (k + 1)).val = k := Fin.val_last k
  have hfin := key (Fin.last k)
  omega

end Formalization3KonradEsa26Matchin.Analysis.PathBound

/-- First conclusion of `lem:aug-path-length` (main.tex:200-202): every explicit
simple augmenting path of length `2k+1` in `M_r ⊕ OPT`, with `M_r` the matching
of any reachable ALT state, starts at an `A`-vertex `a_0` with `cmin(a_0) ≤ k`.
PAPER: main.tex:200-202. -/
theorem Formalization3KonradEsa26Matchin.Analysis.lem_aug_path_length_path_bound {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (hprior : Formalization3KonradEsa26Matchin.Prior) (E : Finset (A × B)) (OPT : Finset (A × B)) (hOPT : Formalization3KonradEsa26Matchin.IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ) (hReach : Formalization3KonradEsa26Matchin.Reachable E M c) (k : ℕ) : ∀ P : Formalization3KonradEsa26Matchin.AugPath OPT M k, Formalization3KonradEsa26Matchin.cmin c E (P.a ⟨0, Nat.succ_pos k⟩) ≤ k := by
  intro P
  -- The local step `cmin(a_i) ≤ cmin(a_{i+1}) + 1` for every `i : Fin k`.
  have hstep : ∀ i : Fin k,
      Formalization3KonradEsa26Matchin.cmin c E (P.a i.castSucc) ≤
        Formalization3KonradEsa26Matchin.cmin c E (P.a i.succ) + 1 := by
    intro i
    have hopt : (P.a i.castSucc, P.b i.castSucc) ∈ E := hOPT.1 (P.opt_edge i.castSucc)
    have hm : (P.a i.succ, P.b i.castSucc) ∈ M := P.m_edge i
    have h1 : Formalization3KonradEsa26Matchin.cmin c E (P.a i.castSucc) ≤
        c (P.b i.castSucc) :=
      Formalization3KonradEsa26Matchin.Analysis.PathBound.cmin_le hopt
    have h2 : c (P.b i.castSucc) ≤
        Formalization3KonradEsa26Matchin.cmin c E (P.a i.succ) + 1 :=
      Formalization3KonradEsa26Matchin.Analysis.PathBound.reachable_matched_counter_le_cmin_add_one
        hReach hm
    omega
  -- Telescope to `cmin(a_k) ≥ cmin(a_0) - k`.
  have htel :=
    Formalization3KonradEsa26Matchin.Analysis.PathBound.telescope
      (fun i => Formalization3KonradEsa26Matchin.cmin c E (P.a i)) hstep
  -- The last `B`-vertex is unmatched, hence has counter `0`, hence `cmin(a_k) = 0`.
  have hzero : c (P.b (Fin.last k)) = 0 :=
    Formalization3KonradEsa26Matchin.Analysis.PathBound.reachable_c_eq_zero_of_unmatched
      hReach P.last_unmatched
  have hopt_last : (P.a (Fin.last k), P.b (Fin.last k)) ∈ E :=
    hOPT.1 (P.opt_edge (Fin.last k))
  have hle : Formalization3KonradEsa26Matchin.cmin c E (P.a (Fin.last k)) ≤
      c (P.b (Fin.last k)) :=
    Formalization3KonradEsa26Matchin.Analysis.PathBound.cmin_le hopt_last
  have hmin_zero : Formalization3KonradEsa26Matchin.cmin c E (P.a (Fin.last k)) = 0 :=
    Nat.eq_zero_of_le_zero (hzero ▸ hle)
  rw [hmin_zero, Nat.zero_add] at htel
  simpa using htel

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `lem_aug_path_length_path_bound` from the last-match invariant
  `reachable_matched_counter_le_cmin_add_one`, P1
  `reachable_c_eq_zero_of_unmatched`, P2 (`stepC_mono`, `cmin_mono`) and
  `telescope`; the `cmin` fallback is discharged in `cmin_le`/`cmin_mono`, so no
  application rests on an empty neighbourhood. Helpers live in the sub-namespace
  `Analysis.PathBound` to keep them clear of the parallel count-bound file.
-/
