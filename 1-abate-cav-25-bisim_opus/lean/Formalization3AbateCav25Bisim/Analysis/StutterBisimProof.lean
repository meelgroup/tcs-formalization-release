import Formalization3AbateCav25Bisim.Model.Program
import Formalization3AbateCav25Bisim.Model.Prior
import Formalization3AbateCav25Bisim.Meta.ModelClosure

/-!
# Successful verification yields a stutter-insensitive bisimulation

This file proves conjunct (A) of `theorem experiment:quotient` (target.tex:325, first
sentence): if `Program.run` returns a quotient, that is, the piecewise verifier
eqn:cert2 (text/ndbl.tex:201-206) answered UNSAT on an exact oracle, then the kernel
of the accepted classifier `f θ̂` is a stutter-insensitive bisimulation
(Definition def:stuttBisim, text/prelims.tex:97-100).

The paper does not prove this step itself. It rests on Corollary col:boundednamjoshi
(text/ndbl.tex:69-84), on Theorem thm:boundednamjoshi (whose proof treats only the
first disjunct) and on the cited Theorem thm:namjoshi (Namjoshi 1997, text/ndbl.tex:7-21).
All three are proved here from scratch; nothing is borrowed.

Route:
* `StutterBisimAux.verify_sound`: an `true` verifier answer on an exact oracle gives
  `Ψ(θ̂, η̂_{f s}, s, t)` for every related pair.
* `StutterBisimAux.localCond_of_psi`: the piecewise ranking folds into the single
  ranking `rk u v := r (η̂ (f v)) u v` (text/ndbl.tex:189-192), giving Namjoshi's local
  conditions eq:first-eq:third in σ-form (`LocalCond`).
* `StutterBisimAux.block_exists`: from any related pair `(π m, t)` there is one matching
  block: `π` stays in the class for `dm ≥ 1` steps, a path segment from `t` stays in the
  class for `dt ≥ 1` steps, and the two endpoints are related again. Proved by nested
  strong induction on the lexicographic measure `(rk(π m, π m), rk(π (m+1), t))`.
* `StutterBisimAux.concat_path`: gluing infinitely many finite path segments into one
  infinite path, with the segment boundaries recorded.
* `StutterBisimAux.namjoshi_stutterBisim`: Namjoshi's theorem in σ-form, assembled
  from the two lemmas above.
-/

set_option autoImplicit false

namespace Formalization3AbateCav25Bisim.Analysis.StutterBisimAux

open Formalization3AbateCav25Bisim

/-- Soundness of the verifier on an exact oracle: if the counterexample query of
eqn:cert2 is UNSAT, every pair of related states satisfies `Ψ` for its class's ranking
parameter.

INTERNAL: oracle/Bool bridge for `Program.verify`.
TEXLINE: text/ndbl.tex:201-206 -/
theorem verify_sound {S C Θ H : Type*} {k : ℕ} (O : SatOracle S) (hO : O.Exact)
    (σ : Fin k → S → S) (f : Θ → S → C) (r : H → S → S → ℕ) (θ : Θ) (η : C → H)
    (h : Program.verify O σ f r θ η = true) :
    ∀ s t, f θ s = f θ t → Psi σ f r θ (η (f θ s)) s t := by
  intro s t hst
  by_contra hneg
  have hsat : O.sat₂ (fun s t => ∃ c : C, f θ s = c ∧ f θ t = c ∧ ¬ Psi σ f r θ (η c) s t)
      = true :=
    (hO.2 _).2 ⟨s, t, f θ s, rfl, hst.symm, hneg⟩
  unfold Program.verify at h
  rw [hsat] at h
  exact absurd h (by decide)

/-- Namjoshi's local well-founded-bisimulation conditions eq:first-eq:third for the
kernel of `g`, with the transition relation presented by `k` successor functions and a
single ranking `rk : S → S → ℕ`.

INTERNAL: the σ-form of the hypothesis of Theorem thm:namjoshi.
TEXLINE: text/ndbl.tex:7-21, 33-41 -/
def LocalCond {S C : Type*} {k : ℕ} (σ : Fin k → S → S) (g : S → C) (rk : S → S → ℕ) :
    Prop :=
  ∀ s t, g s = g t → ∀ i : Fin k,
    (∃ j, g (σ i s) = g (σ j t)) ∨
    (g s = g (σ i s) ∧ rk (σ i s) (σ i s) < rk s s) ∨
    (∃ j, g t = g (σ j t) ∧ rk (σ i s) (σ j t) < rk (σ i s) t)

/-- The piecewise ranking family `η : C → H` folds into the single ranking
`rk u v := r (η (f v)) u v`: in disjuncts (2) and (3) of `Ψ` every second argument
stays in the class of `s`.

PAPER: text/ndbl.tex:189-192 ("While logically equivalent, ...") -/
theorem localCond_of_psi {S C Θ H : Type*} {k : ℕ}
    (σ : Fin k → S → S) (f : Θ → S → C) (r : H → S → S → ℕ) (θ : Θ) (η : C → H)
    (h : ∀ s t, f θ s = f θ t → Psi σ f r θ (η (f θ s)) s t) :
    LocalCond σ (f θ) (fun u v => r (η (f θ v)) u v) := by
  intro s t hst i
  rcases h s t hst i with ⟨j, hj⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2⟩
  · exact Or.inl ⟨j, hj⟩
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    show r (η (f θ (σ i s))) (σ i s) (σ i s) < r (η (f θ s)) s s
    rw [← h1]; exact h2
  · refine Or.inr (Or.inr ⟨j, h1, ?_⟩)
    show r (η (f θ (σ j t))) (σ i s) (σ j t) < r (η (f θ t)) (σ i s) t
    rw [← h1, ← hst]; exact h2

/-- One matching block. Under the local conditions, for a path `π` and a state `t`
related to `π m`, there are `dm, dt ≥ 1` and a path segment `τ` from `t` such that
`π m, …, π (m+dm-1)` and `τ 0, …, τ (dt-1)` all lie in the class of `t`, and
`π (m+dm)` is related to `τ dt`. Stuttering is finite because the measure
`(rk(π m, π m), rk(π (m+1), t))` decreases lexicographically on every non-matching step.

INTERNAL: the finite-stuttering step of Namjoshi's argument.
TEXLINE: text/ndbl.tex:18-21 -/
theorem block_exists {S C : Type*} {k : ℕ} (σ : Fin k → S → S) (g : S → C)
    (rk : S → S → ℕ) (hloc : LocalCond σ g rk) (π : ℕ → S)
    (hπ : ∀ n, ∃ i, σ i (π n) = π (n + 1)) :
    ∀ m t, g (π m) = g t → ∃ dm dt : ℕ, ∃ τ : ℕ → S, 0 < dm ∧ 0 < dt ∧ τ 0 = t ∧
      (∀ p < dt, ∃ i, σ i (τ p) = τ (p + 1)) ∧ g (π (m + dm)) = g (τ dt) ∧
      (∀ x < dm, g (π (m + x)) = g t) ∧ (∀ y < dt, g (τ y) = g t) := by
  suffices H : ∀ D m, rk (π m) (π m) = D → ∀ t, g (π m) = g t →
      ∃ dm dt : ℕ, ∃ τ : ℕ → S, 0 < dm ∧ 0 < dt ∧ τ 0 = t ∧
      (∀ p < dt, ∃ i, σ i (τ p) = τ (p + 1)) ∧ g (π (m + dm)) = g (τ dt) ∧
      (∀ x < dm, g (π (m + x)) = g t) ∧ (∀ y < dt, g (τ y) = g t) from
    fun m t h => H _ m rfl t h
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ihD =>
  intro m hD
  suffices H2 : ∀ E t, rk (π (m + 1)) t = E → g (π m) = g t →
      ∃ dm dt : ℕ, ∃ τ : ℕ → S, 0 < dm ∧ 0 < dt ∧ τ 0 = t ∧
      (∀ p < dt, ∃ i, σ i (τ p) = τ (p + 1)) ∧ g (π (m + dm)) = g (τ dt) ∧
      (∀ x < dm, g (π (m + x)) = g t) ∧ (∀ y < dt, g (τ y) = g t) from
    fun t h => H2 _ t rfl h
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ihE =>
  intro t hE hmt
  obtain ⟨i, hi⟩ := hπ m
  rcases hloc (π m) t hmt i with ⟨j, hj⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2⟩
  · -- (1) an immediate matching transition
    refine ⟨1, 1, fun p => if p = 0 then t else σ j t, one_pos, one_pos, by simp, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have : p = 0 := by omega
      subst this
      exact ⟨j, by simp⟩
    · simp only [one_ne_zero, ite_false]
      rw [← hi]; exact hj
    · intro x hx
      have : x = 0 := by omega
      subst this
      simpa using hmt
    · intro y hy
      have : y = 0 := by omega
      subst this
      simp
  · -- (2) `π` stutters; the diagonal rank of `π` decreases
    rw [hi] at h1 h2
    obtain ⟨dm, dt, τ, hdm, hdt, hτ0, hτp, hnext, hx, hy⟩ :=
      ihD _ (by omega) (m + 1) rfl t (h1.symm.trans hmt)
    refine ⟨dm + 1, dt, τ, by omega, hdt, hτ0, hτp, ?_, ?_, hy⟩
    · rw [show m + (dm + 1) = m + 1 + dm by omega]; exact hnext
    · intro x hx'
      rcases x with _ | x
      · simpa using hmt
      · rw [show m + (x + 1) = m + 1 + x by omega]; exact hx x (by omega)
  · -- (3) `t` stutters; `rk (π (m+1)) ·` decreases
    rw [hi] at h2
    obtain ⟨dm, dt, τ, hdm, hdt, hτ0, hτp, hnext, hx, hy⟩ :=
      ihE _ (by omega) (σ j t) rfl (hmt.trans h1)
    refine ⟨dm, dt + 1, fun p => if p = 0 then t else τ (p - 1), hdm, by omega, by simp,
      ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases p with _ | p
      · exact ⟨j, by simp [hτ0]⟩
      · obtain ⟨i', hi'⟩ := hτp p (by omega)
        exact ⟨i', by simpa using hi'⟩
    · simpa using hnext
    · intro x hx'
      rw [hx x hx', ← h1]
    · intro y hy'
      rcases y with _ | y
      · simp
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [hy y (by omega), ← h1]

/-- Gluing infinitely many finite, non-empty path segments `seg k 0, …, seg k (len k)`,
where each segment ends where the next begins, into one infinite path. Segment `k`
occupies the positions `[B k, B (k+1))` of the result.

INTERNAL: index bookkeeping for building the matching path. -/
theorem concat_path {X : Type*} (R : X → X → Prop) (len : ℕ → ℕ) (seg : ℕ → ℕ → X)
    (B : ℕ → ℕ) (hB0 : B 0 = 0) (hBs : ∀ k, B (k + 1) = B k + len k)
    (hlen : ∀ k, 0 < len k) (hpath : ∀ k p, p < len k → R (seg k p) (seg k (p + 1)))
    (hglue : ∀ k, seg (k + 1) 0 = seg k (len k)) :
    ∃ π' : ℕ → X, IsPath R π' ∧ π' 0 = seg 0 0 ∧
      ∀ k n, B k ≤ n → n < B (k + 1) → π' n = seg k (n - B k) := by
  have hBmono : StrictMono B := strictMono_nat_of_lt_succ fun k => by
    rw [hBs]; have := hlen k; omega
  have hBge : ∀ k, k ≤ B k := fun k => hBmono.id_le k
  have hex : ∀ n, ∃ k, n < B (k + 1) := fun n => ⟨n, by have := hBge (n + 1); omega⟩
  classical
  let K : ℕ → ℕ := fun n => Nat.find (hex n)
  have hK1 : ∀ n, n < B (K n + 1) := fun n => Nat.find_spec (hex n)
  have hK0 : ∀ n, B (K n) ≤ n := by
    intro n
    rcases h : K n with _ | k
    · rw [hB0]; exact Nat.zero_le _
    · have hlt : k < K n := by omega
      have := Nat.find_min (hex n) hlt
      omega
  have hKu : ∀ k n, B k ≤ n → n < B (k + 1) → K n = k := by
    intro k n h1 h2
    have hle : K n ≤ k := Nat.find_min' (hex n) h2
    rcases Nat.lt_or_ge (K n) k with hlt | hge
    · have : B (K n + 1) ≤ B k := hBmono.monotone (by omega)
      have := hK1 n
      omega
    · omega
  refine ⟨fun n => seg (K n) (n - B (K n)), ?_, ?_, ?_⟩
  · intro n
    have h1 := hK0 n
    have h2 := hK1 n
    show R (seg (K n) (n - B (K n))) (seg (K (n + 1)) (n + 1 - B (K (n + 1))))
    rcases Nat.lt_or_ge (n + 1) (B (K n + 1)) with hlt | hge
    · have hK : K (n + 1) = K n := hKu (K n) (n + 1) (by omega) hlt
      rw [hK, show n + 1 - B (K n) = n - B (K n) + 1 by omega]
      apply hpath
      have := hBs (K n); omega
    · have heq : n + 1 = B (K n + 1) := by omega
      have hK : K (n + 1) = K n + 1 := hKu (K n + 1) (n + 1) (by omega)
        (by rw [heq]; exact hBmono (by omega))
      rw [hK, heq, Nat.sub_self, hglue]
      have hB := hBs (K n)
      have hp := hpath (K n) (n - B (K n)) (by omega)
      rwa [show n - B (K n) + 1 = len (K n) by omega] at hp
  · show seg (K 0) (0 - B (K 0)) = seg 0 0
    rw [hKu 0 0 (by rw [hB0]) (by rw [hBs, hB0]; have := hlen 0; omega)]
    simp
  · intro k n h1 h2
    show seg (K n) (n - B (K n)) = seg k (n - B k)
    rw [hKu k n h1 h2]

/-- **Namjoshi's theorem in σ-form.** If the kernel of `g` is label-preserving and
satisfies the local conditions eq:first-eq:third for some ranking `rk : S → S → ℕ`,
then it is a stutter-insensitive bisimulation.

PAPER: text/ndbl.tex:7-17 (Theorem thm:namjoshi), in the bounded-branching form of
Theorem thm:boundednamjoshi (text/ndbl.tex:33-54).
BORROWED: Namjoshi, FSTTCS 1997, Theorem 1 (cited as DBLP:conf/fsttcs/Namjoshi97);
proved here from scratch rather than assumed. -/
theorem namjoshi_stutterBisim {S Pi C : Type*} {k : ℕ} (M : LTS S Pi k) (g : S → C)
    (rk : S → S → ℕ) (hloc : LocalCond M.succ g rk)
    (hLP : ∀ s t, g s = g t → M.label s = M.label t) :
    IsStutterBisim M (fun s t => g s = g t) := by
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩, hLP, ?_⟩
  intro s s' hss π hπ hπ0
  have hss' : g s = g s' := hss
  have hπs : ∀ n, ∃ i, M.succ i (π n) = π (n + 1) := hπ
  have hblk := block_exists M.succ g rk hloc π hπs
  let Sub := {p : ℕ × S // g (π p.1) = g p.2}
  have hblk' : ∀ p : Sub, ∃ dm dt : ℕ, ∃ τ : ℕ → S, 0 < dm ∧ 0 < dt ∧ τ 0 = p.1.2 ∧
      (∀ q < dt, ∃ i, M.succ i (τ q) = τ (q + 1)) ∧ g (π (p.1.1 + dm)) = g (τ dt) ∧
      (∀ x < dm, g (π (p.1.1 + x)) = g p.1.2) ∧ (∀ y < dt, g (τ y) = g p.1.2) :=
    fun p => hblk p.1.1 p.1.2 p.2
  choose dm dt τ hdm hdt hτ0 hτp hnext hx hy using hblk'
  let nxt : Sub → Sub := fun p => ⟨(p.1.1 + dm p, τ p (dt p)), hnext p⟩
  let start : Sub := ⟨(0, s'), by rw [hπ0]; exact hss'⟩
  let A : ℕ → Sub := fun j => nxt^[j] start
  have hA : ∀ j, A (j + 1) = nxt (A j) := fun j => Function.iterate_succ_apply' nxt j start
  let B : ℕ → ℕ := fun j => Nat.rec 0 (fun l acc => acc + dt (A l)) j
  have hBs : ∀ j, B (j + 1) = B j + dt (A j) := fun _ => rfl
  obtain ⟨π', hπ'path, hπ'0, hπ'seg⟩ := concat_path M.trans (fun j => dt (A j))
    (fun j => τ (A j)) B rfl hBs (fun j => hdt _) (fun j q hq => hτp _ q hq)
    (fun j => by rw [hτ0, hA])
  refine ⟨π', hπ'path, ?_, ?_⟩
  · rw [hπ'0, hτ0]; rfl
  · refine ⟨fun j => (A j).1.1, B, rfl, rfl, ?_, ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun j => ?_
      show (A j).1.1 < (A (j + 1)).1.1
      rw [hA]
      show (A j).1.1 < (A j).1.1 + dm (A j)
      have := hdm (A j); omega
    · refine strictMono_nat_of_lt_succ fun j => ?_
      rw [hBs]; have := hdt (A j); omega
    · intro j m n h1 h2 h3 h4
      show g (π m) = g (π' n)
      have h1' : (A j).1.1 ≤ m := h1
      have h2': m < (A j).1.1 + dm (A j) := by
        have : (A (j + 1)).1.1 = (A j).1.1 + dm (A j) := by rw [hA]
        have h2'' : m < (A (j + 1)).1.1 := h2
        omega
      rw [hπ'seg j n h3 h4]
      have hxm := hx (A j) (m - (A j).1.1) (by omega)
      rw [show (A j).1.1 + (m - (A j).1.1) = m by omega] at hxm
      rw [hxm, hy (A j) (n - B j) (by rw [hBs] at h4; omega)]

end Formalization3AbateCav25Bisim.Analysis.StutterBisimAux

/-- Proof-side owner for `Formalization3AbateCav25Bisim.experiment_quotient_bisim`; its
statement is fixed by the proof charter. A successful run (piecewise verifier UNSAT on an
exact oracle) makes the kernel of `f θ̂` a stutter-insensitive bisimulation.

PAPER: target.tex:325 (first sentence of `experiment:quotient`); text/ndbl.tex:69-84,
199, 206. -/
theorem Formalization3AbateCav25Bisim.Analysis.experiment_quotient_bisim_proof (hprior : Prior)
    {S Pi Θ H C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : LTS S Pi k) (f : Θ → S → C) (r : H → S → S → ℕ) (θhat : Θ) (ηhat : C → H)
    (hLP : ∀ s t : S, f θhat s = f θhat t → M.label s = M.label t)
    (O : SatOracle S) (hO : O.Exact)
    (Q : FiniteQuotient C Pi) (hrun : Program.run O M f r θhat ηhat = some Q) :
    IsStutterBisim M (fun s t => f θhat s = f θhat t) := by
  have hver : Program.verify O M.succ f r θhat ηhat = true := by
    unfold Program.run at hrun
    split at hrun
    · rename_i h; exact h
    · exact absurd hrun (by simp)
  exact StutterBisimAux.namjoshi_stutterBisim M (f θhat) _
    (StutterBisimAux.localCond_of_psi M.succ f r θhat ηhat
      (StutterBisimAux.verify_sound O hO M.succ f r θhat ηhat hver)) hLP

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · Namjoshi (σ-form) proved from scratch via a one-block lemma
  (lexicographic rank measure) and path concatenation; no `Prior` field used.
-/

namespace Formalization3AbateCav25Bisim.Analysis.StutterBisimAux

/-- The single ranking counterexample query in eqn:cert is precisely the
constant family case of the piecewise query in eqn:cert2. -/
theorem verify_constant_ranking {S C Θ H : Type*} {k : ℕ} (O : SatOracle S)
    (σ : Fin k → S → S) (f : Θ → S → C) (r : H → S → S → ℕ) (θ : Θ) (η : H) :
    Program.verify O σ f r θ (fun _ => η) =
      !(O.sat₂ fun s t => f θ s = f θ t ∧ ¬ Psi σ f r θ η s t) := by
  have q : (fun s t => ∃ c : C, f θ s = c ∧ f θ t = c ∧ ¬ Psi σ f r θ η s t) =
      (fun s t => f θ s = f θ t ∧ ¬ Psi σ f r θ η s t) := by
    funext s t
    apply propext
    constructor
    · rintro ⟨c, hs, ht, hn⟩
      exact ⟨hs.trans ht.symm, hn⟩
    · rintro ⟨h, hn⟩
      exact ⟨f θ t, h, rfl, hn⟩
  unfold Program.verify
  rw [q]

end Formalization3AbateCav25Bisim.Analysis.StutterBisimAux
