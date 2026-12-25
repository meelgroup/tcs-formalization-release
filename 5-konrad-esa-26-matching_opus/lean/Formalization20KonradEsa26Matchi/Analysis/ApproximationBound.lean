import Formalization20KonradEsa26Matchi.Model.Prior
import Formalization20KonradEsa26Matchi.Model.Prelude
import Formalization20KonradEsa26Matchi.Model.Program
import Formalization20KonradEsa26Matchi.Meta.ModelClosure
import Formalization20KonradEsa26Matchi.Analysis.RunInvariants

/-!
# Approximation bound of Algorithm 1 (Theorem `experiment:alt`, part 2)

`alt_output_approx_owner`: after `roundBudget ε = ⌊49/ε²⌋₊` rounds, the returned
matching `M_T` satisfies `(1 - ε)·|M'| ≤ |M_T|` for every matching `M'` of `G`, for
every `ε > 0` and every admissible choice of the maximal matchings `N_r`. The proof is
closed outright and uses no field of `Prior`.

## The argument, and where it departs from the paper (target.tex:245-268)

The ingredients are the paper's: Properties P1-P3 (target.tex:166-170), the step
`cmin(a_i) − 1 ≤ cmin(a_{i+1})` of Lemma `lem:aug-path-length` (target.tex:203-213),
and a double count of counter increases below a threshold (eqn:391, eqn:555).
Three repairs were needed.

* **Slack invariant instead of history.** The "iteration s when a_{i+1} was most
  recently matched" argument (target.tex:209-212) is replaced by the run invariant
  `c(b) ≤ cmin(a) + 1` for `ab ∈ M_r` (`altState_inv`).
* **No augmenting-path decomposition.** Lemma `lem:aug-path-length`'s bound on paths
  starting at high-`cmin` free vertices is replaced by a level count. One
  alternating step `a ↦ M(M'(a))` maps `{a ∈ A(M') : cmin ≥ j+1}` injectively into
  `{a ∈ A(M_r) : cmin ≥ j}` (`level_step`). Telescoping over `j < K` gives
  `K·#{a ∈ A(M') \ A(M_r) : cmin ≥ K} ≤ |A(M') ∩ A(M_r)| + K·|A(M_r) \ A(M')|`
  (`level_telescope`). Here `S_r` is all of `A(M') \ A(M_r)`; the path-start
  subtlety disappears because the `M_r`-only vertices are counted explicitly.
* **One summed count with integer threshold `K = ⌈2/ε⌉₊`.** The paper splits the rounds
  into heavy ones (at most `36/ε²`) and light ones (at least `13/ε²`). Its per-vertex
  bounds `6/ε` and `2/ε` are off by the ceiling when these are not integers. With
  that correction, its `13/(6ε)` versus `2/ε` comparison fails for moderate `ε`.
  Here every free `M'`-vertex with `cmin < K` in round `r` contributes an event:
  either it is matched by `N_r` and the counter of its new partner (which is in
  `B(M_T)` by P1) rises from below `K`, or its `cmin` rises from below `K` (P3).
  Each vertex has at most `K` such events (`event_count`). Summing gives
  `T·K·|M'| ≤ K²(|M'| + |M_T|) + T(K+1)|M_T|` (`run_count`). Under
  `|M_T| < (1-ε)|M'|` and `0 < ε < 1` this contradicts `T = ⌊49/ε²⌋₊`
  (`budget_contra`). The case `ε ≥ 1` is trivial.

The literal round budget `⌊49/ε²⌋₊` of the statement is unchanged.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Formalization20KonradEsa26Matchi.Analysis

open Finset

section Static

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- `cmin(a) ≤ c(b)` for every neighbour `b` of `a`.

PAPER: target.tex:203 ("by definition of cmin(a_i) … c(b_{i+1}) ≥ cmin(a_i)"). -/
theorem cmin_le_of_mem (E : Finset (A × B)) (c : B → ℕ) {a : A} {b : B} (h : (a, b) ∈ E) :
    cmin E c a ≤ c b := by
  have hb : b ∈ nbr E a := by
    simp only [nbr, mem_image, mem_filter]
    exact ⟨(a, b), ⟨h, rfl⟩, rfl⟩
  have hne : (nbr E a).Nonempty := ⟨b, hb⟩
  rw [cmin, dif_pos hne]
  exact inf'_le c hb

/-- `cmin` is monotone in the counters.

INTERNAL: monotonicity of a minimum; used for Property P2 (target.tex:169).
TEXLINE: target.tex:169 -/
theorem cmin_mono (E : Finset (A × B)) {c c' : B → ℕ} (h : ∀ b, c b ≤ c' b) (a : A) :
    cmin E c a ≤ cmin E c' a := by
  unfold cmin
  split_ifs with hne
  · exact le_inf' hne c' (fun b hb => (inf'_le c hb).trans (h b))
  · exact le_rfl

/-- Lower bound for `cmin` at a vertex with at least one neighbour.

INTERNAL: universal property of the minimum; `cmin` is junk (`0`) on isolated vertices.
TEXLINE: target.tex:135 -/
theorem le_cmin (E : Finset (A × B)) (c : B → ℕ) {a : A} (hne : ∃ b, (a, b) ∈ E) {k : ℕ}
    (h : ∀ b, (a, b) ∈ E → k ≤ c b) : k ≤ cmin E c a := by
  obtain ⟨b0, hb0⟩ := hne
  have hne' : (nbr E a).Nonempty :=
    ⟨b0, by simp only [nbr, mem_image, mem_filter]; exact ⟨(a, b0), ⟨hb0, rfl⟩, rfl⟩⟩
  rw [cmin, dif_pos hne']
  refine le_inf' hne' c (fun b hb => ?_)
  simp only [nbr, mem_image, mem_filter] at hb
  obtain ⟨⟨a', b'⟩, ⟨he, hea⟩, rfl⟩ := hb
  simp only at hea
  subst hea
  exact h b' he

/-- For an edge set injective on `A`-ends, counting covered `A`-vertices with a property is
counting edges whose `A`-end has it.

INTERNAL: Finset bookkeeping for the edge-set encoding. -/
theorem card_coveredA_filter {M : Finset (A × B)} (hM : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f)
    (p : A → Prop) [DecidablePred p] :
    ((coveredA M).filter p).card = (M.filter (fun e => p e.1)).card := by
  rw [coveredA, filter_image, card_image_of_injOn]
  intro e he f hf h
  exact hM e (mem_filter.1 he).1 f (mem_filter.1 hf).1 h

/-- `|A(M)| = |M|` for an edge set injective on `A`-ends.

INTERNAL: Finset bookkeeping for the edge-set encoding. -/
theorem card_coveredA {M : Finset (A × B)} (hM : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) :
    (coveredA M).card = M.card :=
  card_image_of_injOn (fun e he f hf h => hM e he f hf h)

/-- `|B(M)| = |M|` for an edge set injective on `B`-ends.

INTERNAL: Finset bookkeeping for the edge-set encoding (used for `|B_out| = |M_out|`,
target.tex:260). -/
theorem card_coveredB {M : Finset (A × B)} (hM : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f) :
    (coveredB M).card = M.card :=
  card_image_of_injOn (fun e he f hf h => hM e he f hf h)

/-- Level inequality: `#{a ∈ A(M') : cmin a ≥ j+1} ≤ #{a ∈ A(M) : cmin a ≥ j}`.
The map is one alternating step `a ↦ M(M'(a))`: if `cmin a ≥ j+1 ≥ 1` then the
`M'`-partner `b` has `c b ≥ 1`, so `b` is `M`-matched (P1), and its `M`-partner `a'`
has `cmin a' ≥ c b - 1 ≥ j` (slack invariant).

INTERNAL: this is the single step `cmin(a_i) − 1 ≤ cmin(a_{i+1})` of Lemma
`lem:aug-path-length`, aggregated over all vertices instead of along one path.
TEXLINE: target.tex:203-213 -/
theorem level_step (E M M' : Finset (A × B)) (c : B → ℕ) (hM : IsMatching E M)
    (hM' : IsMatching E M') (hP1 : ∀ b, b ∉ coveredB M → c b = 0)
    (hslack : ∀ e ∈ M, c e.2 ≤ cmin E c e.1 + 1) (j : ℕ) :
    ((coveredA M').filter (fun a => j + 1 ≤ cmin E c a)).card ≤
      ((coveredA M).filter (fun a => j ≤ cmin E c a)).card := by
  rw [card_coveredA_filter hM'.2.1, card_coveredA_filter hM.2.1]
  calc (M'.filter (fun e => j + 1 ≤ cmin E c e.1)).card
      = ((M'.filter (fun e => j + 1 ≤ cmin E c e.1)).image Prod.snd).card := by
        rw [card_image_of_injOn]
        intro e he f hf h
        exact hM'.2.2 e (mem_filter.1 he).1 f (mem_filter.1 hf).1 h
    _ ≤ ((M.filter (fun e => j ≤ cmin E c e.1)).image Prod.snd).card := by
        apply card_le_card
        intro b hb
        simp only [mem_image, mem_filter] at hb ⊢
        obtain ⟨e, ⟨he, hje⟩, rfl⟩ := hb
        have hce : cmin E c e.1 ≤ c e.2 := cmin_le_of_mem E c (hM'.1 he)
        have hcov : e.2 ∈ coveredB M := by
          by_contra hn
          have := hP1 _ hn
          omega
        simp only [coveredB, mem_image] at hcov
        obtain ⟨f, hf, hfe⟩ := hcov
        refine ⟨f, ⟨hf, ?_⟩, hfe⟩
        have := hslack f hf
        rw [hfe] at this
        omega
    _ ≤ (M.filter (fun e => j ≤ cmin E c e.1)).card := card_image_le

end Static

/-- Telescoping the level inequality: with `U = A(M')`, `V = A(M)`,
`k · #{a ∈ U \ V : cmin a ≥ k} + #{a ∈ U ∩ V : cmin a ≥ k} ≤ |U ∩ V| + k · |V \ U|`.

INTERNAL: replaces the disjoint-augmenting-path count in the second half of Lemma
`lem:aug-path-length` (free `M'`-vertices of large `cmin` are few, up to the
`M`-only vertices `V \ U`).
TEXLINE: target.tex:215-216 -/
theorem level_telescope {α : Type*} [DecidableEq α] (U V : Finset α) (f : α → ℕ)
    (hlev : ∀ j, (U.filter (fun a => j + 1 ≤ f a)).card ≤ (V.filter (fun a => j ≤ f a)).card)
    (k : ℕ) :
    k * ((U \ V).filter (fun a => k ≤ f a)).card + ((U ∩ V).filter (fun a => k ≤ f a)).card ≤
      (U ∩ V).card + k * (V \ U).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((U \ V).filter (fun a => k + 1 ≤ f a)).card ≤
        ((U \ V).filter (fun a => k ≤ f a)).card :=
      card_le_card (monotone_filter_right _ (fun a _ h => by omega))
    have hsplit : ∀ (X Y : Finset α) (p : α → Prop) [DecidablePred p],
        (X.filter p).card = ((X \ Y).filter p).card + ((X ∩ Y).filter p).card := by
      intro X Y p _
      rw [← card_union_of_disjoint]
      · congr 1
        ext a; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
      · rw [disjoint_left]
        intro a ha hb
        simp only [mem_filter, mem_sdiff, mem_inter] at ha hb
        exact ha.1.2 hb.1.2
    have h2 := hsplit U V (fun a => k + 1 ≤ f a)
    have h3 := hsplit V U (fun a => k ≤ f a)
    rw [inter_comm V U] at h3
    have h4 : ((V \ U).filter (fun a => k ≤ f a)).card ≤ (V \ U).card := card_filter_le _ _
    have h5 := hlev k
    have h6 := Nat.mul_le_mul_left k h1
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

section Step

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Line 7 of Algorithm 1 as an equation.

INTERNAL: unfolding lemma.
TEXLINE: target.tex:139 -/
theorem altStep_c (s : ALTState A B) (N : Finset (A × B)) (b : B) :
    (Program.altStep s N).c b = if b ∈ coveredB N then s.c b + 1 else s.c b := rfl

/-- Counters never decrease in one round.

PAPER: target.tex:169 (Property P2, `c(b)` part). -/
theorem altStep_c_le (s : ALTState A B) (N : Finset (A × B)) (b : B) :
    s.c b ≤ (Program.altStep s N).c b := by
  rw [altStep_c]; split_ifs <;> omega

/-- A matched `B`-vertex stays matched.

PAPER: target.tex:168 (Property P1). -/
theorem coveredB_altStep_left (s : ALTState A B) (N : Finset (A × B)) :
    coveredB s.M ⊆ coveredB (Program.altStep s N).M := by
  intro b hb
  simp only [coveredB, mem_image] at hb ⊢
  obtain ⟨e, he, rfl⟩ := hb
  by_cases hN : e.2 ∈ coveredB N
  · simp only [coveredB, mem_image] at hN
    obtain ⟨f, hf, hfe⟩ := hN
    exact ⟨f, by simp only [Program.altStep, mem_union]; exact Or.inr hf, hfe⟩
  · exact ⟨e, by simp only [Program.altStep, mem_union, mem_filter]; exact Or.inl ⟨he, hN⟩, rfl⟩

/-- `B(N_r)` is matched after round `r`.

INTERNAL: immediate from line 6.
TEXLINE: target.tex:138 -/
theorem coveredB_altStep_right (s : ALTState A B) (N : Finset (A × B)) :
    coveredB N ⊆ coveredB (Program.altStep s N).M := by
  intro b hb
  simp only [coveredB, mem_image] at hb ⊢
  obtain ⟨e, he, rfl⟩ := hb
  exact ⟨e, by simp only [Program.altStep, mem_union]; exact Or.inr he, rfl⟩

/-- `|M|` never decreases in one round.

PAPER: target.tex:168 (Property P1, "|M| never decreases"). -/
theorem card_altStep_le (E : Finset (A × B)) (s : ALTState A B) (N : Finset (A × B))
    (hM : IsMatching E s.M) :
    s.M.card ≤ (Program.altStep s N).M.card := by
  have hdisj : Disjoint (s.M.filter (fun e => e.2 ∉ coveredB N)) N := by
    rw [disjoint_left]
    intro e he heN
    exact (mem_filter.1 he).2 (mem_image_of_mem _ heN)
  have hM2 : (s.M.filter (fun e => e.2 ∈ coveredB N)).card ≤ N.card := by
    calc (s.M.filter (fun e => e.2 ∈ coveredB N)).card
        = ((s.M.filter (fun e => e.2 ∈ coveredB N)).image Prod.snd).card := by
          rw [card_image_of_injOn]
          intro e he f hf h
          exact hM.2.2 e (mem_filter.1 he).1 f (mem_filter.1 hf).1 h
      _ ≤ (coveredB N).card := by
          apply card_le_card
          intro b hb
          simp only [mem_image, mem_filter] at hb
          obtain ⟨e, ⟨_, h⟩, rfl⟩ := hb
          exact h
      _ ≤ N.card := card_image_le
  have hsum := card_filter_add_card_filter_not (s := s.M) (fun e => e.2 ∈ coveredB N)
  show s.M.card ≤ (s.M.filter (fun e => e.2 ∉ coveredB N) ∪ N).card
  rw [card_union_of_disjoint hdisj]
  omega

/-- Property P3: an unmatched `A`-vertex with a neighbour that is not matched by `N_r`
increases its `cmin` by at least one (maximality of `N_r` in `H_r`).

PAPER: target.tex:170 (Property P3). -/
theorem cmin_progress (E : Finset (A × B)) (s : ALTState A B) (N : Finset (A × B))
    (hN : IsMaximalMatching (Program.demandGraph E s) N) {a : A}
    (ha : a ∉ coveredA s.M) (haN : a ∉ coveredA N) (hne : ∃ b, (a, b) ∈ E) :
    cmin E s.c a + 1 ≤ cmin E (Program.altStep s N).c a := by
  apply le_cmin E _ hne
  intro b hb
  have h1 := cmin_le_of_mem E s.c hb
  rw [altStep_c]
  split_ifs with hbN
  · omega
  · rcases Nat.lt_or_ge (cmin E s.c a) (s.c b) with h | h
    · omega
    · exfalso
      have hd : (a, b) ∈ Program.demandGraph E s := by
        simp only [Program.demandGraph, mem_filter]
        exact ⟨hb, ha, by omega⟩
      obtain ⟨f, hf, hf'⟩ := hN.2 _ hd
      rcases hf' with h' | h'
      · exact haN (by simp only [coveredA, mem_image]; exact ⟨f, hf, h'⟩)
      · exact hbN (by simp only [coveredB, mem_image]; exact ⟨f, hf, h'⟩)

/-- One round preserves P1 (`b ∉ B(M) → c b = 0`) and the slack invariant
`c(b) ≤ cmin(a) + 1` for `ab ∈ M`.

INTERNAL: the slack invariant replaces the "most recently matched in iteration s"
history argument of Lemma `lem:aug-path-length`; P1 is target.tex:213.
TEXLINE: target.tex:209-213 -/
theorem altStep_inv (E : Finset (A × B)) (s : ALTState A B) (N : Finset (A × B))
    (hN : IsMatching (Program.demandGraph E s) N)
    (hP1 : ∀ b, b ∉ coveredB s.M → s.c b = 0)
    (hslack : ∀ e ∈ s.M, s.c e.2 ≤ cmin E s.c e.1 + 1) :
    (∀ b, b ∉ coveredB (Program.altStep s N).M → (Program.altStep s N).c b = 0) ∧
      ∀ e ∈ (Program.altStep s N).M,
        (Program.altStep s N).c e.2 ≤ cmin E (Program.altStep s N).c e.1 + 1 := by
  have hcm : ∀ a, cmin E s.c a ≤ cmin E (Program.altStep s N).c a :=
    cmin_mono E (altStep_c_le s N)
  constructor
  · intro b hb
    have h1 : b ∉ coveredB s.M := fun h => hb (coveredB_altStep_left s N h)
    have h2 : b ∉ coveredB N := fun h => hb (coveredB_altStep_right s N h)
    rw [altStep_c, if_neg h2]
    exact hP1 b h1
  · intro e he
    have he' : (e ∈ s.M ∧ e.2 ∉ coveredB N) ∨ e ∈ N := by
      simpa only [Program.altStep, mem_union, mem_filter] using he
    rcases he' with ⟨heM, heN⟩ | heN
    · rw [altStep_c, if_neg heN]
      exact (hslack e heM).trans (Nat.add_le_add_right (hcm e.1) 1)
    · have hd := hN.1 heN
      simp only [Program.demandGraph, mem_filter] at hd
      rw [altStep_c, if_pos (show e.2 ∈ coveredB N from mem_image_of_mem _ heN), hd.2.2]
      exact Nat.add_le_add_right (hcm e.1) 1

end Step

section Round

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Per-round count. With `S = A(M') \ A(M_r)` (free `M'`-vertices), every vertex of `S`
with `cmin < K` is either matched by `N_r` (then its new partner `b` has `c_r b < K`
and `c b` increases: an `EB`-event) or increases its `cmin` (P3: an `EA`-event);
the vertices of `S` with `cmin ≥ K` are bounded by `level_telescope`. Result:
`K·|M'| ≤ K·(#EA + #EB) + (K+1)·|M_r|`.

INTERNAL: one round of the paper's double count, merged over heavy and light rounds.
TEXLINE: target.tex:245-268 -/
theorem round_count (E : Finset (A × B)) (s : ALTState A B) (N M' : Finset (A × B))
    (Bfin : Finset B) (K : ℕ)
    (hM : IsMatching E s.M) (hM' : IsMatching E M')
    (hP1 : ∀ b, b ∉ coveredB s.M → s.c b = 0)
    (hslack : ∀ e ∈ s.M, s.c e.2 ≤ cmin E s.c e.1 + 1)
    (hN : IsMaximalMatching (Program.demandGraph E s) N)
    (hfin : coveredB (Program.altStep s N).M ⊆ Bfin) :
    K * M'.card ≤
      K * (((coveredA M').filter (fun a => cmin E s.c a < K ∧
              cmin E s.c a < cmin E (Program.altStep s N).c a)).card +
           (Bfin.filter (fun b => s.c b < K ∧ s.c b < (Program.altStep s N).c b)).card) +
      (K + 1) * s.M.card := by
  set U := coveredA M' with hUdef
  set V := coveredA s.M with hVdef
  set EA := U.filter (fun a => cmin E s.c a < K ∧
    cmin E s.c a < cmin E (Program.altStep s N).c a) with hEA
  set EB := Bfin.filter (fun b => s.c b < K ∧ s.c b < (Program.altStep s N).c b) with hEB
  have hU : U.card = M'.card := card_coveredA hM'.2.1
  have hV : V.card = s.M.card := card_coveredA hM.2.1
  have hUsplit : (U \ V).card + (U ∩ V).card = U.card := card_sdiff_add_card_inter U V
  have hVsplit : (V \ U).card + (U ∩ V).card = V.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter V U
  have hFsplit := card_filter_add_card_filter_not (s := U \ V) (fun a => K ≤ cmin E s.c a)
  have htel := level_telescope U V (cmin E s.c) (level_step E s.M M' s.c hM hM' hP1 hslack) K
  set Sm := (U \ V).filter (fun a => ¬ K ≤ cmin E s.c a) with hSmdef
  have hSm : Sm.card ≤ EA.card + EB.card := by
    have h := card_filter_add_card_filter_not (s := Sm) (fun a => a ∈ coveredA N)
    have hA : (Sm.filter (fun a => a ∉ coveredA N)).card ≤ EA.card := by
      apply card_le_card
      intro a ha
      simp only [hSmdef, mem_filter, mem_sdiff] at ha
      obtain ⟨⟨⟨haU, haV⟩, haK⟩, haN⟩ := ha
      have hne : ∃ b, (a, b) ∈ E := by
        simp only [hUdef, coveredA, mem_image] at haU
        obtain ⟨e, he, rfl⟩ := haU
        exact ⟨e.2, hM'.1 he⟩
      have := cmin_progress E s N hN haV haN hne
      simp only [hEA, mem_filter]
      exact ⟨haU, by omega, by omega⟩
    have hB : (Sm.filter (fun a => a ∈ coveredA N)).card ≤ EB.card := by
      have heq : Sm.filter (fun a => a ∈ coveredA N) = (coveredA N).filter (fun a => a ∈ Sm) := by
        ext a; simp only [mem_filter]; tauto
      rw [heq, card_coveredA_filter hN.1.2.1]
      calc (N.filter (fun e => e.1 ∈ Sm)).card
          = ((N.filter (fun e => e.1 ∈ Sm)).image Prod.snd).card := by
            rw [card_image_of_injOn]
            intro e he f hf h
            exact hN.1.2.2 e (mem_filter.1 he).1 f (mem_filter.1 hf).1 h
        _ ≤ EB.card := by
            apply card_le_card
            intro b hb
            simp only [mem_image, mem_filter] at hb
            obtain ⟨f, ⟨hf, hfS⟩, rfl⟩ := hb
            simp only [hSmdef, mem_filter] at hfS
            have hd := hN.1.1 hf
            simp only [Program.demandGraph, mem_filter] at hd
            have hc : (Program.altStep s N).c f.2 = s.c f.2 + 1 := by
              rw [altStep_c, if_pos (show f.2 ∈ coveredB N from mem_image_of_mem _ hf)]
            simp only [hEB, mem_filter]
            exact ⟨hfin (coveredB_altStep_right s N (mem_image_of_mem _ hf)), by omega, by omega⟩
    omega
  have h1 := Nat.mul_le_mul_left K hSm
  have h2 : (U ∩ V).card ≤ s.M.card := by rw [← hV]; exact card_le_card inter_subset_right
  have e1 : K * (U \ V).card + K * (U ∩ V).card = K * U.card := by rw [← hUsplit, mul_add]
  have e2 : K * ((U \ V).filter (fun a => K ≤ cmin E s.c a)).card + K * Sm.card =
      K * (U \ V).card := by rw [← hFsplit, mul_add]
  have e3 : K * (V \ U).card + K * (U ∩ V).card = K * s.M.card := by
    rw [← hV, ← hVsplit, mul_add]
  rw [← hU, mul_add, Nat.succ_mul]
  rw [mul_add] at h1
  omega

end Round

section Run

variable {A B : Type*} [DecidableEq A] [DecidableEq B]
variable (E : Finset (A × B)) (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))

/-- Unfolding of one round.

INTERNAL: unfolding lemma (0-based: `altState r` is the paper's state before round `r+1`).
TEXLINE: target.tex:134-139 -/
theorem altState_succ (r : ℕ) :
    Program.altState E sel (r + 1) =
      Program.altStep (Program.altState E sel r)
        (sel (r + 1) (Program.altState E sel r)
          (Program.demandGraph E (Program.altState E sel r))) := rfl

/-- P1 and the slack invariant hold after every number of rounds.

INTERNAL: induction of `altStep_inv`.
TEXLINE: target.tex:168, 209-213 -/
theorem altState_inv (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) (r : ℕ) :
    (∀ b, b ∉ coveredB (Program.altState E sel r).M → (Program.altState E sel r).c b = 0) ∧
      ∀ e ∈ (Program.altState E sel r).M,
        (Program.altState E sel r).c e.2 ≤ cmin E (Program.altState E sel r).c e.1 + 1 := by
  induction r with
  | zero => simp [Program.altState, Program.initState]
  | succ r ih =>
    rw [altState_succ]
    exact altStep_inv E _ _ (hsel _ _ _).1 ih.1 ih.2

/-- Counters are monotone along the run.

PAPER: target.tex:169 (Property P2). -/
theorem altState_c_mono (b : B) : Monotone (fun r => (Program.altState E sel r).c b) :=
  monotone_nat_of_le_succ (fun r => by
    show (Program.altState E sel r).c b ≤ (Program.altState E sel (r + 1)).c b
    rw [altState_succ]; exact altStep_c_le _ _ b)

/-- `cmin` is monotone along the run.

PAPER: target.tex:169 (Property P2). -/
theorem altState_cmin_mono (a : A) :
    Monotone (fun r => cmin E (Program.altState E sel r).c a) :=
  fun _ _ h => cmin_mono E (fun b => altState_c_mono E sel b h) a

/-- `B(M_r)` is monotone along the run.

PAPER: target.tex:168 (Property P1). -/
theorem altState_coveredB_mono : Monotone (fun r => coveredB (Program.altState E sel r).M) :=
  monotone_nat_of_le_succ (fun r => by
    show coveredB (Program.altState E sel r).M ⊆ coveredB (Program.altState E sel (r + 1)).M
    rw [altState_succ]; exact coveredB_altStep_left _ _)

/-- `|M_r|` is monotone along the run.

PAPER: target.tex:168 (Property P1). -/
theorem altState_card_mono (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) :
    Monotone (fun r => (Program.altState E sel r).M.card) :=
  monotone_nat_of_le_succ (fun r => by
    show (Program.altState E sel r).M.card ≤ (Program.altState E sel (r + 1)).M.card
    rw [altState_succ]
    exact card_altStep_le E _ _ (altState_isMatching E sel (fun r s H => (hsel r s H).1) r))

end Run

/-- A monotone `ℕ`-valued sequence can strictly increase from a value below `K` at most
`K` times.

INTERNAL: the per-vertex bound "at most 6/ε (resp. 2/ε) increases below the
threshold", stated with an integer threshold.
TEXLINE: target.tex:260, 268 -/
theorem event_count (g : ℕ → ℕ) (hg : Monotone g) (K T : ℕ) :
    ((range T).filter (fun r => g r < K ∧ g r < g (r + 1))).card ≤ K := by
  calc _ ≤ (range K).card := by
        apply card_le_card_of_injOn g
        · intro r hr
          simp only [coe_filter, Set.mem_setOf_eq, coe_range, Set.mem_Iio] at hr ⊢
          exact hr.2.1
        · intro r hr r' hr' h
          simp only [coe_filter, Set.mem_setOf_eq] at hr hr'
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have := hg (show r + 1 ≤ r' by omega); omega
          · have := hg (show r' + 1 ≤ r by omega); omega
    _ = K := card_range K

/-- Double counting: summing per-round event counts equals summing per-vertex counts.

INTERNAL: exchange of summation.
TEXLINE: target.tex:258-260 -/
theorem sum_filter_card_le {α : Type*} (X : Finset α) (T K : ℕ) (P : ℕ → α → Prop)
    [∀ r x, Decidable (P r x)]
    (h : ∀ x ∈ X, ((range T).filter (fun r => P r x)).card ≤ K) :
    ∑ r ∈ range T, (X.filter (fun x => P r x)).card ≤ K * X.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  calc ∑ x ∈ X, ∑ r ∈ range T, (if P r x then 1 else 0)
      ≤ ∑ _x ∈ X, K := sum_le_sum (fun x hx => by rw [← card_filter]; exact h x hx)
    _ = K * X.card := by rw [sum_const, smul_eq_mul, mul_comm]


/-- The whole double count over `T` rounds, with threshold `K`:
`T·K·|M'| ≤ K·(K·|M'| + K·|M_T|) + T·(K+1)·|M_T|`.

INTERNAL: sum of `round_count` over the rounds with the per-vertex bounds.
TEXLINE: target.tex:245-268 -/
theorem run_count {A B : Type*} [DecidableEq A] [DecidableEq B] (E : Finset (A × B))
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))
    (hsel : ∀ r s H, IsMaximalMatching H (sel r s H))
    (M' : Finset (A × B)) (hM' : IsMatching E M') (K T : ℕ) :
    T * (K * M'.card) ≤
      K * (K * M'.card + K * (Program.altState E sel T).M.card) +
        T * ((K + 1) * (Program.altState E sel T).M.card) := by
  have hmatch := altState_isMatching E sel (fun r s H => (hsel r s H).1)
  set m := (Program.altState E sel T).M.card with hm
  set Bfin := coveredB (Program.altState E sel T).M with hBfin
  have hround : ∀ r ∈ range T, K * M'.card ≤
      K * (((coveredA M').filter (fun a => cmin E (Program.altState E sel r).c a < K ∧
              cmin E (Program.altState E sel r).c a <
                cmin E (Program.altState E sel (r + 1)).c a)).card +
           (Bfin.filter (fun b => (Program.altState E sel r).c b < K ∧
              (Program.altState E sel r).c b < (Program.altState E sel (r + 1)).c b)).card) +
      (K + 1) * m := by
    intro r hr
    have hrT : r + 1 ≤ T := mem_range.1 hr
    have hinv := altState_inv E sel hsel r
    have hfin : coveredB (Program.altState E sel (r + 1)).M ⊆ Bfin :=
      altState_coveredB_mono E sel hrT
    have hcard : (Program.altState E sel r).M.card ≤ m :=
      altState_card_mono E sel hsel (by omega : r ≤ T)
    have h1 := round_count E (Program.altState E sel r) _ M' Bfin K (hmatch r) hM' hinv.1
      hinv.2 (hsel _ _ _) hfin
    have h2 := Nat.mul_le_mul_left (K + 1) hcard
    exact h1.trans (Nat.add_le_add_left h2 _)
  have hEA := sum_filter_card_le (coveredA M') T K
    (fun r a => cmin E (Program.altState E sel r).c a < K ∧
      cmin E (Program.altState E sel r).c a < cmin E (Program.altState E sel (r + 1)).c a)
    (fun a _ => event_count _ (altState_cmin_mono E sel a) K T)
  have hEB := sum_filter_card_le Bfin T K
    (fun r b => (Program.altState E sel r).c b < K ∧
      (Program.altState E sel r).c b < (Program.altState E sel (r + 1)).c b)
    (fun b _ => event_count _ (altState_c_mono E sel b) K T)
  rw [card_coveredA hM'.2.1] at hEA
  rw [hBfin, card_coveredB (hmatch T).2.2] at hEB
  have hsum := Finset.sum_le_sum hround
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_add_distrib,
    sum_const, card_range, smul_eq_mul] at hsum
  exact hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.add_le_add hEA hEB)) _)

/-- The arithmetic: with `K = ⌈2/ε⌉₊`, `T = ⌊49/ε²⌋₊`, `0 < ε < 1`, and
`|M_T| < (1-ε)|M'|`, the count of `run_count` is impossible.

INTERNAL: rounding-safe replacement for the paper's `49 − 36 = 13` and
`13/(6ε) > 2/ε` arithmetic.
TEXLINE: target.tex:260-268 -/
theorem budget_contra (ε K T n m : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hT0 : 0 ≤ T)
    (hK1 : 2 / ε ≤ K) (hK2 : K < 2 / ε + 1) (hT1 : 49 / ε ^ 2 < T + 1)
    (hm0 : 0 ≤ m) (hcon : m < (1 - ε) * n)
    (hreal : T * (K * n) ≤ K * (K * n + K * m) + T * ((K + 1) * m)) : False := by
  have hn : 0 < n := by
    by_contra h
    have h := not_lt.1 h
    have : (1 - ε) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hKe : 2 ≤ K * ε := by
    have := (div_le_iff₀ hε).1 hK1; linarith
  have hKe2 : K * ε < 2 + ε := by
    have h := mul_lt_mul_of_pos_right hK2 hε
    have h' : (2 / ε + 1) * ε = 2 + ε := by field_simp
    linarith
  have hK0 : 0 ≤ K := by
    have : 0 < 2 / ε := by positivity
    linarith
  have hTe : 49 < T * ε ^ 2 + ε ^ 2 := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < ε ^ 2)).1 hT1; linarith
  have h1 : K * K * m ≤ K * K * n :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h2 : T * ((K + 1) * m) ≤ T * ((K + 1) * ((1 - ε) * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcon.le (by linarith)) hT0
  have h3 : n * (T * (K * ε + ε - 1) - 2 * K ^ 2) ≤ 0 := by nlinarith
  have hA : T * (K * ε + ε - 1) ≤ 2 * K ^ 2 := by
    by_contra h
    have h := not_le.1 h
    have := mul_pos hn (by linarith : 0 < T * (K * ε + ε - 1) - 2 * K ^ 2)
    linarith
  have hB1 : T * ε ^ 2 * (K * ε + ε - 1) ≤ 2 * (K * ε) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hA (sq_nonneg ε)
    nlinarith
  have hx : 0 ≤ K * ε + ε - 1 := by linarith
  have hB2 : (49 - ε ^ 2) * (K * ε + ε - 1) ≤ T * ε ^ 2 * (K * ε + ε - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  have hB3 : 48 * (K * ε + ε - 1) ≤ (49 - ε ^ 2) * (K * ε + ε - 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hx
  have hB4 : (K * ε) ^ 2 < 3 * (K * ε) := by
    rw [sq]
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

end Formalization20KonradEsa26Matchi.Analysis

/-- Proof-side owner for `Formalization20KonradEsa26Matchi.alt_output_approx`; its statement is fixed by the proof charter.

PAPER: target.tex:242-269 (Theorem `experiment:alt`, approximation part, and its proof).
The proof follows the paper's double count of counter / min-cost increases with the
repairs described in the module docstring. -/
theorem Formalization20KonradEsa26Matchi.Analysis.alt_output_approx_owner (hprior : Prior) {A B : Type*} [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) (ε : ℝ) (hε : 0 < ε) (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B)) (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) : ∀ M' : Finset (A × B), IsMatching E M' → (1 - ε) * (M'.card : ℝ) ≤ ((Program.altRun E sel (roundBudget ε)).card : ℝ) := by
  intro M' hM'
  show (1 - ε) * (M'.card : ℝ) ≤ ((Program.altState E sel (roundBudget ε)).M.card : ℝ)
  rcases le_or_gt 1 ε with hε1 | hε1
  · have h1 : (1 - ε) * (M'.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)
  by_contra hcon
  have hcon := not_le.1 hcon
  have hnat := run_count E sel hsel M' hM' ⌈2 / ε⌉₊ (roundBudget ε)
  have hreal : ((roundBudget ε : ℕ) : ℝ) * ((⌈2 / ε⌉₊ : ℕ) * (M'.card : ℝ)) ≤
      (⌈2 / ε⌉₊ : ℕ) * ((⌈2 / ε⌉₊ : ℕ) * (M'.card : ℝ) +
        (⌈2 / ε⌉₊ : ℕ) * ((Program.altState E sel (roundBudget ε)).M.card : ℝ)) +
      ((roundBudget ε : ℕ) : ℝ) * (((⌈2 / ε⌉₊ : ℕ) + 1) *
        ((Program.altState E sel (roundBudget ε)).M.card : ℝ)) := by
    exact_mod_cast hnat
  refine budget_contra ε _ _ _ _ hε hε1 (Nat.cast_nonneg _) (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (by positivity)) ?_ (Nat.cast_nonneg _) hcon hreal
  exact Nat.lt_floor_add_one _


/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · `alt_output_approx_owner` via level-telescoping count (no augmenting paths) and one summed double count with `K = ⌈2/ε⌉₊`
-/
