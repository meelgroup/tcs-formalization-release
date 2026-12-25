import Formalization1DalirrooyfardSosa2.Analysis.QueryIncrement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nextV_mem_IOf_succ_of_AR (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (htn : t < Fintype.card V)
    {Q : List V} {u z : V}
    (hAR : nextV π t htn ∈ AR G π t (Q ++ [u, z])) :
    nextV π t htn ∈ IOf G π (t + 1) := by
  have hno := (mem_AR G π t Q u z (nextV π t htn)).mp hAR
  rcases hno with ⟨hadj, hwu, hgt, hnn⟩
  have hzero : (Finset.univ.filter (fun w : V =>
      G.Adj (π.symm ⟨t, htn⟩) w ∧
        rank π w < rank π (π.symm ⟨t, htn⟩) ∧ w ∈ IOf G π t)).card = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨_, hadjw, hltw, hmemw⟩
    have hv_eq : nextV π t htn = π.symm ⟨t, htn⟩ := rfl
    have hrv : rank π (π.symm ⟨t, htn⟩) = t + 1 := by
      simpa [hv_eq] using rank_nextV π t htn
    have hle : rank π w ≤ t := by omega
    exact hnn w (by simpa [hv_eq] using hadjw) hle hmemw
  have : nextV π t htn ∈ step G π (IOf G π t) t := by
    rw [mem_step_iff]
    refine Or.inr ⟨htn, ?_, hzero⟩
    rfl
  simpa [IOf] using this

lemma not_mem_dangerousPathsAt_succ_of_penult (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (htn : t < Fintype.card V)
    (a b : V) {R : List V}
    (hR : R ∈ dangerousPathsAt G π t a b)
    (hpen : penult? R = some (nextV π t htn)) :
    R ∉ dangerousPathsAt G π (t + 1) a b := by
  intro hR1
  rw [mem_dangerousPathsAt] at hR hR1
  have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π hR.2
  obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
  have hpen' : penult? R = some u := by
    rw [hRQ]; exact penult?_append_last_two Q u z
  rw [hpen'] at hpen
  have huv : u = nextV π t htn := Option.some.inj hpen
  have hranku : rank π u = t + 1 := by rw [huv, rank_nextV]
  have hd1 := hR1.2
  rw [hRQ] at hd1
  have hd1' := (dangerousAt_append_last G π (t + 1) Q u z).mp hd1
  omega

lemma not_mem_dangerousPathsAt_succ_of_getLast (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (htn : t < Fintype.card V)
    (a b : V) {R : List V}
    (hR : R ∈ dangerousPathsAt G π t a b)
    (hlast : R.getLast? = some (nextV π t htn)) :
    R ∉ dangerousPathsAt G π (t + 1) a b := by
  intro hR1
  rw [mem_dangerousPathsAt] at hR hR1
  have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π hR.2
  obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
  have hlast' : R.getLast? = some z := by
    rw [hRQ]; exact getLast?_append_last_two Q u z
  rw [hlast'] at hlast
  have hzv : z = nextV π t htn := Option.some.inj hlast
  have hrankz : rank π z = t + 1 := by rw [hzv, rank_nextV]
  have hd1 := hR1.2
  rw [hRQ] at hd1
  have hd1' := (dangerousAt_append_last G π (t + 1) Q u z).mp hd1
  omega

lemma not_mem_dangerousPathsAt_succ_of_AR (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (htn : t < Fintype.card V)
    (a b : V) {R : List V}
    (hR : R ∈ dangerousPathsAt G π t a b)
    (hAR : nextV π t htn ∈ AR G π t R) :
    R ∉ dangerousPathsAt G π (t + 1) a b := by
  intro hR1
  rw [mem_dangerousPathsAt] at hR hR1
  have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π hR.2
  obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
  have hAR' : nextV π t htn ∈ AR G π t (Q ++ [u, z]) := by rwa [hRQ] at hAR
  have hvinfo := (mem_AR G π t Q u z (nextV π t htn)).mp hAR'
  rcases hvinfo with ⟨hadjzv, hvu, hgtv, hnnv⟩
  have hvI : nextV π t htn ∈ IOf G π (t + 1) :=
    nextV_mem_IOf_succ_of_AR G π htn hAR'
  have hd1 := hR1.2
  rw [hRQ] at hd1
  have hd1' := (dangerousAt_append_last G π (t + 1) Q u z).mp hd1
  have hnotI := hd1'.2.2.2.2 (nextV π t htn) hadjzv (by rw [rank_nextV])
  exact hnotI hvI

lemma new_dangerous_card_le_sum_AR (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    (a b : V) :
    let htn : t < Fintype.card V := Nat.lt_of_succ_le ht
    ((dangerousPathsAt G π (t + 1) a b) \ (dangerousPathsAt G π t a b)).card ≤
      ∑ R ∈ ((dangerousPathsAt G π t a b).filter
        (fun R => penult? R = some (nextV π t htn))),
        (AR G π t R).card := by
  intro htn
  classical
  let S := dangerousPathsAt G π t a b
  let Sf := S.filter (fun R => penult? R = some (nextV π t htn))
  let Sig := Finset.sigma Sf (fun R : List V => AR G π t R)
  let Cand := Sig.image (fun p : Σ _ : List V, V => p.1 ++ [p.2])
  have hsub : (dangerousPathsAt G π (t + 1) a b) \ S ⊆ Cand := by
    intro P hP
    rw [Finset.mem_sdiff, mem_dangerousPathsAt] at hP
    rcases hP with ⟨⟨hstP, hD1⟩, hnT0⟩
    have hD0 : ¬ DangerousAt G π t P := by
      intro hDt
      exact hnT0 ((mem_dangerousPathsAt G π t a b P).mpr ⟨hstP, hDt⟩)
    have hlen3 : 3 ≤ P.length :=
      new_dangerous_length_ge_three G π ht hD1 hD0
    obtain ⟨Q, u, z, w, hP3⟩ := exists_append_last_three hlen3
    let R : List V := Q ++ [u, z]
    have hPQ : P = R ++ [w] := by
      rw [hP3]
      simp [R, List.append_assoc]
    have hlenR : 2 ≤ R.length := by simp [R]
    have hD1' : DangerousAt G π (t + 1) (R ++ [w]) := by
      simpa [hPQ] using hD1
    have hD0' : ¬ DangerousAt G π t (R ++ [w]) := by
      intro h; exact hD0 (by simpa [hPQ] using h)
    have hDtR : DangerousAt G π t R :=
      dangerous_prefix_new G π ht hlenR hD1' hD0'
    have hstP' : StartsWith a b (R ++ [w]) := by
      simpa [hPQ] using hstP
    have hstR : StartsWith a b R :=
      (startsWith_append_singleton hlenR).mp hstP'
    have hprops : QueryPathAt G π (t + 1) (Q ++ [u, z]) ∧
        rank π u = t + 1 ∧ w ∈ AR G π t (Q ++ [u, z]) :=
      new_dangerous_extension_props G π ht Q u z w hD1' hDtR
    rcases hprops with ⟨_, hranku, hwAR⟩
    have huv : u = nextV π t htn := by
      apply rank_injective
      rw [hranku, rank_nextV]
    have hRpen : penult? R = some u := by
      change penult? (Q ++ [u, z]) = some u
      exact penult?_append_last_two Q u z
    have hRfilt : R ∈ Sf := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_dangerousPathsAt]
        exact ⟨hstR, hDtR⟩
      · rw [hRpen, huv]
    have hsig : (⟨R, w⟩ : Σ _ : List V, V) ∈ Sig := by
      rw [Finset.mem_sigma]
      refine ⟨hRfilt, ?_⟩
      change w ∈ AR G π t (Q ++ [u, z])
      exact hwAR
    rw [Finset.mem_image]
    refine ⟨⟨R, w⟩, hsig, ?_⟩
    exact hPQ.symm
  calc ((dangerousPathsAt G π (t + 1) a b) \ S).card
      ≤ Cand.card := Finset.card_le_card hsub
    _ ≤ Sig.card := Finset.card_image_le
    _ = ∑ R ∈ Sf, (AR G π t R).card := Finset.card_sigma Sf (fun R => AR G π t R)

lemma dying_card_le_death (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (htn : t < Fintype.card V)
    (a b : V) :
    let v := nextV π t htn
    let S := dangerousPathsAt G π t a b
    let T1 := dangerousPathsAt G π (t + 1) a b
    (S.filter (fun R => penult? R = some v)).card +
      (S.filter (fun R => R.getLast? = some v)).card +
      (S.filter (fun R => v ∈ AR G π t R)).card ≤
      (S \ T1).card := by
  intro v S T1
  classical
  let A1 := S.filter (fun R => penult? R = some v)
  let A2 := S.filter (fun R => R.getLast? = some v)
  let A3 := S.filter (fun R => v ∈ AR G π t R)
  let U := (A1 ∪ A2) ∪ A3
  have hsubU : U ⊆ S \ T1 := by
    intro R hR
    rw [Finset.mem_union, Finset.mem_union] at hR
    rcases hR with (hR1 | hR2) | hR3
    · rw [Finset.mem_filter] at hR1
      rw [Finset.mem_sdiff]
      exact ⟨hR1.1, not_mem_dangerousPathsAt_succ_of_penult G π htn a b hR1.1 hR1.2⟩
    · rw [Finset.mem_filter] at hR2
      rw [Finset.mem_sdiff]
      exact ⟨hR2.1, not_mem_dangerousPathsAt_succ_of_getLast G π htn a b hR2.1 hR2.2⟩
    · rw [Finset.mem_filter] at hR3
      rw [Finset.mem_sdiff]
      exact ⟨hR3.1, not_mem_dangerousPathsAt_succ_of_AR G π htn a b hR3.1 hR3.2⟩
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    rw [Finset.mem_filter] at h1 h2
    have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π
      ((mem_dangerousPathsAt G π t a b R).mp h1.1).2
    obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
    have hpen : penult? R = some u := by
      rw [hRQ]; exact penult?_append_last_two Q u z
    have hlast : R.getLast? = some z := by
      rw [hRQ]; exact getLast?_append_last_two Q u z
    rw [hpen] at h1
    rw [hlast] at h2
    have huv : u = v := Option.some.inj h1.2
    have hzv : z = v := Option.some.inj h2.2
    have hd := ((mem_dangerousPathsAt G π t a b R).mp h1.1).2
    rw [hRQ] at hd
    have hadj : G.Adj u z := ((dangerousAt_append_last G π t Q u z).mp hd).1
    exact G.ne_of_adj hadj (by rw [huv, hzv])
  have hdisj13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro R h1 h3
    rw [Finset.mem_filter] at h1 h3
    have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π
      ((mem_dangerousPathsAt G π t a b R).mp h1.1).2
    obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
    have hpen : penult? R = some u := by
      rw [hRQ]; exact penult?_append_last_two Q u z
    rw [hpen] at h1
    have huv : u = v := Option.some.inj h1.2
    have h3AR : v ∈ AR G π t R := h3.2
    have hAR' : v ∈ AR G π t (Q ++ [u, z]) := by rwa [hRQ] at h3AR
    have hne := mem_AR_w_ne_u G π t hAR'
    exact hne huv.symm
  have hdisj23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro R h2 h3
    rw [Finset.mem_filter] at h2 h3
    have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π
      ((mem_dangerousPathsAt G π t a b R).mp h2.1).2
    obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
    have hlast : R.getLast? = some z := by
      rw [hRQ]; exact getLast?_append_last_two Q u z
    rw [hlast] at h2
    have hzv : z = v := Option.some.inj h2.2
    have h3AR : v ∈ AR G π t R := h3.2
    have hAR' : v ∈ AR G π t (Q ++ [u, z]) := by rwa [hRQ] at h3AR
    have hadj : G.Adj z v := mem_AR_adj G π t hAR'
    subst z
    exact G.ne_of_adj hadj rfl
  have h12u : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left] at hdisj13 hdisj23 ⊢
    intro R hR h3
    rw [Finset.mem_union] at hR
    rcases hR with h1 | h2
    · exact hdisj13 h1 h3
    · exact hdisj23 h2 h3
  have hUcard : U.card = A1.card + A2.card + A3.card := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint h12u, Finset.card_union_of_disjoint hdisj12]
  calc A1.card + A2.card + A3.card = U.card := hUcard.symm
    _ ≤ (S \ T1).card := Finset.card_le_card hsubU

lemma dangerousDrift_step_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    (a b : V) :
    let htn : t < Fintype.card V := Nat.lt_of_succ_le ht
    let v := nextV π t htn
    let S := dangerousPathsAt G π t a b
    (dangerousPathCountAt G π (t + 1) a b : ℝ) -
        (dangerousPathCountAt G π t a b : ℝ) ≤
      ((∑ R ∈ S.filter (fun R => penult? R = some v), (AR G π t R).card : ℕ) : ℝ) -
        (((S.filter (fun R => penult? R = some v)).card : ℝ) +
          ((S.filter (fun R => R.getLast? = some v)).card : ℝ) +
          ((S.filter (fun R => v ∈ AR G π t R)).card : ℝ)) := by
  intro htn v S
  classical
  let T1 := dangerousPathsAt G π (t + 1) a b
  let New := T1 \ S
  let Death := S \ T1
  let Sf := S.filter (fun R => penult? R = some v)
  let A1 := S.filter (fun R => penult? R = some v)
  let A2 := S.filter (fun R => R.getLast? = some v)
  let A3 := S.filter (fun R => v ∈ AR G π t R)
  have hNew : New.card ≤ ∑ R ∈ Sf, (AR G π t R).card :=
    new_dangerous_card_le_sum_AR G π ht a b
  have hDying : A1.card + A2.card + A3.card ≤ Death.card :=
    dying_card_le_death G π htn a b
  have hdiff1 : (S ∪ T1) \ S = New := by
    ext x
    simp only [New, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hdiff2 : (S ∪ T1) \ T1 = Death := by
    ext x
    simp only [Death, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hEq1 : New.card + S.card = (S ∪ T1).card := by
    have h := Finset.card_sdiff_add_card_eq_card (s := S) (t := S ∪ T1)
      (Finset.subset_union_left)
    rwa [hdiff1] at h
  have hEq2 : Death.card + T1.card = (S ∪ T1).card := by
    have h := Finset.card_sdiff_add_card_eq_card (s := T1) (t := S ∪ T1)
      (Finset.subset_union_right)
    rwa [hdiff2] at h
  have hNatEq : New.card + S.card = Death.card + T1.card := by omega
  have hRealEq : (New.card : ℝ) + (S.card : ℝ) =
      (Death.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hNatEq
  have hCandDying : (New.card : ℝ) - (Death.card : ℝ) ≤
      ((∑ R ∈ Sf, (AR G π t R).card : ℕ) : ℝ) -
        ((A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ)) := by
    have hN : (New.card : ℝ) ≤ (∑ R ∈ Sf, (AR G π t R).card : ℕ) := by
      exact_mod_cast hNew
    have hD : ((A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ)) ≤ (Death.card : ℝ) := by
      exact_mod_cast hDying
    linarith
  have hFinal : (T1.card : ℝ) - (S.card : ℝ) =
      (New.card : ℝ) - (Death.card : ℝ) := by linarith
  have hT1 : (dangerousPathCountAt G π (t + 1) a b : ℝ) = (T1.card : ℝ) := rfl
  have hS : (dangerousPathCountAt G π t a b : ℝ) = (S.card : ℝ) := rfl
  rw [hT1, hS, hFinal]
  simpa [Sf, A1, A2, A3] using hCandDying

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
