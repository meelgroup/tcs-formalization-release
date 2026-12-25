import Formalization1DalirrooyfardSosa2.Analysis.EvolutionExtra

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def AR (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (R : List V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    match penult? R, R.getLast? with
    | some u, some z =>
        G.Adj z w ∧ w ≠ u ∧ t < rank π w ∧
          (∀ v, G.Adj w v → rank π v ≤ t → v ∉ IOf G π t)
    | _, _ => False)

lemma mem_AR (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) (Q : List V) (u z w : V) :
    w ∈ AR G π t (Q ++ [u, z]) ↔
      G.Adj z w ∧ w ≠ u ∧ t < rank π w ∧
        (∀ v, G.Adj w v → rank π v ≤ t → v ∉ IOf G π t) := by
  classical
  unfold AR
  simp [penult?_append_last_two]

lemma mem_AR_rank_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) {Q : List V} {u z w : V}
    (hw : w ∈ AR G π t (Q ++ [u, z])) : t < rank π w :=
  ((mem_AR G π t Q u z w).mp hw).2.2.1

lemma mem_AR_w_ne_u (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) {Q : List V} {u z w : V}
    (hw : w ∈ AR G π t (Q ++ [u, z])) : w ≠ u :=
  ((mem_AR G π t Q u z w).mp hw).2.1

lemma mem_AR_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) {Q : List V} {u z w : V}
    (hw : w ∈ AR G π t (Q ++ [u, z])) : G.Adj z w :=
  ((mem_AR G π t Q u z w).mp hw).1

lemma mem_AR_no_revealed_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (t : ℕ) {Q : List V} {u z w v : V}
    (hw : w ∈ AR G π t (Q ++ [u, z])) (hadj : G.Adj w v)
    (hle : rank π v ≤ t) : v ∉ IOf G π t :=
  ((mem_AR G π t Q u z w).mp hw).2.2.2 v hadj hle

lemma AR_mem_unused_of_mem_prefFiber {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V ≃ Fin (Fintype.card V)} {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ)
    {Q : List V} {u z w : V} (hw : w ∈ AR G π t (Q ++ [u, z])) :
    w ∈ unusedVerts t σ := by
  rw [mem_unusedVerts]
  intro hused
  have hle : rank π w ≤ t := (mem_usedVerts_of_mem_prefFiber hπ).mp hused
  have hgt := mem_AR_rank_gt G π t hw
  omega

lemma exists_append_last_three {W : Type*} [Fintype W] [DecidableEq W]
    {p : List W} (h : 3 ≤ p.length) :
    ∃ (Q : List W) (u z w : W), p = Q ++ [u, z, w] := by
  have h2 : 2 ≤ p.length := by omega
  obtain ⟨Q0, u, z, hP⟩ := exists_append_last_two h2
  have hQ0 : Q0 ≠ [] := by
    intro hnil
    rw [hnil] at hP
    have hlenp : p.length = 2 := by rw [hP]; simp
    omega
  rcases List.eq_nil_or_concat' Q0 with hQnil | ⟨Q, v, hQ⟩
  · exact absurd hQnil hQ0
  · refine ⟨Q, v, u, z, ?_⟩
    rw [hP, hQ]
    simp [List.append_assoc]

lemma new_dangerous_extension_props (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) {t : ℕ} (ht : t + 1 ≤ Fintype.card V)
    (Q : List V) (u z w : V)
    (h1 : DangerousAt G π (t + 1) ((Q ++ [u, z]) ++ [w]))
    (hD : DangerousAt G π t (Q ++ [u, z])) :
    QueryPathAt G π (t + 1) (Q ++ [u, z]) ∧
      rank π u = t + 1 ∧ w ∈ AR G π t (Q ++ [u, z]) := by
  have hD' := (dangerousAt_append_last G π t Q u z).mp hD
  rcases hD' with ⟨hadj_uz, hru, hrz, hpref, hnn⟩
  have h1' : DangerousAt G π (t + 1) ((Q ++ [u]) ++ [z, w]) := by
    have hassoc : (Q ++ [u, z]) ++ [w] = (Q ++ [u]) ++ [z, w] := by
      simp [List.append_assoc]
    rwa [hassoc] at h1
  have he := (dangerousAt_append_last G π (t + 1) (Q ++ [u]) z w).mp h1'
  rcases he with ⟨hadj_zw, hrz1, hrw1, hprefR, hnnw⟩
  have hRq : QueryPathAt G π (t + 1) (Q ++ [u, z]) := by
    simpa [List.append_assoc] using hprefR
  have hranku_le : rank π u ≤ t + 1 :=
    ((queryPathAt_append_last G π (t + 1) Q u z).mp hRq).2.1
  have hranku_eq : rank π u = t + 1 := by omega
  have hwu : w ≠ u := by
    intro h; subst h; omega
  have hrz1' : t < rank π z := by omega
  have hrw : t < rank π w := by omega
  have hno_t : ∀ v, G.Adj w v → rank π v ≤ t → v ∉ IOf G π t := by
    intro v hadjv hle hmem
    have hmem1 : v ∈ IOf G π (t + 1) := IOf_mono_le G π (Nat.le_succ t) hmem
    exact hnnw v hadjv (by omega) hmem1
  refine ⟨hRq, hranku_eq, ?_⟩
  rw [mem_AR]
  exact ⟨hadj_zw, hwu, hrw, hno_t⟩

lemma AR_congr_prefix (G : SimpleGraph V) [DecidableRel G.Adj]
    {π π' : V ≃ Fin (Fintype.card V)} {t : ℕ} (ht : t ≤ Fintype.card V)
    (h : ∀ i : Fin t, prefOf π t ht i = prefOf π' t ht i) (R : List V) :
    AR G π t R = AR G π' t R := by
  classical
  have hI : IOf G π t = IOf G π' t := IOf_congr_prefix G ht h t (le_refl t)
  unfold AR
  apply Finset.filter_congr
  intro w _
  cases hp : penult? R with
  | none => simp [hp]
  | some u =>
      cases hl : R.getLast? with
      | none => simp [hp, hl]
      | some z =>
          simp only [hp, hl]
          have hrankw : t < rank π w ↔ t < rank π' w := by
            constructor
            · intro hh
              by_contra hle'
              have hle' : rank π' w ≤ t := Nat.le_of_not_lt hle'
              have hle : rank π w ≤ t := (pref_rank_le_iff ht h).mpr hle'
              omega
            · intro hh
              by_contra hle
              have hle : rank π w ≤ t := Nat.le_of_not_lt hle
              have hle' : rank π' w ≤ t := (pref_rank_le_iff ht h).mp hle
              omega
          have hnn : (∀ v, G.Adj w v → rank π v ≤ t → v ∉ IOf G π t) ↔
              (∀ v, G.Adj w v → rank π' v ≤ t → v ∉ IOf G π' t) := by
            constructor
            · intro hh v hadj hle'
              have hle : rank π v ≤ t := (pref_rank_le_iff ht h).mpr hle'
              have hnot := hh v hadj hle
              rwa [hI] at hnot
            · intro hh v hadj hle
              have hle' : rank π' v ≤ t := (pref_rank_le_iff ht h).mp hle
              have hnot := hh v hadj hle'
              rw [hI]; exact hnot
          constructor
          · rintro ⟨ha, hne, hgt, hno⟩
            exact ⟨ha, hne, hrankw.mp hgt, hnn.mp hno⟩
          · rintro ⟨ha, hne, hgt, hno⟩
            exact ⟨ha, hne, hrankw.mpr hgt, hnn.mpr hno⟩

lemma AR_mem_unused_of_dangerous (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : V ≃ Fin (Fintype.card V)} {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ)
    {a b : V} {R : List V}
    (hR : R ∈ dangerousPathsAt G π t a b) {w : V}
    (hw : w ∈ AR G π t R) : w ∈ unusedVerts t σ := by
  have hd : DangerousAt G π t R := ((mem_dangerousPathsAt G π t a b R).mp hR).2
  have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π hd
  obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
  have hw' : w ∈ AR G π t (Q ++ [u, z]) := by rwa [hRQ] at hw
  exact AR_mem_unused_of_mem_prefFiber hπ hw'

lemma mem_unused_of_penult_dangerous (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : V ≃ Fin (Fintype.card V)} {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ)
    {a b : V} {R : List V}
    (hR : R ∈ dangerousPathsAt G π t a b) {v : V}
    (hpen : penult? R = some v) : v ∈ unusedVerts t σ := by
  have hd : DangerousAt G π t R := ((mem_dangerousPathsAt G π t a b R).mp hR).2
  have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π hd
  obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
  have hpen' : penult? R = some u := by
    rw [hRQ]; exact penult?_append_last_two Q u z
  rw [hpen'] at hpen
  have huv : u = v := Option.some.inj hpen
  have hd' : DangerousAt G π t (Q ++ [u, z]) := by rwa [hRQ] at hd
  have hru : t < rank π u := ((dangerousAt_append_last G π t Q u z).mp hd').2.1
  rw [mem_unusedVerts]
  intro hused
  have hle : rank π v ≤ t := (mem_usedVerts_of_mem_prefFiber hπ).mp hused
  have hru' : t < rank π v := by rwa [huv] at hru
  omega

lemma mem_unused_of_last_dangerous (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : V ≃ Fin (Fintype.card V)} {t : ℕ} {ht : t ≤ Fintype.card V}
    {σ : Fin t → V} (hπ : π ∈ prefFiber t ht σ)
    {a b : V} {R : List V}
    (hR : R ∈ dangerousPathsAt G π t a b) {v : V}
    (hlast : R.getLast? = some v) : v ∈ unusedVerts t σ := by
  have hd : DangerousAt G π t R := ((mem_dangerousPathsAt G π t a b R).mp hR).2
  have hlen : 2 ≤ R.length := dangerousAt_length_two_le G π hd
  obtain ⟨Q, u, z, hRQ⟩ := exists_append_last_two hlen
  have hlast' : R.getLast? = some z := by
    rw [hRQ]; exact getLast?_append_last_two Q u z
  rw [hlast'] at hlast
  have hzv : z = v := Option.some.inj hlast
  have hd' : DangerousAt G π t (Q ++ [u, z]) := by rwa [hRQ] at hd
  have hrz : t < rank π z := ((dangerousAt_append_last G π t Q u z).mp hd').2.2.1
  rw [mem_unusedVerts]
  intro hused
  have hle : rank π v ≤ t := (mem_usedVerts_of_mem_prefFiber hπ).mp hused
  have hrz' : t < rank π v := by rwa [hzv] at hrz
  omega

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
