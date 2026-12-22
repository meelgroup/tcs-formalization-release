import Formalization77LiuSoda26Gray.Model.Prelude
import Formalization77LiuSoda26Gray.Model.Prior
import Formalization77LiuSoda26Gray.Model.Program
import Formalization77LiuSoda26Gray.Meta.ModelClosure
import Formalization77LiuSoda26Gray.Analysis.GensComplete

/-!
# No spanning tree is printed twice by GenS (thm:GrayKN, "exactly once")

PAPER: main.tex:503-507 (proof of thm:GrayKN, "each spanning tree of `K_n` appears
exactly once"), main.tex:331-344 (lem:exhaust, "exactly once").

The paper argues only that every tree appears; that none appears twice is left to the
"exactly once" of lem:exhaust together with GenK's exactly-once property. Here it is
proved for the concrete program, reusing the frame and loop machinery of
`Analysis/GensComplete.lean`:

* `genKVisit_nodup` / `genKListing_nodup`: the concrete GenK listing never repeats a word
  (the sweeps at position `i` take `k` distinct digit values, and the deeper visits keep
  the prefix). `genK_contract` gives coverage and shape but not distinctness.
* `levelWord_of_graph_eq`: at a call with placed set `P` and unplaced set `C`, two parent
  maps that agree with `π` outside `C` and have the same undirected graph have the same
  level word, provided no placed vertex points into `C` (`NoBack`). This is the comparison
  on undirected graphs: `lift` re-roots subtrees, so parent maps are never compared.
* `gensAux_nodup`: induction on the fuel. A call prints the concatenation of the blocks
  of its recursive calls, one block per GenK word; every map in a block has that word as
  its level word (frame condition, `after_inner`), so blocks of distinct words have
  disjoint graph sets, and each block is duplicate-free by induction (`nd_fold`).

Nothing here uses `Prior`; the owner theorem ignores `hprior`.
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray.Analysis.GensNodupProof

open Formalization77LiuSoda26Gray Formalization77LiuSoda26Gray.Program
open Formalization77LiuSoda26Gray.Analysis.GensCompleteProof

variable {n : ℕ}

/-! ## GenK never repeats a word -/

/-- INTERNAL: the `k` digits visited by one sweep are distinct. TEXLINE: main.tex:543-593 -/
theorem dig_inj {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {dd : ℤ} (hdd : dd = 1 ∨ dd = -1) {r r' : ℕ}
    (hr : r < k) (hr' : r' < k) (h : dig k a dd r = dig k a dd r') : r = r' := by
  have h1 := dig_cast hk a dd r
  have h2 := dig_cast hk a dd r'
  have hmod : (a : ℤ) + (r : ℤ) * dd ≡ (a : ℤ) + (r' : ℤ) * dd [ZMOD (k : ℤ)] := by
    unfold Int.ModEq; rw [← h1, ← h2, h]
  have hdvd := hmod.dvd
  have hdvd' : (k : ℤ) ∣ (r' : ℤ) - (r : ℤ) := by
    rcases hdd with rfl | rfl
    · simpa [mul_one, add_sub_add_left_eq_sub] using hdvd
    · have : (a : ℤ) + (r' : ℤ) * -1 - ((a : ℤ) + (r : ℤ) * -1) = -((r' : ℤ) - (r : ℤ)) := by ring
      rw [this, dvd_neg] at hdvd
      exact hdvd
  have habs : |(r' : ℤ) - (r : ℤ)| < (k : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd' habs
  omega

/-- INTERNAL: a GenK visit at position `i` emits pairwise distinct words, all with the
current prefix before `i`. TEXLINE: main.tex:532-534, 595-605 -/
theorem genKVisit_nodup {k j : ℕ} (hk : 1 ≤ k) :
    ∀ rem i (st : GenKState), i + rem + 1 = j → KWF k j st →
      ∃ X, (genKVisit k i rem st).out = st.out ++ X ∧ (X.map Prod.fst).Nodup ∧
        ∀ x ∈ X, ∀ m, m < i → x.1.getD m 0 = st.alpha.getD m 0 := by
  intro rem
  induction rem with
  | zero =>
    intro i st hij hst
    set a := st.alpha.getD i 0
    set dd := st.d.getD i 1
    have hil : i < st.alpha.length := by rw [hst.1]; omega
    have hdd : dd = 1 ∨ dd = -1 := hst.2.2.2.1 i
    rw [genKVisit_zero]
    have key := foldl_range_inv
      (fun st r =>
        let st := if st.s ≠ 0 then genKEmit st else st
        if r < k - 1 then genKAdvance k i st else st)
      (fun r s => KWF k j s ∧ (r < k → s.alpha = st.alpha.set i (dig k a dd r)) ∧ s.d = st.d ∧
        ∃ X, s.out = st.out ++ X ∧ (X.map Prod.fst).Nodup ∧
          ∀ x ∈ X, (∀ m, m < i → x.1.getD m 0 = st.alpha.getD m 0) ∧
            ∃ r', r' < r ∧ x.1.getD i 0 = dig k a dd r') k st
      ⟨hst, fun _ => by
        rw [dig_zero (hst.2.1 i)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some,
          List.set_getElem_self], rfl, [], by simp, by simp, by simp⟩
      (by
        intro r hr s ⟨hs, halpha, hd, X, hX, hXnd, hXp⟩
        have halr := halpha hr
        have hai : s.alpha.getD i 0 = dig k a dd r := by
          rw [halr, getD_set_eq _ _ hil]
        have hpre : ∀ m, m < i → s.alpha.getD m 0 = st.alpha.getD m 0 := by
          intro m hm; rw [halr, getD_set_ne _ _ (by omega)]
        have hY : ∃ Y, (if s.s ≠ 0 then genKEmit s else s).out = st.out ++ Y ∧
            (Y.map Prod.fst).Nodup ∧
            ∀ x ∈ Y, (∀ m, m < i → x.1.getD m 0 = st.alpha.getD m 0) ∧
              ∃ r', r' < r + 1 ∧ x.1.getD i 0 = dig k a dd r' := by
          split_ifs with hss
          · refine ⟨X ++ [(s.alpha, if 1 < s.idx.length ∧ s.idx[0]? = s.idx[1]? then
                s.idx.dropLast else s.idx)], by rw [genKEmit_out, hX, List.append_assoc], ?_, ?_⟩
            · rw [List.map_append, List.nodup_append]
              refine ⟨hXnd, by simp, ?_⟩
              intro x hx y hy hxy
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
              subst hy
              obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
              obtain ⟨_, r', hr', hx'i⟩ := hXp x' hx'
              rw [hxy, hai] at hx'i
              have := dig_inj hk a hdd hr (by omega) hx'i
              omega
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨h1, r', hr', h2⟩ := hXp x hx
                exact ⟨h1, r', by omega, h2⟩
              · simp only [List.mem_singleton] at hx
                subst hx
                exact ⟨hpre, r, by omega, hai⟩
          · exact ⟨X, hX, hXnd, fun x hx => by
              obtain ⟨h1, r', hr', h2⟩ := hXp x hx
              exact ⟨h1, r', by omega, h2⟩⟩
        have hs1 : KWF k j (if s.s ≠ 0 then genKEmit s else s) := by
          split_ifs; exact genKEmit_KWF hs; exact hs
        have ha1 : (if s.s ≠ 0 then genKEmit s else s).alpha = s.alpha := by split_ifs <;> rfl
        have hd1 : (if s.s ≠ 0 then genKEmit s else s).d = s.d := by split_ifs <;> rfl
        simp only
        generalize (if s.s ≠ 0 then genKEmit s else s) = Z at hY hs1 ha1 hd1
        split_ifs with hrk
        · refine ⟨genKAdvance_KWF hk hs1 (by omega), fun _ => ?_, by rw [genKAdvance_d, hd1, hd],
            by simpa [genKAdvance_out] using hY⟩
          rw [genKAdvance_alpha, ha1, halr, getD_set_eq _ _ (by simpa using hil), hd1, hd,
            List.set_set, nextDigit_dig hk]
        · exact ⟨hs1, fun h => absurd h (by omega), by rw [hd1, hd], hY⟩)
    obtain ⟨_, _, _, X, hX, hXnd, hXp⟩ := key
    exact ⟨X, hX, hXnd, fun x hx => (hXp x hx).1⟩
  | succ rem ih =>
    intro i st hij hst
    set a := st.alpha.getD i 0
    set dd := st.d.getD i 1
    have hdd : dd = 1 ∨ dd = -1 := hst.2.2.2.1 i
    rw [genKVisit_succ]
    have key := foldl_range_inv
      (fun st r =>
        let st := resetD k i (genKVisit k (i + 1) rem st)
        if r < k - 1 then genKAdvance k i st else st)
      (fun r s => KWF k j s ∧
        (∃ X, s.out = st.out ++ X ∧ (X.map Prod.fst).Nodup ∧
          ∀ x ∈ X, (∀ m, m < i → x.1.getD m 0 = st.alpha.getD m 0) ∧
            ∃ r', r' < r ∧ x.1.getD i 0 = dig k a dd r') ∧
        (∀ m, m < i → s.alpha.getD m 0 = st.alpha.getD m 0) ∧
        (r < k → s.alpha.getD i 0 = dig k a dd r) ∧ s.d.getD i 1 = dd) k st
      ⟨hst, ⟨[], by simp, by simp, by simp⟩, fun _ _ => rfl,
        fun _ => by rw [dig_zero (hst.2.1 i)], rfl⟩
      (by
        intro r hr s ⟨hs, ⟨X0, hX0, hX0nd, hX0p⟩, hpre_s, hai, hdi⟩
        have hai := hai hr
        obtain ⟨hs2, hpre2, hd2, _, _, _⟩ := genKVisit_struct hk rem (i + 1) s (by omega) hs
        obtain ⟨X2, hX2, hX2nd, hX2p⟩ := ih (i + 1) s (by omega) hs
        set s2 := genKVisit k (i + 1) rem s
        set s3 := resetD k i s2
        have hs3 : KWF k j s3 := resetD_KWF hs2
        have hout3 : s3.out = s2.out := rfl
        have halpha3 : s3.alpha = s2.alpha := rfl
        have hd3 : s3.d.getD i 1 = s2.d.getD i 1 := by
          simp only [s3, resetD]; rw [getDz_set_ne _ _ (by omega)]
        have hX3 : ∃ X, s3.out = st.out ++ X ∧ (X.map Prod.fst).Nodup ∧
            ∀ x ∈ X, (∀ m, m < i → x.1.getD m 0 = st.alpha.getD m 0) ∧
              ∃ r', r' < r + 1 ∧ x.1.getD i 0 = dig k a dd r' := by
          refine ⟨X0 ++ X2, by rw [hout3, hX2, hX0, List.append_assoc], ?_, ?_⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨hX0nd, hX2nd, ?_⟩
            intro x hx y hy hxy
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
            obtain ⟨_, r', hr', hx'i⟩ := hX0p x' hx'
            have hy'i := hX2p y' hy' i (by omega)
            rw [← hxy, hx'i, hai] at hy'i
            have := dig_inj hk a hdd (by omega) hr hy'i
            omega
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨h1, r', hr', h2⟩ := hX0p x hx
              exact ⟨h1, r', by omega, h2⟩
            · refine ⟨fun m hm => ?_, r, by omega, ?_⟩
              · rw [hX2p x hx m (by omega), hpre_s m hm]
              · rw [hX2p x hx i (by omega), hai]
        have hpre3 : ∀ m, m < i → s3.alpha.getD m 0 = st.alpha.getD m 0 := by
          intro m hm; rw [halpha3, hpre2 m (by omega), hpre_s m hm]
        have hai3 : s3.alpha.getD i 0 = dig k a dd r := by rw [halpha3, hpre2 i (by omega), hai]
        have hdi3 : s3.d.getD i 1 = dd := by rw [hd3, hd2 i (by omega), hdi]
        simp only
        split_ifs with hrk
        · refine ⟨genKAdvance_KWF hk hs3 (by omega), by simpa [genKAdvance_out] using hX3,
            fun m hm => ?_, fun _ => ?_, by rw [genKAdvance_d]; exact hdi3⟩
          · rw [genKAdvance_alpha, getD_set_ne _ _ (by omega)]; exact hpre3 m hm
          · rw [genKAdvance_alpha, getD_set_eq _ _ (by rw [hs3.1]; omega), hai3, hdi3,
              nextDigit_dig hk]
        · exact ⟨hs3, hX3, hpre3, fun h => absurd h (by omega), hdi3⟩)
    obtain ⟨_, ⟨X, hX, hXnd, hXp⟩, _⟩ := key
    exact ⟨X, hX, hXnd, fun x hx => (hXp x hx).1⟩

/-- INTERNAL: the concrete GenK listing from a valid start never repeats a word (the
"exactly once" half of GenK's contract; main.tex:532-534 takes it from prior work). -/
theorem genKListing_nodup {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {α : List ℕ}
    (hα : WordOK k j α) : ((genKListing k j α).map Prod.fst).Nodup := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hαl, hαk, _⟩ := hα
  set st0 : GenKState :=
    { alpha := α, d := α.map (fun a => if a = 1 then -1 else 1), s := (α.sum : ℤ),
      idx := [], out := [] } with hst0
  have hlist : genKListing k (J + 1) α = (genKVisit k 0 J st0).out := rfl
  have hdget : ∀ m, st0.d.getD m 1 =
      if m < α.length then (if α.getD m 0 = 1 then -1 else 1) else 1 := by
    intro m
    by_cases hm : m < α.length
    · simp [st0, List.getD_eq_getElem?_getD, hm]
    · simp [st0, List.getD_eq_getElem?_getD, hm]
  have hK0 : KWF k (J + 1) st0 := by
    refine ⟨hαl, hαk, by simp [st0, hαl], fun m => ?_, rfl⟩
    rw [hdget m]
    split_ifs <;> simp
  obtain ⟨X, hX, hXnd, _⟩ := genKVisit_nodup hk J 0 st0 (by omega) hK0
  rw [hlist, hX]
  simpa [st0] using hXnd


/-! ## Graphs separate the blocks of a GenS call -/

/-- INTERNAL: no placed vertex of the call points into the unplaced set `C`. TEXLINE: main.tex:284-300 -/
def NoBack (π : ParentMap n) (P C : List (Fin n)) : Prop := ∀ p ∈ P, ∀ c ∈ C, π p ≠ some c

/-- INTERNAL: at a call with placed set `P` and unplaced set `C`, two maps that agree with
`π` outside `C` and have the same undirected graph have the same level word. This is the
"patterns determine words" step, done on undirected graphs. TEXLINE: main.tex:284-300, 331-344 -/
theorem levelWord_of_graph_eq {π ρ ρ' : ParentMap n} {P C : List (Fin n)}
    (hdis : ∀ x, x ∈ P → x ∉ C) (hnb : NoBack π P C)
    (hρ : ∀ v, v ∉ C → ρ v = π v) (hρ' : ∀ v, v ∉ C → ρ' v = π v)
    (hg : ρ.toGraph = ρ'.toGraph) : levelWord P C ρ = levelWord P C ρ' := by
  have key : ∀ (σ σ' : ParentMap n), (∀ v, v ∉ C → σ' v = π v) → σ.toGraph = σ'.toGraph →
      ∀ c ∈ C, ∀ p ∈ P, σ c = some p → σ' c = some p := by
    intro σ σ' hσ' hg c hc p hp hcp
    have hadj : σ.toGraph.Adj c p := by
      rw [ParentMap.toGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun e => hdis p hp (e ▸ hc), Or.inl hcp⟩
    rw [hg, ParentMap.toGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h
    · rw [hσ' p (hdis p hp)] at h; exact absurd h (hnb p hp c hc)
  rw [levelWord_eq_map, levelWord_eq_map]
  apply List.map_congr_left
  intro c hc
  by_cases h1 : Att P ρ c
  · obtain ⟨p, hp, hcp⟩ := h1
    unfold lwEntry
    rw [hcp, key ρ ρ' hρ' hg c hc p hp hcp]
  · by_cases h2 : Att P ρ' c
    · obtain ⟨p, hp, hcp⟩ := h2
      exact absurd ⟨p, hp, key ρ' ρ hρ hg.symm c hc p hp hcp⟩ h1
    · rw [(lwEntry_eq_zero_iff P ρ c).mpr h1, (lwEntry_eq_zero_iff P ρ' c).mpr h2]

/-- INTERNAL: the GenS loop prints duplicate-free blocks with pairwise distinct level words,
hence a duplicate-free list of graphs. TEXLINE: main.tex:456-469 -/
theorem nd_fold (sel : SiblingSelector n) (fuel : ℕ) (P C : List (Fin n)) (π : ParentMap n)
    (hstep : ∀ σ u (s : List ℕ × List ℕ), InvS π P C σ u → Shape C.length u s.1 s.2 →
      WordOK (P.length + 1) C.length s.1 →
      InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 ∧
      InvS π P C (gensAux sel fuel C s.1 (branchUpdate sel P C σ s.1 s.2)).2 s.1)
    (hblock : ∀ σ u, InvS π P C σ u →
      ((gensAux sel fuel C u σ).1.map ParentMap.toGraph).Nodup ∧
      ∀ ρ ∈ (gensAux sel fuel C u σ).1, InvS π P C ρ u)
    (hsep : ∀ ρ ρ' u u', InvS π P C ρ u → InvS π P C ρ' u' → ρ.toGraph = ρ'.toGraph → u = u') :
    ∀ (steps : List (List ℕ × List ℕ)) acc u δ, InvS π P C acc.2 u →
      List.IsChain (fun a b => Shape C.length a.1 b.1 b.2) ((u, δ) :: steps) →
      (∀ s ∈ steps, WordOK (P.length + 1) C.length s.1) →
      (steps.map Prod.fst).Nodup →
      (acc.1.map ParentMap.toGraph).Nodup →
      (∀ ρ ∈ acc.1, ∃ w, InvS π P C ρ w ∧ w ∉ steps.map Prod.fst) →
      ((steps.foldl (loopF sel fuel P C) acc).1.map ParentMap.toGraph).Nodup ∧
      ∀ ρ ∈ (steps.foldl (loopF sel fuel P C) acc).1, ∃ w, InvS π P C ρ w := by
  intro steps
  induction steps with
  | nil =>
    intro acc u δ _ _ _ _ hnd hmem
    exact ⟨hnd, fun ρ hρ => (hmem ρ hρ).imp fun _ h => h.1⟩
  | cons s steps ih =>
    intro acc u δ hinv hch hok hsnd hnd hmem
    rw [List.isChain_cons_cons] at hch
    obtain ⟨h1, h2⟩ := hstep acc.2 u s hinv hch.1 (hok s (by simp))
    obtain ⟨hbn, hbm⟩ := hblock _ _ h1
    rw [List.map_cons, List.nodup_cons] at hsnd
    rw [List.foldl_cons]
    apply ih (loopF sel fuel P C acc s) s.1 s.2 (by simpa [loopF] using h2) hch.2
      (fun s' hs' => hok s' (by simp [hs'])) hsnd.2
    · simp only [loopF]
      rw [List.map_append, List.nodup_append]
      refine ⟨hnd, hbn, ?_⟩
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      obtain ⟨w, hw, hwn⟩ := hmem x' hx'
      have := hsep x' y' w s.1 hw (hbm y' hy') hxy
      subst this
      exact hwn (by simp)
    · intro ρ hρ
      simp only [loopF] at hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨w, hw, hwn⟩ := hmem ρ hρ
        exact ⟨w, hw, fun h => hwn (by simp [h])⟩
      · exact ⟨s.1, hbm ρ hρ, hsnd.1⟩

/-- INTERNAL: a GenS call prints no graph twice, and every printed map agrees with the
input outside `C` and keeps `C` hanging below `P` (frame condition for printed maps).
TEXLINE: main.tex:456-469, 503-507 -/
theorem gensAux_nodup (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) :
    ∀ fuel (V : List (Fin n)) (t : List ℕ) (π : ParentMap n), V.Nodup →
      Good π (splitP V t) (splitC V t) → NoBack π (splitP V t) (splitC V t) →
      ((gensAux sel fuel V t π).1.map ParentMap.toGraph).Nodup ∧
      ∀ ρ ∈ (gensAux sel fuel V t π).1,
        (∀ v, v ∉ splitC V t → ρ v = π v) ∧ Good ρ (splitP V t) (splitC V t) := by
  intro fuel
  induction fuel with
  | zero => intro V t π _ _ _; simp [gensAux]
  | succ fuel ih =>
    intro V t π hV hG hNB
    rw [gensAux_succ]
    set P := splitP V t
    set C := splitC V t
    split_ifs with hC0
    · refine ⟨by simp, ?_⟩
      intro ρ hρ
      rw [List.mem_singleton] at hρ
      subst hρ
      exact ⟨fun _ _ => rfl, hG⟩
    have hPnd : P.Nodup := splitP_nodup t hV
    have hCnd : C.Nodup := splitC_nodup t hV
    have hdis : ∀ x, x ∈ P → x ∉ C := fun x hP hC => splitP_splitC_disjoint t hV hP hC
    have hinner : ∀ σ u, InvS π P C σ u → InvS π P C (gensAux sel fuel C u σ).2 u := by
      intro σ u ⟨hfr, hGσ, hlw⟩
      subst hlw
      obtain ⟨hfr', hG'⟩ :=
        gensAux_frame sel hsel fuel C (levelWord P C σ) σ hCnd (good_inner hdis hGσ)
      obtain ⟨hG'', hlw''⟩ := after_inner hdis hGσ hfr' hG'
      refine ⟨fun v hv => ?_, hG'', hlw''⟩
      rw [hfr' v (fun h => hv (splitC_sub h)), hfr v hv]
    have hstep : ∀ σ u (s : List ℕ × List ℕ), InvS π P C σ u → Shape C.length u s.1 s.2 →
        WordOK (P.length + 1) C.length s.1 →
        InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 ∧
        InvS π P C (gensAux sel fuel C s.1 (branchUpdate sel P C σ s.1 s.2)).2 s.1 := by
      intro σ u s ⟨hfr, hGσ, hlw⟩ hsh hok
      obtain ⟨b1, b2, b3⟩ := bu_step sel hsel hPnd hCnd hdis hGσ hlw hsh hok
      have h1 : InvS π P C (branchUpdate sel P C σ s.1 s.2) s.1 :=
        ⟨fun v hv => by rw [b1 v hv, hfr v hv], b2, b3⟩
      exact ⟨h1, hinner _ _ h1⟩
    have hblock : ∀ σ u, InvS π P C σ u →
        ((gensAux sel fuel C u σ).1.map ParentMap.toGraph).Nodup ∧
        ∀ ρ ∈ (gensAux sel fuel C u σ).1, InvS π P C ρ u := by
      intro σ u ⟨hfr, hGσ, hlw⟩
      subst hlw
      have hG' := good_inner hdis hGσ
      have hNB' : NoBack σ (splitP C (levelWord P C σ)) (splitC C (levelWord P C σ)) := by
        intro p hp c hc hpc
        obtain ⟨_, q, hq, hpq⟩ := (mem_splitP_levelWord P C σ p).mp hp
        rw [hpq] at hpc
        have hqc : q = c := Option.some.inj hpc
        subst hqc
        exact hdis q hq ((mem_splitC_levelWord P C σ q).mp hc).1
      obtain ⟨hnd, hmem⟩ := ih C (levelWord P C σ) σ hCnd hG' hNB'
      refine ⟨hnd, fun ρ hρ => ?_⟩
      obtain ⟨hfr', hGρ⟩ := hmem ρ hρ
      obtain ⟨hG'', hlw''⟩ := after_inner hdis hGσ hfr' hGρ
      exact ⟨fun v hv => by rw [hfr' v (fun h => hv (splitC_sub h)), hfr v hv], hG'', hlw''⟩
    have hsep : ∀ ρ ρ' u u', InvS π P C ρ u → InvS π P C ρ' u' →
        ρ.toGraph = ρ'.toGraph → u = u' := by
      intro ρ ρ' u u' h h' hg
      rw [← h.2.2, ← h'.2.2]
      exact levelWord_of_graph_eq hdis hNB h.1 h'.1 hg
    have hC : C ≠ [] := fun h => hC0 (by simp [h])
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C hC
    obtain ⟨c', hc'C, p, hpP, hcp⟩ := good_exists_att hdis hG hc
    have hPne : 1 ≤ P.length := List.length_pos_of_mem hpP
    have hok0 : WordOK (P.length + 1) C.length (levelWord P C π) := by
      refine ⟨levelWord_length P C π, fun m => ?_, ?_⟩
      · by_cases hm : m < C.length
        · rw [levelWord_getD P C π hm]; exact lwEntry_lt P π _
        · simp [List.getD_eq_getElem?_getD, levelWord_length, show C.length ≤ m by omega]
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc'C
        exact ⟨m, by rw [levelWord_getD P C π hm, lwEntry_pos_iff]; exact ⟨p, hpP, hcp⟩⟩
    obtain ⟨hhead, hwok, _, hchain⟩ :=
      genK_contract (k := P.length + 1) (j := C.length) (by omega)
        (List.length_pos_of_mem hc) hok0
    have hgnd := genKListing_nodup (k := P.length + 1) (j := C.length) (by omega)
      (List.length_pos_of_mem hc) hok0
    rw [hhead, List.map_cons, List.nodup_cons] at hgnd
    rw [hhead] at hchain
    have hinv0 : InvS π P C π (levelWord P C π) := ⟨fun _ _ => rfl, hG, rfl⟩
    obtain ⟨hb0n, hb0m⟩ := hblock π _ hinv0
    obtain ⟨hnd, hmem⟩ := nd_fold sel fuel P C π hstep hblock hsep _ _ _ [] (hinner π _ hinv0)
      hchain (fun s hs => hwok s (by rw [hhead]; exact List.mem_cons_of_mem _ hs)) hgnd.2 hb0n
      (fun ρ hρ => ⟨_, hb0m ρ hρ, hgnd.1⟩)
    refine ⟨hnd, fun ρ hρ => ?_⟩
    obtain ⟨w, hw⟩ := hmem ρ hρ
    exact ⟨hw.1, hw.2.1⟩

/-! ## The initial call -/

/-- PAPER: main.tex:503-507 (thm:GrayKN: each spanning tree of `K_n` appears exactly once —
the "at most once" half), main.tex:504 ("appears exactly once"). -/
theorem gens_nodup_proof (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n)
    (hsel : SiblingSelectorSpec sel) :
    ((Program.gensListing n sel).map ParentMap.toGraph).Nodup := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hP := splitP_initial m
  have hC := splitC_initial m
  refine (gensAux_nodup sel hsel (m + 1) (List.finRange (m + 1)) (initialWord (m + 1))
    (initialParentMap (m + 1)) (List.nodup_finRange _) ?_ ?_).1
  · -- the initial path hangs below the root
    rw [hP, hC]
    intro c hc
    rw [mem_splitC_initial] at hc
    induction hcv : c.val generalizing c with
    | zero => exact absurd (Fin.ext hcv) hc
    | succ k ih =>
      have hpar : initialParentMap (m + 1) c = some ⟨k, by omega⟩ := by
        simp [initialParentMap, hcv]
      by_cases hk : k = 0
      · subst hk
        exact ⟨1, .step ((mem_splitC_initial m c).mpr hc) hpar (.base (by simp))⟩
      · have hne : (⟨k, by omega⟩ : Fin (m + 1)) ≠ 0 := fun e => hk (congrArg Fin.val e)
        obtain ⟨d, hd⟩ := ih ⟨k, by omega⟩ hne rfl
        exact ⟨d + 1, .step ((mem_splitC_initial m c).mpr hc) hpar hd⟩
  · -- the root has no parent
    rw [hP, hC]
    intro p hp c _
    rw [List.mem_singleton] at hp
    subst hp
    simp [initialParentMap]

end Formalization77LiuSoda26Gray.Analysis.GensNodupProof

/-- Proof-side owner for `Formalization77LiuSoda26Gray.gens_nodup`; its statement is fixed by the proof charter. -/
theorem Formalization77LiuSoda26Gray.Analysis.gens_nodup_owner (hprior : Prior) (n : ℕ) (hn : 1 ≤ n) (sel : SiblingSelector n) (hsel : SiblingSelectorSpec sel) : ((Program.gensListing n sel).map ParentMap.toGraph).Nodup := by
  exact Formalization77LiuSoda26Gray.Analysis.GensNodupProof.gens_nodup_proof n hn sel hsel

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · `gens_nodup_owner` closed outright via `gens_nodup_proof`; GenK word distinctness (`genKListing_nodup`) proved for the concrete listing; graphs separate GenK blocks via `levelWord_of_graph_eq` under `NoBack`
-/
