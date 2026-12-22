import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Model.Prior
import Formalization3KonradEsa26Matchin.Meta.ModelClosure
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthPathBound

/-!
# The counting clause of `lem:aug-path-length` (main.tex:203, 216)

This file closes
`Formalization3KonradEsa26Matchin.Analysis.lem_aug_path_length_count_bound`, the
second conclusion of the paper's Lemma `lem:aug-path-length`: at most
`|OPT| / (k+1)` augmenting paths of `M_r ⊕ OPT` start at a vertex `a ∈ S_r` with
`cmin(a) ≥ k`, stated over natural numbers as
`(k+1) · |{a ∈ S_r : cmin(a) ≥ k}| ≤ |OPT|`.

The paper proves this in two sentences (main.tex:216): the augmenting paths are
vertex-disjoint and each visits at least `k+1` `A_OPT`-vertices. The
vertex-disjointness is not proved in the paper; it is proved here as
`augPath_start_eq_of_a_eq`, using that an augmenting path determines, for each
of its `A`-vertices, its `M`-mate (so the `M`-part of a reachable state must be
functional, supplied by `reachable_isMatching`, which is the invariant at
main.tex:154-155). The counting then sends `(a, i)` with `i : Fin (k+1)` to the
`i`-th `OPT`-edge of a chosen augmenting path from `a`.

## Gap recorded

`Starts` is defined from `Averts OPT`, so `S_r ⊆ A_OPT`; the cardinality
`|A_OPT| = |OPT|` that the paper uses is replaced here by injecting the counted
`(start, index)` pairs directly into `OPT`, which avoids proving that identity
separately. `cmin` remains totalized to `0` on an isolated vertex; no vertex of
a claim has an empty neighbourhood, so that branch is not used.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

/-- Membership in `Starts` unfolded: a start is an `A(OPT)`-vertex that is the
`a_0` of some explicit augmenting path. -/
-- INTERNAL: definitional unfolding of `Starts` used by the count proof.
-- TEXLINE: main.tex:193-196
theorem mem_starts {A B : Type} [DecidableEq A] {OPT M : Finset (A × B)} {a : A} :
    a ∈ Formalization3KonradEsa26Matchin.Starts OPT M ↔
      a ∈ Formalization3KonradEsa26Matchin.Averts OPT ∧
        ∃ k : ℕ, ∃ P : Formalization3KonradEsa26Matchin.AugPath OPT M k,
          P.a ⟨0, Nat.succ_pos k⟩ = a := by
  classical
  unfold Formalization3KonradEsa26Matchin.Starts
  rw [Finset.mem_filter]

/-- Every reachable state's matching component is a matching inside `E`
(main.tex:154-155, and the update at main.tex:138). Proved by induction over
the round relation: a new `N`-edge has an `A`-endpoint outside `Averts M`, so it
never collides with a retained `M`-edge on the `A` side, and on the `B` side a
retained edge avoids `B(N)` by construction. -/
-- PAPER: main.tex:154-155
theorem reachable_isMatching {A B : Type} [DecidableEq A] [DecidableEq B]
    {E M : Finset (A × B)} {c : B → ℕ}
    (h : Formalization3KonradEsa26Matchin.Reachable E M c) :
    Formalization3KonradEsa26Matchin.IsMatching E M := by
  induction h with
  | init =>
      refine ⟨?_, ?_, ?_⟩
      · simp
      · intro a b b' h1; simp at h1
      · intro a a' b h1; simp at h1
  | step hr hN ih =>
      rename_i M c N
      obtain ⟨hNsub, hNfun, hNinj⟩ := hN
      obtain ⟨hMsub, hMfun, hMinj⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rw [Formalization3KonradEsa26Matchin.stepM, Finset.mem_union,
          Finset.mem_filter] at he
        rcases he with ⟨he, _⟩ | he
        · exact hMsub he
        · have := hNsub he
          rw [Formalization3KonradEsa26Matchin.Demand, Finset.mem_filter] at this
          exact this.1
      · intro a b b' h1 h2
        rw [Formalization3KonradEsa26Matchin.stepM, Finset.mem_union,
          Finset.mem_filter] at h1 h2
        rcases h1 with ⟨hm1, hb1⟩ | hn1 <;> rcases h2 with ⟨hm2, hb2⟩ | hn2
        · exact hMfun a b b' hm1 hm2
        · exfalso
          have haM : a ∈ Formalization3KonradEsa26Matchin.Averts M := by
            rw [Formalization3KonradEsa26Matchin.Averts]
            exact Finset.mem_image.mpr ⟨(a, b), hm1, rfl⟩
          have hna : a ∉ Formalization3KonradEsa26Matchin.Averts M := by
            have := hNsub hn2
            rw [Formalization3KonradEsa26Matchin.Demand, Finset.mem_filter] at this
            exact this.2.1
          exact hna haM
        · exfalso
          have haM : a ∈ Formalization3KonradEsa26Matchin.Averts M := by
            rw [Formalization3KonradEsa26Matchin.Averts]
            exact Finset.mem_image.mpr ⟨(a, b'), hm2, rfl⟩
          have hna : a ∉ Formalization3KonradEsa26Matchin.Averts M := by
            have := hNsub hn1
            rw [Formalization3KonradEsa26Matchin.Demand, Finset.mem_filter] at this
            exact this.2.1
          exact hna haM
        · exact hNfun a b b' hn1 hn2
      · intro a a' b h1 h2
        rw [Formalization3KonradEsa26Matchin.stepM, Finset.mem_union,
          Finset.mem_filter] at h1 h2
        rcases h1 with ⟨hm1, hb1⟩ | hn1 <;> rcases h2 with ⟨hm2, hb2⟩ | hn2
        · exact hMinj a a' b hm1 hm2
        · exfalso
          have hbB : b ∈ Formalization3KonradEsa26Matchin.Bverts N := by
            rw [Formalization3KonradEsa26Matchin.Bverts]
            exact Finset.mem_image.mpr ⟨(a', b), hn2, rfl⟩
          exact hb1 hbB
        · exfalso
          have hbB : b ∈ Formalization3KonradEsa26Matchin.Bverts N := by
            rw [Formalization3KonradEsa26Matchin.Bverts]
            exact Finset.mem_image.mpr ⟨(a, b), hn1, rfl⟩
          exact hb2 hbB
        · exact hNinj a a' b hn1 hn2

/-- **Vertex-disjointness of augmenting paths from distinct starts**
(main.tex:216, asserted there without proof). If two explicit augmenting paths
share an `A`-vertex at any positions, their starting `A`-vertices agree. Proved
by strong induction on the sum of the two `Fin` indices: a boundary index `0`
would make a matched `A`-vertex unmatched; for two positive indices, the unique
`M`-mate forces the two `B`-vertices to agree, and the injective half of
`IsMatching E OPT` then pushes the equality one step back. -/
-- PAPER: main.tex:216
theorem augPath_start_eq_of_a_eq {A B : Type} {E OPT M : Finset (A × B)}
    (hOPT : Formalization3KonradEsa26Matchin.IsMatching E OPT)
    (hMfun : ∀ a b b', (a, b) ∈ M → (a, b') ∈ M → b = b')
    {k₁ k₂ : ℕ} (P : Formalization3KonradEsa26Matchin.AugPath OPT M k₁)
    (Q : Formalization3KonradEsa26Matchin.AugPath OPT M k₂)
    (i : Fin (k₁ + 1)) (j : Fin (k₂ + 1)) (h : P.a i = Q.a j) :
    P.a ⟨0, Nat.succ_pos k₁⟩ = Q.a ⟨0, Nat.succ_pos k₂⟩ := by
  let motive : ℕ → Prop := fun n =>
    ∀ (k₁ k₂ : ℕ) (P : Formalization3KonradEsa26Matchin.AugPath OPT M k₁)
      (Q : Formalization3KonradEsa26Matchin.AugPath OPT M k₂)
      (i : Fin (k₁ + 1)) (j : Fin (k₂ + 1)),
      i.val + j.val = n →
      P.a i = Q.a j → P.a ⟨0, Nat.succ_pos k₁⟩ = Q.a ⟨0, Nat.succ_pos k₂⟩
  have key : ∀ n, motive n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k₁ k₂ P Q i j hsum heq
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have hi : i = ⟨0, Nat.succ_pos k₁⟩ := Fin.ext (by simpa using hi0)
          have hj : j = ⟨0, Nat.succ_pos k₂⟩ := Fin.ext (by simpa using hj0)
          rw [hi] at heq; rw [hj] at heq; exact heq
        · exfalso
          have hi : i = ⟨0, Nat.succ_pos k₁⟩ := Fin.ext (by simpa using hi0)
          have hne : j ≠ 0 := by intro hjz; rw [hjz] at hjpos; simp at hjpos
          have hm : (P.a ⟨0, Nat.succ_pos k₁⟩,
              Q.b (Fin.pred j hne).castSucc) ∈ M := by
            have hmq := Q.m_edge (Fin.pred j hne)
            rw [Fin.succ_pred j hne] at hmq
            rw [← heq, hi] at hmq
            exact hmq
          exact (P.first_unmatched _) hm
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · exfalso
          have hj : j = ⟨0, Nat.succ_pos k₂⟩ := Fin.ext (by simpa using hj0)
          have hne : i ≠ 0 := by intro hiz; rw [hiz] at hipos; simp at hipos
          have hm : (Q.a ⟨0, Nat.succ_pos k₂⟩,
              P.b (Fin.pred i hne).castSucc) ∈ M := by
            have hmp := P.m_edge (Fin.pred i hne)
            rw [Fin.succ_pred i hne] at hmp
            rw [heq, hj] at hmp
            exact hmp
          exact (Q.first_unmatched _) hm
        · have hnei : i ≠ 0 := by intro hiz; rw [hiz] at hipos; simp at hipos
          have hnej : j ≠ 0 := by intro hjz; rw [hjz] at hjpos; simp at hjpos
          let i' : Fin k₁ := Fin.pred i hnei
          let j' : Fin k₂ := Fin.pred j hnej
          have hi_succ : i'.succ = i := Fin.succ_pred i hnei
          have hj_succ : j'.succ = j := Fin.succ_pred j hnej
          have hm1 : (P.a i, P.b i'.castSucc) ∈ M := by
            simpa [hi_succ] using P.m_edge i'
          have hm2 : (P.a i, Q.b j'.castSucc) ∈ M := by
            have hq := Q.m_edge j'
            rw [hj_succ] at hq
            rwa [← heq] at hq
          have hbb : P.b i'.castSucc = Q.b j'.castSucc := hMfun (P.a i) _ _ hm1 hm2
          have hopt1 : (P.a i'.castSucc, P.b i'.castSucc) ∈ OPT := P.opt_edge i'.castSucc
          have hopt2 : (Q.a j'.castSucc, Q.b j'.castSucc) ∈ OPT := Q.opt_edge j'.castSucc
          have haa : P.a i'.castSucc = Q.a j'.castSucc := by
            apply hOPT.2.2 (P.a i'.castSucc) (Q.a j'.castSucc) (P.b i'.castSucc)
            · exact hopt1
            · rwa [hbb]
          have hlt : i'.castSucc.val + j'.castSucc.val < n := by
            simp [Fin.val_castSucc, i', j']; omega
          exact ih _ hlt k₁ k₂ P Q i'.castSucc j'.castSucc rfl haa
  exact key (i.val + j.val) k₁ k₂ P Q i j rfl h

/-- Proof-side owner for `Formalization3KonradEsa26Matchin.lem_aug_path_length_count_bound`; its statement is fixed by the proof charter. -/
-- PAPER: main.tex:203, main.tex:216
theorem lem_aug_path_length_count_bound {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (hprior : Formalization3KonradEsa26Matchin.Prior) (E : Finset (A × B)) (OPT : Finset (A × B)) (hOPT : Formalization3KonradEsa26Matchin.IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ) (hReach : Formalization3KonradEsa26Matchin.Reachable E M c) (k : ℕ) : (k + 1) * ((Formalization3KonradEsa26Matchin.Starts OPT M).filter (fun a => k ≤ Formalization3KonradEsa26Matchin.cmin c E a)).card ≤ OPT.card := by
  classical
  let S : Finset A := (Formalization3KonradEsa26Matchin.Starts OPT M).filter
    (fun a => k ≤ Formalization3KonradEsa26Matchin.cmin c E a)
  have hMfun : ∀ a b b', (a, b) ∈ M → (a, b') ∈ M → b = b' :=
    (reachable_isMatching hReach).2.1
  -- Every filtered start has an augmenting path whose half-length is at least `k`,
  -- by the first conclusion of the lemma (`AugPathLengthPathBound`).
  have hex : ∀ x : {a // a ∈ S}, ∃ ℓ : ℕ,
      ∃ P : Formalization3KonradEsa26Matchin.AugPath OPT M ℓ,
        P.a ⟨0, Nat.succ_pos ℓ⟩ = x.1 ∧ k ≤ ℓ := by
    intro x
    have hxS : x.1 ∈ S := x.2
    dsimp only [S] at hxS
    obtain ⟨haStart, hak⟩ := Finset.mem_filter.mp hxS
    obtain ⟨_hA, ℓ, P, hP⟩ := mem_starts.mp haStart
    refine ⟨ℓ, P, hP, ?_⟩
    have hpb := lem_aug_path_length_path_bound hprior E OPT hOPT M c hReach ℓ P
    rw [hP] at hpb
    exact le_trans hak hpb
  choose ℓfun Pfun hPfun using hex
  -- The injection `(start, i) ↦ i`-th `OPT`-edge of the chosen path.
  let f : ({a // a ∈ S} × Fin (k + 1)) → A × B :=
    fun p =>
      let hk := (hPfun p.1).2
      ((Pfun p.1).a (Fin.castLE (Nat.succ_le_succ hk) p.2),
       (Pfun p.1).b (Fin.castLE (Nat.succ_le_succ hk) p.2))
  have hf_maps : Set.MapsTo f
      ↑(S.attach ×ˢ (Finset.univ : Finset (Fin (k + 1)))) ↑OPT := by
    intro p _hp
    have hopt := (Pfun p.1).opt_edge
      (Fin.castLE (Nat.succ_le_succ (hPfun p.1).2) p.2)
    dsimp only [f]
    exact hopt
  have hf_inj : (↑(S.attach ×ˢ (Finset.univ : Finset (Fin (k + 1)))) : Set _).InjOn f := by
    intro p _hp q _hq hpq
    rcases p with ⟨x, i⟩
    rcases q with ⟨y, j⟩
    have haeq : (Pfun x).a (Fin.castLE (Nat.succ_le_succ (hPfun x).2) i)
              = (Pfun y).a (Fin.castLE (Nat.succ_le_succ (hPfun y).2) j) := by
      have h := congrArg Prod.fst hpq
      dsimp only [f] at h
      exact h
    have hstarteq := augPath_start_eq_of_a_eq hOPT hMfun (Pfun x) (Pfun y)
      (Fin.castLE (Nat.succ_le_succ (hPfun x).2) i)
      (Fin.castLE (Nat.succ_le_succ (hPfun y).2) j) haeq
    have hxy : x = y := by
      apply Subtype.ext
      rw [← (hPfun x).1, ← (hPfun y).1]
      exact hstarteq
    subst hxy
    have hij : i = j := by
      apply Fin.castLE_injective (Nat.succ_le_succ (hPfun x).2)
      exact (Pfun x).a_inj haeq
    rw [hij]
  have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
  rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_fin] at hcard
  change (k + 1) * S.card ≤ OPT.card
  rw [Nat.mul_comm (k + 1) S.card]
  exact hcard

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · closed · `lem_aug_path_length_count_bound` via `reachable_isMatching`,
  `augPath_start_eq_of_a_eq` and the injection `(a,i) ↦ i`-th `OPT`-edge of a
  chosen augmenting path from `a`. Relies on the `sorry` currently held by
  `Analysis.lem_aug_path_length_path_bound` for the `k ≤ ℓ` upgrade.
-/
