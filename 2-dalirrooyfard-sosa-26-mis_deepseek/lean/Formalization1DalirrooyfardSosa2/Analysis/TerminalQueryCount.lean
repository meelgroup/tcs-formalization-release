import Formalization1DalirrooyfardSosa2.Analysis.QueryChain
import Formalization1DalirrooyfardSosa2.Analysis.TerminalCount
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

namespace Formalization1DalirrooyfardSosa2
namespace Analysis
namespace Greedy

open Formalization1DalirrooyfardSosa2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma startsWith_second_eq {a b c : V} {P : List V}
    (h1 : StartsWith a b P) (h2 : StartsWith a c P) : b = c := by
  rcases h1 with ⟨R1, rfl⟩
  rcases h2 with ⟨R2, h2⟩
  injection h2 with _ h2'
  injection h2' with hbc _

lemma queryPathsAt_card_eq_zero_of_not_queryEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) (hnot : ¬ QueryEdge G π a b) :
    (queryPathsAt G π (Fintype.card V) a b).card = 0 := by
  classical
  by_contra hne
  obtain ⟨P, hP⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [mem_queryPathsAt] at hP
  rcases hP with ⟨⟨R, rfl⟩, hq⟩
  have hc := (queryPathAt_card_iff_chain G π (a :: b :: R)).mp hq
  simp only [QueryChain] at hc
  exact hnot hc.1

lemma queryPathsAt_card_eq_one_add_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) (hE : QueryEdge G π a b) :
    (queryPathsAt G π (Fintype.card V) a b).card =
      1 + ∑ c : V, (queryPathsAt G π (Fintype.card V) b c).card := by
  classical
  let Sig := Finset.sigma (Finset.univ : Finset V)
    (fun c : V => queryPathsAt G π (Fintype.card V) b c)
  let Img := Sig.image (fun p : Σ _ : V, List V => a :: p.2)
  have hinj : Set.InjOn (fun p : Σ _ : V, List V => a :: p.2) (↑Sig : Set (Σ _ : V, List V)) := by
    intro p hp q hq hEq
    simp only [Sig, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and] at hp hq
    have htail : p.2 = q.2 := by
      have := congrArg (fun L : List V => L.tail) hEq
      simpa using this
    have hstp : StartsWith b p.1 p.2 :=
      ((mem_queryPathsAt G π (Fintype.card V) b p.1 p.2).mp hp).1
    have hstq : StartsWith b q.1 q.2 :=
      ((mem_queryPathsAt G π (Fintype.card V) b q.1 q.2).mp hq).1
    have hhead : p.1 = q.1 := by
      rw [htail] at hstp
      exact startsWith_second_eq hstp hstq
    cases p with
    | mk c Q =>
        cases q with
        | mk d Q' =>
            dsimp only at htail hhead
            subst htail
            subst hhead
            rfl
  have hImgCard : Img.card = ∑ c : V, (queryPathsAt G π (Fintype.card V) b c).card := by
    unfold Img
    rw [Finset.card_image_of_injOn hinj]
    exact Finset.card_sigma Finset.univ
      (fun c : V => queryPathsAt G π (Fintype.card V) b c)
  have hdisj : Disjoint ({[a, b]} : Finset (List V)) Img := by
    rw [Finset.disjoint_left]
    intro P hPs hPi
    rw [Finset.mem_singleton] at hPs
    rw [Finset.mem_image] at hPi
    rcases hPi with ⟨p, hp, rfl⟩
    simp only [Sig, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
    have hlen : 2 ≤ (p.2).length := queryPathAt_length G π
      ((mem_queryPathsAt G π (Fintype.card V) b p.1 p.2).mp hp).2
    have hlen1 : ([a, b] : List V).length = 1 + p.2.length := by
      have := congrArg List.length hPs
      simp at this ⊢
      omega
    simp at hlen1
    omega
  have hEqSet : queryPathsAt G π (Fintype.card V) a b =
      ({[a, b]} : Finset (List V)) ∪ Img := by
    ext P
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · intro hP
      rw [mem_queryPathsAt] at hP
      rcases hP with ⟨⟨R, rfl⟩, hq⟩
      have hc := (queryPathAt_card_iff_chain G π (a :: b :: R)).mp hq
      simp only [QueryChain] at hc
      rcases hc.2 with hnil | htail
      · left
        rw [hnil]
      · right
        rcases R with _ | ⟨c, R'⟩
        · simp [QueryChain] at htail
        · let Q : List V := b :: c :: R'
          have hQchain : QueryChain G π Q := by
            change QueryChain G π (b :: c :: R')
            simpa [QueryChain] using htail
          have hQmem : Q ∈ queryPathsAt G π (Fintype.card V) b c := by
            rw [mem_queryPathsAt]
            exact ⟨⟨R', rfl⟩, (queryPathAt_card_iff_chain G π Q).mpr hQchain⟩
          refine ⟨⟨c, Q⟩, ?_, ?_⟩
          · rw [show Sig = Finset.sigma (Finset.univ : Finset V)
                (fun c : V => queryPathsAt G π (Fintype.card V) b c) from rfl,
              Finset.mem_sigma]
            exact ⟨Finset.mem_univ _, hQmem⟩
          · rfl
    · rintro (rfl | hImg)
      · rw [mem_queryPathsAt]
        refine ⟨⟨[], rfl⟩, ?_⟩
        rw [queryPathAt_card_iff_chain]
        simp only [QueryChain]
        exact ⟨hE, Or.inl trivial⟩
      · rcases hImg with ⟨p, hp, rfl⟩
        simp only [Sig, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
        rcases p with ⟨c, Q⟩
        dsimp only at hp ⊢
        rw [mem_queryPathsAt] at hp ⊢
        rcases hp with ⟨⟨R, hQeq⟩, hQq⟩
        have hQchain : QueryChain G π Q :=
          (queryPathAt_card_iff_chain G π Q).mp hQq
        rw [hQeq] at hQchain
        refine ⟨⟨c :: R, by rw [hQeq]⟩, ?_⟩
        rw [queryPathAt_card_iff_chain, hQeq]
        simp only [QueryChain]
        exact ⟨hE, Or.inr hQchain⟩
  rw [hEqSet]
  rw [Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_singleton, hImgCard]

lemma terminal_queryPathCountAt_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (a b : V) :
    queryPathCountAt G π (Fintype.card V) a b =
      terminalQueryPathCount G π a b := by
  classical
  let n := Fintype.card V
  have hmain : ∀ m : ℕ, ∀ a b : V, n - rank π b = m →
      (queryPathsAt G π n a b).card =
        (if QueryEdge G π a b then pathCount G π b else 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro a b hmb
        by_cases hE : QueryEdge G π a b
        · rw [if_pos hE]
          rw [queryPathsAt_card_eq_one_add_sum G π a b hE]
          rw [pathCount_eq]
          congr 1
          apply Finset.sum_congr rfl
          intro c _
          by_cases hEc : QueryEdge G π b c
          · have hlt : rank π b < rank π c := hEc.2.1
            have hcb := rank_le_card π c
            have hbb := rank_le_card π b
            have hm' : n - rank π c < m := by omega
            have hrec := ih (n - rank π c) hm' b c rfl
            rw [hrec, if_pos hEc]
          · have hzero := queryPathsAt_card_eq_zero_of_not_queryEdge G π b c hEc
            rw [hzero, if_neg hEc]
        · rw [if_neg hE]
          exact queryPathsAt_card_eq_zero_of_not_queryEdge G π a b hE
  have h := hmain (n - rank π b) a b rfl
  unfold queryPathCountAt terminalQueryPathCount
  exact h

end Greedy
end Analysis
end Formalization1DalirrooyfardSosa2
