import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Model.Prior
import Formalization3KonradEsa26Matchin.Meta.ModelClosure
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthPathBound
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.TerminalWalk

/-!
# The matching-cardinality inequality behind `cor:approx`

`optCardLeCardAddStartsCard` is the correct replacement for the paper's unproved
step `|M| + |𝒜| = |OPT|` in the proof of `cor:approx` (main.tex:238).  It states
`|OPT| ≤ |M| + |Starts OPT M|` for two arbitrary matchings of the same edge set,
with no maximality, reachability or `ε` hypothesis.  It is proved by the terminal
injection of `Analysis/TerminalWalk.lean` and Finset cardinal arithmetic; the
paper's equality is its equality case when `OPT` is maximum.

## Gap recorded

The paper asserts the equality `|M| + |𝒜| = |OPT|` without proof; it is false for
a non-maximum `OPT` (take `OPT = {(a₀,b₀)}`, `M = {(a₁,b₁)}` disjoint: then
`Starts OPT M = {a₀}` and `1 ≠ 1 + 1`).  Only the inequality is true and it is all
the final arithmetic of `cor:approx` needs.  The paper also fixes `OPT` maximum
(main.tex:177); here `OPT` is any matching, and a maximum one is the specialization
that reads as the approximation guarantee.  No perfect matching is used.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- For a matching `M`, the number of `A`-endpoints equals the number of edges. -/
-- INTERNAL: cardinal bookkeeping, used in `optCardLeCardAddStartsCard`.
-- TEXLINE: main.tex:238
theorem Averts_card {M : Finset (A × B)}
    (hM : ∀ a b b', (a, b) ∈ M → (a, b') ∈ M → b = b') :
    (Averts M).card = M.card := by
  classical
  unfold Averts
  rw [Finset.card_image_of_injOn]
  intro e1 he1 e2 he2 h
  obtain ⟨a1, b1⟩ := e1
  obtain ⟨a2, b2⟩ := e2
  simp only [Prod.fst] at h
  subst h
  have hb : b1 = b2 := hM a1 b1 b2 he1 he2
  rw [hb]

/-- Every augmenting-path start is unmatched in `M`, hence lies in
`A(OPT) \ A(M)`. -/
-- INTERNAL: the `S_r ⊆ A_OPT \ A(M)` fact used in the cardinal split.
-- TEXLINE: main.tex:193-196
theorem starts_subset_Averts_sdiff {OPT M : Finset (A × B)} :
    Starts OPT M ⊆ Averts OPT \ Averts M := by
  intro a ha
  rw [mem_starts] at ha
  obtain ⟨haA, k, P, hP⟩ := ha
  refine Finset.mem_sdiff.mpr ⟨haA, ?_⟩
  intro haM
  rw [mem_Averts] at haM
  obtain ⟨b, hb⟩ := haM
  have hb' : (P.a ⟨0, Nat.succ_pos k⟩, b) ∈ M := by
    rw [hP]; exact hb
  exact P.first_unmatched b hb'

end Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin
open Formalization3KonradEsa26Matchin.Analysis

/-- Proof-side owner for `Formalization3KonradEsa26Matchin.opt_card_le_card_add_starts_card`; its statement is fixed by the proof charter. -/
-- PAPER: main.tex:238
theorem Formalization3KonradEsa26Matchin.Analysis.optCardLeCardAddStartsCard {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B)) (hOPT : IsMatching E OPT) (M : Finset (A × B)) (hM : IsMatching E M) : OPT.card ≤ M.card + (Starts OPT M).card := by
  classical
  rcases isEmpty_or_nonempty A with hAempty | hAne
  · have hOPT0 : OPT = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun e he => hAempty.false e.1)
    have hM0 : M = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun e he => hAempty.false e.1)
    have hS0 : Starts OPT M = ∅ := by
      rw [hOPT0, hM0]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      rw [mem_starts] at ha
      exact absurd ha.1 (by simp [Averts])
    rw [hS0, hOPT0, hM0]
    simp
  rcases isEmpty_or_nonempty B with hBempty | hBne
  · have hOPT0 : OPT = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun e he => hBempty.false e.2)
    have hM0 : M = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun e he => hBempty.false e.2)
    have hS0 : Starts OPT M = ∅ := by
      rw [hOPT0, hM0]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      rw [mem_starts] at ha
      exact absurd ha.1 (by simp [Averts])
    rw [hS0, hOPT0, hM0]
    simp
  haveI : Nonempty A := hAne
  haveI : Nonempty B := hBne
  have hOPTcard : (Averts OPT).card = OPT.card := Averts_card hOPT.2.1
  have hMcard : (Averts M).card = M.card := Averts_card hM.2.1
  have hSsub : Starts OPT M ⊆ Averts OPT \ Averts M := starts_subset_Averts_sdiff
  -- The terminal injection of `TerminalWalk`: `U ⊆ A(OPT) \ A(M)` into `A(M) \ A(OPT)`.
  have hUcard :
      ((Averts OPT \ Averts M) \ Starts OPT M).card ≤ (Averts M \ Averts OPT).card := by
    obtain ⟨g, hg⟩ := exists_injective_terminal_of_not_starts hOPT hM
    have hcard := Fintype.card_le_of_injective g hg
    have hdom :
        Fintype.card {a : A // a ∈ Averts OPT ∧ a ∉ Averts M ∧ a ∉ Starts OPT M} =
          ((Averts OPT \ Averts M) \ Starts OPT M).card :=
      Fintype.card_of_subtype ((Averts OPT \ Averts M) \ Starts OPT M)
        (fun x => by simp [Finset.mem_sdiff, and_assoc])
    have hcod :
        Fintype.card {a : A // a ∈ Averts M ∧ a ∉ Averts OPT} =
          (Averts M \ Averts OPT).card :=
      Fintype.card_of_subtype (Averts M \ Averts OPT)
        (fun x => by simp [Finset.mem_sdiff])
    rwa [hdom, hcod] at hcard
  -- Cardinal splits of `A(OPT)` and `A(M)`.
  have hE3 : (Averts OPT \ Averts M).card =
      ((Averts OPT \ Averts M) \ Starts OPT M).card + (Starts OPT M).card := by
    rw [← Finset.card_sdiff_add_card_inter (Averts OPT \ Averts M) (Starts OPT M),
      Finset.inter_eq_right.mpr hSsub]
  have hE4 : (Averts OPT).card =
      (Averts OPT ∩ Averts M).card + (Averts OPT \ Averts M).card :=
    (Finset.card_inter_add_card_sdiff (Averts OPT) (Averts M)).symm
  have hE5 : (Averts OPT ∩ Averts M).card = (Averts M ∩ Averts OPT).card := by
    rw [Finset.inter_comm]
  have hE6 : (Averts M).card =
      (Averts M ∩ Averts OPT).card + (Averts M \ Averts OPT).card :=
    (Finset.card_inter_add_card_sdiff (Averts M) (Averts OPT)).symm
  calc
    OPT.card = (Averts OPT).card := hOPTcard.symm
    _ = (Averts OPT ∩ Averts M).card + (Averts OPT \ Averts M).card := hE4
    _ = (Averts OPT ∩ Averts M).card +
          (((Averts OPT \ Averts M) \ Starts OPT M).card + (Starts OPT M).card) := by
        rw [hE3]
    _ = (Averts M ∩ Averts OPT).card +
          (((Averts OPT \ Averts M) \ Starts OPT M).card + (Starts OPT M).card) := by
        rw [hE5]
    _ ≤ (Averts M ∩ Averts OPT).card +
          ((Averts M \ Averts OPT).card + (Starts OPT M).card) := by
        omega
    _ = ((Averts M ∩ Averts OPT).card + (Averts M \ Averts OPT).card) +
          (Starts OPT M).card := by omega
    _ = (Averts M).card + (Starts OPT M).card := by rw [← hE6]
    _ = M.card + (Starts OPT M).card := by rw [hMcard]
