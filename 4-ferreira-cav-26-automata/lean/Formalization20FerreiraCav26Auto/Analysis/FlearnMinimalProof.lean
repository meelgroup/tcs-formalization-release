import Formalization20FerreiraCav26Auto.Model.Prelude
import Formalization20FerreiraCav26Auto.Model.Program
import Formalization20FerreiraCav26Auto.Model.Prior
import Formalization20FerreiraCav26Auto.Meta.ModelClosure
import Formalization20FerreiraCav26Auto.Analysis.FlearnProgramProof

/-!
# Minimality half of `thm:flearn_correct`

This file proves `Formalization20FerreiraCav26Auto.Analysis.thm_flearn_correct_minimal_proof`:
if a terminating run of `alg:learn` returns a hypothesis `H`, then `H` is a minimal WFA.

The argument follows `main.tex:351-363`.  The terminating run yields `T.eq H = none`,
hence `H.sem = L` by the teacher contract (`def:teacher2`).  Writing `d = |L|` for the
language dimension, the paper then argues by contradiction that the loop cannot pass
state budget `d`: a sound `getaut` at `n = d` cannot return `false`, because the minimal
`d`-state WFA is `O`-correct for every observation set `O`.  We encode this as an
induction over the terminating run (`learns_nStates_le_langDim`) carrying the suffix
invariants `O` finite/nonempty, `1 ≤ n`, and `n ≤ d`; the `falseStep` case is where the
`getaut`-at-`langDim` contradiction fires.  Instantiated at the initial state
`({[]}, 1)`, the bound gives `H.nStates ≤ d`, while minimality of `langDim` gives
`d ≤ H.nStates`; hence `H.nStates = d`, which is exactly `Minimal H`.

The paper's termination theorem and its finite-semiring corollary are outside this
target (`main.tex:365-396`) and are not used here.
-/

set_option autoImplicit false

namespace Formalization20FerreiraCav26Auto.Analysis

/-- INTERNAL: the witness half of the `Nat.find` definition of `langDim`: there is a WFA
with exactly `langDim hL` states recognizing `L`.  TEXLINE: main.tex:164 -/
lemma langDim_spec {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (hL : Recognizable L) :
    ∃ A : WFA S Sigma, A.nStates = langDim hL ∧ A.sem = L := by
  classical
  have hEx : ∃ n, ∃ A : WFA S Sigma, A.nStates = n ∧ A.sem = L := by
    rcases hL with ⟨A, hA⟩
    exact ⟨A.nStates, A, rfl, hA⟩
  exact Nat.find_spec (p := fun n => ∃ A : WFA S Sigma, A.nStates = n ∧ A.sem = L) hEx

/-- INTERNAL: the minimality half of the `Nat.find` definition of `langDim`: every WFA
recognizing `L` has at least `langDim hL` states.  TEXLINE: main.tex:164 -/
lemma langDim_min {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (hL : Recognizable L) (A : WFA S Sigma) (hA : A.sem = L) :
    langDim hL ≤ A.nStates := by
  classical
  have hEx : ∃ n, ∃ A : WFA S Sigma, A.nStates = n ∧ A.sem = L := by
    rcases hL with ⟨A, hA⟩
    exact ⟨A.nStates, A, rfl, hA⟩
  exact Nat.find_min' (p := fun n => ∃ A : WFA S Sigma, A.nStates = n ∧ A.sem = L)
    hEx ⟨A, rfl, hA⟩

/-- INTERNAL: the language dimension of a recognizable language is positive, because
WFAs have a nonempty state set.  TEXLINE: main.tex:99-164 -/
lemma langDim_pos {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (hL : Recognizable L) : 1 ≤ langDim hL := by
  obtain ⟨A, hAn, hAsem⟩ := langDim_spec hL
  rw [← hAn]
  exact A.hn

/-- INTERNAL: for every observation set `O`, a `langDim hL`-state `O`-correct WFA for `L`
exists (take the minimal WFA, which agrees with `L` everywhere).  This is the "such a WFA
exists for all `O`" step of `main.tex:362`.  TEXLINE: main.tex:362 -/
lemma langDim_exists_OCorrect {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    (hL : Recognizable L) (O : Set (List Sigma)) :
    ∃ A : WFA S Sigma, A.nStates = langDim hL ∧ OCorrect L O A := by
  obtain ⟨A, hAn, hAsem⟩ := langDim_spec hL
  exact ⟨A, hAn, fun w _ => by rw [hAsem]⟩

/-- INTERNAL: a terminating run returns a hypothesis on which the teacher's equivalence
query answered `true` (`none`).  TEXLINE: main.tex:362 (using def:teacher2) -/
lemma learns_eq_none {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop}
    {O : Set (List Sigma)} {n : Nat} {H : WFA S Sigma}
    (hrun : Learns T Getaut T.mem O n H) : T.eq H = none := by
  induction hrun with
  | halt _ heq => exact heq
  | falseStep _ _ ih => exact ih
  | cexStep _ _ _ ih => exact ih

/-- INTERNAL: a sound `getaut` cannot answer `false` at budget equal to the language
dimension, because the minimal WFA is a `langDim`-state `O`-correct WFA.  This is the
contradiction used in the `falseStep` branch.  TEXLINE: main.tex:362 -/
lemma getaut_none_impossible_at_langDim
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop}
    (hGetaut : GetautSound (L := L) Getaut T.mem)
    (hL : Recognizable L) {O : Set (List Sigma)} (hO : O.Finite) (hOn : O.Nonempty) :
    ¬ Getaut T.mem O (langDim hL) none := by
  intro hG
  have hpos : 1 ≤ langDim hL := langDim_pos hL
  have h := (hGetaut O hO hOn (langDim hL) hpos none hG).1
  exact h.mp rfl (langDim_exists_OCorrect hL O)

/-- INTERNAL: pass-through invariant for `alg:learn`.  Any terminating suffix run that
starts at budget `n ≤ langDim hL` (with a finite nonempty observation set and `1 ≤ n`)
returns a hypothesis with at most `langDim hL` states.  The `falseStep` case uses
`getaut_none_impossible_at_langDim` to rule out the increment at `n = langDim hL`.
TEXLINE: main.tex:362 -/
lemma learns_nStates_le_langDim
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop}
    (hGetaut : GetautSound (L := L) Getaut T.mem)
    (hL : Recognizable L)
    {O : Set (List Sigma)} {n : Nat} {H : WFA S Sigma}
    (hrun : Learns T Getaut T.mem O n H)
    (hO : O.Finite) (hOn : O.Nonempty) (h1 : 1 ≤ n) (hnd : n ≤ langDim hL) :
    H.nStates ≤ langDim hL := by
  revert hO hOn h1 hnd
  refine Learns.rec
    (motive := fun (O : Set (List Sigma)) (n : Nat) (H : WFA S Sigma)
        (_ : Learns T Getaut T.mem O n H) =>
      O.Finite → O.Nonempty → 1 ≤ n → n ≤ langDim hL → H.nStates ≤ langDim hL)
    ?_ ?_ ?_ hrun
  · intro O n H hG _ hO hOn h1 hnd
    have hsome := (hGetaut O hO hOn n h1 (some H) hG).2 H rfl
    rw [hsome.1]
    exact hnd
  · intro O n H hG _ ih hO hOn h1 hnd
    by_cases hnext : n + 1 ≤ langDim hL
    · exact ih hO hOn (by omega) hnext
    · push Not at hnext
      have hnd' : n = langDim hL := by omega
      have hGd : Getaut T.mem O (langDim hL) none := by rwa [hnd'] at hG
      exact absurd hGd (getaut_none_impossible_at_langDim hGetaut hL hO hOn)
  · intro O n H w H' hG _ _ ih hO hOn h1 hnd
    exact ih (hO.union (Set.finite_singleton w))
      (Set.Nonempty.mono Set.subset_union_left hOn) h1 hnd

end Formalization20FerreiraCav26Auto.Analysis

open Formalization20FerreiraCav26Auto

/-- PAPER: `thm:flearn_correct` (`main.tex:351-363`), minimality half: a terminating run
of `alg:learn` returning `H` yields that `H` is a minimal WFA. -/
theorem Formalization20FerreiraCav26Auto.Analysis.thm_flearn_correct_minimal_proof {S : Type} [Semiring S] {Sigma : Type} [Fintype Sigma] (hprior : Prior) {L : List Sigma → S} (T : Teacher S Sigma L) (Getaut : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma) → Prop) (hGetaut : GetautSound (L := L) Getaut T.mem) {H : WFA S Sigma} (hrun : Learns T Getaut T.mem ({[]} : Set (List Sigma)) 1 H) : Minimal H := by
  have hHnone : T.eq H = none := Formalization20FerreiraCav26Auto.Analysis.learns_eq_none hrun
  have hHsem : H.sem = L := (T.eq_true_iff H).mp hHnone
  have hL : Recognizable L := ⟨H, hHsem⟩
  have hdpos : 1 ≤ langDim hL := Formalization20FerreiraCav26Auto.Analysis.langDim_pos hL
  have hle : H.nStates ≤ langDim hL :=
    Formalization20FerreiraCav26Auto.Analysis.learns_nStates_le_langDim hGetaut hL hrun
      (by simp) (by simp) (le_refl 1) hdpos
  have hge : langDim hL ≤ H.nStates :=
    Formalization20FerreiraCav26Auto.Analysis.langDim_min hL H hHsem
  have hHn : H.nStates = langDim hL := le_antisymm hle hge
  intro A' hA'
  have hA'L : A'.sem = L := hA'.trans hHsem
  have hmin : langDim hL ≤ A'.nStates :=
    Formalization20FerreiraCav26Auto.Analysis.langDim_min hL A' hA'L
  rw [hHn]
  exact hmin

namespace Formalization20FerreiraCav26Auto.Analysis

/-- Pass-through for actual reachable loop-top states: none of them can pass the
language dimension.  This is the executable counterpart of
`learns_nStates_le_langDim`, using `getaut_none_impossible_at_langDim` in the
`falseStep` case.  TEXLINE: main.tex:362-382 -/
lemma stepReachable_n_le_langDim
    {S : Type} [Semiring S] {Sigma : Type} {L : List Sigma → S}
    {T : Teacher S Sigma L}
    {g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma)}
    (hG : GetautSound (L := L) (fun mem O n r => g mem O n = r) T.mem)
    (hL : Recognizable L)
    {st : LearnState S Sigma}
    (h : StepReachable T.mem g T.eq st) :
    st.n ≤ langDim hL := by
  refine StepReachable.rec (motive := fun st _ => st.n ≤ langDim hL) ?_ ?_ h
  · change 1 ≤ langDim hL
    exact langDim_pos hL
  · intro st st' hst hstep ih
    have hinv := stepReachable_invariant hst
    simp only [Program.step] at hstep
    cases hget : g T.mem st.O st.n with
    | none =>
        simp only [hget, Sum.inr.injEq] at hstep
        have hst' : st' = { O := st.O, n := st.n + 1, H := none } := by
          simpa using hstep.symm
        subst st'
        by_cases hlt : st.n < langDim hL
        · show st.n + 1 ≤ langDim hL
          omega
        · have hne : st.n = langDim hL := by omega
          have hbad : (fun mem O n r => g mem O n = r) T.mem st.O (langDim hL) none := by
            rw [← hne]
            exact hget
          exact absurd hbad (getaut_none_impossible_at_langDim hG hL hinv.1 hinv.2.1)
    | some B =>
        cases heq : T.eq B with
        | none =>
            simp [hget, heq] at hstep
        | some w =>
            simp only [hget, heq, Sum.inr.injEq] at hstep
            have hst' : st' = { O := st.O ∪ {w}, n := st.n, H := none } := by
              simpa using hstep.symm
            subst st'
            show st.n ≤ langDim hL
            exact ih

/-- Executable form of the minimality half of `thm:flearn_correct`: if the
fuel-indexed `Program.learn` actually halts and returns `H`, then `H` is a minimal
WFA.  The proof instantiates the functional `getaut` as a result relation, uses the
teacher fields `T.mem` and `T.eq`, and applies
`thm_flearn_correct_minimal_proof`. -/
theorem thm_flearn_program_minimal
    {S : Type} [Semiring S] {Sigma : Type} [Fintype Sigma]
    (hprior : Prior) {L : List Sigma → S} (T : Teacher S Sigma L)
    (g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma))
    (hG : GetautSound (L := L) (fun mem O n r => g mem O n = r) T.mem)
    {fuel : Nat} {H : WFA S Sigma}
    (hlearn : Program.learn T.mem g T.eq fuel = some H) :
    Minimal H := by
  have hrun : Learns T (fun mem O n r => g mem O n = r) T.mem
      ({[]} : Set (List Sigma)) 1 H :=
    learn_refines_learns hlearn
  exact thm_flearn_correct_minimal_proof hprior T _ hG hrun

/-- Executable form of `thm:flearn_correct` (`main.tex:351-359`): a halted
`Program.learn` returns a minimal WFA recognizing `L`.  This combines the
`Learns` refinement with the teacher's equivalence-query contract. -/
theorem thm_flearn_program_correct
    {S : Type} [Semiring S] {Sigma : Type} [Fintype Sigma]
    (hprior : Prior) {L : List Sigma → S} (T : Teacher S Sigma L)
    (g : (List Sigma → S) → Set (List Sigma) → Nat → Option (WFA S Sigma))
    (hG : GetautSound (L := L) (fun mem O n r => g mem O n = r) T.mem)
    {fuel : Nat} {H : WFA S Sigma}
    (hlearn : Program.learn T.mem g T.eq fuel = some H) :
    H.sem = L ∧ Minimal H := by
  have hrun : Learns T (fun mem O n r => g mem O n = r) T.mem
      ({[]} : Set (List Sigma)) 1 H :=
    learn_refines_learns hlearn
  have hsem : H.sem = L := (T.eq_true_iff H).mp (learns_eq_none hrun)
  exact ⟨hsem, thm_flearn_correct_minimal_proof hprior T _ hG hrun⟩

end Formalization20FerreiraCav26Auto.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · added `stepReachable_n_le_langDim` for actual loop-top states, plus
  executable `thm_flearn_program_minimal` and `thm_flearn_program_correct` via
  `learn_refines_learns`.
* r1 · proved · closed `thm_flearn_correct_minimal_proof` via the `langDim` witness/minimality
  API and the suffix induction `learns_nStates_le_langDim`.
-/
