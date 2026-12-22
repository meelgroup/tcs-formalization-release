import Formalization10LaumenCav26Dfa.Model.Prior
import Formalization10LaumenCav26Dfa.Model.Program
import Formalization10LaumenCav26Dfa.Meta.ModelClosure

/-!
# `correctn`, minimality half

If the learner returns `H : DFA α (Fin s.n)`, then no complete DFA with fewer than `s.n`
states separates `L₁` and `L₂` (correctness.tex:43-49).

The paper says "whenever we increment `n`, there does not exist a valid hypothesis with
`n` or fewer states". Here that is the run invariant `MinInv`, proved by induction on the
fuel. `MinInv` says:
* the tree's outputs are consistent with the teacher (`minTreeConsistent`), and
* every separating DFA `B` has `n ≤ |B|` and `B.eval` is injective on the basis.

Steps:
* Init: `n = 1`.
* Queries and counterexample processing: `S` and `n` are unchanged, and consistency
  comes from `Teacher.Correct`.
* Promotion (`notsmallers`): the new basis word is apart from all old ones
  (`minimal_apartB_sound`). Apart words have distinct `B.eval` images
  (`minimal_apart_eval_ne`, which is `la: apartness refinement` with `extensionlemma`).
  So the basis embeds into `B`'s states.
* UNSAT (`notsmallersmt`): a separating `B` with exactly `n` states would give a
  satisfying assignment of constraints (1)-(4) (`minimal_smt_model`, the UNSAT half of
  `smtcorrect` with its invariant hypotheses explicit). That contradicts `SmtSolver.Correct`.
  Hence `n + 1 ≤ |B|`.

Departures from the paper:
* `notsmallersmt` is used in the "at most `n`" form. "Exactly `n`" suffices only together
  with the invariant `n ≤ |B|`.
* The morphism of `extensionlemma` is never built as an object. Its two uses (the output
  condition and apartness) are proved directly for `w ↦ B.eval w`.
* `Prior` is not used, and neither is `Disjoint L₁ L₂`.
-/

namespace Formalization10LaumenCav26Dfa.Analysis

open Formalization10LaumenCav26Dfa

universe u v

variable {α : Type u}

/-- The tree's defined outputs agree with the teacher: `+` only on words of `L₁`,
`-` only on words of `L₂`.
INTERNAL: the run invariant used silently by the proof of `extensionlemma`.
TEXLINE: sections/correctness.tex:12-24 -/
def minTreeConsistent (L₁ L₂ : Language α) (T : ObsTree α) : Prop :=
  ∀ w, (T.out w = some true → w ∈ L₁) ∧ (T.out w = some false → w ∈ L₂)

/-- On a consistent tree, a separating DFA accepts `w` exactly when `F_T(w) = +`.
This is the second morphism condition for `w ↦ B.eval w`.
PAPER: sections/correctness.tex:12-24 (`extensionlemma`, cases (1) and (2)). -/
theorem minimal_out_accepts {L₁ L₂ : Language α} {T : ObsTree α}
    (hc : minTreeConsistent L₁ L₂ T) {σ : Type*} {B : DFA α σ} (hB : Separates L₁ L₂ B)
    {w : List α} {b : Bool} (hw : T.out w = some b) : (w ∈ B.accepts ↔ b = true) := by
  cases b with
  | true => exact iff_of_true (hB.1 ((hc w).1 hw)) rfl
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro hacc
    exact Set.disjoint_left.mp hB.2 ((hc w).2 hw) hacc

/-- Apart tree states have distinct images under `B.eval` for any separating `B`. This is
`la: apartness refinement` specialised to complete DFAs and composed with
`extensionlemma`. The word representation means `B.eval (p ++ v) = B.evalFrom (B.eval p) v`.
PAPER: sections/preliminaries.tex:222-249 (specialised); sections/correctness.tex:38-41. -/
theorem minimal_apart_eval_ne {L₁ L₂ : Language α} {T : ObsTree α}
    (hc : minTreeConsistent L₁ L₂ T) {σ : Type*} {B : DFA α σ} (hB : Separates L₁ L₂ B)
    {p q : List α} (hpq : Apart T p q) : B.eval p ≠ B.eval q := by
  obtain ⟨v, b, c, hb, hc', hne⟩ := hpq
  intro heq
  have h1 := minimal_out_accepts hc hB hb
  have h2 := minimal_out_accepts hc hB hc'
  have : (p ++ v ∈ B.accepts ↔ q ++ v ∈ B.accepts) := by
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at *
    rw [heq]
  apply hne
  cases b <;> cases c <;> simp_all

variable [DecidableEq α]

/-- The executable apartness check is sound for `Apart`.
INTERNAL: links the program guard `apartB` to the Prelude's `Apart`.
TEXLINE: sections/preliminaries.tex:188-192 -/
theorem minimal_apartB_sound {T : ObsTree α} {p q : List α}
    (h : Program.apartB T p q = true) : Apart T p q := by
  simp only [Program.apartB, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨t, -, -, hw⟩ := h
  refine ⟨t.drop p.length, ?_⟩
  unfold Program.witnessB at hw
  cases hx : T.out (p ++ t.drop p.length) <;> cases hy : T.out (q ++ t.drop p.length) <;>
    simp only [hx, hy, Program.conflict] at hw <;> try exact absurd hw Bool.false_ne_true
  rename_i b c
  exact ⟨b, c, hx, hy, by simpa using hw⟩


omit [DecidableEq α] in
/-- The UNSAT half of `smtcorrect`, in the form the run needs. Assume a consistent tree, a
separating DFA `B` with exactly `n` states that is injective on the basis, and an
admissible basis numbering `e`. Then constraints (1)-(4) are satisfiable. The model
relabels `B`'s states as `Fin n` so that each basis word `p` lands on `e p`.
PAPER: sections/encoding.tex:32-35 (`smtcorrect`, second part), used as in
sections/correctness.tex:26-33 (`notsmallersmt`). The paper gives no proof. Its invariant
hypotheses (consistency, injectivity on `S`, the numbering) are explicit here. -/
theorem minimal_smt_model {L₁ L₂ : Language α} {T : ObsTree α}
    (hc : minTreeConsistent L₁ L₂ T) {σ : Type*} [Fintype σ] (B : DFA α σ)
    (hB : Separates L₁ L₂ B) (S : Finset (List α)) (hinj : Set.InjOn B.eval (S : Set (List α)))
    (e : List α → ℕ) (he1 : ∀ p ∈ S, e p < S.card) (he2 : ∀ p ∈ S, ∀ q ∈ S, e p = e q → p = q)
    (n : ℕ) (hn : Fintype.card σ = n) : ∃ M : SmtModel α n, SmtConstraints T S e n M := by
  classical
  have hSn : S.card ≤ n := by
    rw [← hn, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn B.eval (fun _ _ => Finset.mem_univ _) hinj
  let g : σ → ℕ := fun x => if h : ∃ p ∈ S, B.eval p = x then e h.choose else 0
  have hg : ∀ p ∈ S, g (B.eval p) = e p := by
    intro p hp
    have h : ∃ p' ∈ S, B.eval p' = B.eval p := ⟨p, hp, rfl⟩
    simp only [g, h, dite_true]
    rw [hinj h.choose_spec.1 hp h.choose_spec.2]
  obtain ⟨φ, hφ⟩ := Finset.exists_equiv_extend_of_card_eq (α := σ) (t := Finset.range n)
    (s := S.image B.eval) (f := g) (by simp [hn])
    (by
      intro y hy
      simp only [Finset.mem_image] at hy
      obtain ⟨x, ⟨p, hp, rfl⟩, rfl⟩ := hy
      rw [hg p hp, Finset.mem_range]
      exact lt_of_lt_of_le (he1 p hp) hSn)
    (by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hg p hp, hg q hq] at hxy
      rw [he2 p hp q hq hxy])
  let ι : σ → Fin n := fun x => ⟨φ x, Finset.mem_range.mp (φ x).2⟩
  have hι : Function.Injective ι := by
    intro x y hxy
    apply φ.injective
    apply Subtype.ext
    exact congrArg Fin.val hxy
  have hιp : ∀ p ∈ S, (ι (B.eval p)).val = e p := by
    intro p hp
    simp only [ι]
    rw [hφ _ (Finset.mem_image_of_mem _ hp), hg p hp]
  have : Nonempty σ := ⟨B.start⟩
  have hinv : ∀ x, Function.invFun ι (ι x) = x := Function.leftInverse_invFun hι
  refine ⟨⟨fun i a => ι (B.step (Function.invFun ι i) a),
    fun i => decide (Function.invFun ι i ∈ B.accept), fun w => ι (B.eval w)⟩, ?_, ?_, ?_, ?_⟩
  · intro w _ a _
    simp only [DFA.eval_append_singleton, hinv]
  · intro w _ b hw
    have := minimal_out_accepts hc hB hw
    rw [DFA.mem_accepts] at this
    simp only [hinv]
    cases b <;> simpa using this
  · exact hιp
  · intro q _ _
    by_cases h : S.card ≤ (ι (B.eval q)).val
    · exact Or.inl h
    · right
      have hsurj : S.image e = Finset.range S.card := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          simp only [Finset.mem_image] at hy
          obtain ⟨p, hp, rfl⟩ := hy
          exact Finset.mem_range.mpr (he1 p hp)
        · rw [Finset.card_range, Finset.card_image_of_injOn]
          intro p hp q hq hpq
          exact he2 p hp q hq hpq
      have hmem : (ι (B.eval q)).val ∈ S.image e := by
        rw [hsurj, Finset.mem_range]; omega
      simp only [Finset.mem_image] at hmem
      obtain ⟨p, hp, hpe⟩ := hmem
      refine ⟨p, hp, ?_, hpe.symm⟩
      intro hA
      apply minimal_apart_eval_ne hc hB hA
      apply hι
      apply Fin.ext
      rw [hιp p hp, hpe]

/-- The run invariant. The tree is consistent with the teacher, and every separating DFA
(states in universe `w`) has at least `n` states and is injective on the basis.
INTERNAL: the invariant behind "whenever we increment `n` there is no valid hypothesis
with `n` or fewer states".
TEXLINE: sections/correctness.tex:1-2,47-49 -/
def MinInv.{w} (L₁ L₂ : Language α) (s : Program.LState α) : Prop :=
  minTreeConsistent L₁ L₂ s.tree ∧
    ∀ (σ : Type w) [Fintype σ] (B : DFA α σ), Separates L₁ L₂ B →
      s.n ≤ Fintype.card σ ∧ Set.InjOn B.eval (s.basis : Set (List α))

/-- A membership query preserves `MinInv`: basis and `n` are unchanged, and the new
output comes from a correct teacher.
INTERNAL: query case of the run invariant.
TEXLINE: sections/lsharpbox.tex:18-32 -/
theorem minimal_inv_query.{w} {L₁ L₂ : Language α} {tch : Teacher α}
    (htch : tch.Correct L₁ L₂) {s : Program.LState α} (hs : MinInv.{u, w} L₁ L₂ s)
    (x : List α) : MinInv.{u, w} L₁ L₂ (Program.query tch s x).1 := by
  obtain ⟨hc, hB⟩ := hs
  rcases hm : tch.mem x with _ | _ | _ <;> simp only [Program.query, hm]
  · refine ⟨?_, hB⟩
    intro u
    simp only [Program.setOut]
    split_ifs with hu
    · subst hu; exact ⟨fun _ => (htch.1 u).1 hm, fun h => by simp at h⟩
    · exact hc u
  · refine ⟨?_, hB⟩
    intro u
    simp only [Program.setOut]
    split_ifs with hu
    · subst hu; exact ⟨fun h => by simp at h, fun _ => (htch.2.1 u).1 hm⟩
    · exact hc u
  · exact ⟨hc, hB⟩

/-- Counterexample processing (a fold of queries) preserves `MinInv`.
INTERNAL: counterexample case of the run invariant.
TEXLINE: sections/lsharpbox.tex:59-61 -/
theorem minimal_inv_processCex.{w} {L₁ L₂ : Language α} {tch : Teacher α}
    (htch : tch.Correct L₁ L₂) {s : Program.LState α} (hs : MinInv.{u, w} L₁ L₂ s)
    (x : List α) : MinInv.{u, w} L₁ L₂ (Program.processCex tch s x).1 := by
  unfold Program.processCex
  suffices h : ∀ (l : List (List α)) (acc : Program.LState α × List (Program.Event α)),
      MinInv.{u, w} L₁ L₂ acc.1 → MinInv.{u, w} L₁ L₂ (l.foldl (fun (acc : Program.LState α × List (Program.Event α)) u =>
      if Program.queried acc.1 u = true then acc
      else
        let r := Program.query tch acc.1 u
        (r.1, acc.2 ++ [r.2])) acc).1 from h _ _ hs
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons u l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact h
    · exact minimal_inv_query htch h u

/-- The initial state satisfies `MinInv`: `n = 1` and every DFA has a start state.
INTERNAL: base case of the run invariant.
TEXLINE: sections/lsharpbox.tex:40 -/
theorem minimal_inv_init.{w} {L₁ L₂ : Language α} {tch : Teacher α}
    (htch : tch.Correct L₁ L₂) : MinInv.{u, w} L₁ L₂ (Program.init tch).1 := by
  unfold Program.init
  apply minimal_inv_query htch
  refine ⟨fun _ => ⟨fun h => by simp at h, fun h => by simp at h⟩, ?_⟩
  intro σ _ B _
  refine ⟨?_, ?_⟩
  · have : Nonempty σ := ⟨B.start⟩
    exact Fintype.card_pos
  · simp


/-- `MinInv` lifted to outcomes, read off the outcome's learner state.
INTERNAL: induction predicate for `minimal_inv_run`. -/
def MinOutInv.{w} (L₁ L₂ : Language α) : Program.Outcome α → Prop
  | .running s => MinInv.{u, w} L₁ L₂ s
  | .returned s _ => MinInv.{u, w} L₁ L₂ s

/-- One round preserves the invariant. Promotion uses `notsmallers` (the basis embeds into
any separating DFA), UNSAT uses `notsmallersmt` (no separating DFA with exactly `n`
states), and queries leave `S` and `n` unchanged.
PAPER: sections/correctness.tex:47-49 (the inductive step of `correctn`'s proof, via
`notsmallersmt` at correctness.tex:26-33 and `notsmallers` at correctness.tex:35-41). -/
theorem minimal_inv_step.{w} {L₁ L₂ : Language α} {tch : Teacher α}
    (htch : tch.Correct L₁ L₂) {smt : SmtSolver α} (hsmt : smt.Correct) (i : ℕ)
    (s : Program.LState α) (r : Program.Rule α) (hs : MinInv.{u, w} L₁ L₂ s) :
    MinOutInv.{u, w} L₁ L₂ (Program.step tch smt i s r).1 := by
  cases r with
  | promote q =>
    simp only [Program.step]
    split
    · rename_i hok
      simp only [Program.promoteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hqS⟩, hap⟩ := hok
      refine ⟨hs.1, fun σ _ B hB => ?_⟩
      obtain ⟨h1, h2⟩ := hs.2 σ B hB
      have hinj : Set.InjOn B.eval ((insert q s.basis : Finset (List α)) : Set (List α)) := by
        rw [Finset.coe_insert, Set.injOn_insert (by simpa using hqS)]
        refine ⟨h2, ?_⟩
        rintro ⟨p, hp, hpq⟩
        exact minimal_apart_eval_ne hs.1 hB (minimal_apartB_sound (hap p hp)) hpq.symm
      refine ⟨max_le h1 ?_, hinj⟩
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn B.eval (fun _ _ => Finset.mem_univ _) hinj
    · exact hs
  | extend q v =>
    simp only [Program.step]
    split
    · exact minimal_inv_query htch hs _
    · exact hs
  | identify q p r v =>
    simp only [Program.step]
    split
    · exact minimal_inv_query htch hs _
    · exact hs
  | validity e =>
    simp only [Program.step]
    split
    · rename_i hok
      simp only [Program.numberingOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨he1, he2⟩ := hok
      split
      · rename_i hnone
        refine ⟨hs.1, fun σ _ B hB => ?_⟩
        obtain ⟨h1, h2⟩ := hs.2 σ B hB
        refine ⟨?_, h2⟩
        by_contra hlt
        obtain ⟨M, hM⟩ := minimal_smt_model hs.1 B hB s.basis h2 e he1 he2 s.n (by
          simp only at hlt ⊢; omega)
        exact hsmt.2 _ _ _ _ _ hnone M hM
      · split
        · exact hs
        · exact minimal_inv_processCex htch hs _
    · exact hs

/-- The invariant holds after any number of rounds.
INTERNAL: fuel induction over `Program.run`.
TEXLINE: sections/correctness.tex:47-49 -/
theorem minimal_inv_run.{w} {L₁ L₂ : Language α} {tch : Teacher α}
    (htch : tch.Correct L₁ L₂) {smt : SmtSolver α} (hsmt : smt.Correct)
    (sched : ℕ → Program.LState α → Program.Rule α) (k : ℕ) :
    MinOutInv.{u, w} L₁ L₂ (Program.run tch smt sched k).outcome := by
  induction k with
  | zero => exact minimal_inv_init htch
  | succ k ih =>
    simp only [Program.run]
    split
    · rename_i s heq
      rw [heq] at ih
      exact minimal_inv_step htch hsmt _ _ _ ih
    · rename_i s H heq
      rw [heq] at ih
      exact ih

end Formalization10LaumenCav26Dfa.Analysis

/-- Proof-side owner for `Formalization10LaumenCav26Dfa.correctn_minimal`; its statement is fixed by the proof charter.
PAPER: sections/correctness.tex:43-49 (minimality half of `correctn`). -/
theorem Formalization10LaumenCav26Dfa.Analysis.correctn_minimal_proof.{u, v} (hprior : Prior) {α : Type u} [Fintype α] [DecidableEq α] (L₁ L₂ : Language α) (hdisj : Disjoint L₁ L₂) (tch : Formalization10LaumenCav26Dfa.Teacher α) (htch : tch.Correct L₁ L₂) (smt : Formalization10LaumenCav26Dfa.SmtSolver α) (hsmt : smt.Correct) (sched : ℕ → Formalization10LaumenCav26Dfa.Program.LState α → Formalization10LaumenCav26Dfa.Program.Rule α) (fuel : ℕ) (s : Formalization10LaumenCav26Dfa.Program.LState α) (H : DFA α (Fin s.n)) (hret : (Formalization10LaumenCav26Dfa.Program.run tch smt sched fuel).outcome = .returned s H) : ∀ (σ' : Type v) [Fintype σ'] (H' : DFA α σ'), Fintype.card σ' < Fintype.card (Fin s.n) → ¬ Formalization10LaumenCav26Dfa.Separates L₁ L₂ H' := by
  intro σ' _ H' hlt hsep
  have hinv := Formalization10LaumenCav26Dfa.Analysis.minimal_inv_run.{u, v} htch hsmt sched fuel
  rw [hret] at hinv
  have h := (hinv.2 σ' H' hsep).1
  rw [Fintype.card_fin] at hlt
  omega


/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `correctn_minimal_proof` via run invariant `MinInv`; probes `scratch/minimal_probe1-9.lean`
-/
