import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Meta.ModelClosure
import Formalization4CariEsa26Nfa.Analysis.FrameworkAccepts
import Formalization4CariEsa26Nfa.Analysis.RestrictReachable
import Formalization4CariEsa26Nfa.Model.Program
import Formalization4CariEsa26Nfa.Interface.Encoding
import Formalization4CariEsa26Nfa.Interface.Pseudocode
import Formalization4CariEsa26Nfa.Interface.ProgramModel

namespace Formalization4CariEsa26Nfa.Analysis
open Formalization4CariEsa26Nfa

/-- INTERNAL: blocks of the relational oracle are subsets of the partitioned set; the "blocks are subsets" clause used by the backward extraction.
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
theorem relOracle_subset {σ : Type*} (R : σ → σ → Prop) {S B : Set σ} (hB : B ∈ relOracle R S) :
    B ⊆ S := by
  obtain ⟨q, hq, rfl⟩ := hB
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  induction hp with
  | refl => exact hq
  | tail _ hbc _ => exact hbc.2.1

/-- INTERNAL: for symmetric `R`, two blocks of `relOracle R S` containing `R`-related points coincide (they are connected components).
TEXLINE: sections/disambiguationConditions-new.tex:9-17 -/
theorem relOracle_eq_of_rel {σ : Type*} (R : σ → σ → Prop) (hR : ∀ x y, R x y → R y x)
    {S B₁ B₂ : Set σ} {p q : σ} (h₁ : B₁ ∈ relOracle R S) (h₂ : B₂ ∈ relOracle R S)
    (hp : p ∈ B₁) (hq : q ∈ B₂) (hpq : R p q) : B₁ = B₂ := by
  have hpS := relOracle_subset R h₁ hp
  have hqS := relOracle_subset R h₂ hq
  obtain ⟨q₁, -, rfl⟩ := h₁
  obtain ⟨q₂, -, rfl⟩ := h₂
  simp only [Set.mem_setOf_eq] at hp hq
  set E : σ → σ → Prop := fun x y => x ∈ S ∧ y ∈ S ∧ R x y with hE
  have hsymm : ∀ {a b}, Relation.ReflTransGen E a b → Relation.ReflTransGen E b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hR _ _ hbc.2.2⟩ ih
  have h12 : Relation.ReflTransGen E q₁ q₂ :=
    (hp.tail ⟨hpS, hqS, hpq⟩).trans (hsymm hq)
  ext x
  simp only [Set.mem_setOf_eq]
  exact ⟨fun hx => (hsymm h12).trans hx, fun hx => h12.trans hx⟩

/-- INTERNAL: `CF_𝒜` is symmetric.
TEXLINE: sections/disambiguationConditions-new.tex:30-34 -/
theorem commonFuture_symm {α σ : Type*} (M : NFA α σ) (p q : σ) (h : commonFuture M p q) :
    commonFuture M q p := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h2, h1⟩

/-- INTERNAL: backward extraction along an accepting run of `framework M O` whose oracle blocks are subsets: every block `S_i` of the run contains a state with an accepting continuation on the remaining suffix `w.drop i`.
TEXLINE: sections/disambiguationConditions-new.tex:36-47 -/
theorem framework_run_exists_future {α σ : Type*} (M : NFA α σ) (O : Set σ → Set (Set σ))
    (hO : ∀ S B, B ∈ O S → B ⊆ S) {w : List α} (r : AcceptingRun (framework M O) w) :
    ∀ i : Fin (w.length + 1), ∃ p ∈ r.states i,
      (M.evalFrom {p} (w.drop i) ∩ M.accept).Nonempty := by
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    obtain ⟨p, hp, hpa⟩ := r.accept_mem
    refine ⟨p, hp, p, ?_, hpa⟩
    simp
  | cast i ih =>
    obtain ⟨p', hp', x, hx, hxa⟩ := ih
    have hsub := hO _ _ (r.step_mem i) hp'
    obtain ⟨p, hp, hpp'⟩ := (NFA.mem_stepSet).1 hsub
    refine ⟨p, hp, x, ?_, hxa⟩
    have hdrop : w.drop (i.castSucc : ℕ) = w.get i :: w.drop (i.succ : ℕ) := by
      simpa using List.drop_eq_getElem_cons (l := w) i.isLt
    rw [hdrop, NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    exact ⟨p', hpp', hx⟩

/-- INTERNAL: restricting an unambiguous NFA to its reachable states keeps it unambiguous (runs map injectively through `Subtype.val`).
TEXLINE: sections/framework.tex:39 -/
theorem isUnambiguous_restrictReachable {α τ : Type*} (N : NFA α τ) (h : IsUnambiguous N) :
    IsUnambiguous (restrictReachable N) := by
  intro w r₁ r₂
  let lift : AcceptingRun (restrictReachable N) w → AcceptingRun N w := fun r =>
    { states := fun i => (r.states i).1
      start_mem := r.start_mem
      accept_mem := r.accept_mem
      step_mem := r.step_mem }
  have := h w (lift r₁) (lift r₂)
  funext i
  exact Subtype.ext (congrFun this i)

/-- INTERNAL: first conjunct — `framework M (cfOracle M)` is unambiguous, by forward induction along two runs using the backward extraction to produce a common future at each position.
TEXLINE: sections/disambiguationConditions-new.tex:36-47 -/
theorem cfFramework_isUnambiguous_aux {α σ : Type*} (M : NFA α σ) :
    IsUnambiguous (framework M (cfOracle M)) := by
  intro w r₁ r₂
  have hO : ∀ S B, B ∈ cfOracle M S → B ⊆ S := fun S B hB => relOracle_subset _ hB
  have hA : ∀ {S B₁ B₂ : Set σ}, B₁ ∈ cfOracle M S → B₂ ∈ cfOracle M S →
      ∀ i : Fin (w.length + 1), B₁ = r₁.states i → B₂ = r₂.states i → B₁ = B₂ := by
    intro S B₁ B₂ h₁ h₂ i e₁ e₂
    obtain ⟨p, hp, hpf⟩ := framework_run_exists_future M _ hO r₁ i
    obtain ⟨q, hq, hqf⟩ := framework_run_exists_future M _ hO r₂ i
    subst e₁ e₂
    exact relOracle_eq_of_rel _ (commonFuture_symm M) h₁ h₂ hp hq ⟨_, hpf, hqf⟩
  funext i
  induction i using Fin.induction with
  | zero => exact hA r₁.start_mem r₂.start_mem 0 rfl rfl
  | succ i ih =>
    have h₂ := r₂.step_mem i
    rw [← ih] at h₂
    exact hA (r₁.step_mem i) h₂ i.succ rfl rfl

end Formalization4CariEsa26Nfa.Analysis

/-- Proof-side owner for `Formalization4CariEsa26Nfa.cfFramework_isUnambiguous`; its statement is fixed by the proof charter. -/
theorem Formalization4CariEsa26Nfa.Analysis.cfFramework_isUnambiguous_proof (hprior : Formalization4CariEsa26Nfa.Prior) {α σ : Type*} (M : NFA α σ) : Formalization4CariEsa26Nfa.IsUnambiguous (Formalization4CariEsa26Nfa.framework M (Formalization4CariEsa26Nfa.cfOracle M)) ∧ Formalization4CariEsa26Nfa.IsUnambiguous (Formalization4CariEsa26Nfa.restrictReachable (Formalization4CariEsa26Nfa.framework M (Formalization4CariEsa26Nfa.cfOracle M))) := by
  exact ⟨Formalization4CariEsa26Nfa.Analysis.cfFramework_isUnambiguous_aux M,
    Formalization4CariEsa26Nfa.Analysis.isUnambiguous_restrictReachable _
      (Formalization4CariEsa26Nfa.Analysis.cfFramework_isUnambiguous_aux M)⟩

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `cfFramework_isUnambiguous_proof` via backward extraction + forward induction; no `Prior` field used
-/
