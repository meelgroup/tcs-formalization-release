import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Meta.ModelClosure
import Formalization4CariEsa26Nfa.Analysis.FrameworkAccepts
import Formalization4CariEsa26Nfa.Analysis.RestrictReachable
import Formalization4CariEsa26Nfa.Model.Program
import Formalization4CariEsa26Nfa.Interface.Encoding
import Formalization4CariEsa26Nfa.Interface.Pseudocode
import Formalization4CariEsa26Nfa.Interface.ProgramModel

/-!
# The common-future framework leaves an unambiguous automaton unchanged

For an unambiguous NFA `M` all of whose states are reachable, the trimmed common-future
framework automaton `restrictReachable (framework M (cfOracle M))` is isomorphic to `M`
via `q ↦ {q}`.

Argument: two distinct states reached by one word cannot share a common future in a UFA
(gluing gives two accepting runs that differ at that position), so on every set of states
reached by one word `cfOracle M` returns the singletons. Hence the reachable framework
states are exactly the singletons `{q}`, and their start, final and transition sets match
those of `M`. No `Prior` field is used.
-/

namespace Formalization4CariEsa26Nfa.Analysis
open Formalization4CariEsa26Nfa

/-- INTERNAL: a state in `M.evalFrom S w` is the end of an explicit state sequence over `w`
starting in `S` (the run reading of `Δ(S, w)`).
TEXLINE: sections/preliminaries-new.tex:3-12 -/
theorem cfIso_exists_states_of_mem_evalFrom {α σ : Type*} (M : NFA α σ) :
    ∀ (w : List α) (S : Set σ) (t : σ), t ∈ M.evalFrom S w →
      ∃ f : Fin (w.length + 1) → σ, f 0 ∈ S ∧ f (Fin.last _) = t ∧
        ∀ i : Fin w.length, f i.succ ∈ M.step (f i.castSucc) (w.get i) := by
  intro w
  induction w with
  | nil =>
    intro S t ht
    exact ⟨fun _ => t, by simpa using ht, rfl, fun i => i.elim0⟩
  | cons a w ih =>
    intro S t ht
    rw [NFA.evalFrom_cons] at ht
    obtain ⟨f, hf0, hfl, hfs⟩ := ih _ _ ht
    obtain ⟨s, hs, hsf⟩ := NFA.mem_stepSet.1 hf0
    refine ⟨Fin.cons s f, hs, ?_, ?_⟩
    · exact (Fin.cons_succ (α := fun _ => σ) s f (Fin.last _)).trans hfl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hsf
      · simpa using hfs j

/-- INTERNAL: gluing — if `p ∈ Δ(S, u)` and `p` has a continuation over `v` into `T`, there is
a state sequence over `u ++ v` from `S` into `T` passing through `p` at position `|u|`.
TEXLINE: sections/preliminaries-new.tex:3-12 -/
theorem cfIso_exists_run_through {α σ : Type*} (M : NFA α σ) (v : List α) (T : Set σ) :
    ∀ (u : List α) (S : Set σ) (p : σ), p ∈ M.evalFrom S u → (M.evalFrom {p} v ∩ T).Nonempty →
      ∃ h : Fin ((u ++ v).length + 1) → σ, h 0 ∈ S ∧
        h ⟨u.length, by simp; omega⟩ = p ∧ h (Fin.last _) ∈ T ∧
        ∀ i : Fin (u ++ v).length, h i.succ ∈ M.step (h i.castSucc) ((u ++ v).get i) := by
  intro u
  induction u with
  | nil =>
    intro S p hp hv
    obtain ⟨x, hx, hxT⟩ := hv
    obtain ⟨g, hg0, hgl, hgs⟩ := cfIso_exists_states_of_mem_evalFrom M v {p} x hx
    rw [Set.mem_singleton_iff] at hg0
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · simpa [hg0] using hp
    · simpa using hg0
    · simpa [hgl] using hxT
    · simpa using hgs
  | cons a u ih =>
    intro S p hp hv
    rw [NFA.evalFrom_cons] at hp
    obtain ⟨h, h0, hu, hl, hs⟩ := ih _ _ hp hv
    obtain ⟨s, hsS, hss⟩ := NFA.mem_stepSet.1 h0
    refine ⟨Fin.cons s h, hsS, ?_, ?_, ?_⟩
    · exact (Fin.cons_succ (α := fun _ => σ) s h ⟨u.length, by simp; omega⟩).trans hu
    · exact (Fin.cons_succ (α := fun _ => σ) s h (Fin.last _)).symm ▸ hl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hss
      · simpa using hs j

/-- INTERNAL: in a UFA, two states reached by the same word that share a common future are
equal (otherwise gluing yields two accepting runs over `w ++ v` differing at position `|w|`).
This is the only use of unambiguity.
TEXLINE: sections/disambiguationConditions-new.tex:30-47 -/
theorem ufa_not_commonFuture_of_mem_eval {α σ : Type*} (M : NFA α σ) (hU : IsUnambiguous M)
    {w : List α} {p q : σ} (hp : p ∈ M.eval w) (hq : q ∈ M.eval w)
    (hpq : commonFuture M p q) : p = q := by
  obtain ⟨v, hpv, hqv⟩ := hpq
  obtain ⟨f, f0, fp, fl, fs⟩ := cfIso_exists_run_through M v M.accept w M.start p hp hpv
  obtain ⟨g, g0, gq, gl, gs⟩ := cfIso_exists_run_through M v M.accept w M.start q hq hqv
  have := hU (w ++ v) ⟨f, f0, fl, fs⟩ ⟨g, g0, gl, gs⟩
  rw [← fp, ← gq]
  exact congrFun this _

/-- INTERNAL: for a UFA, the common-future oracle splits any set of states reached by one
word into singletons.
TEXLINE: sections/disambiguationConditions-new.tex:9-17, 30-35 -/
theorem cfOracle_eq_singletons_of_subset_eval {α σ : Type*} (M : NFA α σ) (hU : IsUnambiguous M)
    {w : List α} {T : Set σ} (hT : T ⊆ M.eval w) :
    cfOracle M T = (fun q => ({q} : Set σ)) '' T := by
  have hcls : ∀ q, {p | Relation.ReflTransGen
      (fun x y => x ∈ T ∧ y ∈ T ∧ commonFuture M x y) q p} = {q} := by
    intro q
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ hbc ih =>
        rw [← ih]
        exact (ufa_not_commonFuture_of_mem_eval M hU (hT hbc.1) (hT hbc.2.1) hbc.2.2).symm
    · rintro rfl
      exact Relation.ReflTransGen.refl
  ext B
  simp only [cfOracle, relOracle, Set.mem_setOf_eq, Set.mem_image, hcls]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

/-- INTERNAL: for a UFA, the states of `framework M (cfOracle M)` reached by `w` are exactly
the singletons of the states of `M` reached by `w`.
TEXLINE: sections/framework.tex:29-39 -/
theorem cfFramework_eval_eq_singletons {α σ : Type*} (M : NFA α σ) (hU : IsUnambiguous M)
    (w : List α) :
    (framework M (cfOracle M)).eval w = (fun q => ({q} : Set σ)) '' M.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [NFA.eval_nil, NFA.eval_nil]
    exact cfOracle_eq_singletons_of_subset_eval M hU (w := []) (by rw [NFA.eval_nil])
  | append_singleton w a ih =>
    rw [NFA.eval_append_singleton, NFA.eval_append_singleton, ih]
    have hsub : ∀ q ∈ M.eval w, M.stepSet {q} a ⊆ M.eval (w ++ [a]) := by
      intro q hq r hr
      rw [NFA.eval_append_singleton, NFA.mem_stepSet]
      rw [NFA.stepSet_singleton] at hr
      exact ⟨q, hq, hr⟩
    ext B
    simp only [NFA.mem_stepSet, Set.mem_image]
    constructor
    · rintro ⟨S, ⟨q, hq, rfl⟩, hB⟩
      change B ∈ cfOracle M (M.stepSet {q} a) at hB
      rw [cfOracle_eq_singletons_of_subset_eval M hU (hsub q hq)] at hB
      obtain ⟨r, hr, rfl⟩ := hB
      rw [NFA.stepSet_singleton] at hr
      exact ⟨r, ⟨q, hq, hr⟩, rfl⟩
    · rintro ⟨r, ⟨q, hq, hr⟩, rfl⟩
      refine ⟨{q}, ⟨q, hq, rfl⟩, ?_⟩
      change {r} ∈ cfOracle M (M.stepSet {q} a)
      rw [cfOracle_eq_singletons_of_subset_eval M hU (hsub q hq), NFA.stepSet_singleton]
      exact ⟨r, hr, rfl⟩

end Formalization4CariEsa26Nfa.Analysis

open Formalization4CariEsa26Nfa Formalization4CariEsa26Nfa.Analysis in
/-- Proof-side owner for `Formalization4CariEsa26Nfa.cfFramework_iso_of_isUnambiguous`; its statement is fixed by the proof charter. -/
theorem Formalization4CariEsa26Nfa.Analysis.cfFramework_iso_of_isUnambiguous_proof (hprior : Formalization4CariEsa26Nfa.Prior) {α σ : Type*} (M : NFA α σ) (hU : Formalization4CariEsa26Nfa.IsUnambiguous M) (hreach : ∀ q, q ∈ Formalization4CariEsa26Nfa.reachableStates M) : Nonempty (Formalization4CariEsa26Nfa.NFAIso M (Formalization4CariEsa26Nfa.restrictReachable (Formalization4CariEsa26Nfa.framework M (Formalization4CariEsa26Nfa.cfOracle M)))) := by
  have hmem : ∀ q : σ, ({q} : Set σ) ∈ reachableStates (framework M (cfOracle M)) := by
    intro q
    obtain ⟨w, hw⟩ := hreach q
    exact ⟨w, by rw [cfFramework_eval_eq_singletons M hU]; exact ⟨q, hw, rfl⟩⟩
  let f : σ → reachableStates (framework M (cfOracle M)) := fun q => ⟨{q}, hmem q⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact Set.singleton_injective (congrArg Subtype.val h)
    · rintro ⟨B, w, hB⟩
      rw [cfFramework_eval_eq_singletons M hU] at hB
      obtain ⟨q, -, rfl⟩ := hB
      exact ⟨q, rfl⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_, ?_, ?_⟩⟩
  · intro p
    change p ∈ M.start ↔ ({p} : Set σ) ∈ cfOracle M M.start
    rw [cfOracle_eq_singletons_of_subset_eval M hU (w := []) (by rw [NFA.eval_nil])]
    simp
  · intro p
    change p ∈ M.accept ↔ (({p} : Set σ) ∩ M.accept).Nonempty
    exact Set.singleton_inter_nonempty.symm
  · intro p a q
    change q ∈ M.step p a ↔ ({q} : Set σ) ∈ cfOracle M (M.stepSet {p} a)
    obtain ⟨w, hw⟩ := hreach p
    have hsub : M.stepSet {p} a ⊆ M.eval (w ++ [a]) := by
      intro r hr
      rw [NFA.eval_append_singleton, NFA.mem_stepSet]
      rw [NFA.stepSet_singleton] at hr
      exact ⟨p, hw, hr⟩
    rw [cfOracle_eq_singletons_of_subset_eval M hU hsub, NFA.stepSet_singleton]
    simp

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `cfFramework_iso_of_isUnambiguous_proof` via run gluing (`ufa_not_commonFuture_of_mem_eval`), singleton oracle on reached sets, and `q ↦ {q}`; no `Prior` field used
-/
