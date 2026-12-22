import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Meta.ModelClosure
import Formalization4CariEsa26Nfa.Analysis.FrameworkAccepts

/-!
# Restricting the framework automaton to reachable states preserves its language

`restrictReachable N` has the same language as `N` for every NFA `N`
(`restrictReachable_accepts_eq`), proved from the simulation invariant
`Subtype.val '' (restrictReachable N).eval w = N.eval w`. Composed with
`framework_accepts_eq_proof`, this gives the language equality for the reachable
restriction of the framework automaton.
-/

namespace Formalization4CariEsa26Nfa.Analysis

/-- INTERNAL: every state reached by some word is in `reachableStates`; immediate from
the definition. -/
theorem mem_reachableStates_of_mem_eval {α τ : Type*} (N : NFA α τ) {w : List α} {q : τ}
    (h : q ∈ N.eval w) : q ∈ reachableStates N :=
  ⟨w, h⟩

/-- INTERNAL: simulation invariant between `restrictReachable N` and `N`: the images of
the reached subtype states are exactly the states reached in `N`.
TEXLINE: framework.tex:39 -/
theorem image_val_restrictReachable_eval {α τ : Type*} (N : NFA α τ) (w : List α) :
    Subtype.val '' ((restrictReachable N).eval w) = N.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [NFA.eval_nil, NFA.eval_nil]
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hq
      refine ⟨⟨q, mem_reachableStates_of_mem_eval N (w := []) ?_⟩, hq, rfl⟩
      rw [NFA.eval_nil]; exact hq
  | append_singleton w a ih =>
    rw [NFA.eval_append_singleton, NFA.eval_append_singleton]
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [NFA.mem_stepSet] at ht ⊢
      obtain ⟨s, hs, hts⟩ := ht
      exact ⟨s.1, ih ▸ ⟨s, hs, rfl⟩, hts⟩
    · intro hq
      have hq' := hq
      rw [NFA.mem_stepSet] at hq
      obtain ⟨s, hs, hqs⟩ := hq
      rw [← ih] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      have hreach : q ∈ reachableStates N := by
        refine mem_reachableStates_of_mem_eval N (w := w ++ [a]) ?_
        rw [NFA.eval_append_singleton]; exact hq'
      refine ⟨⟨q, hreach⟩, ?_, rfl⟩
      rw [NFA.mem_stepSet]
      exact ⟨t, ht, hqs⟩

/-- INTERNAL: restricting any NFA to its reachable states preserves its language.
TEXLINE: framework.tex:39 -/
theorem restrictReachable_accepts_eq {α τ : Type*} (N : NFA α τ) :
    (restrictReachable N).accepts = N.accepts := by
  ext x
  change (∃ S ∈ (restrictReachable N).accept, S ∈ (restrictReachable N).eval x) ↔
    ∃ S ∈ N.accept, S ∈ N.eval x
  constructor
  · rintro ⟨t, ht, htx⟩
    exact ⟨t.1, ht, image_val_restrictReachable_eval N x ▸ ⟨t, htx, rfl⟩⟩
  · rintro ⟨q, hq, hqx⟩
    rw [← image_val_restrictReachable_eval N x] at hqx
    obtain ⟨t, ht, rfl⟩ := hqx
    exact ⟨t, hq, ht⟩

end Formalization4CariEsa26Nfa.Analysis

/-- Proof-side owner for `Formalization4CariEsa26Nfa.framework_restrictReachable_accepts_eq`; its statement is fixed by the proof charter. -/
theorem Formalization4CariEsa26Nfa.Analysis.framework_restrictReachable_accepts_eq_proof (hprior : Prior) {α σ : Type*} (M : NFA α σ) (O : Set σ → Set (Set σ)) (hO : ∀ S, IsPartitionOf S (O S)) : (restrictReachable (framework M O)).accepts = M.accepts := by
  rw [Formalization4CariEsa26Nfa.Analysis.restrictReachable_accepts_eq (framework M O)]
  exact Formalization4CariEsa26Nfa.Analysis.framework_accepts_eq_proof hprior M O hO

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · parent closed via `restrictReachable_accepts_eq` + `framework_accepts_eq_proof`
-/
