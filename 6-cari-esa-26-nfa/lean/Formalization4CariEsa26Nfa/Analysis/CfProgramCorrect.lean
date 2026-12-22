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
# Correctness of the common-future program

`cfProgram_correct_proof`: the pairs returned by `Program.cfProgram A L` are exactly the pairs
with a common accepting future. The proof rewrites the program's answer to the listing-free
pseudocode answer `Interface.cfPseudo A` (`cfProgram_val_toFinset_eq_cfPseudo`, owned by
`Interface/ProgramModel.lean`), then uses `mem_cfPseudo_iff_commonFuture`, proved here: a pair
is reachable from `F × F` along the reversed product edges iff it has a common accepting
future. Both soundness (the paper's direction) and completeness are proved. No `Prior` field is
used.
-/

namespace Formalization4CariEsa26Nfa.Analysis

open Formalization4CariEsa26Nfa.Interface

/-- `(p, q)` lies in the pseudocode answer `cfPseudo A` (pairs reachable from `F × F` in the
reversed product automaton) iff `p` and `q` have a common accepting future in `A`.
Soundness by induction along the reachability path, completeness by induction on the word.

INTERNAL: set-level correctness of transcript steps S1–S5, split off from the program bridge.
TEXLINE: sections/app-disambiguationConditions.tex:186-187 -/
theorem mem_cfPseudo_iff_commonFuture {α σ : Type} [DecidableEq α] [DecidableEq σ]
    (A : FinNFA α σ) (p q : σ) :
    (p, q) ∈ cfPseudo A ↔ commonFuture A.toNFA p q := by
  rw [cfPseudo, mem_reachFrom]
  constructor
  · rintro ⟨x, hx, hxy⟩
    suffices H : ∀ y, Relation.ReflTransGen (fun a b => (a, b) ∈ revProdEdges A) x y →
        commonFuture A.toNFA y.1 y.2 from H _ hxy
    intro y hxy
    induction hxy with
    | refl =>
      rw [mem_seedPairs] at hx
      exact ⟨[], ⟨x.1, by simpa using hx.1⟩, ⟨x.2, by simpa using hx.2⟩⟩
    | tail _ hbc ih =>
      rename_i b c _
      obtain ⟨v, ⟨t₁, ht₁, hf₁⟩, ⟨t₂, ht₂, hf₂⟩⟩ := ih
      obtain ⟨a, h₁, h₂⟩ := (mem_revProdEdges A _ _).1 hbc
      refine ⟨a :: v, ⟨t₁, ?_, hf₁⟩, ⟨t₂, ?_, hf₂⟩⟩
      · rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
        exact ⟨b.1, h₁, ht₁⟩
      · rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
        exact ⟨b.2, h₂, ht₂⟩
  · rintro ⟨v, h₁, h₂⟩
    induction v generalizing p q with
    | nil =>
      obtain ⟨t₁, ht₁, hf₁⟩ := h₁
      obtain ⟨t₂, ht₂, hf₂⟩ := h₂
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at ht₁ ht₂
      rw [ht₁] at hf₁
      rw [ht₂] at hf₂
      refine ⟨(p, q), (mem_seedPairs A _).2 ⟨?_, ?_⟩, Relation.ReflTransGen.refl⟩
      · simpa using hf₁
      · simpa using hf₂
    | cons a v ih =>
      obtain ⟨t₁, ht₁, hf₁⟩ := h₁
      obtain ⟨t₂, ht₂, hf₂⟩ := h₂
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at ht₁ ht₂
      obtain ⟨r₁, hr₁, ht₁⟩ := ht₁
      obtain ⟨r₂, hr₂, ht₂⟩ := ht₂
      obtain ⟨x, hx, hxr⟩ := ih r₁ r₂ ⟨t₁, ht₁, hf₁⟩ ⟨t₂, ht₂, hf₂⟩
      exact ⟨x, hx, hxr.tail ((mem_revProdEdges A _ _).2 ⟨a, hr₁, hr₂⟩)⟩

end Formalization4CariEsa26Nfa.Analysis

/-- Proof-side owner for `Formalization4CariEsa26Nfa.cfProgram_correct`; its statement is fixed by the proof charter. -/
theorem Formalization4CariEsa26Nfa.Analysis.cfProgram_correct_proof (hprior : Formalization4CariEsa26Nfa.Prior) {α σ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq α] (A : Formalization4CariEsa26Nfa.FinNFA α σ) (L : Formalization4CariEsa26Nfa.Program.Listing A) (p q : σ) : (p, q) ∈ (Formalization4CariEsa26Nfa.Program.cfProgram A L).val.toFinset ↔ Formalization4CariEsa26Nfa.commonFuture A.toNFA p q := by
  rw [Formalization4CariEsa26Nfa.cfProgram_val_toFinset_eq_cfPseudo A L]
  exact Formalization4CariEsa26Nfa.Analysis.mem_cfPseudo_iff_commonFuture A p q

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `cfProgram_correct_proof` via `cfProgram_val_toFinset_eq_cfPseudo` (still `sorry` in Interface/ProgramModel) and `mem_cfPseudo_iff_commonFuture`; no `Prior` field used
-/
