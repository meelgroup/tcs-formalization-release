import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Formalization20KonradEsa26Matchi.Model.Prior
import Formalization20KonradEsa26Matchi.Model.Prelude
import Formalization20KonradEsa26Matchi.Model.Program
import Formalization20KonradEsa26Matchi.Meta.ModelClosure

/-!
# Run invariants of Algorithm 1

The current matching `M` of Algorithm 1 (target.tex:126–143) is a matching of `E`
after every number of completed rounds (`altState_isMatching`), hence so is the
returned edge set (`alt_output_isMatching_owner`). The paper takes this for granted;
here it is the invariant kept by one round (`altStep_isMatching`): the new matching is
the old edges whose `B`-end is untouched by `N_r`, together with `N_r`, and `N_r` only
uses `A`-vertices left uncovered by `M`.

Only the matching half of the selector contract is used; the round budget plays no
role, so the invariant holds for every number of rounds.
-/

set_option autoImplicit false

namespace Formalization20KonradEsa26Matchi.Analysis

/-- One round preserves the matching property: if `M` is a matching of `E` and `N` is
a matching of the demand graph `H_r`, then `{ab ∈ M : b ∉ B(N)} ∪ N` is a matching
of `E`.

INTERNAL: invariant implicit in Algorithm 1 returning a matching; the paper never
states it.
TEXLINE: target.tex:136-138 -/
theorem altStep_isMatching {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (s : ALTState A B) (N : Finset (A × B))
    (hM : IsMatching E s.M) (hN : IsMatching (Program.demandGraph E s) N) :
    IsMatching E (Program.altStep s N).M := by
  obtain ⟨hMsub, hMA, hMB⟩ := hM
  obtain ⟨hNsub, hNA, hNB⟩ := hN
  have hNE : N ⊆ E := hNsub.trans (Finset.filter_subset _ _)
  have hNfree : ∀ f ∈ N, f.1 ∉ coveredA s.M := fun f hf =>
    (Finset.mem_filter.1 (hNsub hf)).2.1
  have hcovA : ∀ e ∈ s.M, e.1 ∈ coveredA s.M := fun e he =>
    Finset.mem_image_of_mem _ he
  have hcovB : ∀ f ∈ N, f.2 ∈ coveredB N := fun f hf =>
    Finset.mem_image_of_mem _ hf
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [Program.altStep, Finset.mem_union, Finset.mem_filter] at he
    rcases he with ⟨he, _⟩ | he
    · exact hMsub he
    · exact hNE he
  · intro e he f hf h
    simp only [Program.altStep, Finset.mem_union, Finset.mem_filter] at he hf
    rcases he with ⟨he, _⟩ | he <;> rcases hf with ⟨hf, _⟩ | hf
    · exact hMA e he f hf h
    · exact absurd (h ▸ hcovA e he) (hNfree f hf)
    · exact absurd (h ▸ hcovA f hf) (hNfree e he)
    · exact hNA e he f hf h
  · intro e he f hf h
    simp only [Program.altStep, Finset.mem_union, Finset.mem_filter] at he hf
    rcases he with ⟨he, he'⟩ | he <;> rcases hf with ⟨hf, hf'⟩ | hf
    · exact hMB e he f hf h
    · exact absurd (h ▸ hcovB f hf) he'
    · exact absurd (h ▸ hcovB e he) hf'
    · exact hNB e he f hf h

/-- After every number `r` of completed rounds, the current matching is a matching of
`E`, provided the selector always returns a matching of its input graph.

INTERNAL: run invariant by induction on the number of rounds; reusable by the
approximation analysis.
TEXLINE: target.tex:126-143 -/
theorem altState_isMatching {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))
    (hsel : ∀ r s H, IsMatching H (sel r s H)) :
    ∀ r, IsMatching E (Program.altState E sel r).M := by
  intro r
  induction r with
  | zero =>
    refine ⟨Finset.empty_subset _, ?_, ?_⟩ <;>
      simp [Program.altState, Program.initState]
  | succ r ih =>
    exact altStep_isMatching E _ _ ih (hsel _ _ _)

end Formalization20KonradEsa26Matchi.Analysis

/-- Proof-side owner for `Formalization20KonradEsa26Matchi.alt_output_isMatching`; its statement is fixed by the proof charter. -/
theorem Formalization20KonradEsa26Matchi.Analysis.alt_output_isMatching_owner (hprior : Prior) {A B : Type*} [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) (ε : ℝ) (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B)) (hsel : ∀ r s H, IsMaximalMatching H (sel r s H)) : IsMatching E (Program.altRun E sel (roundBudget ε)) := by
  exact Formalization20KonradEsa26Matchi.Analysis.altState_isMatching E sel (fun r s H => (hsel r s H).1) (roundBudget ε)


/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `alt_output_isMatching_owner` via `altState_isMatching` / `altStep_isMatching`
-/

namespace Formalization20KonradEsa26Matchi.Analysis

/-- A largest matching among the finitely many subsets is maximal.
This discharges existence of a selector for line 5, even for empty graphs. -/
theorem exists_maximal_selector {A B : Type*} [DecidableEq A] [DecidableEq B] :
    ∃ sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B),
      ∀ r s H, IsMaximalMatching H (sel r s H) := by
  classical
  have ex (H : Finset (A × B)) : ∃ N, IsMaximalMatching H N := by
    let F := H.powerset.filter (IsMatching H)
    have mem (M) : M ∈ F ↔ IsMatching H M :=
      ⟨fun h => (Finset.mem_filter.mp h).2,
       fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩⟩
    have ne : F.Nonempty := ⟨∅, (mem _).mpr (by simp [IsMatching])⟩
    obtain ⟨N, hn, largest⟩ := Finset.exists_max_image F Finset.card ne
    have m := (mem N).mp hn
    refine ⟨N, m, ?_⟩
    intro e he
    by_contra free
    have hne : e ∉ N := fun h => free ⟨e, h, Or.inl rfl⟩
    have bigger : IsMatching H (insert e N) := by
      refine ⟨Finset.insert_subset he m.1, ?_, ?_⟩
      · intro x hx y hy h
        rcases Finset.mem_insert.mp hx with rfl | hxN <;>
          rcases Finset.mem_insert.mp hy with rfl | hyN
        · rfl
        · exact (free ⟨y, hyN, Or.inl h.symm⟩).elim
        · exact (free ⟨x, hxN, Or.inl h⟩).elim
        · exact m.2.1 x hxN y hyN h
      · intro x hx y hy h
        rcases Finset.mem_insert.mp hx with rfl | hxN <;>
          rcases Finset.mem_insert.mp hy with rfl | hyN
        · rfl
        · exact (free ⟨y, hyN, Or.inr h.symm⟩).elim
        · exact (free ⟨x, hxN, Or.inr h⟩).elim
        · exact m.2.2 x hxN y hyN h
    have bad := largest _ ((mem _).mpr bigger)
    rw [Finset.card_insert_of_notMem hne] at bad
    exact Nat.not_succ_le_self _ bad
  exact ⟨fun _ _ H => (ex H).choose, fun _ _ H => (ex H).choose_spec⟩

end Formalization20KonradEsa26Matchi.Analysis
