import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound

/-!
# Prefix reachability and matching-cardinality monotonicity for `Program.run`

This file collects the structural facts about the executable round loop
(`Model/Program.lean`) that the main approximation proof needs:

* `run_append`: the fold over a concatenation is the fold of the folds;
* `run_take_succ`: the state after `r+1` rounds is one `step` from the state
  after `r` rounds (the round is the `r`-th entry of `Ns`);
* `run_reachable_prefix`: every prefix state is `Reachable`, using only the
  caller's maximality hypothesis `hmax` through its `IsMatching` component;
* `Bverts_stepM_subset`, `Bverts_subset_run`, `Bverts_take_subset_final`:
  property P1 in the form that a `B`-endpoint used before stays used after
  (main.tex:168);
* `Bverts_card`: for a matching, the number of `B`-endpoints equals the number
  of edges;
* `runMatching_card_mono_take`: the matching cardinality is monotone in the
  prefix length, obtained from `Bverts` persistence and `Bverts_card`.

PAPER: main.tex:168 (P1) for the persistence statements; the reachability of
prefix states is the paper's standing "state at the beginning of iteration `r`"
(main.tex:201) and is proved here, not assumed.
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin
open Formalization3KonradEsa26Matchin.Analysis.PathBound

set_option autoImplicit false

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The fold over a concatenation: `run s (l₁ ++ l₂) = run (run s l₁) l₂`.
INTERNAL: structural fact about `Program.run`. -/
theorem run_append (s : Finset (A × B) × (B → ℕ))
    (l₁ l₂ : List (Finset (A × B))) :
    Program.run s (l₁ ++ l₂) = Program.run (Program.run s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons N l ih =>
      show Program.run (Program.step s N) (l ++ l₂) =
        Program.run (Program.run (Program.step s N) l) l₂
      exact ih (Program.step s N)

/-- One more round: the state after `r+1` rounds is the state after `r`
rounds stepped by the `r`-th entry of `Ns`. INTERNAL: uses
`List.take_add_one`. -/
theorem run_take_succ (s : Finset (A × B) × (B → ℕ))
    (Ns : List (Finset (A × B))) (r : ℕ) (hr : r < Ns.length) :
    Program.run s (Ns.take (r + 1)) =
      Program.step (Program.run s (Ns.take r)) Ns[r] := by
  have htake : Ns.take (r + 1) = Ns.take r ++ [Ns[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some]
  rw [htake, run_append]
  rfl

/-- Every prefix state of the run is `Reachable`. The caller's `hmax` supplies
the validity of each round's matching inside the current demand subgraph
through the `IsMatching` half of `IsMaximalIn`.
PAPER: main.tex:201 (the state at the beginning of an iteration is reachable
from `(∅,0)`); the per-round validity is main.tex:137. -/
theorem run_reachable_prefix (E : Finset (A × B)) (Ns : List (Finset (A × B)))
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    ∀ r : ℕ, r ≤ Ns.length →
      Reachable E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2 := by
  intro r
  induction r with
  | zero =>
      intro _
      exact Reachable.init
  | succ r ih =>
      intro hr
      have hr' : r < Ns.length := Nat.lt_of_succ_le hr
      have ih' := ih (Nat.le_of_lt hr')
      rw [run_take_succ Program.initialState Ns r hr']
      exact Reachable.step ih' (hmax r hr').1

/-- For a matching, the number of `B`-endpoints equals the number of edges.
INTERNAL: the `B`-side analogue of `Averts_card`, needed by the high-round
count. -/
theorem Bverts_card {N : Finset (A × B)}
    (hN : ∀ a a' b, (a, b) ∈ N → (a', b) ∈ N → a = a') :
    (Bverts N).card = N.card := by
  classical
  unfold Bverts
  rw [Finset.card_image_of_injOn]
  intro e1 he1 e2 he2 h
  obtain ⟨a1, b1⟩ := e1
  obtain ⟨a2, b2⟩ := e2
  simp only [Prod.snd] at h
  subst h
  have ha : a1 = a2 := hN a1 a2 b1 he1 he2
  rw [ha]

/-- **P1 at the round level.** Every `B`-endpoint used by `M` is still used by
`stepM M N`. An old edge survives unless its `B`-endpoint is used by `N`, in
which case that `N`-edge already supplies the endpoint. PAPER: main.tex:168. -/
theorem Bverts_stepM_subset (M N : Finset (A × B)) :
    Bverts M ⊆ Bverts (stepM M N) := by
  intro b hb
  rw [Bverts] at hb ⊢
  obtain ⟨e, heM, he2⟩ := Finset.mem_image.mp hb
  by_cases hbN : b ∈ Bverts N
  · rw [Bverts] at hbN
    obtain ⟨e', he'N, he'2⟩ := Finset.mem_image.mp hbN
    exact Finset.mem_image.mpr ⟨e', by rw [mem_stepM]; exact Or.inr he'N, he'2⟩
  · exact Finset.mem_image.mpr ⟨e, by
        rw [mem_stepM]
        exact Or.inl ⟨heM, by rw [he2]; exact hbN⟩, he2⟩

/-- **P1 over a suffix of rounds.** If a `B`-endpoint is used by the state
before the remaining list `l`, it is used by the final state. PAPER:
main.tex:168. -/
theorem Bverts_subset_run (s : Finset (A × B) × (B → ℕ))
    (l : List (Finset (A × B))) :
    Bverts s.1 ⊆ Bverts (Program.runMatching s l) := by
  induction l generalizing s with
  | nil => simp [Program.runMatching, Program.run]
  | cons N l ih =>
      have h : Bverts (Program.step s N).1 ⊆
          Bverts (Program.runMatching (Program.step s N) l) := ih (Program.step s N)
      have hstep : Bverts s.1 ⊆ Bverts (Program.step s N).1 :=
        Bverts_stepM_subset s.1 N
      intro x hx
      exact h (hstep hx)

/-- **P1 in the prefix-to-final form.** Every `B`-endpoint used before round
`r` is used by the final matching. PAPER: main.tex:168. -/
theorem Bverts_take_subset_final (Ns : List (Finset (A × B))) (r : ℕ)
    (hr : r ≤ Ns.length) :
    Bverts (Program.runMatching Program.initialState (Ns.take r)) ⊆
      Bverts (Program.runMatching Program.initialState Ns) := by
  have hsplit : Ns.take r ++ Ns.drop r = Ns := List.take_append_drop r Ns
  have hbase : Bverts (Program.runMatching Program.initialState (Ns.take r)) ⊆
      Bverts (Program.runMatching
        (Program.run Program.initialState (Ns.take r)) (Ns.drop r)) :=
    Bverts_subset_run (Program.run Program.initialState (Ns.take r)) (Ns.drop r)
  have heq : Program.runMatching Program.initialState (Ns.take r ++ Ns.drop r) =
      Program.runMatching
        (Program.run Program.initialState (Ns.take r)) (Ns.drop r) := by
    unfold Program.runMatching
    rw [run_append]
  calc Bverts (Program.runMatching Program.initialState (Ns.take r))
      ⊆ Bverts (Program.runMatching
          (Program.run Program.initialState (Ns.take r)) (Ns.drop r)) := hbase
    _ = Bverts (Program.runMatching Program.initialState (Ns.take r ++ Ns.drop r)) := by
          rw [heq]
    _ = Bverts (Program.runMatching Program.initialState Ns) := by rw [hsplit]

/-- The final set returned by a run over valid maximal per-round matchings is a
matching in `E`. This is the "returns a matching" half of the algorithm's
guarantee. PAPER: main.tex:141 (the algorithm returns the maintained matching),
with the invariant of main.tex:154-155. -/
theorem runMatching_isMatching (E : Finset (A × B))
    (Ns : List (Finset (A × B)))
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    IsMatching E (Program.runMatching Program.initialState Ns) := by
  have h := run_reachable_prefix E Ns hmax Ns.length (le_refl _)
  rw [List.take_length] at h
  simpa [Program.runMatching] using reachable_isMatching h

/-- **P1 gives cardinal monotonicity.** The matching before round `r` is no
larger than the final matching. Both are matchings, so their cardinalities are
their numbers of `B`-endpoints, and `Bverts` is monotone. PAPER: main.tex:168. -/
theorem runMatching_card_mono_take (E : Finset (A × B))
    (Ns : List (Finset (A × B)))
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r])
    (r : ℕ) (hr : r ≤ Ns.length) :
    (Program.runMatching Program.initialState (Ns.take r)).card ≤
      (Program.runMatching Program.initialState Ns).card := by
  have hMr : IsMatching E (Program.runMatching Program.initialState (Ns.take r)) :=
    reachable_isMatching (run_reachable_prefix E Ns hmax r hr)
  have htake : Ns.take Ns.length = Ns := List.take_length
  have hMo : IsMatching E (Program.runMatching Program.initialState Ns) := by
    have h := reachable_isMatching
      (run_reachable_prefix E Ns hmax Ns.length (le_refl _))
    rwa [htake] at h
  have hsub := Bverts_take_subset_final Ns r hr
  have hcardr : (Bverts (Program.runMatching Program.initialState (Ns.take r))).card =
      (Program.runMatching Program.initialState (Ns.take r)).card :=
    Bverts_card hMr.2.2
  have hcardo : (Bverts (Program.runMatching Program.initialState Ns)).card =
      (Program.runMatching Program.initialState Ns).card :=
    Bverts_card hMo.2.2
  calc (Program.runMatching Program.initialState (Ns.take r)).card
      = (Bverts (Program.runMatching Program.initialState (Ns.take r))).card :=
        hcardr.symm
    _ ≤ (Bverts (Program.runMatching Program.initialState Ns)).card :=
        Finset.card_le_card hsub
    _ = (Program.runMatching Program.initialState Ns).card := hcardo

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `run_append`, `run_take_succ`, `run_reachable_prefix`,
  `Bverts_card`, the three P1 persistence lemmas, and
  `runMatching_card_mono_take`, all from `Program.run` unfolding and the
  `IsMatching` half of the caller's `IsMaximalIn`.
-/
