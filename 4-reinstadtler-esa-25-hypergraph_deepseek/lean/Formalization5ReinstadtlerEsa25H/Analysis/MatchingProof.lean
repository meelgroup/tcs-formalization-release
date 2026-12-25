import Formalization5ReinstadtlerEsa25H.Model.Prior
import Formalization5ReinstadtlerEsa25H.Model.Program
import Formalization5ReinstadtlerEsa25H.Meta.ModelClosure

/-!
# `Formalization5ReinstadtlerEsa25H.Analysis.MatchingProof`

Structural correctness of the paper's `SwapSet` algorithm: the final matching
`M` returned by the fold is a matching of stream edges, i.e.
`IsMatchingOfStream edge stream (run edge wt alpha stream).M`.

This is not one of the paper's displayed claims.  The paper simply says "let `M`
be the matching returned by the Greedy Swapping Algorithm"; the fact that the
returned set is a matching all of whose edges were seen is presupposed.  The
argument is purely combinatorial and uses none of `hd`, `halpha`, `hne`,
`hcard`, `hw`, `hstream`: a swap inserts the arriving edge and deletes exactly
the old edges meeting it, so it never removes a previously seen edge from the
stream support and never introduces a conflict among retained edges.

The two structural facts are proved for an arbitrary `step` and then lifted to
the fold `runPrefix` by induction on the list.  Both carry an arbitrary
accumulated state, which is what `List.foldl`'s recursion needs.
-/

namespace Formalization5ReinstadtlerEsa25H.Analysis

open Formalization5ReinstadtlerEsa25H

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]

/-- INTERNAL: the `M` component of one `step` is contained in the old matching
together with the arriving edge.  In the accepting branch it is
`(s.M \ C) ∪ {e}`; in the rejecting branch it is unchanged. -/
lemma step_M_subset (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (s : State I) (e : I) :
    (Program.step edge wt alpha s e).M ⊆ insert e s.M := by
  unfold Program.step
  split_ifs with h
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hx
    rcases hx with ⟨hx, -⟩ | hx
    · exact Finset.mem_insert_of_mem hx
    · rw [hx]; exact Finset.mem_insert_self e s.M
  · intro x hx
    exact Finset.mem_insert_of_mem hx

/-- INTERNAL: one `step` preserves pairwise disjointness of the matching.  The
accepting branch keeps a subset of the old matching and adds `e`, which by
construction meets no retained edge (retained edges are outside the conflict
set); the rejecting branch leaves the state unchanged. -/
lemma step_pairwiseDisjoint (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ) (s : State I)
    (e : I) (hs : PairwiseDisjoint edge s.M) :
    PairwiseDisjoint edge (Program.step edge wt alpha s e).M := by
  unfold PairwiseDisjoint at hs ⊢
  unfold Program.step
  split_ifs with h
  · intro a ha b hb hab
    have ha' : a = e ∨ (a ∈ s.M ∧ a ∉ conflict edge s.M e) := by
      simpa [Finset.mem_union, Finset.mem_sdiff] using ha
    have hb' : b = e ∨ (b ∈ s.M ∧ b ∉ conflict edge s.M e) := by
      simpa [Finset.mem_union, Finset.mem_sdiff] using hb
    rcases ha' with hae | ⟨haM, haC⟩
    · rw [hae]
      rcases hb' with hbe | ⟨hbM, hbC⟩
      · rw [hbe] at hab
        exact absurd hae hab
      · have hnot : ¬ Meets edge b e := by
          intro hm
          apply hbC
          rw [conflict, Finset.mem_filter]
          exact ⟨hbM, hm⟩
        have hd : Disjoint (edge b) (edge e) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.mp hnot
        exact Disjoint.symm hd
    · rcases hb' with hbe | ⟨hbM, hbC⟩
      · rw [hbe]
        have hnot : ¬ Meets edge a e := by
          intro hm
          apply haC
          rw [conflict, Finset.mem_filter]
          exact ⟨haM, hm⟩
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hnot
      · exact hs a haM b hbM hab
  · exact hs

/-- INTERNAL: folding `step` over a list keeps `M` inside the initial set `A`
together with the elements of the list.  Generalized over the initial state and
the ambient set `A` so that `List.foldl`'s recursion applies directly. -/
lemma foldl_M_subset (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ)
    (q : List I) (A : Finset I) (s : State I) (hs : s.M ⊆ A) :
    (q.foldl (Program.step edge wt alpha) s).M ⊆ A ∪ q.toFinset := by
  induction q generalizing A s with
  | nil => simpa using hs
  | cons a q ih =>
      rw [List.foldl_cons]
      have h1 : (Program.step edge wt alpha s a).M ⊆ insert a A := by
        calc (Program.step edge wt alpha s a).M ⊆ insert a s.M :=
              step_M_subset edge wt alpha s a
          _ ⊆ insert a A := Finset.insert_subset_insert a hs
      have h2 := ih (insert a A) (Program.step edge wt alpha s a) h1
      rw [List.toFinset_cons]
      intro x hx
      have hx' := h2 hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx' ⊢
      tauto

/-- INTERNAL: folding `step` over a list preserves pairwise disjointness of the
matching, for every initial state. -/
lemma foldl_pairwiseDisjoint (edge : I → Finset V) (wt : I → ℝ) (alpha : ℝ)
    (q : List I) (s : State I) (hs : PairwiseDisjoint edge s.M) :
    PairwiseDisjoint edge (q.foldl (Program.step edge wt alpha) s).M := by
  induction q generalizing s with
  | nil => simpa using hs
  | cons a q ih =>
      rw [List.foldl_cons]
      exact ih (Program.step edge wt alpha s a)
        (step_pairwiseDisjoint edge wt alpha s a hs)

end Formalization5ReinstadtlerEsa25H.Analysis

/-- Proof-side owner for `Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_correct_matching`; its statement is fixed by the proof charter.

PAPER: paper.tex:490-491 (the returned `M` is a matching of the stream's
edges), with the matching definition at paper.tex:172. -/
theorem Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_correct_matching_proof (hprior : Formalization5ReinstadtlerEsa25H.Prior) {V I : Type} [DecidableEq V] [DecidableEq I] (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha) (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty) (hcard : ∀ i, (edge i).card ≤ d) (wt : I → ℝ) (hw : ∀ i, 0 < wt i) (stream : List I) (hstream : stream.Nodup) : Formalization5ReinstadtlerEsa25H.IsMatchingOfStream edge stream (Formalization5ReinstadtlerEsa25H.Program.run edge wt alpha stream).M := by
  have hsub : (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream).M ⊆
      stream.toFinset := by
    simpa [Formalization5ReinstadtlerEsa25H.Program.runPrefix] using
      Formalization5ReinstadtlerEsa25H.Analysis.foldl_M_subset edge wt alpha stream ∅
        ⟨∅, ∅⟩ (by simp)
  have hdisj : Formalization5ReinstadtlerEsa25H.PairwiseDisjoint edge
      (Formalization5ReinstadtlerEsa25H.Program.runPrefix edge wt alpha stream).M := by
    simpa [Formalization5ReinstadtlerEsa25H.Program.runPrefix] using
      Formalization5ReinstadtlerEsa25H.Analysis.foldl_pairwiseDisjoint edge wt alpha stream
        ⟨∅, ∅⟩ (by simp [Formalization5ReinstadtlerEsa25H.PairwiseDisjoint])
  exact ⟨hsub, hdisj⟩

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed the target `formalization5reinstadtleresa25h_correct_matching_proof`
  via `step_M_subset`, `step_pairwiseDisjoint`, `foldl_M_subset`,
  `foldl_pairwiseDisjoint`; structural, no `Prior` field and none of the numeric
  hypotheses needed.
-/
