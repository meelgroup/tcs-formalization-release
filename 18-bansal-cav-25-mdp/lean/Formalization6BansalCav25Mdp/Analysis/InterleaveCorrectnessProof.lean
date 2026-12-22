import Formalization6BansalCav25Mdp.Model.Prelude
import Formalization6BansalCav25Mdp.Model.Prior
import Formalization6BansalCav25Mdp.Model.Program
import Formalization6BansalCav25Mdp.Meta.ModelClosure
import Arlib.MDP.EndComponent
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Counterexample to successful execution of INTERLEAVE

The full four-state process has one action per state. From 0, the forward layers
are {0}, {1,3}, {2}. The last pick is forced to 2. The backward search returns
C = {0,1,2}, and the first attractor removes all of C. The second child is the
loop on {3}, with one edge instead of five. Algorithm 1 passes it the start 2.

Section/appendix2.tex:183 invokes induction on the strength of the child graph
lemma. The singleton still has to belong to the child (Section/interleave-algo.tex:12,
39–42,58,72). The failure below occurs at that check with fuel remaining.
-/

open Formalization6BansalCav25Mdp

namespace Formalization6BansalCav25Mdp.Analysis.CycleSink

/-- INTERNAL: The cycle 0 → 1 → 2 → 0, with an exit from 0 to the sink 3. -/
def input : Graph (Fin 4) Unit :=
  ⟨{0, 1, 2, 3}, {(0, (), 1), (0, (), 3), (1, (), 2), (2, (), 0), (3, (), 3)}⟩

/-- INTERNAL: Graph induced on the nonempty second region. -/
def sink : Graph (Fin 4) Unit := ⟨{3}, {(3, (), 3)}⟩

/-- INTERNAL: The unique last layer forces the saved vertex into the starting SCC.
TEXLINE: Section/appendix1.tex:38-51, Section/interleave-algo.tex:57-68 -/
theorem forced_search (pick : Pick (Fin 4) Unit) :
    Program.sccFwdNewStart pick [] input 0 =
      .ok ({0, 1, 2}, input.V, 2, [(input, some 0, {2}, 2)]) := by
  have hf :
      Program.fwdNewVertex pick [] input 0 =
        .ok (input.V, 2, [(input, some 0, {2}, 2)]) := by
    have hp : Program.pickFrom pick [] input (some 0) {2} =
        .ok (2, [(input, some 0, {2}, 2)]) := by
      unfold Program.pickFrom
      rw [dite_eq_left (Finset.singleton_nonempty _)]
      dsimp only
      rw [Finset.mem_singleton.mp
        (pick [] input (some 0) {2} (Finset.singleton_nonempty _)).property]
    have hloop : Program.loop (fun x => decide (x.pending ≠ ∅))
        (Program.forwardStep input) input.V.card ⟨∅, ∅, {0}⟩ =
          some ⟨{0, 1, 3, 2}, {2}, ∅⟩ := by rfl
    unfold Program.fwdNewVertex
    rw [hloop]
    dsimp only
    rw [hp]
    rw [show ({0, 1, 3, 2} : Finset (Fin 4)) = input.V by decide]
    rfl
  unfold Program.sccFwdNewStart
  have hback : Program.loop (fun C => decide (¬ Program.pre input C ∩ input.V ⊆ C))
      (fun C => C ∪ (Program.pre input C ∩ input.V)) input.V.card {0} =
        some {0, 1, 2} := by decide
  rw [hf]
  simp only [bind, Except.bind, hback]
  rfl

/-- INTERNAL: The failure is the invalid recursive start, with the exact child graph.
TEXLINE: Section/interleave-algo.tex:39-42, Section/appendix2.tex:183 -/
theorem run_invalidStart (pick : Pick (Fin 4) Unit) :
    Program.run input (some 0) pick = .error (.invalidStart sink 2) := by
  unfold Program.run
  rw [Program.interleave]
  have hr : Program.resolveStart pick [] input (some 0) = .ok (0, []) := by rfl
  rw [hr]
  simp only [bind, Except.bind]
  rw [forced_search]
  -- The first attractor exhausts the cycle. The call on {3} rejects 2 at entry.
  rfl

/-- INTERNAL: Split mass equally between 1 and 3 at 0. All other rows are deterministic. -/
noncomputable def row (s : Fin 4) : PMF (Fin 4) :=
  if s = 0 then
    PMF.map (fun b => if b then 1 else 3)
      (PMF.ofFintype (fun _ : Bool => 1 / 2) (by
        rw [Fintype.sum_bool]
        exact ENNReal.add_halves 1))
  else PMF.pure (if s = 1 then 2 else if s = 2 then 0 else 3)

/-- INTERNAL: One action is enabled everywhere, with initial mass at 0. -/
noncomputable def process : MDP (Fin 4) Unit where
  dInit := PMF.pure 0
  row s _ := some (row s)
  state_enabled _ := ⟨(), rfl⟩
  action_enabled _ := ⟨0, rfl⟩

/-- INTERNAL: Compute the support without deciding equality of PMFs. -/
theorem support_iff (s t : Fin 4) :
    Supports process s () t ↔
      if s = 0 then 3 = t ∨ 1 = t else t = (if s = 1 then 2 else if s = 2 then 0 else 3) := by
  have half : (1 : ENNReal) / 2 ≠ 0 := (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).ne'
  change (∃ μ, some (row s) = some μ ∧ t ∈ μ.support) ↔ _
  simp only [Option.some.injEq, exists_eq_left']
  by_cases hs : s = 0
  · rw [row, ite_eq_left hs, PMF.mem_support_map_iff, Bool.exists_bool, ite_eq_left hs]
    simp only [PMF.mem_support_ofFintype_iff, Bool.false_eq_true, ite_false, ite_true]
    exact or_congr (and_iff_right half) (and_iff_right half)
  · rw [row, ite_eq_right hs, PMF.mem_support_pure_iff, ite_eq_right hs]

/-- INTERNAL: All pairs of the ambient process give exactly the five displayed edges.
TEXLINE: Section/prelims.tex:17-19 -/
theorem input_eq_graph : input = graph process Finset.univ := by
  have hv : states (Finset.univ : Finset (Fin 4 × Unit)) = input.V := by decide
  unfold graph
  dsimp only
  rw [hv]
  apply congrArg (Graph.mk input.V)
  apply Finset.ext
  rintro ⟨s, ⟨⟩, t⟩
  classical
  rw [Finset.mem_filter, support_iff]
  revert s t
  decide

end Formalization6BansalCav25Mdp.Analysis.CycleSink

open Formalization6BansalCav25Mdp.Analysis.CycleSink in
/-- INTERNAL: Refute universal correctness already on small types. The whole process
is MEC-closed, yet even the existence of a successful result fails.
TEXLINE: Section/interleave-algo.tex:259-265, Section/appendix2.tex:183 -/
theorem Formalization6BansalCav25Mdp.Analysis.interleaveCorrectnessProof_false :
    ¬ ∀ (_hprior : Prior) {S A : Type} [Fintype S] [Fintype A] [Nonempty S]
      [DecidableEq S] [DecidableEq A] (M : MDP S A) (B : Finset (S × A))
      (_hB : SubMDP M B) (_hMEC : MECClosed M B) (G : Graph S A)
      (_hG : G = graph M B) (start : Option S) (_hStart : LegalStart G start)
      (pick : Pick S A),
      ∃ O : Finset (Graph S A), Program.run G start pick = .ok O ∧
        ∀ H, H ∈ O ↔ H ∈ Target M (states B) := by
  intro correct
  have hB : SubMDP process Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun _ _ => rfl, ?_⟩
    intro _ _ t _
    exact Finset.mem_image_of_mem Prod.fst (Finset.mem_univ (t, ()))
  have hMEC : MECClosed process Finset.univ := fun Q _ _ => Finset.subset_univ Q
  have hStart : LegalStart input (some 0) := by
    intro v hv
    cases hv
    decide
  let pick : Pick (Fin 4) Unit := fun _ _ _ _ h =>
    ⟨Classical.choose h, Classical.choose_spec h⟩
  obtain ⟨O, hrun, _⟩ := correct ⟨⟩ process Finset.univ hB hMEC input
    input_eq_graph (some 0) hStart pick
  rw [run_invalidStart] at hrun
  cases hrun
