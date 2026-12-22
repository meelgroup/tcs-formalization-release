import Formalization70KaplanEsa26Cataly.Analysis.MachineRefinement
import Formalization70KaplanEsa26Cataly.Analysis.TheoremProof
import Formalization70KaplanEsa26Cataly.Model.Prior

/-!
# Owners for the register-machine statements

* `thm_calculating_Fk_machine_refines_owner` — the machine run computes exactly the
  `r_o`, the final catalytic memory and the pass count of `Program.run`, with no
  out-of-range address (from `MachineProof.run_refines` and `bridge_run`).
* `thm_calculating_Fk_machine_space_owner` — the regular registers the run touches lie
  in the five-register `Machine.footprint`; every other regular register keeps its
  initial value; every index value written is at most `max n (k + 1)` (from the
  generic frame theorems of `Analysis/MachineFrame.lean`).
* `thm_calculating_Fk_machine_owner` — the combination with the proved theorem
  `thm_calculating_Fk`: output `F_k(σ)` in `Z_q`, restoration, 4 passes, at most 5
  regular registers, integer recovery.

`hprior` is unused.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Analysis.MachineProof

open Formalization70KaplanEsa26Cataly.Machine

/-- `touched` never shrinks: every register touched at an intermediate point of an
execution is still in `touched` at its end. -/
theorem exec_touched_mono {n k q : ℕ} (σ : List (Fin n)) (tape : List (ZMod q)) (p : Stmt) :
    ∀ (cur : ℕ) (s : MState n k q), s.touched ⊆ (exec σ tape cur p s).touched := by
  induction p with
  | skip => intro cur s; exact subset_refl _
  | instr i => intro cur s; rw [exec_instr, step_touched]; exact Finset.subset_union_left
  | seq a b iha ihb => intro cur s; exact (iha cur s).trans (ihb cur _)
  | loop c lo hi body ih =>
    intro cur s
    rw [exec_loop']
    refine loopRun_preserve (fun t => s.touched ⊆ t.touched) _ _ _
      (fun t ht => ht.trans (ih cur t)) (fun t v ht => ?_) _ _ ?_
    · simp only [setIdx_touched]; exact ht.trans (Finset.subset_insert _ _)
    · show s.touched ⊆ insert _ (s.touched ∪ lo.regs ∪ hi.regs)
      exact (Finset.subset_union_left.trans Finset.subset_union_left).trans
        (Finset.subset_insert _ _)
  | pass body ih =>
    intro cur s
    rw [exec_pass]
    exact foldl_preserve (fun t => s.touched ⊆ t.touched) _
      (fun t x ht => ht.trans (ih x.val t)) _ _ (subset_refl _)

theorem alg1_regs_subset : alg1.regs ⊆ footprint := by decide

theorem wData_alg1 : wData alg1 = {rO, rT} := by decide

theorem wIdx_alg1 : wIdx alg1 = {rI, rJ, rE} := by decide

theorem footprint_card : footprint.card = 5 := by decide

end Formalization70KaplanEsa26Cataly.Analysis.MachineProof

open Formalization70KaplanEsa26Cataly
open Formalization70KaplanEsa26Cataly.Analysis.MachineProof

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine_refines`.
PAPER: Catalytic-Streaming-Final-Version.tex:244-256 (Algorithm 1), :927-955 (Algorithm 2). -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_machine_refines_owner
    (_hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) (d : ℕ → ZMod q)
    (ι : ℕ → ℕ) :
    (Machine.run n k q σ τ d ι).dreg Machine.rO = (Program.run n k q σ τ).val.out ∧
      (Machine.run n k q σ τ d ι).cat = (Program.run n k q σ τ).val.cat ∧
      (Machine.run n k q σ τ d ι).passes = (Program.run n k q σ τ).val.passes ∧
      (Machine.run n k q σ τ d ι).fault = false := by
  obtain ⟨hp, ⟨hf, -⟩, hn⟩ := run_refines σ τ d ι
  have hb := bridge_run σ τ
  rw [← hp] at hb
  simp only [proj, Interface.Pseudocode.PState.mk.injEq] at hb
  refine ⟨hb.2.symm, hb.1.symm, ?_, hf⟩
  rw [hn, Interface.run_val_passes]
  rfl

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine_space`.
PAPER: Catalytic-Streaming-Final-Version.tex:144-146 (space at every point), :150, :210. -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_machine_space_owner
    (_hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) (d : ℕ → ZMod q)
    (ι : ℕ → ℕ) :
    (Machine.run n k q σ τ d ι).touched ⊆ Machine.footprint ∧
      Machine.footprint.card = 5 ∧
      (Machine.run n k q σ τ d ι).maxIdx ≤ max n (k + 1) ∧
      (∀ a, Machine.Reg.data a ∉ Machine.footprint → (Machine.run n k q σ τ d ι).dreg a = d a) ∧
      (∀ a, Machine.Reg.idx a ∉ Machine.footprint → (Machine.run n k q σ τ d ι).ireg a = ι a) := by
  refine ⟨exec_touched σ _ Machine.alg1 0 _ _ alg1_regs_subset (Finset.empty_subset _),
    footprint_card, (run_refines σ τ d ι).2.1.2, ?_, ?_⟩
  · intro a ha
    refine exec_dreg_frame σ _ a Machine.alg1 ?_ 0 _
    rw [wData_alg1]
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> exact ha (by decide)
  · intro a ha
    refine exec_ireg_frame σ _ a Machine.alg1 ?_ 0 _
    rw [wIdx_alg1]
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> exact ha (by decide)

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_machine`.
PAPER: Catalytic-Streaming-Final-Version.tex:204-211 (Theorem 3), Algorithm 1 :244-256. -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_machine_owner
    (hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) (d : ℕ → ZMod q)
    (ι : ℕ → ℕ) :
    (Machine.run n k q σ τ d ι).dreg Machine.rO = (Fk k σ : ZMod q) ∧
      (Machine.run n k q σ τ d ι).cat = τ ∧
      (Machine.run n k q σ τ d ι).passes = 4 ∧
      (Machine.run n k q σ τ d ι).fault = false ∧
      (Machine.run n k q σ τ d ι).touched.card ≤ 5 ∧
      (Machine.run n k q σ τ d ι).maxIdx ≤ max n (k + 1) ∧
      (0 < k → σ.length ^ k < q → ((Machine.run n k q σ τ d ι).dreg Machine.rO).val = Fk k σ) := by
  obtain ⟨hO, hC, hP, hF⟩ :=
    Analysis.thm_calculating_Fk_machine_refines_owner hprior n k q σ τ d ι
  obtain ⟨hT, hcard, hM, -, -⟩ :=
    Analysis.thm_calculating_Fk_machine_space_owner hprior n k q σ τ d ι
  obtain ⟨o, r, ⟨p, -⟩, -, -, z⟩ := Analysis.thm_calculating_Fk_assembly hprior n k q σ τ
  refine ⟨hO.trans o, hC.trans r, hP.trans p, hF, hcard ▸ Finset.card_le_card hT, hM, ?_⟩
  intro hk hq
  rw [hO]
  exact z hk hq
