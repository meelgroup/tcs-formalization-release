import Formalization70KaplanEsa26Cataly.Analysis.MachineFrame
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel

/-!
# The register-machine Algorithm 1 refines the pseudocode

`run_refines` proves that the machine run `Machine.run n k q σ τ d ι`, projected to
`(cat, dreg rO)`, is `Interface.Pseudocode.run n k q σ τ`, for every modulus `q`, every
stream, every catalytic content `τ` and every initial regular contents `d`, `ι`. It
also proves that no address is ever out of range, that every index register value
written is at most `max n (k + 1)`, and that the run makes 4 passes.

The proof goes bottom-up:

* `exec_powT` — the power loop leaves `r_i^(hi − lo)` in `T` (expression evaluation).
* `exec_loop_fold` — a counted loop over `[base, base + N)` whose body refines `pbody j`
  at counter value `base + j` refines the fold of `pbody` over `List.finRange N`
  (indexed loops).
* `exec_I1`, `exec_I2`, `exec_I3`, `exec_U` — the per-item programs refine
  `powI1`, `powI2`, `powI3`, `uncompute`. Coefficients are read from the input tape at
  the address held in `rJ` (`coefTape_getD`).
* `exec_items`, `exec_passBy` — item loops and passes.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Analysis.MachineProof

open Formalization70KaplanEsa26Cataly.Machine
open Formalization70KaplanEsa26Cataly.Interface

variable {n k q : ℕ}

/-- The part of a machine state that the answer consists of: catalytic memory and `r_o`. -/
def proj (s : MState n k q) : Pseudocode.PState n k q := ⟨s.cat, s.dreg rO⟩

/-- No fault so far, and every index value written is at most `M`. -/
def Ok (M : ℕ) (s : MState n k q) : Prop := s.fault = false ∧ s.maxIdx ≤ M

theorem rE_ne_rI : rE ≠ rI := by decide
theorem rJ_ne_rI : rJ ≠ rI := by decide
theorem rE_ne_rJ : rE ≠ rJ := by decide
theorem rT_ne_rO : rT ≠ rO := by decide

/-! ## Addressing -/

theorem catAddr_of_lt (i j : ℕ) (hi : i < n) (hj : j < k + 1) :
    catAddr n k i j = some (⟨i, hi⟩, ⟨j, hj⟩) := by
  simp [catAddr, hi, hj]

theorem catRead_of_lt (c : CatMem n k q) (i j : ℕ) (hi : i < n) (hj : j < k + 1) :
    catRead c i j = c (⟨i, hi⟩, ⟨j, hj⟩) := by
  simp [catRead, catAddr_of_lt i j hi hj]

theorem catWrite_of_lt (c : CatMem n k q) (i j : ℕ) (v : ZMod q) (hi : i < n) (hj : j < k + 1) :
    catWrite c i j v = Function.update c (⟨i, hi⟩, ⟨j, hj⟩) v := by
  simp [catWrite, catAddr_of_lt i j hi hj]

theorem catOk_of_lt (i j : ℕ) (hi : i < n) (hj : j < k + 1) : catOk n k i j = true := by
  simp [catOk, catAddr_of_lt i j hi hj]

/-- **Coefficient addressing.** The input tape has `k + 1` cells, and cell `j ≤ k`
holds `c_j`. -/
theorem coefTape_length : (coefTape k q).length = k + 1 := by simp [coefTape]

theorem coefTape_getD (j : ℕ) (hj : j < k + 1) :
    (coefTape k q).getD j 0 = Program.coeff q k j := by
  simp [coefTape, List.getD_eq_getElem?_getD, hj]

theorem take_finRange_succ (N m : ℕ) (h : m < N) :
    (List.finRange N).take (m + 1) = (List.finRange N).take m ++ [⟨m, h⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
  simp

/-! ## Expression evaluation: the power loop -/

/-- `powT lo hi` leaves `r_i^(hi − lo)` in `T`, where `i` is the item in `rI`, without
fault and with every counter value at most `M`. -/
theorem exec_powT (σ : List (Fin n)) (tape : List (ZMod q)) (cur : ℕ) (lo hi : IExp) (M i : ℕ)
    (t : MState n k q) (hin : i < n) (hI : t.ireg rI = i) (hok : Ok M t)
    (hle : lo.eval n k t.ireg ≤ hi.eval n k t.ireg) (hM : hi.eval n k t.ireg ≤ M) :
    (exec σ tape cur (powT lo hi) t).dreg rT =
        (catRead t.cat i 0) ^ (hi.eval n k t.ireg - lo.eval n k t.ireg) ∧
      Ok M (exec σ tape cur (powT lo hi) t) := by
  have hk0 : 0 < k + 1 := Nat.succ_pos k
  rw [powT, exec_seq, exec_loop', exec_instr]
  simp only [step_ireg]
  have key := loopRun_inv rE (hi.eval n k t.ireg)
    (exec σ tape cur (.instr (.mulCat rT rI .base)))
    (fun v u => lo.eval n k t.ireg ≤ v ∧
      u.dreg rT = (catRead t.cat i 0) ^ (v - lo.eval n k t.ireg) ∧ Ok M u ∧
      u.cat = t.cat ∧ u.ireg rI = i)
    (by
      rintro v u hv hc ⟨hl, hT, ⟨hf, hm⟩, hcat, hIu⟩
      refine ⟨by rw [exec_instr, step_ireg]; exact hc, by omega, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [setIdx_dreg, exec_instr, step, Col.eval, Function.update_self, hT, hcat, hIu]
        rw [show v + 1 - lo.eval n k t.ireg = (v - lo.eval n k t.ireg) + 1 by omega, pow_succ]
      · simp [exec_instr, step, Col.eval, hf, hIu, catOk_of_lt i 0 hin hk0]
      · simp only [setIdx_maxIdx, exec_instr, step_maxIdx]; omega
      · simp [exec_instr, step, hcat]
      · simp only [setIdx_ireg, exec_instr, step_ireg]
        rw [Function.update_of_ne rI_ne_rE]; exact hIu)
    (hi.eval n k t.ireg) (lo.eval n k t.ireg)
    (loopStart n k rE lo hi (step tape cur (.setOne rT) t)) (by simp) hle (by omega)
    ⟨le_refl _, by simp [step], ⟨by simpa [step] using hok.1,
      by simp only [loopStart_maxIdx, step_maxIdx, step_ireg]; exact max_le hok.2 (by omega)⟩,
      by simp [step], by simp [Function.update_of_ne rI_ne_rE, hI]⟩
  exact ⟨key.2.1, key.2.2.1⟩
where rI_ne_rE : rI ≠ rE := by decide

/-! ## Indexed loops -/

/-- **Counted loops refine folds.** A loop `c ← base; while c < base + N do (body; c++)`
whose body, at counter value `base + j`, refines `pbody j`, keeps `Ok M` and the side
condition `S` on index registers, and does not move the counter, refines the fold of
`pbody` over `List.finRange N`. -/
theorem exec_loop_fold (σ : List (Fin n)) (tape : List (ZMod q)) (cur c base N M : ℕ)
    (hiE : IExp) (body : Stmt) (pbody : Fin N → Pseudocode.PState n k q → Pseudocode.PState n k q)
    (S : (ℕ → ℕ) → Prop) (hS : ∀ ι v, S ι → S (Function.update ι c v))
    (hbody : ∀ (j : Fin N) (u : MState n k q), u.ireg c = base + j.val → Ok M u → S u.ireg →
      proj (exec σ tape cur body u) = pbody j (proj u) ∧ Ok M (exec σ tape cur body u) ∧
      S (exec σ tape cur body u).ireg ∧ (exec σ tape cur body u).ireg c = base + j.val)
    (t : MState n k q) (hB : hiE.eval n k t.ireg = base + N) (hM : base + N ≤ M)
    (hok : Ok M t) (hSt : S t.ireg) :
    proj (exec σ tape cur (.loop c (.lit base) hiE body) t) =
        (List.finRange N).foldl (fun s j => pbody j s) (proj t) ∧
      Ok M (exec σ tape cur (.loop c (.lit base) hiE body) t) ∧
      S (exec σ tape cur (.loop c (.lit base) hiE body) t).ireg := by
  rw [exec_loop', hB]
  have key := loopRun_inv c (base + N) (exec σ tape cur body)
    (fun v u => base ≤ v ∧ Ok M u ∧ S u.ireg ∧
      proj u = ((List.finRange N).take (v - base)).foldl (fun s j => pbody j s) (proj t))
    (by
      rintro v u hv hc ⟨hb, hoku, hSu, hpu⟩
      obtain ⟨h1, ⟨hf, hm⟩, h3, h4⟩ :=
        hbody ⟨v - base, by omega⟩ u (by simp only; omega) hoku hSu
      refine ⟨by rw [h4]; simp only; omega, by omega, ⟨by simpa using hf, ?_⟩, ?_, ?_⟩
      · simp only [setIdx_maxIdx]; omega
      · simp only [setIdx_ireg]; exact hS _ _ h3
      · rw [show v + 1 - base = (v - base) + 1 by omega, take_finRange_succ N _ (by omega),
          List.foldl_append, ← hpu]
        exact h1)
    (base + N) base (loopStart n k c (.lit base) hiE t) (by simp [IExp.eval]) (by omega) (by omega)
    ⟨le_refl _, ⟨hok.1, by simp only [loopStart_maxIdx]; exact max_le hok.2 (by simp [IExp.eval]; omega)⟩,
      by simp only [loopStart_ireg]; exact hS _ _ hSt, by simp [proj]⟩
  obtain ⟨-, h2, h3, h4⟩ := key
  refine ⟨?_, h2, h3⟩
  rw [h4, Nat.add_sub_cancel_left, List.take_of_length_le (by simp)]

/-! ## The per-item programs -/

variable (σ : List (Fin n)) (cur : ℕ)

/-- `I_1^i` on the machine refines `powI1 i`. -/
theorem exec_I1 (M : ℕ) (hM : max n (k + 1) ≤ M) (i : Fin n) (u : MState n k q)
    (hI : u.ireg rI = i.val) (hok : Ok M u) :
    proj (exec σ (coefTape k q) cur progI1 u) = Pseudocode.powI1 i (proj u) ∧
      Ok M (exec σ (coefTape k q) cur progI1 u) ∧
      (exec σ (coefTape k q) cur progI1 u).ireg rI = i.val := by
  have hM' : k + 1 ≤ M := le_trans (le_max_right _ _) hM
  refine exec_loop_fold σ _ cur rJ 1 k M (.succ .parK) _ _ (fun ι => ι rI = i.val)
    (fun ι v h => (Function.update_of_ne rJ_ne_rI.symm v ι).trans h) ?_ u
    (by simp [IExp.eval]; omega) (by omega) hok hI
  intro j w hJ hokw hIw
  have hj : 1 + j.val < k + 1 := by omega
  obtain ⟨hT, hok1⟩ := exec_powT σ (coefTape k q) cur (.lit 0) (.reg rJ) M i.val w i.isLt hIw hokw
    (by simp [IExp.eval]) (by simp [IExp.eval, hJ]; omega)
  set w1 := exec σ (coefTape k q) cur (powT (.lit 0) (.reg rJ)) w with hw1
  have hc1 : w1.cat = w.cat := exec_cat_of_noCatWrite _ _ _ rfl _ _
  have hO1 : w1.dreg rO = w.dreg rO := exec_dreg_frame _ _ _ _ (by decide) _ _
  have hI1 : w1.ireg rI = i.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hIw
  have hJ1 : w1.ireg rJ = 1 + j.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hJ
  simp only [IExp.eval, hJ, Nat.sub_zero] at hT
  rw [exec_seq, ← hw1, exec_seq, exec_seq, exec_instr, exec_instr, exec_instr]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [proj, step, Col.eval, hI1, hJ1, Function.update_self,
      Function.update_of_ne rT_ne_rO.symm, hO1, hT, hc1]
    rw [coefTape_getD _ hj, catRead_of_lt _ _ _ i.isLt hj, catRead_of_lt _ _ _ i.isLt (by omega)]
    simp only [Pseudocode.setOut, Pseudocode.PState.mk.injEq, true_and, Program.coeff,
      Pseudocode.coeff]
    have e1 : (⟨1 + j.val, hj⟩ : Fin (k + 1)) = j.succ := Fin.ext (by simp; omega)
    have e0 : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
    have ez : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
    rw [e1, e0, ez, add_comm 1 j.val]
    ring
  · simp [step, Col.eval, hI1, hJ1, hok1.1, catOk_of_lt _ _ i.isLt hj, coefTape_length, hj]
  · simpa using hok1.2
  · simpa using hI1
  · simpa using hJ1

/-- `I_3^i` on the machine refines `powI3 i`. -/
theorem exec_I3 (M : ℕ) (hM : max n (k + 1) ≤ M) (i : Fin n) (u : MState n k q)
    (hI : u.ireg rI = i.val) (hok : Ok M u) :
    proj (exec σ (coefTape k q) cur progI3 u) = Pseudocode.powI3 i (proj u) ∧
      Ok M (exec σ (coefTape k q) cur progI3 u) ∧
      (exec σ (coefTape k q) cur progI3 u).ireg rI = i.val := by
  have hM' : k + 1 ≤ M := le_trans (le_max_right _ _) hM
  refine exec_loop_fold σ _ cur rJ 1 k M (.succ .parK) _ _ (fun ι => ι rI = i.val)
    (fun ι v h => (Function.update_of_ne rJ_ne_rI.symm v ι).trans h) ?_ u
    (by simp [IExp.eval]; omega) (by omega) hok hI
  intro j w hJ hokw hIw
  have hj : 1 + j.val < k + 1 := by omega
  obtain ⟨hT, hok1⟩ := exec_powT σ (coefTape k q) cur (.lit 0) (.reg rJ) M i.val w i.isLt hIw hokw
    (by simp [IExp.eval]) (by simp [IExp.eval, hJ]; omega)
  set w1 := exec σ (coefTape k q) cur (powT (.lit 0) (.reg rJ)) w with hw1
  have hc1 : w1.cat = w.cat := exec_cat_of_noCatWrite _ _ _ rfl _ _
  have hO1 : w1.dreg rO = w.dreg rO := exec_dreg_frame _ _ _ _ (by decide) _ _
  have hI1 : w1.ireg rI = i.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hIw
  have hJ1 : w1.ireg rJ = 1 + j.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hJ
  simp only [IExp.eval, hJ, Nat.sub_zero] at hT
  rw [exec_seq, ← hw1, exec_seq, exec_seq, exec_instr, exec_instr, exec_instr]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [proj, step, Col.eval, hI1, hJ1, Function.update_self,
      Function.update_of_ne rT_ne_rO.symm, hO1, hT, hc1]
    rw [coefTape_getD _ hj, catRead_of_lt _ _ _ i.isLt hj, catRead_of_lt _ _ _ i.isLt (by omega)]
    simp only [Pseudocode.setOut, Pseudocode.PState.mk.injEq, true_and, Program.coeff,
      Pseudocode.coeff]
    have e1 : (⟨1 + j.val, hj⟩ : Fin (k + 1)) = j.succ := Fin.ext (by simp; omega)
    have e0 : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
    have ez : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
    rw [e1, e0, ez, add_comm 1 j.val]
    ring
  · simp [step, Col.eval, hI1, hJ1, hok1.1, catOk_of_lt _ _ i.isLt hj, coefTape_length, hj]
  · simpa using hok1.2
  · simpa using hI1
  · simpa using hJ1

/-- The register loop of `I_2^i` (`r_{i,j} ← r_{i,j} − r_i^{k−j}`, `neg = true`) and of
`U^i` (`r_{i,j} ← r_{i,j} + r_i^{k−j}`, `neg = false`), one iteration at `j`. -/
theorem exec_auxBody (tape : List (ZMod q)) (M : ℕ) (hM : max n (k + 1) ≤ M) (i : Fin n)
    (j : Fin k) (w : MState n k q) (hJ : w.ireg rJ = 1 + j.val) (hIw : w.ireg rI = i.val)
    (hokw : Ok M w) (neg : Bool) :
    proj (exec σ tape cur (.seq (powT (.reg rJ) .parK)
        (.instr (if neg then .catSub rI (.reg rJ) rT else .catAdd rI (.reg rJ) rT))) w) =
      ⟨Function.update w.cat (i, j.succ)
        (if neg then w.cat (i, j.succ) - w.cat (i, 0) ^ (k - (j.val + 1))
          else w.cat (i, j.succ) + w.cat (i, 0) ^ (k - (j.val + 1))), w.dreg rO⟩ ∧
      Ok M (exec σ tape cur (.seq (powT (.reg rJ) .parK)
        (.instr (if neg then .catSub rI (.reg rJ) rT else .catAdd rI (.reg rJ) rT))) w) ∧
      (exec σ tape cur (.seq (powT (.reg rJ) .parK)
        (.instr (if neg then .catSub rI (.reg rJ) rT else .catAdd rI (.reg rJ) rT))) w).ireg rI
        = i.val ∧
      (exec σ tape cur (.seq (powT (.reg rJ) .parK)
        (.instr (if neg then .catSub rI (.reg rJ) rT else .catAdd rI (.reg rJ) rT))) w).ireg rJ
        = 1 + j.val := by
  have hM' : k + 1 ≤ M := le_trans (le_max_right _ _) hM
  have hj : 1 + j.val < k + 1 := by omega
  obtain ⟨hT, hok1⟩ := exec_powT σ tape cur (.reg rJ) .parK M i.val w i.isLt hIw hokw
    (by simp [IExp.eval, hJ]; omega) (by simp [IExp.eval]; omega)
  set w1 := exec σ tape cur (powT (.reg rJ) .parK) w with hw1
  have hc1 : w1.cat = w.cat := exec_cat_of_noCatWrite _ _ _ rfl _ _
  have hO1 : w1.dreg rO = w.dreg rO := exec_dreg_frame _ _ _ _ (by decide) _ _
  have hI1 : w1.ireg rI = i.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hIw
  have hJ1 : w1.ireg rJ = 1 + j.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hJ
  simp only [IExp.eval, hJ] at hT
  have e1 : (⟨1 + j.val, hj⟩ : Fin (k + 1)) = j.succ := Fin.ext (by simp; omega)
  have e0 : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
  have ez : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
  have hk : k - (1 + j.val) = k - (j.val + 1) := by rw [add_comm]
  rw [exec_seq, ← hw1, exec_instr]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [proj, step, Col.eval, hI1, hJ1, hO1, hT, hc1]
      rw [catWrite_of_lt _ _ _ _ i.isLt hj, catRead_of_lt _ _ _ i.isLt hj,
        catRead_of_lt _ _ _ i.isLt (Nat.succ_pos k), e1, e0, ez, hk]
    · simp [step, Col.eval, hI1, hJ1, hok1.1, catOk_of_lt _ _ i.isLt hj]
    · simpa using hok1.2
    · simpa using hI1
    · simpa using hJ1
  · simp only [↓reduceIte]
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [proj, step, Col.eval, hI1, hJ1, hO1, hT, hc1]
      rw [catWrite_of_lt _ _ _ _ i.isLt hj, catRead_of_lt _ _ _ i.isLt hj,
        catRead_of_lt _ _ _ i.isLt (Nat.succ_pos k), e1, e0, ez, hk]
    · simp [step, Col.eval, hI1, hJ1, hok1.1, catOk_of_lt _ _ i.isLt hj]
    · simpa using hok1.2
    · simpa using hI1
    · simpa using hJ1

/-- `I_2^i` on the machine refines `powI2 i`. -/
theorem exec_I2 (M : ℕ) (hM : max n (k + 1) ≤ M) (i : Fin n) (u : MState n k q)
    (hI : u.ireg rI = i.val) (hok : Ok M u) :
    proj (exec σ (coefTape k q) cur progI2 u) = Pseudocode.powI2 i (proj u) ∧
      Ok M (exec σ (coefTape k q) cur progI2 u) ∧
      (exec σ (coefTape k q) cur progI2 u).ireg rI = i.val := by
  have hM' : k + 1 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨h1, hok1, hI1⟩ := exec_loop_fold σ (coefTape k q) cur rJ 1 k M (.succ .parK)
    (.seq (powT (.reg rJ) .parK) (.instr (.catSub rI (.reg rJ) rT)))
    (fun j s => Pseudocode.setCat s (i, j.succ)
      (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1))))
    (fun ι => ι rI = i.val)
    (fun ι v h => (Function.update_of_ne rJ_ne_rI.symm v ι).trans h)
    (by
      intro j w hJ hokw hIw
      obtain ⟨a, b, c, d⟩ := exec_auxBody σ cur (coefTape k q) M hM i j w hJ hIw hokw true
      simp only [↓reduceIte] at a b c d
      refine ⟨?_, b, c, d⟩
      rw [a]; simp [proj, Pseudocode.setCat])
    u (by simp [IExp.eval]; omega) (by omega) hok hI
  set u1 := exec σ (coefTape k q) cur (.loop rJ (.lit 1) (.succ .parK)
    (.seq (powT (.reg rJ) .parK) (.instr (.catSub rI (.reg rJ) rT)))) u with hu1
  obtain ⟨hT, hok2⟩ := exec_powT σ (coefTape k q) cur (.lit 0) .parK M i.val u1 i.isLt hI1 hok1
    (by simp [IExp.eval]) (by simp [IExp.eval]; omega)
  set u2 := exec σ (coefTape k q) cur (powT (.lit 0) .parK) u1 with hu2
  have hc2 : u2.cat = u1.cat := exec_cat_of_noCatWrite _ _ _ rfl _ _
  have hO2 : u2.dreg rO = u1.dreg rO := exec_dreg_frame _ _ _ _ (by decide) _ _
  have hI2 : u2.ireg rI = i.val := (exec_ireg_frame _ _ _ _ (by decide) _ _).trans hI1
  simp only [IExp.eval, Nat.sub_zero] at hT
  rw [progI2, exec_seq, ← hu1, exec_seq, ← hu2, exec_instr]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hp : proj u1 = (Pseudocode.forEachAux (fun j s => Pseudocode.setCat s (i, j.succ)
        (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) (proj u)) := h1
    simp only [Pseudocode.powI2, ← hp]
    simp only [proj, step, Function.update_self, hO2, hT,
      hc2, Pseudocode.setOut]
    rw [catRead_of_lt _ _ _ i.isLt (Nat.succ_pos k)]
    rfl
  · simpa [step] using hok2.1
  · simpa using hok2.2
  · simpa using hI2

/-- `U^i` on the machine refines `uncompute i`. -/
theorem exec_U (M : ℕ) (hM : max n (k + 1) ≤ M) (i : Fin n) (u : MState n k q)
    (hI : u.ireg rI = i.val) (hok : Ok M u) :
    proj (exec σ (coefTape k q) cur progU u) = Pseudocode.uncompute i (proj u) ∧
      Ok M (exec σ (coefTape k q) cur progU u) ∧
      (exec σ (coefTape k q) cur progU u).ireg rI = i.val := by
  have hM' : k + 1 ≤ M := le_trans (le_max_right _ _) hM
  exact exec_loop_fold σ (coefTape k q) cur rJ 1 k M (.succ .parK)
    (.seq (powT (.reg rJ) .parK) (.instr (.catAdd rI (.reg rJ) rT)))
    (fun j s => Pseudocode.setCat s (i, j.succ)
      (s.cat (i, j.succ) + s.cat (i, 0) ^ (k - (j.val + 1))))
    (fun ι => ι rI = i.val)
    (fun ι v h => (Function.update_of_ne rJ_ne_rI.symm v ι).trans h)
    (by
      intro j w hJ hokw hIw
      obtain ⟨a, b, c, d⟩ := exec_auxBody σ cur (coefTape k q) M hM i j w hJ hIw hokw false
      simp only [Bool.false_eq_true, ↓reduceIte] at a b c d
      refine ⟨?_, b, c, d⟩
      rw [a]; simp [proj, Pseudocode.setCat])
    u (by simp [IExp.eval]; omega) (by omega) hok hI

/-! ## Item loops and passes -/

/-- `∀ i ∈ [n], run body` on the machine refines the pseudocode item loop. -/
theorem exec_items (M : ℕ) (hM : max n (k + 1) ≤ M) (body : Stmt)
    (pbody : Fin n → Pseudocode.PState n k q → Pseudocode.PState n k q)
    (hb : ∀ (i : Fin n) (u : MState n k q), u.ireg rI = i.val → Ok M u →
      proj (exec σ (coefTape k q) cur body u) = pbody i (proj u) ∧
      Ok M (exec σ (coefTape k q) cur body u) ∧
      (exec σ (coefTape k q) cur body u).ireg rI = i.val)
    (u : MState n k q) (hok : Ok M u) :
    proj (exec σ (coefTape k q) cur (items body) u) = Pseudocode.forEachItem pbody (proj u) ∧
      Ok M (exec σ (coefTape k q) cur (items body) u) := by
  obtain ⟨h1, h2, -⟩ := exec_loop_fold σ (coefTape k q) cur rI 0 n M .parN body pbody
    (fun _ => True) (fun _ _ _ => trivial)
    (fun i w hc hokw _ => by
      obtain ⟨a, b, c⟩ := hb i w (by simpa using hc) hokw
      exact ⟨a, b, trivial, by simpa using c⟩)
    u (by simp [IExp.eval]) (by simpa using le_trans (le_max_left _ _) hM) hok trivial
  exact ⟨h1, h2⟩

/-- A pass on the machine refines the pseudocode pass, and starts one pass. -/
theorem exec_passBy (tape : List (ZMod q)) (M : ℕ) (δ : ℤ) (u : MState n k q) (hok : Ok M u) :
    proj (exec σ tape cur (passBy δ) u) = Pseudocode.pass (δ : ZMod q) σ (proj u) ∧
      Ok M (exec σ tape cur (passBy δ) u) ∧
      (exec σ tape cur (passBy δ) u).passes = u.passes + 1 := by
  rw [passBy, exec_pass]
  have gen : ∀ (l : List (Fin n)) (t : MState n k q), Ok M t →
      proj (l.foldl (fun s x => exec σ tape x.val (.instr (.streamAdd δ)) s) t) =
        Pseudocode.pass (δ : ZMod q) l (proj t) ∧
      Ok M (l.foldl (fun s x => exec σ tape x.val (.instr (.streamAdd δ)) s) t) ∧
      (l.foldl (fun s x => exec σ tape x.val (.instr (.streamAdd δ)) s) t).passes = t.passes := by
    intro l
    induction l with
    | nil => intro t ht; exact ⟨rfl, ht, rfl⟩
    | cons x l ih =>
      intro t ht
      have hx0 : 0 < k + 1 := Nat.succ_pos k
      obtain ⟨a, b, c⟩ := ih (exec σ tape x.val (.instr (.streamAdd δ)) t)
        ⟨by simp [exec_instr, step, ht.1, catOk_of_lt _ _ x.isLt hx0],
          by simpa [exec_instr] using ht.2⟩
      refine ⟨?_, b, by rw [List.foldl_cons, c]; simp [exec_instr]⟩
      rw [List.foldl_cons, a]
      simp only [Pseudocode.pass, List.foldl_cons]
      congr 1
      simp only [proj, exec_instr, step, Pseudocode.passStep, Pseudocode.setCat]
      rw [catWrite_of_lt _ _ _ _ x.isLt hx0, catRead_of_lt _ _ _ x.isLt hx0]
      rfl
  obtain ⟨a, b, c⟩ := gen σ { u with passes := u.passes + 1 } hok
  exact ⟨a, b, c⟩

/-! ## The whole run -/

/-- **Refinement.** The register-machine run of Algorithm 1, projected to the catalytic
memory and `r_o`, is the pseudocode run, for every `q`, `σ`, `τ` and every initial
regular contents `d`, `ι`. No address is out of range, every index value written is at
most `max n (k + 1)`, and the run starts exactly 4 passes. -/
theorem run_refines (σ : List (Fin n)) (τ : CatMem n k q) (d : ℕ → ZMod q) (ι : ℕ → ℕ) :
    proj (Machine.run n k q σ τ d ι) = Pseudocode.run n k q σ τ ∧
      Ok (max n (k + 1)) (Machine.run n k q σ τ d ι) ∧
      (Machine.run n k q σ τ d ι).passes = 4 := by
  set M := max n (k + 1)
  have hM : max n (k + 1) ≤ M := le_refl _
  set tape := coefTape k q
  rw [Machine.run, alg1]
  simp only [exec_seq]
  -- line 1: r_o ← 0
  set s0 := exec σ tape 0 (.instr (.setZero rO)) (initM τ d ι) with hs0
  have p0 : proj s0 = Pseudocode.initState τ := by
    simp [hs0, proj, exec_instr, step, initM, Pseudocode.initState]
  have o0 : Ok M s0 := ⟨by simp [hs0, exec_instr, step, initM], by simp [hs0, exec_instr, initM]⟩
  have n0 : s0.passes = 0 := by simp [hs0, exec_instr, initM]
  -- line 2
  obtain ⟨p1, o1⟩ := exec_items σ 0 M hM progI1 Pseudocode.powI1
    (fun i u hI hok => exec_I1 σ 0 M hM i u hI hok) s0 o0
  set s1 := exec σ tape 0 (items progI1) s0 with hs1
  have n1 : s1.passes = 0 := (exec_passes_of_noPass _ _ _ rfl _ _).trans n0
  -- line 3
  obtain ⟨p2, o2, n2⟩ := exec_passBy σ 0 tape M 1 s1 o1
  set s2 := exec σ tape 0 (passBy 1) s1 with hs2
  -- line 4
  obtain ⟨p3, o3⟩ := exec_items σ 0 M hM progI2 Pseudocode.powI2
    (fun i u hI hok => exec_I2 σ 0 M hM i u hI hok) s2 o2
  set s3 := exec σ tape 0 (items progI2) s2 with hs3
  have n3 : s3.passes = s2.passes := exec_passes_of_noPass _ _ _ rfl _ _
  -- line 5
  obtain ⟨p4, o4, n4⟩ := exec_passBy σ 0 tape M (-1) s3 o3
  set s4 := exec σ tape 0 (passBy (-1)) s3 with hs4
  -- line 6
  obtain ⟨p5, o5⟩ := exec_items σ 0 M hM progI3 Pseudocode.powI3
    (fun i u hI hok => exec_I3 σ 0 M hM i u hI hok) s4 o4
  set s5 := exec σ tape 0 (items progI3) s4 with hs5
  have n5 : s5.passes = s4.passes := exec_passes_of_noPass _ _ _ rfl _ _
  -- line 7a
  obtain ⟨p6, o6, n6⟩ := exec_passBy σ 0 tape M 1 s5 o5
  set s6 := exec σ tape 0 (passBy 1) s5 with hs6
  -- line 7b
  obtain ⟨p7, o7⟩ := exec_items σ 0 M hM progU Pseudocode.uncompute
    (fun i u hI hok => exec_U σ 0 M hM i u hI hok) s6 o6
  set s7 := exec σ tape 0 (items progU) s6 with hs7
  have n7 : s7.passes = s6.passes := exec_passes_of_noPass _ _ _ rfl _ _
  -- line 7c
  obtain ⟨p8, o8, n8⟩ := exec_passBy σ 0 tape M (-1) s7 o7
  refine ⟨?_, o8, by rw [n8, n7, n6, n5, n4, n3, n2, n1]⟩
  rw [p8, p7, p6, p5, p4, p3, p2, p1, p0]
  simp only [Pseudocode.run, Pseudocode.line7_inverse, Pseudocode.line6_I3,
    Pseudocode.line5_pass2, Pseudocode.line4_I2, Pseudocode.line3_pass1, Pseudocode.line2_I1]
  push_cast
  rfl

end Formalization70KaplanEsa26Cataly.Analysis.MachineProof
