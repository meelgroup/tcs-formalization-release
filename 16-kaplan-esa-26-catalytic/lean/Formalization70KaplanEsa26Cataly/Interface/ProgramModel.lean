import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Operations
import Arlib.Computation.Charged

/-!
# The program and the model are the same algorithm

`Formalization70KaplanEsa26Cataly.Model.Program` is what the paper's claims are about: a charged
computation whose state is sealed and whose cost is an operator applied to it.
`Formalization70KaplanEsa26Cataly.Interface.Pseudocode` is the same algorithm as mathematics for the
answer/output object the correctness theorem measures. Time and space stay over
`Formalization70KaplanEsa26Cataly.Model.Program`; this file is only the transport for correctness.

It is a ladder. Each theorem below is proved from the ones above it, and
`bridge_run` is the top: it is the one lemma the analysis rewrites
through, and the only one anything outside this file should need.

Every rung is proved. The loop rungs share one list induction, `bridge_foldl_list`
(`Charged.foldl` against `List.foldl`); the per-step squares are definitional, because the
counters written by `setCounters` are invisible in `(cat, r_o)`.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly

/-- The program's hard-wired constant c_j and the pseudocode's restated copy are the same element of ZMod q. Both bodies are `(-1)^j * (k.choose j : ZMod q)`, so this is `rfl`. -/
theorem bridge_coeff (q k j : ℕ) : Formalization70KaplanEsa26Cataly.Program.coeff q k j = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.coeff q k j := by
  rfl

/-- Algorithm 1 line 1. Projecting the program's initial state (catalytic memory τ, r_o = 0, counters 0) to (cat, r_o) gives the pseudocode's initial state. The proof is `rfl`. -/
theorem bridge_initState {n k q : ℕ} (τ : Formalization70KaplanEsa26Cataly.CatMem n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.initState τ).cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.initState τ)⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.initState τ := by
  rfl

/-- INTERNAL: one list induction serving every loop rung. A `Charged.foldl` whose body
projects to a pure (cat, r_o) step projects to the `List.foldl` of those steps. Both
`Program.forEachAux`/`forEachItem` and their pseudocode copies are folds over `List.finRange`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:244-256 -/
theorem bridge_foldl_list {n k q : ℕ} {ι : Type}
    (body : ι → Formalization70KaplanEsa26Cataly.State n k q → Formalization70KaplanEsa26Cataly.Model.Operations.Prog (Formalization70KaplanEsa26Cataly.State n k q))
    (pbody : ι → Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q → Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q)
    (h : ∀ (j : ι) (s : Formalization70KaplanEsa26Cataly.State n k q), (⟨(body j s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (body j s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = pbody j ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩)
    (l : List ι) (s : Formalization70KaplanEsa26Cataly.State n k q) :
    (⟨(Arlib.Computation.Charged.foldl (fun s j => body j s) l s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Arlib.Computation.Charged.foldl (fun s j => body j s) l s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = l.foldl (fun s j => pbody j s) ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [Arlib.Computation.Charged.val_foldl_cons, List.foldl_cons, ← h]
    exact ih _

/-- For any increment δ, a forward pass of the charged program, projected to (cat, r_o), is the pseudocode's `List.foldl` pass. The proof is induction on σ generalizing s, using `passView_nil`/`passView_cons` and `cat_writeCat`/`readOut_writeCat`. -/
theorem bridge_pass {n k q : ℕ} (δ : ZMod q) (σ : List (Fin n)) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Interface.passView δ σ s).cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Interface.passView δ σ s)⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.pass δ σ ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  induction σ generalizing s with
  | nil => rfl
  | cons x σ ih =>
    rw [Interface.passView_cons, ih]
    rfl

/-- If each charged inner-loop body projects to a pure (cat, r_o) step, then the charged `for j = 1..k` loop projects to the pseudocode's `List.foldl` loop. The proof is induction on `List.finRange k` generalizing s. It needs `Charged.foldl` to unfold on `[]` and `::` under `.val`; whether arlib already has a `Charged.val_foldl` lemma for this is unconfirmed. -/
theorem bridge_forEachAux {n k q : ℕ} (body : Fin k → Formalization70KaplanEsa26Cataly.State n k q → Formalization70KaplanEsa26Cataly.Model.Operations.Prog (Formalization70KaplanEsa26Cataly.State n k q)) (pbody : Fin k → Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q → Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) (h : ∀ (j : Fin k) (s : Formalization70KaplanEsa26Cataly.State n k q), (⟨(body j s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (body j s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = pbody j ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.forEachAux body s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.forEachAux body s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.forEachAux pbody ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  exact bridge_foldl_list body pbody h (List.finRange k) s

/-- If each per-item charged program projects to a pure (cat, r_o) map, then the sequential `∀ i ∈ [n]` loop of the program projects to the pseudocode's item loop. The proof is the same `Charged.foldl` induction as `bridge_forEachAux`, over `List.finRange n`. -/
theorem bridge_forEachItem {n k q : ℕ} (body : Fin n → Formalization70KaplanEsa26Cataly.State n k q → Formalization70KaplanEsa26Cataly.Model.Operations.Prog (Formalization70KaplanEsa26Cataly.State n k q)) (pbody : Fin n → Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q → Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) (h : ∀ (i : Fin n) (s : Formalization70KaplanEsa26Cataly.State n k q), (⟨(body i s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (body i s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = pbody i ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.forEachItem body s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.forEachItem body s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.forEachItem pbody ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  exact bridge_foldl_list body pbody h (List.finRange n) s

/-- The charged I_1^i, projected to (cat, r_o), is the pseudocode's `powI1 i`. Rewrite with `I1_eq` and apply `bridge_forEachAux`. The per-step side goal follows from `val_I1Body`/`I1Step`, because `setCounters` touches neither cat nor r_o, together with `bridge_coeff`. -/
theorem bridge_I1 {n k q : ℕ} (i : Fin n) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.I1 i s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.I1 i s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.powI1 i ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  rw [Interface.I1_eq]
  exact bridge_forEachAux _ _ (fun j t => rfl) s

/-- The charged I_2^i, projected to (cat, r_o), is the pseudocode's `powI2 i`. Rewrite with `I2_val`, apply `bridge_forEachAux` to the inner loop (`val_I2Body`/`I2Step`), then close the `I2Tail` line r_o += r_i^k by unfolding. -/
theorem bridge_I2 {n k q : ℕ} (i : Fin n) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.I2 i s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.I2 i s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.powI2 i ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  rw [Interface.I2_val]
  have hloop := bridge_forEachAux (Interface.I2Body i)
    (fun j s => Formalization70KaplanEsa26Cataly.Interface.Pseudocode.setCat s (i, j.succ)
      (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) (fun j t => rfl) s
  unfold Formalization70KaplanEsa26Cataly.Interface.Pseudocode.powI2
  rw [← hloop]
  rfl

/-- The charged I_3^i, projected to (cat, r_o), is the pseudocode's `powI3 i`. The proof follows `bridge_I1`, via `I3_eq`, `val_I3Body` and `bridge_coeff`. -/
theorem bridge_I3 {n k q : ℕ} (i : Fin n) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.I3 i s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.I3 i s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.powI3 i ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  rw [Interface.I3_eq]
  exact bridge_forEachAux _ _ (fun j t => rfl) s

/-- The charged uncompute loop U^i, projected to (cat, r_o), is the pseudocode's `uncompute i`. The proof is `U_eq`, then `bridge_forEachAux` with `val_UBody`/`UStep`. -/
theorem bridge_U {n k q : ℕ} (i : Fin n) (s : Formalization70KaplanEsa26Cataly.State n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.U i s).val.cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Program.U i s).val⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.uncompute i ⟨s.cat, Formalization70KaplanEsa26Cataly.Program.readOut s⟩ := by
  rw [Interface.U_eq]
  exact bridge_forEachAux _ _ (fun j t => rfl) s

/-- The program's state after its eight phases, projected to (cat, r_o), is the pseudocode's run. Rewrite with `finalState_eq` and unfold `itemsView` and the pseudocode's line functions. Then push the projection inward one phase at a time: the pass rung for each pass, and the item-loop rung with the matching per-item rung for each offline phase, ending at the initial-state rung. -/
theorem bridge_finalState {n k q : ℕ} (σ : List (Fin n)) (τ : Formalization70KaplanEsa26Cataly.CatMem n k q) : (⟨(Formalization70KaplanEsa26Cataly.Interface.finalState n k q σ τ).cat, Formalization70KaplanEsa26Cataly.Program.readOut (Formalization70KaplanEsa26Cataly.Interface.finalState n k q σ τ)⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.run n k q σ τ := by
  rw [Interface.finalState_eq]
  simp only [Interface.Pseudocode.run, Interface.Pseudocode.line7_inverse,
    Interface.Pseudocode.line6_I3, Interface.Pseudocode.line5_pass2,
    Interface.Pseudocode.line4_I2, Interface.Pseudocode.line3_pass1,
    Interface.Pseudocode.line2_I1]
  -- line 7c: 4th pass
  rw [bridge_pass]; congr 1
  -- line 7b: ∀ i, U^i
  rw [Interface.itemsView, bridge_forEachItem _ _ bridge_U]; congr 1
  -- line 7a: 3rd pass
  rw [bridge_pass]; congr 1
  -- line 6: ∀ i, I_3^i
  rw [Interface.itemsView, bridge_forEachItem _ _ bridge_I3]; congr 1
  -- line 5: 2nd pass
  rw [bridge_pass]; congr 1
  -- line 4: ∀ i, I_2^i
  rw [Interface.itemsView, bridge_forEachItem _ _ bridge_I2]; congr 1
  -- line 3: 1st pass
  rw [bridge_pass]; congr 1
  -- line 2: ∀ i, I_1^i
  rw [Interface.itemsView, bridge_forEachItem _ _ bridge_I1, bridge_initState τ]

/-- The answer of the charged Algorithm 1 (final catalytic memory and returned r_o) equals the pseudocode's run, for every n, k, q, σ and τ, with no hypothesis. `passes` is left out on purpose: it is a resource claim about Model/Program. The proof is `run_val_cat`, `run_val_out`, then `bridge_finalState`. -/
theorem bridge_run {n k q : ℕ} (σ : List (Fin n)) (τ : Formalization70KaplanEsa26Cataly.CatMem n k q) : (⟨(Formalization70KaplanEsa26Cataly.Program.run n k q σ τ).val.cat, (Formalization70KaplanEsa26Cataly.Program.run n k q σ τ).val.out⟩ : Formalization70KaplanEsa26Cataly.Interface.Pseudocode.PState n k q) = Formalization70KaplanEsa26Cataly.Interface.Pseudocode.run n k q σ τ := by
  rw [Interface.run_val_cat, Interface.run_val_out]
  exact bridge_finalState σ τ

end Formalization70KaplanEsa26Cataly

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · all eleven rungs plus `bridge_foldl_list`; `bridge_run` axioms: propext, Quot.sound
-/
