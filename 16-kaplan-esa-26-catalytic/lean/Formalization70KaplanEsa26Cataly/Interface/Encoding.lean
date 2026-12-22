import Formalization70KaplanEsa26Cataly.Model.Program

/-!
# Encoding: specification-side views of Algorithm 1

Every lemma in this file is `rfl`, except `finalState_eq`, which is proved by
rewriting with `rfl` lemmas only. The file names the pieces of
`Model/Program.lean` that the correctness proofs in `Analysis/` need to talk about.
It proves nothing about the paper.

## Class indirection

There is nothing to collapse. `Model/Operations.lean` declares a project-local
currency `Op` (`pass`, `read`, `ring`), and every wrapper is a direct
`Charged.op Op.… (value)`. No arlib operation class such as `StdOp` or `Cell`
appears between the program and its tally. To compute the value of a wrapper,
unfold it and use `Charged.val_op` (for example
`simp only [Model.Operations.addMulPow, Charged.val_op]`). No per-operation lemma is
stated here.

## Views of a run

`State n k q` is a plain structure with a catalytic memory and a regular
workspace, and no field is sealed. The only opaque part is the `Charged` wrapper,
and `Charged.val` is noncomputable. The views below are `noncomputable` for that
reason, and so that no line of an algorithm can call them.

* `finalState n k q σ τ` is the state after the eight phases of `algorithm1`.
  `run_val_out`, `run_val_cat` and `run_val_passes` read the three fields of
  `(run n k q σ τ).val` off it.
* `finalState_eq` splits it into the phases of Algorithm 1, in transcript order:
  - line 2: `itemsView I1` (∀ i, `I_1^i`);
  - line 3: `passView 1` (1st pass);
  - line 4: `itemsView I2` (∀ i, `I_2^i`);
  - line 5: `passView (-1)` (2nd pass);
  - line 6: `itemsView I3` (∀ i, `I_3^i`);
  - line 7a: `passView 1` (3rd pass, the inverse of the 2nd);
  - line 7b: `itemsView U` (∀ i, `U^i`);
  - line 7c: `passView (-1)` (4th pass, the inverse of the 1st).
  `runPhases_val_nil` and `runPhases_val_cons` are the phase-list recursion it is
  built from.
  This matches the `algorithmTranscript` of the restatement step for step.
* `passView δ σ s` is a forward scan as a pure state map. `passView_nil` and
  `passView_cons` give its recursion. Each step is
  `writeCat s (x, 0) (s.cat (x, 0) + δ)`, which is what the scan invariant
  (`pass_spec`) is proved against.
* `I1Body`, `I2Body`, `I3Body` and `UBody` are the inner-loop bodies of the
  per-item programs, copied from `Model/Program.lean`. The `rfl` lemmas `I1_eq`,
  `I2_val`, `I3_eq` and `U_eq` tie each copy to the model, so a drift in `Model/`
  breaks this file instead of silently changing a proof's subject. `I1Step`,
  `I2Step`, `I3Step` and `UStep` are their values as pure state maps, and
  `I2Tail` is `I_2`'s final line `r_o ← r_o + r_i^k`.

Turning a `Charged.foldl` whose bodies have these values into `List.foldl` takes
induction. That is a claim, not an `rfl`, so it belongs in
`Interface/ProgramModel.lean`.

## Frame lemmas

`readOut`, `writeOut`, `writeCat`, `setCounters` and `initState` commute in the
expected way, definitionally. These are `@[simp]`.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Interface

open Arlib.Computation
open Formalization70KaplanEsa26Cataly.Model.Operations
open Formalization70KaplanEsa26Cataly.Program

variable {n k q : ℕ}

/-! ## Frame lemmas for register access -/

@[simp] theorem cat_writeOut (s : State n k q) (v : ZMod q) :
    (writeOut s v).cat = s.cat := rfl

@[simp] theorem readOut_writeOut (s : State n k q) (v : ZMod q) :
    readOut (writeOut s v) = v := rfl

@[simp] theorem cat_writeCat (s : State n k q) (p : CatReg n k) (v : ZMod q) :
    (writeCat s p v).cat = Function.update s.cat p v := rfl

@[simp] theorem readOut_writeCat (s : State n k q) (p : CatReg n k) (v : ZMod q) :
    readOut (writeCat s p v) = readOut s := rfl

@[simp] theorem cat_setCounters (i : Fin n) (j : ℕ) (s : State n k q) :
    (setCounters i j s).cat = s.cat := rfl

@[simp] theorem readOut_setCounters (i : Fin n) (j : ℕ) (s : State n k q) :
    readOut (setCounters i j s) = readOut s := rfl

@[simp] theorem cat_initState (τ : CatMem n k q) : (initState τ).cat = τ := rfl

@[simp] theorem readOut_initState (τ : CatMem n k q) : readOut (initState τ) = 0 := rfl

/-! ## Passes -/

/-- A forward pass with increment `δ`, as a pure state map: the value of the scan
that `runPhase σ (.pass (passStep δ))` performs after its `beginPass`. -/
noncomputable def passView (δ : ZMod q) (σ : List (Fin n)) (s : State n k q) :
    State n k q :=
  (Charged.foldl (fun s x => do
      let x ← readItem x
      passStep δ x s) σ s).val

@[simp] theorem passView_nil (δ : ZMod q) (s : State n k q) :
    passView δ [] s = s := rfl

/-- One step of a pass on item `x`: `r_x ← r_x + δ`, then the rest of the stream. -/
@[simp] theorem passView_cons (δ : ZMod q) (x : Fin n) (σ : List (Fin n))
    (s : State n k q) :
    passView δ (x :: σ) s = passView δ σ (writeCat s (x, 0) (s.cat (x, 0) + δ)) := rfl

theorem runPhase_pass_val (δ : ZMod q) (σ : List (Fin n)) (s : State n k q) :
    (runPhase σ (.pass (passStep δ)) s).val = passView δ σ s := rfl

/-! ## Offline item loops -/

/-- An offline phase `∀ i ∈ [n], run body i`, as a pure state map. -/
noncomputable def itemsView (body : Fin n → State n k q → Prog (State n k q))
    (s : State n k q) : State n k q :=
  (forEachItem body s).val

theorem runPhase_offline_val (σ : List (Fin n))
    (body : Fin n → State n k q → Prog (State n k q)) (s : State n k q) :
    (runPhase σ (.offline (forEachItem body)) s).val = itemsView body s := rfl

/-! ## Inner-loop bodies of the powering programs -/

/-- Inner body of `I_1^i` at paper index `j.val + 1`. -/
noncomputable def I1Body (i : Fin n) (j : Fin k) (s : State n k q) : Prog (State n k q) := do
  let s := setCounters i (j.val + 1) s
  let o ← addMulPow (readOut s) (coeff q k (j.val + 1)) (s.cat (i, j.succ))
    (s.cat (i, 0)) (j.val + 1)
  pure (writeOut s o)

/-- Value of `I1Body`: `r_o ← r_o + c_j · r_{i,j} · r_i^j`, counters set to `(i, j)`. -/
noncomputable def I1Step (i : Fin n) (j : Fin k) (s : State n k q) : State n k q :=
  writeOut (setCounters i (j.val + 1) s)
    (readOut s + coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1))

theorem I1_eq (i : Fin n) (s : State n k q) : I1 i s = forEachAux (I1Body i) s := rfl

@[simp] theorem val_I1Body (i : Fin n) (j : Fin k) (s : State n k q) :
    (I1Body i j s).val = I1Step i j s := rfl

/-- Inner body of `I_2^i` at paper index `j.val + 1`. -/
noncomputable def I2Body (i : Fin n) (j : Fin k) (s : State n k q) : Prog (State n k q) := do
  let s := setCounters i (j.val + 1) s
  let v ← subPow (s.cat (i, j.succ)) (s.cat (i, 0)) (k - (j.val + 1))
  pure (writeCat s (i, j.succ) v)

/-- Value of `I2Body`: `r_{i,j} ← r_{i,j} − r_i^{k−j}`, counters set to `(i, j)`. -/
noncomputable def I2Step (i : Fin n) (j : Fin k) (s : State n k q) : State n k q :=
  writeCat (setCounters i (j.val + 1) s) (i, j.succ)
    (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))

/-- `I_2^i`'s last line: `r_o ← r_o + r_i^k`. -/
noncomputable def I2Tail (i : Fin n) (s : State n k q) : State n k q :=
  writeOut s (readOut s + s.cat (i, 0) ^ k)

theorem I2_val (i : Fin n) (s : State n k q) :
    (I2 i s).val = I2Tail i (forEachAux (I2Body i) s).val := rfl

@[simp] theorem val_I2Body (i : Fin n) (j : Fin k) (s : State n k q) :
    (I2Body i j s).val = I2Step i j s := rfl

/-- Inner body of `I_3^i` at paper index `j.val + 1`. -/
noncomputable def I3Body (i : Fin n) (j : Fin k) (s : State n k q) : Prog (State n k q) := do
  let s := setCounters i (j.val + 1) s
  let o ← subMulPow (readOut s) (coeff q k (j.val + 1)) (s.cat (i, j.succ))
    (s.cat (i, 0)) (j.val + 1)
  pure (writeOut s o)

/-- Value of `I3Body`: `r_o ← r_o − c_j · r_{i,j} · r_i^j`, counters set to `(i, j)`. -/
noncomputable def I3Step (i : Fin n) (j : Fin k) (s : State n k q) : State n k q :=
  writeOut (setCounters i (j.val + 1) s)
    (readOut s - coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1))

theorem I3_eq (i : Fin n) (s : State n k q) : I3 i s = forEachAux (I3Body i) s := rfl

@[simp] theorem val_I3Body (i : Fin n) (j : Fin k) (s : State n k q) :
    (I3Body i j s).val = I3Step i j s := rfl

/-- Inner body of `U^i` at paper index `j.val + 1`. -/
noncomputable def UBody (i : Fin n) (j : Fin k) (s : State n k q) : Prog (State n k q) := do
  let s := setCounters i (j.val + 1) s
  let v ← addPow (s.cat (i, j.succ)) (s.cat (i, 0)) (k - (j.val + 1))
  pure (writeCat s (i, j.succ) v)

/-- Value of `UBody`: `r_{i,j} ← r_{i,j} + r_i^{k−j}`, counters set to `(i, j)`. -/
noncomputable def UStep (i : Fin n) (j : Fin k) (s : State n k q) : State n k q :=
  writeCat (setCounters i (j.val + 1) s) (i, j.succ)
    (s.cat (i, j.succ) + s.cat (i, 0) ^ (k - (j.val + 1)))

theorem U_eq (i : Fin n) (s : State n k q) : U i s = forEachAux (UBody i) s := rfl

@[simp] theorem val_UBody (i : Fin n) (j : Fin k) (s : State n k q) :
    (UBody i j s).val = UStep i j s := rfl

/-! ## The run -/

/-- The state of Algorithm 1 after its eight phases (lines 2-7). -/
noncomputable def finalState (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) :
    State n k q :=
  (runPhases σ (algorithm1 n k q) (initState τ)).val

@[simp] theorem run_val_out (σ : List (Fin n)) (τ : CatMem n k q) :
    (run n k q σ τ).val.out = readOut (finalState n k q σ τ) := rfl

@[simp] theorem run_val_cat (σ : List (Fin n)) (τ : CatMem n k q) :
    (run n k q σ τ).val.cat = (finalState n k q σ τ).cat := rfl

@[simp] theorem run_val_passes (σ : List (Fin n)) (τ : CatMem n k q) :
    (run n k q σ τ).val.passes = passCount (algorithm1 n k q) := rfl

theorem runPhases_val_nil (σ : List (Fin n)) (s : State n k q) :
    (runPhases σ ([] : List (Phase (State n k q) n)) s).val = s := rfl

theorem runPhases_val_cons (σ : List (Fin n)) (ph : Phase (State n k q) n)
    (ps : List (Phase (State n k q) n)) (s : State n k q) :
    (runPhases σ (ph :: ps) s).val = (runPhases σ ps (runPhase σ ph s).val).val := rfl

/-- **Algorithm 1 phase by phase** (lines 2-7, in transcript order).

This is a definitional unfolding. It is proved by rewriting with the `rfl` lemmas
above only, because a bare `rfl` sends the elaborator's unifier down the wrong
unfolding and times out. -/
theorem finalState_eq (σ : List (Fin n)) (τ : CatMem n k q) :
    finalState n k q σ τ =
      passView (-1) σ                    -- line 7c: 4th pass
        (itemsView U                     -- line 7b: ∀ i, U^i
          (passView 1 σ                  -- line 7a: 3rd pass
            (itemsView I3                -- line 6: ∀ i, I_3^i
              (passView (-1) σ           -- line 5: 2nd pass
                (itemsView I2            -- line 4: ∀ i, I_2^i
                  (passView 1 σ          -- line 3: 1st pass
                    (itemsView I1        -- line 2: ∀ i, I_1^i
                      (initState τ)))))))) := by
  rw [finalState, algorithm1]
  simp only [runPhases_val_cons, runPhases_val_nil, runPhase_pass_val, runPhase_offline_val]

end Formalization70KaplanEsa26Cataly.Interface
