import Formalization8ChechikIcalp26Stre.Model.Program

/-!
# Reading the streaming assignment

* prelim.tex 18–23 and intro.tex 3–5 → `edgeView` names the endpoint pair
  passed to each update by `Program.scan`. The order of the tape is unchanged.
* alg.tex 19–36,134–136,158–160 → `partialView` reads the same table before
  and after preprocessing and each ColorExtend call. A missing entry reads
  as uncolored here, so table length still matters at completion.
* alg.tex 38–41 and intro.tex 26–28 → `phaseResult` is the table handed to
  `Program.output` after the outer phases. Its answer-side decoder `decode`
  accepts only a complete table of the requested length. The palette and
  adjacency tests belong to `Success`.

`Work` already uses the concrete `Op` and `Cell` types. The two scope rules
below only project values, leaving the resource observations on the program.
-/

set_option autoImplicit false

namespace Formalization8ChechikIcalp26Stre.Interface

open Model.Operations Program

@[simp] theorem val_live {α β : Type} [Encoding α] (x : α) (body : Work β) :
    (live x body).val = body.val := rfl

@[simp] theorem val_stage {α : Type} [Encoding α] (x : α) :
    (stage x).val = x := rfl

noncomputable def edgeView {n : ℕ} (e : Sym2 (Fin n)) : Edge :=
  ((Sym2.lift ⟨min, min_comm⟩ e).val, (Sym2.lift ⟨max, max_comm⟩ e).val)

@[simp] theorem edgeView_mk {n : ℕ} (v w : Fin n) :
    edgeView s(v, w) = ((min v w).val, (max v w).val) := rfl

noncomputable def partialView {n : ℕ} (φ : Assignment) (v : Fin n) : Option ℕ :=
  φ[v.val]?.join

@[simp] theorem partialView_apply {n : ℕ} (φ : Assignment) (v : Fin n) :
    partialView φ v = φ[v.val]?.join := rfl

/-- The argument to the final output operation, including early failure. -/
noncomputable def phaseResult (D : Access) (n : ℕ) (read : Scanner) : Option Assignment :=
  let Δ := (degree read n).val
  let q := (D.scalar (.extra Δ)).val
  (phases D read (List.replicate n none) Δ q).val

/- The direct reduction
   @[simp] theorem val_color (D : Access) (n : ℕ) (read : Scanner) :
       (color D n read).val = (output n (phaseResult D n read)).val := rfl
   timed out reducing the whole computation. The bridge can use
   `Charged.val_bind` and `val_live` before identifying this argument. -/
@[simp] theorem phaseResult_eq (D : Access) (n : ℕ) (read : Scanner) :
    phaseResult D n read =
      let Δ := (degree read n).val
      (phases D read (List.replicate n none) Δ (D.scalar (.extra Δ)).val).val := rfl

/-- Read only the natural-number table retained on the success branch. -/
noncomputable def tableView (n : ℕ) (data : List ℕ) (v : Fin n) : ℕ :=
  data[v.val]?.getD 0

@[simp] theorem tableView_apply (n : ℕ) (data : List ℕ) (v : Fin n) :
    tableView n data v = data[v.val]?.getD 0 := rfl

/-- Failure of a phase, a wrong length, or any uncolored vertex prevents
the table from being returned. In particular, the empty table passes at n = 0. -/
noncomputable def decode (n : ℕ) : Option Assignment → Answer n
  | none => none
  | some a =>
    if a.length == n && a.all Option.isSome then
      some (tableView n (a.map fun c => c.getD 0))
    else none

@[simp] theorem decode_none (n : ℕ) : decode n none = none := rfl

@[simp] theorem decode_some (n : ℕ) (a : Assignment) :
    decode n (some a) =
      if a.length == n && a.all Option.isSome then
        some (tableView n (a.map fun c => c.getD 0))
      else none := rfl

end Formalization8ChechikIcalp26Stre.Interface
