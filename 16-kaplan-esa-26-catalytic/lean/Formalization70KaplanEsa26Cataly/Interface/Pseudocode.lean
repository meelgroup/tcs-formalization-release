import Formalization70KaplanEsa26Cataly.Model.Prelude

/-!
# Pseudocode: Algorithm 1 as pure mathematics

Source: `Catalytic-Streaming-Final-Version.tex`, Algorithm 1 "4-Pass `F_k` Computation"
(:244-256), the per-item powering programs `I_1, I_2, I_3` of Algorithm 2 (Appendix A,
:931-955), and the proof of Theorem `thm:calculating F_k` (:232-242).

This file writes Algorithm 1 as a composition of pure state maps
`PState n k q → PState n k q`. A `PState` holds exactly what the answer of the algorithm
consists of: the catalytic memory `cat` (all `n·(k+1)` registers) and the output
register `out` (`r_o`). `Pseudocode.run n k q σ τ` is the state at the end of the run,
and its two fields are the answer: `out` is the returned `r_o` (line 8), and `cat` is the
final catalytic memory that the restoration claim is about.

There is no pass counter, register counter or cost field here. Passes, register counts
and charged operations are properties of `Model/Program.lean` (`Program.passCount`,
`Fintype.card RegReg`, the `Charged` tally) and stay there.

## Why there are two definitions

`Program.run` (in `Model/Program.lean`) is a `Charged Op Cell` computation. Every
register assignment is wrapped in a charged `Op.ring`, every pass in a charged
`Op.pass` and every stream symbol in a charged `Op.read`; its loops are
`Charged.foldl`, not `List.foldl`; its value is reached only through
`Charged.val`; and its state threads the regular workspace including the two loop
counters `item` and `inner`, which are control state that no part of the answer depends
on. That shape is right for the resource claims (passes are counted off the same
phase list and tally that is executed) and wrong for the correctness argument, which
wants Mathlib's `List.foldl`, `Function.update` and `Finset.sum` lemmas directly.

This file is the same algorithm with the charging and the control counters removed:
the loops are `List.foldl` over `List.finRange`, every assignment is the bare `ZMod q`
expression, and the state is `(cat, out)`. The bridge (next pass) proves that the
projection of `(Program.run n k q σ τ).val` to `(out, cat)` agrees with
`Pseudocode.run n k q σ τ`; that is where `Charged.foldl` is turned into `List.foldl`
by induction. `Analysis/` then proves the paper's correctness claims about
`Pseudocode.run`.

The usual reason for this split — a sealed ordered container on the program side and a
`Finset` on the specification side, so that the analysis compares sets rather than
histories — does **not** arise here: Algorithm 1 has no container. Its only data are
the register file `CatReg n k → ZMod q` and `r_o`, which are already extensional
functions on both sides. The item loops are kept sequential (`List.finRange n`) here
as in the program, because that is the order the program executes; the analysis
converts them to the `Finset` sum `∑ i : Fin n` by the offline-loop decomposition
lemma (disjoint slots, additive `r_o`). Nothing in the correctness argument depends on
a representation that `Finset` would quotient away, so this interface is possible.

## Correspondence ledger

Restatement `algorithmTranscript` step → pseudocode declaration → program declaration
it bridges to (`Formalization70KaplanEsa26Cataly.Program.*`):

* **Alg 1 line 1** (Initial State: `r_o = 0`, `r_i = τ_i`, `r_j^i = τ_j^i`,
  `c_i = (-1)^i C(k,i)`) → `initState τ` (`cat = τ`, `out = 0`) and the hard-wired
  constant `coeff q k j` → `Program.initState τ` (which also zeroes the two loop
  counters, dropped here) and `Program.coeff`. The paper indexes `c` by `i ∈ [n]`;
  `c_j` is defined for `j ∈ [k]` (:928), and that is what `coeff` takes.
* **Alg 1 line 2 / Alg 2 line 1** (`∀ i ∈ [n]`, run `I_1^i`) → `line2_I1`
  `= forEachItem powI1` → `Program.Phase.offline (Program.forEachItem Program.I1)`,
  first entry of `Program.algorithm1`.
* **Alg 1 line 3** (1st pass, `r_{x_ℓ} ← r_{x_ℓ} + 1`) → `line3_pass1 σ = pass 1 σ`
  → `Program.Phase.pass (Program.passStep 1)`.
* **Alg 1 line 4 / Alg 2 lines 3-4** (`∀ i`, run `I_2^i`) → `line4_I2`
  `= forEachItem powI2` → `Program.Phase.offline (Program.forEachItem Program.I2)`.
* **Alg 1 line 5** (2nd pass, `r_{x_ℓ} ← r_{x_ℓ} − 1`) → `line5_pass2 σ = pass (-1) σ`
  → `Program.Phase.pass (Program.passStep (-1))`.
* **Alg 1 line 6 / Alg 2 line 6** (`∀ i`, run `I_3^i`) → `line6_I3`
  `= forEachItem powI3` → `Program.Phase.offline (Program.forEachItem Program.I3)`.
* **Alg 1 line 7** ("Execute the inverse of every operation in reverse order without
  changing `r_o` using two more passes to restore `r_1,…,r_n`") → `line7_inverse σ`
  `= pass (-1) σ ∘ forEachItem uncompute ∘ pass 1 σ` → the last three entries of
  `Program.algorithm1`: `Program.Phase.pass (Program.passStep 1)`,
  `Program.Phase.offline (Program.forEachItem Program.U)`,
  `Program.Phase.pass (Program.passStep (-1))`.
* **Alg 1 line 8** (Return `r_o`) → `run`, whose `out` field is the returned value and
  whose `cat` field is the final catalytic memory → the final `pure` of `Program.run`
  (fields `RunResult.out` and `RunResult.cat`; `RunResult.passes` has no counterpart
  here by design).

Register names: slot `(i, 0)` is the paper's `r_i` (role of `r` in the Powering
Lemma); slot `(i, j.succ)` for `j : Fin k` is `r_{i,j+1}` (written `r_{j+1}^i` in
Algorithm 1, and `r_{j+1}` in Algorithm 2, which reuses `i` as its inner index);
`PState.out` is `r_o`.

`MODEL:` gaps found — none. `Model/Program.lean` transcribes every step above, in the
transcript's order, with the same expressions. The decisions it makes, which this file
makes identically and which are disclosed in `Model/Program.lean` and
`Model/Theorem.lean`, are:

* **Line 7 by forward scans.** Read literally, line 7 scans the stream backward, which
  the streaming model (:136) does not allow. Pass steps are pointwise additions to base
  registers and commute, so the forward scans `pass 1 σ` (3rd pass, inverse of the
  2nd) and `pass (-1) σ` (4th pass, inverse of the 1st) have the effect of the
  reversed ones. The order pass 3 → `uncompute` → pass 4 is forced: `uncompute` must
  read `r_i = τ_i + f_i`, the value `I_2` read. The inverses of `I_3`, of `I_2`'s
  `r_o` line and of `I_1` write only `r_o` and are omitted, as "without changing
  `r_o`" says.
* **Inner order of `uncompute`.** The literal reverse order would run `j = k, …, 1`;
  here (and in `Program.U`) it runs `j = 1, …, k`. The iterations write the disjoint
  slots `(i, j)` and read only those and `(i, 0)`, so the order is immaterial; this is a
  proof fact, not an assumption.
* **Sequential item loops.** "`∀ i ∈ [n]`, run `I_t^i`" (parallel in the paper) is a
  sequential `List.foldl` over `List.finRange n`. The per-item programs write disjoint
  catalytic slots and change `r_o` additively; that the order is immaterial is an
  `Analysis/` lemma.
* **Inner loops** range over `j : Fin k`, standing for the paper's index
  `j.val + 1 ∈ [1..k]`; the slot written is `(i, j.succ)`, never slot `0`, and the
  exponent `k − (j.val + 1)` never truncates.
* **Ring expressions as single assignments.** `c_j · r_{i,j} · r_i^j` and
  `r_i^{k−j}` are evaluated as one `ZMod q` expression; temporaries are not modelled
  (disclosed in `Model/Prelude.lean`).

The program additionally threads the loop counters `item`, `inner` (via
`Program.setCounters`). They are written but never read by any assignment, so dropping
them changes no `cat` or `out` value; the bridge must show exactly this.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Interface.Pseudocode

noncomputable section

variable {n k q : ℕ}

/-! ## State and register access -/

/-- The state of Algorithm 1 as far as its answer is concerned: the catalytic memory
(`n·(k+1)` registers) and the output register `r_o`. The loop counters of the
program's regular workspace are control state and are not part of it. -/
structure PState (n k q : ℕ) where
  /-- Catalytic memory: `cat (i, 0) = r_i`, `cat (i, j.succ) = r_{i,j+1}`. -/
  cat : CatMem n k q
  /-- The output register `r_o`. -/
  out : ZMod q

/-- The hard-wired constant `c_j = (-1)^j · C(k, j)` cast into `ZMod q` (Appendix A :928).
Same definition as `Program.coeff`; it is restated so that this file does not depend on
the charged program. -/
def coeff (q k j : ℕ) : ZMod q := (-1) ^ j * (k.choose j : ZMod q)

/-- Assign the catalytic register `p`. -/
def setCat (s : PState n k q) (p : CatReg n k) (v : ZMod q) : PState n k q :=
  { s with cat := Function.update s.cat p v }

/-- Assign the output register `r_o`. -/
def setOut (s : PState n k q) (v : ZMod q) : PState n k q :=
  { s with out := v }

/-! ## Line 1: initial state -/

/-- Algorithm 1 line 1. The catalytic registers hold the arbitrary initial contents `τ`
(`τ (i, 0) = τ_i`, `τ (i, j) = τ_{i,j}`), and the algorithm sets `r_o := 0`. -/
def initState (τ : CatMem n k q) : PState n k q :=
  ⟨τ, 0⟩

/-! ## Loops -/

/-- `∀ i ∈ [n], run body i`, executed sequentially for `i = 0, …, n-1`. -/
def forEachItem (body : Fin n → PState n k q → PState n k q) (s : PState n k q) :
    PState n k q :=
  (List.finRange n).foldl (fun s i => body i s) s

/-- `for j = 1 to k do body`, with `j : Fin k` standing for the paper's `j.val + 1`. -/
def forEachAux (body : Fin k → PState n k q → PState n k q) (s : PState n k q) :
    PState n k q :=
  (List.finRange k).foldl (fun s j => body j s) s

/-! ## The per-item powering programs (Algorithm 2, instantiated on item `i`) -/

/-- `I_1^i` (Algorithm 2 line 1): for `j = 1..k`, `r_o ← r_o + c_j · r_{i,j} · r_i^j`. -/
def powI1 (i : Fin n) (s : PState n k q) : PState n k q :=
  forEachAux (fun j s =>
    setOut s (s.out + coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1)))
    s

/-- `I_2^i` (Algorithm 2 lines 3-4): for `j = 1..k`, `r_{i,j} ← r_{i,j} − r_i^{k−j}`;
then `r_o ← r_o + r_i^k`. -/
def powI2 (i : Fin n) (s : PState n k q) : PState n k q :=
  let s := forEachAux (fun j s =>
    setCat s (i, j.succ) (s.cat (i, j.succ) - s.cat (i, 0) ^ (k - (j.val + 1)))) s
  setOut s (s.out + s.cat (i, 0) ^ k)

/-- `I_3^i` (Algorithm 2 line 6): for `j = 1..k`, `r_o ← r_o − c_j · r_{i,j} · r_i^j`. -/
def powI3 (i : Fin n) (s : PState n k q) : PState n k q :=
  forEachAux (fun j s =>
    setOut s (s.out - coeff q k (j.val + 1) * s.cat (i, j.succ) * s.cat (i, 0) ^ (j.val + 1)))
    s

/-- `U^i`, the catalytic part of the inverse of `I_2^i` (Algorithm 1 line 7): for
`j = 1..k`, `r_{i,j} ← r_{i,j} + r_i^{k−j}`. It writes neither `r_o` nor `r_i`. -/
def uncompute (i : Fin n) (s : PState n k q) : PState n k q :=
  forEachAux (fun j s =>
    setCat s (i, j.succ) (s.cat (i, j.succ) + s.cat (i, 0) ^ (k - (j.val + 1)))) s

/-! ## Passes -/

/-- One step of a pass on the current stream item `x`: `r_x ← r_x + δ`. It sees only
`x` and writes only slot `(x, 0)`. -/
def passStep (δ : ZMod q) (x : Fin n) (s : PState n k q) : PState n k q :=
  setCat s (x, 0) (s.cat (x, 0) + δ)

/-- One forward sequential scan of the stream `σ = x_1, …, x_m`, applying `passStep δ`
to each item in order (Definition :136). -/
def pass (δ : ZMod q) (σ : List (Fin n)) (s : PState n k q) : PState n k q :=
  σ.foldl (fun s x => passStep δ x s) s

/-! ## Algorithm 1, one function per transcript step -/

/-- Line 2: `∀ i ∈ [n]`, run `I_1^i`. -/
def line2_I1 (s : PState n k q) : PState n k q :=
  forEachItem powI1 s

/-- Line 3: 1st pass, `r_{x_ℓ} ← r_{x_ℓ} + 1`. -/
def line3_pass1 (σ : List (Fin n)) (s : PState n k q) : PState n k q :=
  pass 1 σ s

/-- Line 4: `∀ i ∈ [n]`, run `I_2^i`. -/
def line4_I2 (s : PState n k q) : PState n k q :=
  forEachItem powI2 s

/-- Line 5: 2nd pass, `r_{x_ℓ} ← r_{x_ℓ} − 1`. -/
def line5_pass2 (σ : List (Fin n)) (s : PState n k q) : PState n k q :=
  pass (-1) σ s

/-- Line 6: `∀ i ∈ [n]`, run `I_3^i`. -/
def line6_I3 (s : PState n k q) : PState n k q :=
  forEachItem powI3 s

/-- Line 7: the inverse phase, without changing `r_o`. Realised as the 3rd pass
(forward, `+1`, inverse of the 2nd), then `∀ i`, `U^i`, then the 4th pass (forward,
`−1`, inverse of the 1st). The forward scans replace the literal reverse-order scans;
pass steps are pointwise additions and commute. The order pass 3 → `U` → pass 4 is
forced, since `U^i` must read `r_i = τ_i + f_i`. -/
def line7_inverse (σ : List (Fin n)) (s : PState n k q) : PState n k q :=
  pass (-1) σ (forEachItem uncompute (pass 1 σ s))

/-- **Algorithm 1** (lines 1-8). From the arbitrary catalytic contents `τ` and the
stream `σ`, the final state; its `out` is the returned `r_o` (line 8) and its `cat` is
the complete final catalytic memory. -/
def run (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) : PState n k q :=
  line7_inverse σ (line6_I3 (line5_pass2 σ (line4_I2 (line3_pass1 σ (line2_I1 (initState τ))))))

end

end Formalization70KaplanEsa26Cataly.Interface.Pseudocode
