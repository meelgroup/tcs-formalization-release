import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Formalization7KrapivinSat26Cnf.Analysis.PartsCeil
import Formalization7KrapivinSat26Cnf.Analysis.PartSizeCeil
import Formalization7KrapivinSat26Cnf.Analysis.CeilSqrtCeil
import Formalization7KrapivinSat26Cnf.Analysis.CeilCbrtCeil
import Formalization7KrapivinSat26Cnf.Analysis.PEGuard
import Formalization7KrapivinSat26Cnf.Analysis.AMOIndGuard
import Formalization7KrapivinSat26Cnf.Analysis.GPE2Guard
import Formalization7KrapivinSat26Cnf.Analysis.EdgeCapacity
import Formalization7KrapivinSat26Cnf.Analysis.MECorrect
import Formalization7KrapivinSat26Cnf.Analysis.MEPropComplete
import Formalization7KrapivinSat26Cnf.Analysis.MEClauseCount
import Formalization7KrapivinSat26Cnf.Analysis.MEAuxCount

/-!
# `thm:am1` — the multipartite encoding of `AtMostOne`

Paper (main.tex:195-197): *There exists a propagation-complete encoding for the
`AtMostOne(x_1, …, x_n)` constraint using `2n + 2√(2n) + O(n^{1/3})` clauses and
`√(2n) + O(n^{1/3})` auxiliary variables.*

The paper's proof (main.tex:354-366) exhibits the multipartite encoding `ME_n`;
this file states the claims about that concrete construction `Program.ME n`
(`Model/Program.lean`) and then the paper's existential sentence.

## Headline parts (milestones)

* M2 `multipartite_correct` — `ME_n` encodes `AtMostOne_n`, for every `n`
  (main.tex:361, both directions).
* M3 `multipartite_propComplete` — `ME_n` is propagation complete in the sense of
  main.tex:271-277, for every `n`, over **all** finite sets of input-literal
  assumptions (the paper's proof only treats the case `x_a ⊢₁ ¬x_b`, main.tex:363;
  the remaining cases are a proof obligation, not a narrowing).
* M4 `multipartite_clauses` — clause count `2n + 2√(2n) + O(n^{1/3})`.
* M5 `multipartite_aux` — auxiliary count `√(2n) + O(n^{1/3})`.

M4 and M5 are separate theorems and separate milestones.

**Statement decision (O-notation).** M4 and M5 are stated in the literal two-sided
reading: the *difference* between the count and its main term is
`O(n^{1/3})` as `n → ∞` (`Asymptotics.IsBigO` along `Filter.atTop`, one constant and
one cutoff for all large `n`). This implies the paper's operational upper bound
`count ≤ main term + C·n^{1/3}`, and for `ME_n` it is also true from below (the `2n`
edge clauses and the `2N` per-part projection clauses are distinct, and the number
`N` of used vertices satisfies `C(N, 2) ≥ n`, so `N ≥ √(2n)`).

The only binder of the headline is `n : ℕ` (plus the empty `Prior`). Edge capacity,
the recursion guards, and the correctness, propagation and size facts of `PE`,
`AMOInd`, `GPE2` (lem-amo-indicator and the cited product encodings) are proof
obligations, never hypotheses.

## Program-interpretation obligations

The program computes `p`, `q` and the grid/cube sides with natural-number arithmetic
and guards its recursions with never-taken fallbacks (see `Model/Program.lean`). The
theorems in the first section say that those computations are the paper's real
ceilings (`parts_eq_paper`, `partSize_eq_paper`, `ceilSqrt_eq_paper`,
`ceilCbrt_eq_paper`) and that the paper's branch is always taken (`pe_guard`,
`amoInd_guard`, `gpe2_guard`, `edge_capacity`). They support the faithful reading of
`Program.ME`; they are not part of the paper's claim and do not change it.

## Correspondence ledger

* main.tex:196 "propagation-complete encoding for `AtMostOne(x_1..x_n)`" →
  `multipartite_correct`, `multipartite_propComplete`.
* main.tex:196, 365 "`2n + 2√(2n) + O(∛n)` clauses" → `multipartite_clauses`.
* main.tex:196, 365 "`√(2n) + O(∛n)` auxiliary variables" → `multipartite_aux`.
* main.tex:196 "There exists …" → `exists_propComplete_amo_encoding`.
* main.tex:355 `p := ⌈n^{1/6}⌉ + 1`, `q := ⌈√2·n^{1/3}⌉` → `parts_eq_paper`,
  `partSize_eq_paper`; "`|E(G)| = C(p,2)q² ≥ n`" → `edge_capacity`.
* main.tex:306-310 PE recursion, `p = ⌈√n⌉` → `pe_guard`, `ceilSqrt_eq_paper`;
  appendix/amo_proofs.tex:5 → `amoInd_guard`; main.tex:494 `⌈∛n⌉` → `gpe2_guard`,
  `ceilCbrt_eq_paper`.
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf

open Filter Asymptotics

/-! ## Program-interpretation obligations -/

/-- The program's number of parts is the paper's `p = ⌈n^{1/6}⌉ + 1` (main.tex:355). -/
theorem parts_eq_paper (n : ℕ) :
    Program.parts n = ⌈(n : ℝ) ^ ((1 : ℝ) / 6)⌉₊ + 1 := by
    exact Formalization7KrapivinSat26Cnf.Analysis.parts_eq_paper_proof n

/-- The program's part size is the paper's `q = ⌈√2 · n^{1/3}⌉` (main.tex:355). -/
theorem partSize_eq_paper (n : ℕ) :
    Program.partSize n = ⌈Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
    exact Formalization7KrapivinSat26Cnf.Analysis.partSize_eq_paper_proof n

/-- The program's grid side is the paper's `⌈√m⌉` (main.tex:307,
appendix/amo_proofs.tex:5), including `m = 0`. -/
theorem ceilSqrt_eq_paper (m : ℕ) : Program.ceilSqrt m = ⌈Real.sqrt (m : ℝ)⌉₊ := by
    exact Formalization7KrapivinSat26Cnf.Analysis.ceilSqrt_eq_paper_proof m

/-- The program's cube side is the paper's `⌈∛m⌉` (main.tex:494), including `m = 0`. -/
theorem ceilCbrt_eq_paper (m : ℕ) :
    Program.ceilCbrt m = ⌈(m : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
    exact Formalization7KrapivinSat26Cnf.Analysis.ceilCbrt_eq_paper_proof m

/-- On the paper's recursive branch of `PE` (`m ≥ 5`), the side `s = ⌈√m⌉` satisfies
`s < m` and `m ≤ s²`, so `Program.PE` never takes its fallback. -/
theorem pe_guard (m : ℕ) (hm : 5 ≤ m) :
    Program.ceilSqrt m < m ∧ m ≤ Program.ceilSqrt m * Program.ceilSqrt m := by
    exact Formalization7KrapivinSat26Cnf.Analysis.pe_guard_proof m hm

/-- `m ≤ ⌈√m⌉²` for every `m`, so `Program.AMOInd` never takes its fallback. -/
theorem amoInd_guard (m : ℕ) : m ≤ Program.ceilSqrt m * Program.ceilSqrt m := by
    exact Formalization7KrapivinSat26Cnf.Analysis.amoInd_guard_proof m

/-- On the recursive branch of `GPE2` (`m ≥ 10`), the side `s = ⌈∛m⌉` satisfies
`s² < m` and `m ≤ s³`, so `Program.GPE2` never takes its fallback. -/
theorem gpe2_guard (m : ℕ) (hm : 10 ≤ m) :
    Program.ceilCbrt m * Program.ceilCbrt m < m ∧
      m ≤ Program.ceilCbrt m * Program.ceilCbrt m * Program.ceilCbrt m := by
    exact Formalization7KrapivinSat26Cnf.Analysis.gpe2_guard_proof m hm

/-- main.tex:355: the complete `p`-partite graph with `q` vertices per part has at least
`n` edges, so `Program.ME` never takes its fallback. -/
theorem edge_capacity (n : ℕ) :
    n ≤ (Program.crossEdges (Program.parts n) (Program.partSize n)).length := by
    exact Formalization7KrapivinSat26Cnf.Analysis.edge_capacity_proof n

/-! ## The headline -/

/-- **M2.** The multipartite encoding `ME_n` encodes `AtMostOne(x_1, …, x_n)`
(main.tex:261-267, 361). -/
theorem multipartite_correct (hprior : Prior) (n : ℕ) :
    Encodes (AMO n) (Program.ME n).cnf := by
    exact Formalization7KrapivinSat26Cnf.Analysis.multipartite_correct_proof hprior n

/-- **M3.** The multipartite encoding `ME_n` is propagation complete
(main.tex:271-277, 363). -/
theorem multipartite_propComplete (hprior : Prior) (n : ℕ) :
    PropComplete (Program.ME n).cnf := by
    exact Formalization7KrapivinSat26Cnf.Analysis.multipartite_propComplete_proof hprior n

/-- **M4.** `ME_n` has `2n + 2√(2n) + O(n^{1/3})` clauses (main.tex:196, 365). -/
theorem multipartite_clauses (hprior : Prior) :
    (fun n : ℕ =>
        ((Program.ME n).clauseCount : ℝ) - (2 * (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ))))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) := by
    exact Formalization7KrapivinSat26Cnf.Analysis.multipartite_clauses_proof hprior

/-- **M5.** `ME_n` has `√(2n) + O(n^{1/3})` auxiliary variables (main.tex:196, 365). -/
theorem multipartite_aux (hprior : Prior) :
    (fun n : ℕ => ((Program.ME n).auxCount : ℝ) - Real.sqrt (2 * (n : ℝ)))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) := by
    exact Formalization7KrapivinSat26Cnf.Analysis.multipartite_aux_proof hprior

/-- **`thm:am1`, for the paper's construction.** For every `n`, the multipartite encoding
`ME_n` is a propagation-complete encoding of `AtMostOne(x_1, …, x_n)`; it uses
`2n + 2√(2n) + O(n^{1/3})` clauses and `√(2n) + O(n^{1/3})` auxiliary variables. -/
theorem multipartite_encoding (hprior : Prior) :
    (∀ n : ℕ, Encodes (AMO n) (Program.ME n).cnf ∧ PropComplete (Program.ME n).cnf) ∧
      ((fun n : ℕ =>
          ((Program.ME n).clauseCount : ℝ) - (2 * (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ))))
        =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
      ((fun n : ℕ => ((Program.ME n).auxCount : ℝ) - Real.sqrt (2 * (n : ℝ)))
        =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  ⟨fun n => ⟨multipartite_correct hprior n, multipartite_propComplete hprior n⟩,
    multipartite_clauses hprior, multipartite_aux hprior⟩

/-- **`thm:am1`, in the paper's words** (main.tex:196): there exists a family of
propagation-complete encodings of `AtMostOne(x_1, …, x_n)` with
`2n + 2√(2n) + O(n^{1/3})` clauses and `√(2n) + O(n^{1/3})` auxiliary variables. -/
theorem exists_propComplete_amo_encoding (hprior : Prior) :
    ∃ E : (n : ℕ) → Enc (Fin n),
      (∀ n : ℕ, Encodes (AMO n) (E n).cnf ∧ PropComplete (E n).cnf) ∧
      ((fun n : ℕ => ((E n).clauseCount : ℝ) - (2 * (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ))))
        =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
      ((fun n : ℕ => ((E n).auxCount : ℝ) - Real.sqrt (2 * (n : ℝ)))
        =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  ⟨Program.ME, multipartite_encoding hprior⟩

end Formalization7KrapivinSat26Cnf

#modelClosure Formalization7KrapivinSat26Cnf.Program.ME

#modelClosureOfType Formalization7KrapivinSat26Cnf.multipartite_encoding
#print axioms Formalization7KrapivinSat26Cnf.multipartite_encoding

#surplusIn Formalization7KrapivinSat26Cnf.Model from Formalization7KrapivinSat26Cnf.multipartite_encoding

/-!
HANDOFF NOTES
Review observations only; these notes do not change theorem status.
Proof trust: 2 proof-trust issue(s), starting with
lean/Formalization7KrapivinSat26Cnf/Analysis/CeilCbrtCeil.lean:11 →
Model/Theorem.lean:104
-/
