import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Edge capacity of the multipartite graph

Claims `n ≤ |crossEdges (parts n) (partSize n)|`, the Lean form of
`|E(G)| = C(p,2)·q² ≥ n` (main.tex:355), for every `n` (including `n = 0`).

Proof route (closed, no `sorry`):
* `leastUpTo_spec`: the value returned by `leastUpTo` satisfies the predicate whenever
  the bound does. So `n ≤ k^6` with `parts n = k + 1`, and `8n² ≤ q^6` with
  `q = partSize n`.
* `crossEdges_length_eq_sum` and `crossEdges_two_mul_length`:
  `2·|crossEdges (k+1) q| = (k+1)·k·q²`, which is the exact count `C(p,2)·q²`.
* `two_mul_le_sq_mul_sq`: `n ≤ k^6` and `8n² ≤ q^6` give `2n ≤ k²q²`, by cancelling cubes.
The paper's real-valued ceilings are never used, because the search-based `parts` and
`partSize` already carry the needed inequalities.
-/

section
open scoped Filter

namespace Formalization7KrapivinSat26Cnf.Analysis.EdgeCapacity

open Formalization7KrapivinSat26Cnf.Program

/-- INTERNAL: specification of the bounded search `leastUpTo`. If the bound satisfies the
predicate, so does the returned value. -/
theorem leastUpTo_spec (bound : ℕ) (P : ℕ → Bool) (h : P bound = true) :
    P (leastUpTo bound P) = true := by
  unfold leastUpTo
  cases hf : (List.range (bound + 1)).find? P with
  | none => simpa using h
  | some a => simpa using List.find?_some hf

/-- INTERNAL: the vertices in parts strictly after the part of `u` number `q·(p-1-u.1)`.
TEXLINE: main.tex:355 -/
theorem vertexList_filter_length (p q : ℕ) (u : Vertex p q) :
    ((vertexList p q).filter fun w => decide (u.1 < w.1)).length
      = q * (p - 1 - u.1) := by
  unfold vertexList
  rw [List.filter_flatMap, List.length_flatMap]
  simp only [List.filter_map, Function.comp_def, List.length_map]
  have : ∀ a : Fin p, (List.filter (fun _ : Fin q => decide (u.1 < a)) (List.finRange q)).length
      = if u.1 < a then q else 0 := by
    intro a; split_ifs with h <;> simp [h]
  simp only [this]
  rw [← Fin.sum_univ_def, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.filter_lt_eq_Ioi, Fin.card_Ioi, smul_eq_mul, mul_comm]

/-- INTERNAL: the number of cross-part edges as a sum over parts.
TEXLINE: main.tex:355 -/
theorem crossEdges_length_eq_sum (p q : ℕ) :
    (crossEdges p q).length = ∑ k : Fin p, q * (q * (p - 1 - k)) := by
  unfold crossEdges
  rw [List.length_flatMap]
  simp only [List.length_map, vertexList_filter_length]
  unfold vertexList
  rw [List.flatMap_def, List.map_flatten, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def]
  congr 1; ext k
  rw [← Fin.sum_univ_def]; simp

/-- INTERNAL: the Gauss sum `2·∑_{i<k+1} (k - i) = (k+1)·k`. -/
theorem two_mul_sum_reflect (k : ℕ) :
    2 * ∑ i : Fin (k + 1), (k + 1 - 1 - (i : ℕ)) = (k + 1) * k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => k + 1 - 1 - i),
    Finset.sum_range_reflect (fun i => i) (k + 1)]
  rw [mul_comm, Finset.sum_range_id_mul_two]; simp

/-- PAPER: main.tex:355 — `|E(G)| = C(p,2)·q²`, here for `p = k + 1`, written as
`2·|E| = p(p-1)q²`. -/
theorem crossEdges_two_mul_length (k q : ℕ) :
    2 * (crossEdges (k + 1) q).length = (k + 1) * k * q ^ 2 := by
  rw [crossEdges_length_eq_sum]
  have h : ∑ i : Fin (k + 1), q * (q * (k + 1 - 1 - (i : ℕ)))
      = q ^ 2 * ∑ i : Fin (k + 1), (k + 1 - 1 - (i : ℕ)) := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [h, ← two_mul_sum_reflect k]; ring

/-- INTERNAL: cube cancellation. From `n ≤ k^6` and `8n² ≤ q^6` we get `2n ≤ k²q²`, the
`p ≈ n^{1/6}`, `q ≈ √2·n^{1/3}` arithmetic behind `C(p,2)q² ≥ n`.
TEXLINE: main.tex:355 -/
theorem two_mul_le_sq_mul_sq {n k q : ℕ} (hk : n ≤ k ^ 6) (hq : 8 * n ^ 2 ≤ q ^ 6) :
    2 * n ≤ k ^ 2 * q ^ 2 := by
  have h3 : (2 * n) ^ 3 ≤ (k ^ 2 * q ^ 2) ^ 3 := by
    have := Nat.mul_le_mul hk hq
    calc (2 * n) ^ 3 = n * (8 * n ^ 2) := by ring
      _ ≤ k ^ 6 * q ^ 6 := this
      _ = (k ^ 2 * q ^ 2) ^ 3 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3

end Formalization7KrapivinSat26Cnf.Analysis.EdgeCapacity

open Formalization7KrapivinSat26Cnf.Analysis.EdgeCapacity in
/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.edge_capacity`; its statement is fixed by the proof charter.

PAPER: main.tex:355 — "This way, |E(G)| = C(p,2)q² ≥ n." -/
theorem Formalization7KrapivinSat26Cnf.Analysis.edge_capacity_proof (n : ℕ) : n ≤ (Formalization7KrapivinSat26Cnf.Program.crossEdges (Formalization7KrapivinSat26Cnf.Program.parts n) (Formalization7KrapivinSat26Cnf.Program.partSize n)).length := by
  set k := Formalization7KrapivinSat26Cnf.Program.leastUpTo n (fun k => decide (n ≤ k ^ 6))
    with hkdef
  set q := Formalization7KrapivinSat26Cnf.Program.partSize n with hqdef
  have hk : n ≤ k ^ 6 := by
    have := leastUpTo_spec n (fun k => decide (n ≤ k ^ 6))
      (by simpa using Nat.le_self_pow (by norm_num : (6 : ℕ) ≠ 0) n)
    simpa [← hkdef] using this
  have hq : 8 * n ^ 2 ≤ q ^ 6 := by
    have hb : 8 * n ^ 2 ≤ (2 * n) ^ 6 := by
      have : n ^ 2 ≤ n ^ 6 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · exact Nat.pow_le_pow_right h (by norm_num)
      calc 8 * n ^ 2 ≤ 64 * n ^ 6 := by omega
        _ = (2 * n) ^ 6 := by ring
    have := leastUpTo_spec (2 * n) (fun t => decide (8 * n ^ 2 ≤ t ^ 6)) (by simpa using hb)
    simpa [hqdef, Formalization7KrapivinSat26Cnf.Program.partSize] using this
  have hp : Formalization7KrapivinSat26Cnf.Program.parts n = k + 1 := rfl
  rw [hp]
  have hlen := crossEdges_two_mul_length k q
  have h2 := two_mul_le_sq_mul_sq hk hq
  have h3 : k ^ 2 * q ^ 2 ≤ (k + 1) * k * q ^ 2 := by
    apply Nat.mul_le_mul_right; nlinarith
  omega

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r2 · proved · `edge_capacity_proof` closed via exact count `2|E| = (k+1)k q²` and cube cancellation
-/
