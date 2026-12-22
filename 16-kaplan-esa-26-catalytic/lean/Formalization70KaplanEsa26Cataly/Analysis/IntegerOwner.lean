import Formalization70KaplanEsa26Cataly.Model.Prelude
import Formalization70KaplanEsa26Cataly.Model.Program
import Formalization70KaplanEsa26Cataly.Model.Prior
import Formalization70KaplanEsa26Cataly.Meta.ModelClosure
import Mathlib.Data.Fintype.Prod
import Formalization70KaplanEsa26Cataly.Interface.Encoding
import Formalization70KaplanEsa26Cataly.Interface.Pseudocode
import Formalization70KaplanEsa26Cataly.Interface.ProgramModel
import Formalization70KaplanEsa26Cataly.Analysis.OutputOwner

/-!
# Integer recovery for the `F_k` algorithm

This file proves the integer-recovery clause of Theorem 3
(`Catalytic-Streaming-Final-Version.tex:210`, "To compute $F_k$ over the integers it is
enough to take $q = O(m^k)$"). The clause is stated with the explicit bound
`σ.length ^ k < q` in place of the paper's asymptotic `q = O(m^k)`, and it needs `0 < k`.
The proof goes through the tight core lemma `out_val_eq_of_Fk_lt`
(`Fk k σ < q → out.val = Fk k σ`, which has no `k` guard) and through the bound
`Fk_le_length_pow` (`F_k ≤ m^k` for `k ≥ 1`). The latter uses the counting identity
`sum_count_eq_length` (`Σ_i f_i = m`). All the algorithmic content comes from
`Analysis.thm_calculating_Fk_output_owner`.

`k = 0` is excluded from this clause only. Under Lean's `0^0 = 1`, `Fk 0 σ = n`, which
can exceed `σ.length ^ 0 = 1`.
-/

namespace Formalization70KaplanEsa26Cataly.Analysis

/-- The frequencies of a stream add up to its length: `Σ_i f_i = m`.
INTERNAL: counting identity used to bound `F_k` by `m^k`; the paper uses it implicitly.
TEXLINE: Catalytic-Streaming-Final-Version.tex:210 -/
theorem sum_count_eq_length {n : ℕ} (σ : List (Fin n)) :
    ∑ i : Fin n, σ.count i = σ.length := by
  induction σ with
  | nil => simp
  | cons x σ ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- For `k ≥ 1`, `F_k(σ) ≤ m^k`, where `m = σ.length`.
INTERNAL: the bound behind the paper's "q = O(m^k)" remark. It fails for `k = 0`, because
`Fk 0 σ = n`.
TEXLINE: Catalytic-Streaming-Final-Version.tex:210 -/
theorem Fk_le_length_pow {n : ℕ} (k : ℕ) (σ : List (Fin n)) (hk : 0 < k) :
    Fk k σ ≤ σ.length ^ k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold Fk
  calc ∑ i : Fin n, σ.count i ^ (k' + 1)
      ≤ ∑ i : Fin n, σ.length ^ k' * σ.count i := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (List.count_le_length) _)
    _ = σ.length ^ k' * σ.length := by rw [← Finset.mul_sum, sum_count_eq_length]
    _ = σ.length ^ (k' + 1) := (pow_succ _ _).symm

/-- The tight core of integer recovery: if `F_k(σ) < q`, the canonical representative of
the returned `r_o` is `F_k(σ)`. There is no guard on `k`.
INTERNAL: tight form of the integer clause, which the headline clause is derived from.
TEXLINE: Catalytic-Streaming-Final-Version.tex:210 -/
theorem out_val_eq_of_Fk_lt (hprior : Prior) (n k q : ℕ) (σ : List (Fin n))
    (τ : CatMem n k q) (h : Fk k σ < q) :
    (Program.run n k q σ τ).val.out.val = Fk k σ := by
  rw [thm_calculating_Fk_output_owner hprior n k q σ τ]
  exact ZMod.val_natCast_of_lt h

end Formalization70KaplanEsa26Cataly.Analysis

/-- Proof-side owner for `Formalization70KaplanEsa26Cataly.thm_calculating_Fk_integer`; its statement is fixed by the proof charter. -/
theorem Formalization70KaplanEsa26Cataly.Analysis.thm_calculating_Fk_integer_owner (hprior : Prior) (n k q : ℕ) (σ : List (Fin n)) (τ : CatMem n k q) : 0 < k → σ.length ^ k < q → (Program.run n k q σ τ).val.out.val = Fk k σ := by
  intro hk hlt
  exact Formalization70KaplanEsa26Cataly.Analysis.out_val_eq_of_Fk_lt hprior n k q σ τ
    (lt_of_le_of_lt (Formalization70KaplanEsa26Cataly.Analysis.Fk_le_length_pow k σ hk) hlt)

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · owner closed through `out_val_eq_of_Fk_lt`, `Fk_le_length_pow`, `sum_count_eq_length`
-/
