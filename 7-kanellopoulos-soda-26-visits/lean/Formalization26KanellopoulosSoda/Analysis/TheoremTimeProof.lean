import Formalization26KanellopoulosSoda.Model.Prelude
import Formalization26KanellopoulosSoda.Model.Prior
import Formalization26KanellopoulosSoda.Model.Operations
import Formalization26KanellopoulosSoda.Model.Program
import Formalization26KanellopoulosSoda.Meta.ModelClosure
import Formalization26KanellopoulosSoda.Interface.Encoding
import Formalization26KanellopoulosSoda.Interface.Pseudocode
import Formalization26KanellopoulosSoda.Interface.ProgramModel

/-!
# Running time of the distinct-deadline Two-Visits algorithm

Proves `Analysis.distinct_linear_time_proof`, the time half of Theorem
`thrm:distinct_linear` (main.tex:771): one run of `Program.distinctTwoVisits` costs at
most `100 * (n + 1)` unit-cost operations (`Model.Operations.rate = Rate.unit Op`), for
every input, including `n = 0` and deadlines of any size.  The bound covers the decision
and the construction together, since the program performs both in one run and the
schedule writes are charged operations of that run.

The paper only asserts the bound (main.tex:758-768: each phase is a linear scan, no
sorting).  The accounting here is read off the program text through arlib's charged API
(`Charged.steps_bind`, `Charged.steps_op`, `Charged.steps_foldl_le`,
`Charged.steps_repeatWhile_le`):

* `stripLarge`: at most `n` rounds of at most `10` operations (`TimeCost.strip_steps`);
  its value `m` is at most `n` (`TimeCost.strip_val_le`).
* `gapScan d m`: one doubling plus `2m` rounds (`TimeCost.gap_steps`).
* `clusterSplit d m`: `m` rounds (`TimeCost.split_steps`).
* `clusterCheck`: per cluster `(p, q)` at most `15 * (q - p + 1)` operations
  (`TimeCost.pm_steps`, `TimeCost.check_steps`), and the cluster sizes `q - p + 1`
  produced by `clusterSplit d m` sum to at most `m` (`TimeCost.split_size_sum`).
* `buildSchedule d m`: `2m` merge rounds and `n - m` append rounds
  (`TimeCost.build_steps`).

No correctness lemma is used: the cost does not depend on the answer.  The hypotheses
`StrictMono d`, `0 < d i` and `hprior` are not needed for the bound.
-/

set_option autoImplicit false

namespace Formalization26KanellopoulosSoda.Analysis.TimeCost

open Arlib.Computation
open Formalization26KanellopoulosSoda.Model.Operations (rate)

/-- INTERNAL: the steps of a conditional are the steps of the branch taken.  Stated with
an arbitrary `Decidable` instance so that it rewrites the `if` of a `do` block before the
condition's `Charged.val` is simplified.
TEXLINE: main.tex:771 -/
theorem steps_ite {κ κₛ α : Type} [Fintype κ] [DecidableEq κ] (C : Rate κ) (c : Prop)
    [Decidable c] (p q : Charged κ κₛ α) :
    Charged.steps C (if c then p else q) =
      if c then Charged.steps C p else Charged.steps C q := by
  split_ifs <;> rfl

/-- INTERNAL: the value of a conditional is the value of the branch taken.
TEXLINE: main.tex:551 -/
theorem val_ite {κ κₛ α : Type} (c : Prop) [Decidable c] (p q : Charged κ κₛ α) :
    (if c then p else q).val = if c then p.val else q.val := by
  split_ifs <;> rfl

/-- INTERNAL: a property holding on both branches holds on the conditional. -/
theorem ite_prop {α : Type} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

/-- INTERNAL: `if c then some x else none = some y` forces `y = x`. -/
theorem ite_some_eq {c : Prop} [Decidable c] {x y : ℕ}
    (h : (if c then some x else none) = some y) : y = x := by
  split_ifs at h
  simp_all

/-- INTERNAL: an invariant preserved by every continuing step of a `foldlWhile` holds of
its result.  arlib's `Charged` fields are private and it has no `val` lemma for a
`foldlWhile` step, so the match is split directly. -/
theorem foldlWhile_inv {κ κₛ ι β : Type} (P : β → Prop)
    (f : β → ι → Charged κ κₛ (Option β))
    (hf : ∀ b a b', P b → (f b a).val = some b' → P b') :
    ∀ (l : List ι) (b : β), P b → P (Charged.foldlWhile f l b).val := by
  intro l
  induction l with
  | nil => intro b hb; exact hb
  | cons a l ih =>
    intro b hb
    unfold Charged.foldlWhile
    dsimp only
    split
    · exact hb
    · rename_i b' heq
      exact ih b' (hf b a b' hb heq)

/-- INTERNAL: a fold whose step on element `a` costs at most `w a` costs at most
`Σ w a`.  The non-uniform version of arlib's `Charged.steps_foldl_le`, needed for the
cluster loop, whose rounds cost the size of their cluster. -/
theorem steps_foldl_le_sum {κ κₛ ι β : Type} [Fintype κ] [DecidableEq κ] (C : Rate κ)
    (f : β → ι → Charged κ κₛ β) (w : ι → ℕ)
    (hf : ∀ b a, Charged.steps C (f b a) ≤ w a) :
    ∀ (l : List ι) (b : β), Charged.steps C (Charged.foldl f l b) ≤ (l.map w).sum := by
  intro l
  induction l with
  | nil => intro b; simp [Charged.steps]
  | cons a l ih =>
    intro b
    have h1 := ih (f b a).val
    have h2 := hf b a
    simp only [Charged.steps, Charged.cost_foldl_cons, CostVec.steps_add, List.map_cons,
      List.sum_cons] at *
    omega

/-- INTERNAL: an invariant indexed by the round number, preserved by each round of a
fold over `List.range' k r`, holds after the fold. -/
theorem foldl_inv_range' {κ κₛ β : Type} (f : β → ℕ → Charged κ κₛ β) (I : ℕ → β → Prop)
    (hf : ∀ k b, I k b → I (k + 1) (f b k).val) :
    ∀ (r k : ℕ) (b : β), I k b → I (k + r) (Charged.foldl f (List.range' k r) b).val := by
  intro r
  induction r with
  | zero => intro k b hb; simpa using hb
  | succ r ih =>
    intro k b hb
    rw [List.range'_succ, Charged.val_foldl_cons]
    have := ih (k + 1) (f b k).val (hf k b hb)
    rwa [show k + 1 + r = k + (r + 1) by omega] at this

/-- Unfold the charged primitives and add up the cost of a straight-line block. -/
macro "kso_time_cost_simp" : tactic => `(tactic| simp only [Model.Operations.readDeadline,
    Model.Operations.readAt, Model.Operations.le, Model.Operations.lt, Model.Operations.eq,
    Model.Operations.add, Model.Operations.sub, Model.Operations.double, Model.Operations.push,
    Model.Operations.emit, Charged.steps_bind, Charged.steps_op, steps_ite,
    Charged.steps_pure, Rate.unit_cost, Nat.add_zero])

/-- INTERNAL: the strip loop (S2, main.tex:551) costs at most `10` per round over `n`
rounds of fuel.
TEXLINE: main.tex:551 -/
theorem strip_steps {n : ℕ} (d : Fin n → ℕ) :
    Charged.steps rate (Program.stripLarge d) ≤ n * 10 := by
  unfold Program.stripLarge
  apply Charged.steps_repeatWhile_le
  intro r m
  kso_time_cost_simp
  split_ifs <;> omega

/-- INTERNAL: the strip loop returns a prefix length `m ≤ n`: it starts at `n` and each
continuing round decrements.
TEXLINE: main.tex:551 -/
theorem strip_val_le {n : ℕ} (d : Fin n → ℕ) : (Program.stripLarge d).val ≤ n := by
  unfold Program.stripLarge Charged.repeatWhile
  apply foldlWhile_inv (fun b => b ≤ n) _ _ (List.range n) n le_rfl
  intro b r b' hb h
  simp only [Model.Operations.lt, Model.Operations.sub, Model.Operations.readDeadline,
    Model.Operations.double, Charged.val_bind, val_ite] at h
  simp only [Charged.val_op, Charged.val_pure] at h
  simp only [decide_eq_true_eq] at h
  by_cases h1 : 0 < b
  · simp only [h1, ↓reduceIte] at h
    have := ite_some_eq h
    omega
  · simp only [h1, ↓reduceIte, reduceCtorEq] at h

/-- INTERNAL: the gap scan (S4, main.tex:554-560) costs one doubling plus at most `10`
per position of `[1, 2m]`.
TEXLINE: main.tex:554-560 -/
theorem gap_steps {n : ℕ} (d : Fin n → ℕ) (m : ℕ) :
    Charged.steps rate (Program.gapScan d m) ≤ 1 + 2 * m * 10 := by
  unfold Program.gapScan
  kso_time_cost_simp
  refine Nat.add_le_add_left
    (le_of_le_of_eq (Charged.steps_foldl_le (k := 10) rate ?_ _ _) (by simp)) 1
  intro st r
  kso_time_cost_simp
  split_ifs <;> omega

/-- INTERNAL: the cluster split (S5, main.tex:634-636) costs at most `10` per prefix
index.
TEXLINE: main.tex:634-636 -/
theorem split_steps {n : ℕ} (d : Fin n → ℕ) (m : ℕ) :
    Charged.steps rate (Program.clusterSplit d m) ≤ m * 10 := by
  unfold Program.clusterSplit
  kso_time_cost_simp
  refine le_of_le_of_eq (Charged.steps_foldl_le (k := 10) rate ?_ _ _) (by simp)
  intro st r
  kso_time_cost_simp
  split_ifs <;> omega

/-- INTERNAL: the clusters produced by `clusterSplit d m` have sizes `q - p + 1` summing
to at most `m`.  Invariant at round `j`: the open cluster starts at `st.1 ≤ j`, and the
closed clusters' sizes sum to at most `st.1`.
TEXLINE: main.tex:634-636 -/
theorem split_size_sum {n : ℕ} (d : Fin n → ℕ) (m : ℕ) :
    (((Program.clusterSplit d m).val.toList).map (fun c => c.2 - c.1 + 1)).sum ≤ m := by
  unfold Program.clusterSplit
  simp only [Charged.val_bind, Charged.val_pure]
  rw [List.range_eq_range']
  let I : ℕ → ℕ × Array (ℕ × ℕ) → Prop := fun k st =>
    st.1 ≤ k ∧ (st.2.toList.map (fun c => c.2 - c.1 + 1)).sum ≤ st.1
  suffices h : ∀ (f : ℕ × Array (ℕ × ℕ) → ℕ →
      Charged Model.Operations.Op Model.Operations.Cell (ℕ × Array (ℕ × ℕ))),
      (∀ k st, I k st → I (k + 1) (f st k).val) →
      ((Charged.foldl f (List.range' 0 m) (0, #[])).val.2.toList.map
        (fun c => c.2 - c.1 + 1)).sum ≤ m by
    apply h
    intro k st hk
    simp only [Model.Operations.readDeadline, Model.Operations.lt, Model.Operations.eq,
      Model.Operations.add, Model.Operations.push, Charged.val_bind, val_ite]
    simp only [Charged.val_op, Charged.val_pure]
    obtain ⟨hk1, hk2⟩ := hk
    have hpush : I (k + 1) (k + 1, st.2.push (st.1, k)) := by
      refine ⟨le_rfl, ?_⟩
      simp only [Array.toList_push, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have hsame : I (k + 1) st := ⟨by omega, hk2⟩
    exact ite_prop (I (k + 1)) (ite_prop (I (k + 1)) hsame hpush) hpush
  intro f hf
  have := foldl_inv_range' f I hf m 0 (0, #[]) ⟨le_rfl, by simp⟩
  simp only [I, Nat.zero_add] at this
  omega

/-- INTERNAL: one Position Matching check (S6, main.tex:762-766) on cluster `(p, q)`
costs two operations plus at most `10` per cluster node.
TEXLINE: main.tex:762-766 -/
theorem pm_steps {n : ℕ} (d : Fin n → ℕ) (g : Array ℕ) (p q next : ℕ) :
    Charged.steps rate (Program.pmDistinct d g p q next) ≤ 2 + (q - p + 1) * 10 := by
  unfold Program.pmDistinct
  kso_time_cost_simp
  refine le_trans (b := 1 + (1 + (q - p + 1) * 10)) ?_ (by omega)
  gcongr
  refine le_of_le_of_eq (Charged.steps_foldl_le (k := 10) rate ?_ _ _) (by simp)
  intro ok k
  kso_time_cost_simp
  split_ifs <;> omega

/-- INTERNAL: the cluster loop (S5-S6, main.tex:718-732) costs at most `15 * |C|` per
cluster `C`.
TEXLINE: main.tex:718-732 -/
theorem check_steps {n : ℕ} (d : Fin n → ℕ) (g : Array ℕ) (cs : Array (ℕ × ℕ)) :
    Charged.steps rate (Program.clusterCheck d g cs) ≤
      (cs.toList.map (fun c => 15 * (c.2 - c.1 + 1))).sum := by
  unfold Program.clusterCheck
  kso_time_cost_simp
  apply steps_foldl_le_sum
  intro st c
  kso_time_cost_simp
  have := pm_steps d g c.1 c.2 st.2
  split_ifs <;> omega

/-- INTERNAL: the schedule build (S7, main.tex:768, 551) costs a doubling and at most
`10` per position of `[1, 2m]`, then a subtraction and at most `10` per stripped node.
All `2n` schedule writes are among these charges.
TEXLINE: main.tex:768 -/
theorem build_steps {n : ℕ} (d : Fin n → ℕ) (m : ℕ) :
    Charged.steps rate (Program.buildSchedule d m) ≤
      1 + 2 * m * 10 + (1 + (n - m) * 10) := by
  unfold Program.buildSchedule
  kso_time_cost_simp
  refine le_trans (b := 1 + (2 * m * 10 + (1 + (n - m) * 10))) ?_ (by omega)
  gcongr
  · refine le_of_le_of_eq (Charged.steps_foldl_le (k := 10) rate ?_ _ _) (by simp)
    intro st r
    kso_time_cost_simp
    split_ifs <;> omega
  · refine le_of_le_of_eq (Charged.steps_foldl_le (k := 10) rate ?_ _ _) (by simp)
    intro s r
    kso_time_cost_simp
    omega

end Formalization26KanellopoulosSoda.Analysis.TimeCost

open Arlib.Computation in
/-- Proof-side owner for `Formalization26KanellopoulosSoda.distinct_linear_time`; its statement is fixed by the proof charter.

PAPER: main.tex:771 (Theorem `thrm:distinct_linear`, both sentences: decision and
construction in `O(n)` time, one run).  The constant is `C = 100`: the phases cost at
most `10n`, `1 + 20m`, `10m`, `15m` and `2 + 20m + 10(n - m)` with `m ≤ n`. -/
theorem Formalization26KanellopoulosSoda.Analysis.distinct_linear_time_proof (hprior : Formalization26KanellopoulosSoda.Prior) : ∃ C : ℕ, ∀ (n : ℕ) (d : Fin n → ℕ), StrictMono d → (∀ i, 0 < d i) → Arlib.Computation.Charged.steps Formalization26KanellopoulosSoda.Model.Operations.rate (Formalization26KanellopoulosSoda.Program.distinctTwoVisits d) ≤ C * (n + 1) := by
  refine ⟨100, fun n d _ _ => ?_⟩
  unfold Formalization26KanellopoulosSoda.Program.distinctTwoVisits
  simp only [Charged.steps_bind, Analysis.TimeCost.steps_ite, Charged.steps_pure]
  have hm := Analysis.TimeCost.strip_val_le d
  have h1 := Analysis.TimeCost.strip_steps d
  have h2 := Analysis.TimeCost.gap_steps d (Program.stripLarge d).val
  have h3 := Analysis.TimeCost.split_steps d (Program.stripLarge d).val
  have h4 := Analysis.TimeCost.check_steps d (Program.gapScan d (Program.stripLarge d).val).val
    (Program.clusterSplit d (Program.stripLarge d).val).val
  have h5 := Analysis.TimeCost.split_size_sum d (Program.stripLarge d).val
  have h6 := Analysis.TimeCost.build_steps d (Program.stripLarge d).val
  rw [List.sum_map_mul_left] at h4
  split_ifs <;> omega

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `distinct_linear_time_proof` with `C = 100`, via per-phase cost lemmas in
  `Analysis.TimeCost`; no correctness lemma, `Prior` field or open placeholder used
-/
