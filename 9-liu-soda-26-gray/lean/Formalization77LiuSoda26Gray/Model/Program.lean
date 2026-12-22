import Formalization77LiuSoda26Gray.Model.Prelude
import Formalization77LiuSoda26Gray.Meta.CostSeal

/-!
# The program: GenS (Algorithm 1) with NextK = GenK (Algorithm 2) and Lift

This file transcribes Algorithm 1 `alg:spanning_complete` (main.tex:439-472, prose
main.tex:474-497). NextK is backed by GenK, Algorithm 2 `alg:k-ary`
(main.tex:543-593, 624). Where the pseudocode leaves the semantics open, the
executable reference is the paper's own Python: `k_ary` in
appendix/appendix_k-ary.tex, and `spanning_level` / `lift_node` in
appendix/appendix_complete.tex. Everything is deterministic and total. The
selected theorem is correctness only, so there is no cost currency and no
`Charged` wrapper (the constant-amortized-time claim `thm:gens_complexity`,
main.tex:620-636, is a non-goal).

## Public entry point and its observation

`gensListing n sel` is the list of parent maps printed by the run, in print order.
Entry `i` is the global `π` at the `i`-th execution of Algorithm 1 line 5
("Print spanning tree"). The theorem observes `ParentMap.toGraph` of each entry.
For `n = 0` the listing is `[]`; the theorem's domain is `1 ≤ n`. For `n = 1` the
top call has `C = []` and prints the one-vertex tree once.

## Correspondence ledger

| Paper | Lean |
|---|---|
| init: `π(v) = v-1`, `π(1) = 0` (main.tex:476) | `initialParentMap` |
| initial call `GenS({1..n}, 10^{n-1})` (main.tex:496) | `gensListing`, `initialWord`, `List.finRange n` |
| line 2: `P ← v_i ∈ V, a_i > 0` | `splitP` (order-preserving filter of `V`) |
| line 3: `C ← v_i ∈ V, a_i = 0` | `splitC` |
| lines 4-6: `|C| = 0` ⇒ print, return | `gensAux`, branch `C.length = 0` returns `[π]` |
| lines 7-10: `b_i ← j` where `π(c_i) = p_j` (1-based) | `levelWord` |
| line 11: `GenS(C, t_ℓ)` | `gensAux` (the `first` call) |
| lines 12-13: `while NextK ≠ ∅: t_ℓ, δ ← NextK(t_ℓ, |P|+1)` | `nextKSteps`, consumed by one `List.foldl` step per iteration |
| lines 14-15, case (d): `|δ| > 1` | `branchUpdate`, first branch, with `lift` |
| lines 16-17, cases (a)/(c): `b_{δ₀} > 0`, `π(c_{δ₀}) ← p_{b_{δ₀}}` | `branchUpdate`, second branch |
| lines 18-19, case (b): `π(c_{δ₀}) ← c_j`, `b_j > 0` | `branchUpdate`, third branch, `c_j = C[sel π C t_ℓ]` |
| line 20: `GenS(C, t_ℓ)` | `gensAux` inside the fold |
| Algorithm 2 `GenK(i, k, α)` | `genKVisit`, `genKEmit`, `genKAdvance`, `genKListing` |
| `Lift(c_{δ₁})` (main.tex:462, 486-488; `lift_node`) | `lift`, `liftAux` |
| `k = |P|+1`, length `|C|` | arguments `P.length + 1`, `C.length` of `nextKSteps` |
| `n` | the `n` in `Fin n`, argument of `gensListing` |
| case-(b) choice of `j` | parameter `sel : SiblingSelector n`, spec `SiblingSelectorSpec` (Prelude) |

## Deviations from the literal Algorithm 1 (all disclosed)

1. **One NextK step per loop iteration (statement decision; typo repair).** Line 12
   calls NextK in the `while` condition and line 13 calls it again. Read literally,
   each iteration advances twice and skips words. The prose (main.tex:483-485) and
   the Python (`for t_l, idx in K` after `next(K)`) advance once per iteration. Here
   NextK is the tail of the GenK listing that starts at the `t_ℓ` computed at lines
   7-10, so the start word is not emitted again. The loop is a `List.foldl` over it.
2. **Case-(d) order (statement decision; follows the Python).** The pseudocode puts
   `π(c_{δ₁}) ← π(c_{δ₀})` before `Lift(c_{δ₁})`, and in that order Lift would walk
   through the new parent into `P`. `branchUpdate` follows `spanning_level`
   (appendix_complete.tex:70-76) instead: save `temp = π(c_{δ₀})`, detach `c_{δ₀}`,
   reverse the parent pointers on the path from `c_{δ₁}` up to `c_{δ₀}`, then set
   `π(c_{δ₁}) ← temp`.
3. **Case-(b) sibling (statement decision).** The paper leaves `j` open. The model
   takes it as the parameter `sel`, and the headline quantifies over every `sel`
   meeting `SiblingSelectorSpec`. The selector sees `π` before the update, `C`, and
   the new word.
4. **GenK direction initialisation (paper defect resolved by the Python).**
   Algorithm 2 does not initialise `d` or `s`. The prose special case at
   main.tex:581-582 ("set `d_i = 1` … updating `a_i` from 0 to `k-1`") contradicts
   the paper's own ternary example from `0120` (main.tex:587). The model follows
   `k_ary`: `d_i = -1` iff `a_i = 1`, else `+1`; `s = Σ α`; after each child sweep,
   `d_{i+1} ← 1` if `a_{i+1} = k-1`, else `d_{i+1} ← -d_{i+1}`. RUN.md records
   that this reproduces the `0120` example. For the binary start `11` it gives
   `11, 10, 01` rather than main.tex:612's `11, 01, 10`; the appendix order is
   used. The cyclic-rotation description of Section 2.2 (main.tex:433-437) is
   **not** the model.
5. **δ normalisation (follows the Python).** Between two emitted words, GenK
   records each changed position in `idx`. Across the suppressed `0^j` there are
   two such positions. If they coincide, `k_ary` pops the duplicate
   (`if len(idx) > 1 and idx[0] == idx[1]: idx.pop()`), which `genKEmit`
   reproduces. So `δ₀` is the position that went to `0` and `δ₁` the position
   that left `0`. Mixed-radix reordering (`order` in `k_ary`) is the identity
   when all radices are equal, so it is omitted.
6. **Termination (model gap, guarded).** `gensAux` uses fuel. The top call has
   fuel `n`, and each recursive call has fuel one less. A call with fuel `0`
   returns `([], π)`: it **prints nothing** and changes nothing. This fallback
   is unreachable only if every call has `t ≠ 0`, so that `|C| < |V|` (obligation
   `call_state_consistency`). The algorithm has no separate `P = ∅` guard.
7. **Lift fuel (model gap, guarded).** `liftAux` walks at most `n` vertices. If
   the walk does not reach a vertex with no parent, `lift` returns `π` unchanged
   (obligation `lift_guard`).
8. **Out-of-range index fallbacks.** In `branchUpdate`, a position of `δ` or a
   symbol that does not index `C` or `P` leaves `π` unchanged. On reachable states
   every index is in range (obligation `call_state_consistency` together with the
   NextK obligations).
9. **Data structures.** The hash maps `m`, the linked list `C'` and the counter
   `n_c` of Appendix A exist only for the complexity theorem, which is a non-goal.
   The model uses plain lists and functions instead.

## Subroutines: contracts and open obligations

None of these is borrowed: every one is the paper's own construction, so every
correctness fact below is a same-paper **proof obligation** for `Analysis/` and
never a `Prior` field. No subroutine has a cost obligation, because the selected
theorem makes no resource claim.

* **GenK / NextK** (main.tex:543-605; `k_ary`).
  - Inputs: base `k = |P|+1 ≥ 2`, length `j = |C| ≥ 1`, and a start word `α` of
    length `j` with symbols `< k` and `α ≠ 0^j`.
  - Output: `genKListing k j α`, the list of `(word, δ)` pairs in emission order.
    `nextKSteps` is its tail.
  - Implementation: `genKListing` (concrete, in this file).
  - Obligation `genK_from_start_spec`: the listing has head `α` and lists every
    nonzero word exactly once.
  - Obligation `genK_transition_shape` (`lem:genk_gc`): consecutive words either
    differ at a single position with `δ = [i]`, or (base 2 only) are weight-one
    words `0..r..0` at `δ₀` and `δ₁ ≠ δ₀` with the same `r`, and `δ = [δ₀, δ₁]`.
    Line 15 copies the old `P`-parent, so it needs `r` to be equal on both sides.
    If that fails in some base, the pivot conjunct is false for this program; that
    is to be reported, not patched.
* **Lift** (main.tex:462, 486-488; `lift_node`).
  - Inputs: `π` with `c_{δ₀}` detached, and `c_{δ₁}`.
  - Output: `π` with the pointers on the path `c_{δ₁} → … → c_{δ₀}` reversed.
  - Implementation: `lift`.
  - Obligation `lift_guard`: the fuel fallback is never taken on reachable states.
  - Obligation `caseD_edges`: the edge set after the case-(d) update is the old one
    minus `{c_{δ₀}, p}` plus `{c_{δ₁}, p}`.
* **Level word** (lines 7-10; main.tex:284-292). Implementation: `levelWord`.
  - Obligation: it equals the level-`ℓ` encoding of the current tree, and the
    frame condition holds (recursive calls never change parents at depth `≤ ℓ`).
* **Branch updates** (lines 14-19; `lem:diff` cases (a)-(d)). Implementation:
  `branchUpdate`.
  - Obligation: each update is a single pivot, keeps levels `0..ℓ-1`, and
    re-encodes to the new `t_ℓ`.
  - Note: `lem:diff` as literally stated needs the extra hypothesis `t'_ℓ ≠ 0`.
* **GenS** (Algorithm 1). Implementation: `gensAux`, `gensListing`.
  - Obligations: `first_and_last_print`, `subtree_enumeration`, and the bridge from
    rooted parent maps to undirected trees. Together these give the headline in
    `Model/Theorem.lean`.
-/

set_option autoImplicit false

namespace Formalization77LiuSoda26Gray.Program

open Formalization77LiuSoda26Gray

/-! ## GenK (Algorithm 2), as realised by the Python `k_ary` -/

/-- The mutable state of one GenK run (`k_ary`'s closure variables): the current word
`alpha`, the direction array `d` (entries `±1`), the running digit sum `s` (used to
suppress `0^j`), the positions `idx` changed since the last emitted word, and the
words emitted so far, each with its `δ`, in order. -/
structure GenKState where
  alpha : List ℕ
  d : List ℤ
  s : ℤ
  idx : List ℕ
  out : List (List ℕ × List ℕ)

/-- Algorithm 2 lines 4-6 at a leaf with `s ≠ 0`: output `(α, δ)` and reset `δ ← ∅`.
Before outputting, apply `k_ary`'s duplicate pop
(`if len(idx) > 1 and idx[0] == idx[1]: idx.pop()`). -/
def genKEmit (st : GenKState) : GenKState :=
  let δ := if 1 < st.idx.length ∧ st.idx[0]? = st.idx[1]? then st.idx.dropLast else st.idx
  { st with out := st.out ++ [(st.alpha, δ)], idx := [] }

/-- Algorithm 2 lines 10-12 (for `r < k`): `s ← s + ((a_i + d_i + k) mod k) - a_i`,
`a_i ← (a_i + d_i + k) mod k`, `δ ← δ, i`. Positions are 0-based. -/
def genKAdvance (k i : ℕ) (st : GenKState) : GenKState :=
  let aB : ℕ := st.alpha.getD i 0
  let aA : ℕ := (((aB : ℤ) + st.d.getD i 1 + (k : ℤ)) % (k : ℤ)).toNat
  { st with
    s := st.s + (aA : ℤ) - (aB : ℤ)
    alpha := st.alpha.set i aA
    idx := st.idx ++ [i] }

/-- `GenK(i, k, α)` (Algorithm 2), as `k_ary._next(i)`, at 0-based position `i` with
`rem` positions below it (`rem = 0` is the last position, `i = |α|`). The loop
`for r = 1 to k` is a fold over `List.range k`, and `r < k` becomes `r < k - 1`
for the 0-based `r`. At a non-leaf position, after the child sweep, the child's
direction is set to `1` if its symbol is `k-1`, and flipped otherwise. -/
def genKVisit (k : ℕ) : ℕ → ℕ → GenKState → GenKState
  | i, 0, st =>
    (List.range k).foldl
      (fun st r =>
        let st := if st.s ≠ 0 then genKEmit st else st
        if r < k - 1 then genKAdvance k i st else st)
      st
  | i, rem + 1, st =>
    (List.range k).foldl
      (fun st r =>
        let st := genKVisit k (i + 1) rem st
        let dNext : ℤ :=
          if st.alpha.getD (i + 1) 0 = k - 1 then 1 else -(st.d.getD (i + 1) 1)
        let st := { st with d := st.d.set (i + 1) dNext }
        if r < k - 1 then genKAdvance k i st else st)
      st

/-- The GenK listing of nonzero `k`-ary words of length `j` starting at `α`, each with
its change list `δ`, in emission order. This is the full output of `k_ary([k-1]*j, α)`.
The initial state follows `k_ary`: `d_i = -1` iff `a_i = 1`, `s = Σ α`, `δ = ∅`.
GenS never calls it with `j = 0` (the `|C| = 0` base case returns first), and in
that case it returns `[]`. -/
def genKListing (k j : ℕ) (α : List ℕ) : List (List ℕ × List ℕ) :=
  match j with
  | 0 => []
  | j' + 1 =>
    (genKVisit k 0 j'
      { alpha := α
        d := α.map (fun a => if a = 1 then -1 else 1)
        s := (α.sum : ℤ)
        idx := []
        out := [] }).out

/-- **NextK** (Algorithm 1 lines 12-13): the results returned by successive calls
`NextK(t_ℓ, k)`, in order. The `i`-th element is the `i`-th loop iteration's
`(t_ℓ, δ)`. This is the GenK listing started at the `t_ℓ` of lines 7-10 with its
first entry (the start word itself) dropped, exactly like `next(K)` in
`spanning_level`. When it is exhausted, NextK returns `∅` and the loop exits. -/
def nextKSteps (k j : ℕ) (α : List ℕ) : List (List ℕ × List ℕ) :=
  (genKListing k j α).tail

/-! ## Lift -/

/-- The recursion of `lift_node` with an explicit fuel bound. Following parents from
`v` until a vertex with no parent, set each visited parent's pointer to the child it
was reached from. Returns `none` if the fuel runs out first. -/
def liftAux {n : ℕ} : ℕ → ParentMap n → Fin n → Option (ParentMap n)
  | 0, _, _ => none
  | fuel + 1, π, v =>
    match π v with
    | none => some π
    | some p => (liftAux fuel π p).map fun π' => Function.update π' p (some v)

/-- `Lift(v)` (main.tex:462, 486-488; `lift_node`): reverse the parent pointers on the
path from `v` up to the top of its detached component, so that the top's parent becomes
its child on the path, and so on down to `v`. `v`'s own pointer is unchanged, and the
caller resets it. Fuel is `n` vertices. If the walk does not end, `π` is returned
**unchanged** (obligation `lift_guard`: never on reachable states). -/
def lift {n : ℕ} (π : ParentMap n) (v : Fin n) : ParentMap n :=
  (liftAux n π v).getD π

/-! ## GenS (Algorithm 1) -/

/-- Line 2: `P ← v_i ∈ V where a_i > 0`, in the order of `V`. -/
def splitP {n : ℕ} (V : List (Fin n)) (t : List ℕ) : List (Fin n) :=
  (V.zip t).filterMap fun vt => if 0 < vt.2 then some vt.1 else none

/-- Line 3: `C ← v_i ∈ V where a_i = 0`, in the order of `V`. -/
def splitC {n : ℕ} (V : List (Fin n)) (t : List ℕ) : List (Fin n) :=
  (V.zip t).filterMap fun vt => if vt.2 = 0 then some vt.1 else none

/-- Lines 7-10: `t_ℓ = b_1 … b_{|C|}`, where `b_i = j` if `π(c_i) = p_j ∈ P`
(`j` 1-based), and `b_i = 0` otherwise. -/
def levelWord {n : ℕ} (P C : List (Fin n)) (π : ParentMap n) : List ℕ :=
  C.map fun c =>
    match π c with
    | some p => if p ∈ P then P.idxOf p + 1 else 0
    | none => 0

/-- Lines 14-19: the parent-map update for one NextK step `(t', δ)`. All indices are
0-based positions in `C`, and `P` is indexed by `symbol - 1`.

* case (d), `|δ| > 1`: save `temp = π(c_{δ₀})`, detach `c_{δ₀}`, `Lift(c_{δ₁})`, then
  set `π(c_{δ₁}) ← temp` (the Python order; see deviation 2);
* cases (a)/(c), `b_{δ₀} > 0` in the new word: `π(c_{δ₀}) ← p_{b_{δ₀}}`;
* case (b), otherwise: `π(c_{δ₀}) ← c_j` with `j = sel π C t'`.

An index out of range leaves `π` unchanged. This is unreachable; see deviation 8. -/
def branchUpdate {n : ℕ} (sel : SiblingSelector n) (P C : List (Fin n))
    (π : ParentMap n) (t' δ : List ℕ) : ParentMap n :=
  if 1 < δ.length then
    match C[δ.getD 0 0]?, C[δ.getD 1 0]? with
    | some c0, some c1 =>
      let temp := π c0
      Function.update (lift (Function.update π c0 none) c1) c1 temp
    | _, _ => π
  else
    match C[δ.getD 0 0]? with
    | none => π
    | some c0 =>
      let b := t'.getD (δ.getD 0 0) 0
      if 0 < b then
        match P[b - 1]? with
        | some p => Function.update π c0 (some p)
        | none => π
      else
        match C[sel π C t']? with
        | some cj => Function.update π c0 (some cj)
        | none => π

/-- `GenS(V, t_{ℓ-1})` (Algorithm 1) run from the global parent map `π`, with fuel.
Returns the parent maps printed during the call, in order, and the global `π` when the
call returns. Threading `π` through the result is how the global variable is modelled.
A call with fuel `0` prints nothing and changes nothing (deviation 6). -/
def gensAux {n : ℕ} (sel : SiblingSelector n) :
    ℕ → List (Fin n) → List ℕ → ParentMap n → List (ParentMap n) × ParentMap n
  | 0, _, _, π => ([], π)
  | fuel + 1, V, t, π =>
    let P := splitP V t
    let C := splitC V t
    if C.length = 0 then
      -- lines 4-6: print the spanning tree and return
      ([π], π)
    else
      -- lines 7-10
      let tl := levelWord P C π
      -- line 11
      let first := gensAux sel fuel C tl π
      -- lines 12-20: one NextK step per iteration
      (nextKSteps (P.length + 1) C.length tl).foldl
        (fun acc step =>
          let π' := branchUpdate sel P C acc.2 step.1 step.2
          let r := gensAux sel fuel C step.1 π'
          (acc.1 ++ r.1, r.2))
        first

/-- The initial spanning tree, the path `1-2-⋯-n` (main.tex:476): `π(v) = v-1` for
`v ≥ 2` and the root has no parent. In 0-based labels, `π 0 = none` and
`π v = v - 1`. -/
def initialParentMap (n : ℕ) : ParentMap n := fun v =>
  if v.val = 0 then none
  else some ⟨v.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le v.val 1) v.isLt⟩

/-- The initial word `t_0 = 1 0^{n-1}` (main.tex:496). -/
def initialWord (n : ℕ) : List ℕ := 1 :: List.replicate (n - 1) 0

/-- **The GenS listing.** The parent maps printed by the initial call
`GenS({1,…,n}, 10^{n-1})` (main.tex:496), starting from the path, in print order.
The case-(b) choice is `sel`. -/
def gensListing (n : ℕ) (sel : SiblingSelector n) : List (ParentMap n) :=
  (gensAux sel n (List.finRange n) (initialWord n) (initialParentMap n)).1

end Formalization77LiuSoda26Gray.Program

#programSeal Formalization77LiuSoda26Gray.Program

#executableModule Formalization77LiuSoda26Gray.Model.Program
