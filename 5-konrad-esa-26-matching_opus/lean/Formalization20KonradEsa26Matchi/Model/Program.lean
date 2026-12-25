import Formalization20KonradEsa26Matchi.Model.Prelude
import Formalization20KonradEsa26Matchi.Meta.CostSeal

/-!
# Program: Algorithm 1 (the ALT algorithm without freezing)

The executable transcription of Algorithm 1 (`alg:1-eps`, target.tex:126–143, prose
at target.tex:146–171). The theorem claims correctness and approximation only, so no
cost currency is introduced and nothing is charged.

## Correspondence ledger

| Paper (target.tex) | Lean |
|---|---|
| Input `G = (A,B,E)`, `ε > 0` (line 128) | binders `E : Finset (A × B)` of every definition; `ε` enters only through the round count, see line 2 |
| line 1: `M = ∅`, `c(b) = 0` (132) | `Program.initState` |
| line 2: `for r = 1, 2, …, 49/ε²` (134) | `Program.altState` (structural recursion over the number of completed rounds) and `Program.altRun`'s bound `T`; the theorem instantiates `T := roundBudget ε = ⌊49/ε²⌋₊` (`Model/Prelude.lean`) |
| line 3: `cmin(a) := min { c(b) : b ∈ Γ(a) }` for `a ∈ A \ A(M)` (135) | `cmin` (`Model/Prelude.lean`), evaluated inside `Program.demandGraph` |
| line 4: `H_r` = edges `(a,b)` with `a ∉ A(M)`, `c(b) = cmin(a)` (136) | `Program.demandGraph` |
| line 5: `N_r` := a maximal matching of `H_r` (137) | the call `sel r s (demandGraph E s)` in `Program.altRound` |
| line 6: `M ← { ab ∈ M : b ∉ B(N_r) } ∪ N_r` (138) | the `M` field of `Program.altStep` |
| line 7: `c(b) += 1` for `b ∈ B(N_r)` (139) | the `c` field of `Program.altStep` |
| line 8: `RETURN M` (141) | `Program.altRun` |

Paper differences from the original ALT that are respected: there is **no freezing
condition** (no `c(b) ≤ 3/ε` filter in `H_r`, target.tex:136 and 148), and counters
increase by **1**, not by `ε` (target.tex:146).

Lines 3–4 of a round read the counters from before that round's line-7 update, and
line 6 reads `B(N_r)` of the same round; `altStep` computes both fields from the
pre-round state `s`, which is exactly this sequential order.

## Round indexing

`altState E sel r` is the state **after `r` completed rounds**, i.e. the state at the
*beginning* of the paper's iteration `r + 1`: the paper's `M_{r+1}` and `c^{r+1}` are
`(altState E sel r).M` and `(altState E sel r).c`. `altState E sel 0 = initState` (the
empty execution), and the step from `altState E sel r` is the paper's iteration
`r + 1`, so the selector is called with the paper's 1-based round index `r + 1`.
The paper's `N_{r+1}` is `sel (r + 1) (altState E sel r) (demandGraph E (altState E sel r))`.

## Subroutine: the maximal matching of line 5

* **Paper location:** target.tex:137, "Compute a maximal matching `N_r` in `H_r`";
  definitions at target.tex:74. The paper leaves the choice unspecified.
* **Inputs:** the round index `r : ℕ`, the current state `s : ALTState A B`, and the
  demand graph `H : Finset (A × B)`.
* **Output:** an edge set `N : Finset (A × B)`.
* **Validity condition / correctness contract:** `IsMaximalMatching H N`
  (`Model/Prelude.lean`): `N ⊆ H`, `N` is a matching, and every edge of `H` meets an
  edge of `N`.
* **Implementation:** an explicit implementation parameter
  `sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B)` of every definition
  below. It is deliberately *not* fixed: the theorem quantifies over every `sel`
  satisfying the contract on all arguments (hypothesis `hsel` of the headline), so
  every execution of the nondeterministic line 5 is covered. Because `sel` sees the
  round index and the current state, any history-dependent choice sequence is
  realised by some `sel`.
* **Correctness obligation:** none on this side; the contract is a hypothesis of the
  theorem, discharged by whoever supplies `sel`. Proof-side sanity obligation
  (non-vacuity): some `sel` satisfies the contract on every argument.
* **Cost obligation:** none; the selected theorem states no resource bound.
-/

set_option autoImplicit false

namespace Formalization20KonradEsa26Matchi.Program

open Formalization20KonradEsa26Matchi

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Line 1 (target.tex:132): `M = ∅` and `c(b) = 0` for every `b ∈ B`. -/
def initState : ALTState A B :=
  ⟨∅, fun _ => 0⟩

/-- Lines 3–4 (target.tex:135–136): the demand graph
`H_r = { (a,b) ∈ E : a ∉ A(M), c(b) = cmin(a) }` for the current state `s`, where
`cmin(a)` is the minimum current counter over `Γ(a)` (line 3). No freezing condition. -/
def demandGraph (E : Finset (A × B)) (s : ALTState A B) : Finset (A × B) :=
  E.filter (fun e => e.1 ∉ coveredA s.M ∧ s.c e.2 = cmin E s.c e.1)

/-- Lines 6–7 (target.tex:138–139) for the matching `N = N_r` chosen in line 5:
`M ← { ab ∈ M : b ∉ B(N) } ∪ N` and `c(b) ← c(b) + 1` for every `b ∈ B(N)`, other
counters unchanged. Both fields are computed from the pre-round state `s`. -/
def altStep (s : ALTState A B) (N : Finset (A × B)) : ALTState A B where
  M := s.M.filter (fun e => e.2 ∉ coveredB N) ∪ N
  c := fun b => if b ∈ coveredB N then s.c b + 1 else s.c b

/-- One iteration `r` of the loop body (lines 3–7): build `H_r` from the current
state `s`, let `N_r := sel r s H_r` (line 5, the maximal-matching subroutine), and
apply the updates of lines 6–7. -/
def altRound (E : Finset (A × B))
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B))
    (r : ℕ) (s : ALTState A B) : ALTState A B :=
  altStep s (sel r s (demandGraph E s))

/-- The loop of line 2: the state after `r` completed rounds, starting from line 1.
`altState E sel 0` is the initial state; round number `r + 1` (paper indexing) is
applied to `altState E sel r`. Structural recursion, so the run is total. -/
def altState (E : Finset (A × B))
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B)) : ℕ → ALTState A B
  | 0 => initState
  | r + 1 => altRound E sel (r + 1) (altState E sel r)

/-- Algorithm 1 run for exactly `T` rounds, returning the final matching (line 8,
"RETURN M"). The paper's run is `altRun E sel (roundBudget ε)`, i.e.
`T = ⌊49/ε²⌋₊` (line 2; `roundBudget` in `Model/Prelude.lean`). -/
def altRun (E : Finset (A × B))
    (sel : ℕ → ALTState A B → Finset (A × B) → Finset (A × B)) (T : ℕ) :
    Finset (A × B) :=
  (altState E sel T).M

end Formalization20KonradEsa26Matchi.Program

#programSeal Formalization20KonradEsa26Matchi.Program
#executableModule Formalization20KonradEsa26Matchi.Model.Program
