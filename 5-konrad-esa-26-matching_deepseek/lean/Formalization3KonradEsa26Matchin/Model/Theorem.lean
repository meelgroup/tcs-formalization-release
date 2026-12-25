import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Model.Prior
import Formalization3KonradEsa26Matchin.Meta.ModelClosure
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthPathBound
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.OptCardStarts
import Formalization3KonradEsa26Matchin.Analysis.CorApproxProof
import Formalization3KonradEsa26Matchin.Analysis.MainApproxProof
import Formalization3KonradEsa26Matchin.Analysis.RealError
import Formalization3KonradEsa26Matchin.Analysis.RealBudget

/-!
# `lem:aug-path-length` — the audit surface

The lemma of main.tex:200-217 for the ALT algorithm without freezing
(`alg:1-eps`, main.tex:126-143). It has two conclusions for the same data:

1. every explicit simple augmenting path of length `2k+1` in `M_r ⊕ OPT` starts
   at an `A`-vertex `a_0` with `cmin(a_0) ≤ k`;
2. `(k+1) · |{a ∈ S_r : cmin(a) ≥ k}| ≤ |OPT|`.

Both are deterministic correctness claims over every state reachable from
`(∅, 0)` by finitely many rounds, every matching `OPT ⊆ E` (not necessarily
maximum), and every `k : ℕ`. There is no probability, no failure event and no
resource bound.

## Correspondence ledger

Paper location -> Lean declaration

* main.tex:200-202, first conclusion `k ≥ cmin(a_0)`
  -> `lem_aug_path_length_path_bound`.
* main.tex:203 and 216, second conclusion, "at most `|OPT|/(k+1)` augmenting
  paths that start at `S_r`-vertices `a` with `cmin(a) ≥ k`"
  -> `lem_aug_path_length_count_bound`, stated as the equivalent natural-number
  inequality `(k+1) * count ≤ OPT.card` over the starting vertices.
* main.tex:200-217, the lemma as a whole -> `lem_aug_path_length`, the
  conjunction of the two parts.
* main.tex:201, "the state of the algorithm at the beginning of any iteration
  `r`" -> the binder `hReach : Reachable E M c` (`Model/Prelude.lean`).
* main.tex:177, `A_OPT = A(OPT)` -> the `Averts OPT` filter inside `Starts`.
* main.tex:74 / 177, "`OPT` is a maximum matching" -> the binder
  `hOPT : IsMatching E OPT`. Only matching-ness is used, so maximum is relaxed
  to matching; a maximum matching is an instance, so the paper's statement is
  the immediate specialization.

## Hypotheses and the parts split

Neither conclusion adds a hypothesis beyond `hOPT` and `hReach`. In particular
the theorem does not assume the invariants the proof establishes — `M` is a
matching in `E`, P1 (`c(b) = 0` for `b` unmatched in `M`), P2 (`c` and `cmin`
are nondecreasing), the last-match bound `c(b) ≤ cmin(a) + 1` on `M`-edges,
vertex-disjointness of augmenting paths, and `|A(OPT)| = |OPT|`. Those are
proof obligations under `Analysis/`, not hypotheses here. Likewise `a_0 ∈ S_r`
is not a hypothesis: the `AugPath` witness itself places `a_0` in `Starts`.

The two conclusions are split into one part theorem each, and the capstone
`lem_aug_path_length` is their conjunction. Later proof passes close the two
parts; the capstone is already the assembly.

## Recorded gaps and paper issues

* P1 (main.tex:168) and P2 (main.tex:169) are asserted by the paper without
  proof, and are proved here as internal invariants, not assumed.
* The paper asserts vertex-disjointness of the augmenting paths (main.tex:216)
  without proof; it is an internal counting argument, not a hypothesis.
* The proof's "iteration `s` when `a_{i+1}` was most recently matched to
  `b_{i+1}`" step (main.tex:211) assumes `b_{i+1}` has not been rematched since
  `s`; the formal proof uses the invariant `c(b) ≤ cmin(a) + 1` on `M`-edges
  instead, which is proved by induction.
* `cmin` is undefined in the paper on an `A`-vertex with empty neighbourhood
  (main.tex:135, 159); it is totalized to `0` here and every vertex used in a
  claim has an `OPT`-neighbour, so the fallback is never load-bearing.
* The paper counts augmenting paths whereas the target counts starting
  vertices. This is the author's selected final form; each start of an
  augmenting path in `M ⊕ OPT` determines its path, but that uniqueness is not
  needed for this statement.
* The paper's Acknowledgements report an unlocalized gap for bipartite graphs
  without perfect matchings (main.tex:678-679). This lemma is stated without
  any perfectness or maximum-`OPT` assumption; `cor:approx`, the main theorem,
  P3 and the Section 4 lower bound are outside the target and are not claimed.
-/

namespace Formalization3KonradEsa26Matchin

set_option autoImplicit false

/-! ## Part 1: the path-length bound -/

/-- Every explicit simple augmenting path of length `2k+1` in `M ⊕ OPT`, with
`M` part of a reachable ALT state, starts at an `A`-vertex `a_0` with
`cmin(a_0) ≤ k` (main.tex:200-202, `lem:aug-path-length`, first conclusion). -/
theorem lem_aug_path_length_path_bound {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ)
    (hReach : Reachable E M c) (k : ℕ) :
    ∀ P : AugPath OPT M k, cmin c E (P.a ⟨0, Nat.succ_pos k⟩) ≤ k := by
    exact Formalization3KonradEsa26Matchin.Analysis.lem_aug_path_length_path_bound (A := A) (B := B) hprior E OPT hOPT M c hReach k

/-! ## Part 2: the counting bound -/

/-- The number of augmenting-path starts `a ∈ S_r` with `cmin(a) ≥ k`, counted
on the `A(OPT)`-vertices, satisfies `(k+1) · |{a : cmin(a) ≥ k}| ≤ |OPT|`
(main.tex:203, 216, `lem:aug-path-length`, second conclusion). This is the
paper's "at most `|OPT|/(k+1)` paths" in the natural-number form. -/
theorem lem_aug_path_length_count_bound {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ)
    (hReach : Reachable E M c) (k : ℕ) :
    (k + 1) * ((Starts OPT M).filter (fun a => k ≤ cmin c E a)).card ≤ OPT.card := by
    exact Formalization3KonradEsa26Matchin.Analysis.lem_aug_path_length_count_bound (A := A) (B := B) hprior E OPT hOPT M c hReach k

/-! ## The lemma -/

/-- **`lem:aug-path-length`** (main.tex:200-217), for the ALT algorithm without
freezing. For every finite bipartite graph with edge set `E ⊆ A × B`, every
matching `OPT ⊆ E` (not necessarily maximum), every state `(M,c)` reachable from
`(∅, 0)` by finitely many rounds using any matching `N` inside the demand
subgraph, and every `k : ℕ`:

1. every explicit simple augmenting path of length `2k+1` satisfies
   `cmin(a_0) ≤ k`;
2. `(k+1) · |{a ∈ S_r : cmin(a) ≥ k}| ≤ |OPT|`. -/
theorem lem_aug_path_length {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ)
    (hReach : Reachable E M c) (k : ℕ) :
    (∀ P : AugPath OPT M k, cmin c E (P.a ⟨0, Nat.succ_pos k⟩) ≤ k) ∧
      (k + 1) * ((Starts OPT M).filter (fun a => k ≤ cmin c E a)).card ≤ OPT.card :=
  ⟨lem_aug_path_length_path_bound hprior E OPT hOPT M c hReach k,
   lem_aug_path_length_count_bound hprior E OPT hOPT M c hReach k⟩

#modelClosureOfType lem_aug_path_length
#print axioms lem_aug_path_length

/-! ## The auxiliary counting inequality (`cor:approx`'s replacement for `|M| + |𝒜| = |OPT|`)

The paper's proof of `cor:approx` concludes from the unproved equality
`|M| + |𝒜| = |OPT|` on the set `𝒜` of augmenting paths (main.tex:238). That
equality presumes each `S_r`-start determines a single augmenting path and is
false when `OPT` is not a maximum matching. The author replaces it by the
inequality below, which holds for every pair of matchings `OPT`, `M` of `E`, and
which is all the final arithmetic of the corollary needs.

It counts the starting vertices `Starts OPT M` directly (every odd length
`2k+1`, `k : ℕ`) and adds no reachability, `ε`, maximum-`OPT` or
perfect-matching hypothesis. -/

/-- For any two matchings `M` and `OPT` of the edge set `E`,
`|OPT| ≤ |M| + |S(OPT,M)|`, where `S(OPT,M) = Starts OPT M` is the set of
`A(OPT)`-vertices that start an explicit simple augmenting path of some length
`2k+1` in `M ⊕ OPT`.

This is the author-supplied replacement for the paper's unproved equality
`|M| + |𝒜| = |OPT|` (main.tex:238), which fails when `OPT` is not maximum. It
has no reachability, `ε`, maximum-`OPT` or perfect-matching hypothesis. -/
theorem opt_card_le_card_add_starts_card {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (M : Finset (A × B)) (hM : IsMatching E M) :
    OPT.card ≤ M.card + (Starts OPT M).card := by
    exact Formalization3KonradEsa26Matchin.Analysis.optCardLeCardAddStartsCard (A := A) (B := B) hprior E OPT hOPT M hM

/-! ## `cor:approx` — the approximation guarantee at a reachable state

The paper's Corollary `cor:approx` (main.tex:231-239). The paper fixes `OPT` to
be a maximum matching (main.tex:177) and phrases the conclusion as "`M_r` is a
`(1-ε)`-approximation"; the target below keeps `OPT` an arbitrary matching of
`E` (the maximum case is the specialization) and states the equivalent linear
Real inequality `(1-ε)·|OPT| ≤ |M|` (main.tex:74).

The sole additional hypothesis is the author's count bound on the low-cost
augmenting-path starts `S_r^- = {a ∈ S_r : cmin(a) < 2/ε}` without freezing. The
progress argument that produces such a state (main.tex:251-268) is outside this
target; the corollary is conditional on it. Reachability supplies `M`'s
matching property (`reachable_isMatching`), so `IsMatching E M` is not a
hypothesis. There is no probability, no round budget and no resource claim. -/
theorem cor_approx {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (M : Finset (A × B)) (c : B → ℕ)
    (hReach : Reachable E M c) (ε : ℝ) (hε : 0 < ε)
    (hcount : (((Starts OPT M).filter (fun a => (cmin c E a : ℝ) < 2 / ε)).card : ℝ)
      ≤ ε / 2 * (OPT.card : ℝ)) :
    (1 - ε) * (OPT.card : ℝ) ≤ (M.card : ℝ) := by
    exact Formalization3KonradEsa26Matchin.Analysis.corApprox (A := A) (B := B) hprior E OPT hOPT M c hReach ε hε hcount

#modelClosureOfType opt_card_le_card_add_starts_card
#print axioms opt_card_le_card_add_starts_card
#modelClosureOfType cor_approx
#print axioms cor_approx

/-! ## The main theorem: `alg:1-eps` without freezing is a `(1 - 1/n)`-approximation

The paper's theorem at main.tex:242-269 (it carries no LaTeX `\\label`; project
records call it `t4`). It assembles the Section 3 analysis: on the rounds where
the round's demand matching is large it uses the counting bound
`lem_aug_path_length_count_bound` to cap their number, and on the remaining
rounds it uses `cor:approx` together with P3 to count `cmin` increments.

The paper states it for a real `ε > 0` and a maximum matching `OPT`; following
the author's decisions this surface states the reciprocal-integer specialization
`ε = 1/n` (`n ≥ 1`), which makes `2/ε = 2n`, `6/ε = 6n`, `36/ε² = 36n²`,
`13/ε² = 13n²` and `49/ε² = 49n²` exact integers, and takes `OPT` to be any
matching of `E` — the maximum case is the paper's guarantee.

The round count `49n²` is a hypothesis on the length of the supplied list `Ns`,
not a proved resource bound: the whole list is run, and the proof analyzes a
`49n²`-round prefix, the longer run dominating it by P1's monotonicity of `|M|`.

Maximality is essential and is an explicit hypothesis: each `Ns[r]` is a maximal
matching of the demand subgraph `H_r = Demand E M_r c_r` of the prefix state
`(M_r, c_r) = Program.run Program.initialState (Ns.take r)` (0-indexed; this is
the state *before* round `r`). `Reachable` is deliberately left as is. With
`N_r = ∅` in every round the conclusion fails, and P3, which the paper asserts
without proof, requires both this maximality and a neighbour of the unmatched
vertex; those are proved as internal `Analysis/` lemmas, not assumed here.

There is no maximum-`OPT`, perfect-matching, general-real-`ε`, probability or
resource hypothesis. The claim is deterministic and quantified over every list
of valid maximal per-round matchings. -/

/-- **The approximation guarantee of `alg:1-eps`** (main.tex:242-269). For every
finite bipartite edge set `E ⊆ A × B`, every matching `OPT` of `E` (not
necessarily maximum), every `n ≥ 1`, and every list `Ns` of at least `49 n²`
per-round edge sets that are maximal matchings in the successive demand
subgraphs of the prefix states, the returned matching `M_out` satisfies
`(n - 1) · |OPT| ≤ n · |M_out|`, i.e. `|M_out| ≥ (1 - 1/n) · |OPT|`. For a
maximum `OPT` this is the paper's `(1 - ε)`-approximation with `ε = 1/n` after
`49/ε²` rounds. -/
theorem runMatching_card_approx {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (n : ℕ) (hn : 1 ≤ n)
    (Ns : List (Finset (A × B))) (hlen : 49 * n ^ 2 ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (n - 1) * OPT.card ≤ n * (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
    exact Formalization3KonradEsa26Matchin.Analysis.runMatching_card_approx_proof (A := A) (B := B) hprior E OPT hOPT n hn Ns hlen hmax

#modelClosureOfType runMatching_card_approx
#print axioms runMatching_card_approx

/-! ## The approximation guarantee at an arbitrary real error

The reciprocal-integer theorem above is extended to an arbitrary
`0 < ε < 1` by specializing at `n = ⌈1/ε⌉`. Since `n ≥ 1/ε`, the guarantee
`1 - 1/n ≥ 1 - ε` holds and the list length `49 n²` is available. The paper's
`49/ε²` budget is retained exactly when `1/ε` is an integer; otherwise the
ceiling `⌈1/ε⌉` is the rounding obstruction recorded in
`Analysis/RealError.lean`. -/

/-- **The approximation guarantee of `alg:1-eps` at a real error**
(main.tex:242-269). For every finite bipartite edge set `E ⊆ A × B`, every
matching `OPT` of `E` (not necessarily maximum), every real `0 < ε < 1`, and
every list `Ns` of at least `49 · ⌈1/ε⌉²` per-round edge sets that are maximal
matchings in the successive demand subgraphs of the prefix states, the returned
matching `M_out` satisfies `(1 - ε) · |OPT| ≤ |M_out|` and is a matching in
`E`. When `1/ε` is an integer the budget is exactly the paper's `49/ε²`. -/
theorem runMatching_card_approx_real {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B)))
    (hlen : 49 * (Nat.ceil (1 / ε)) ^ 2 ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (1 - ε) * (OPT.card : ℝ) ≤
        (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
    exact Formalization3KonradEsa26Matchin.Analysis.runMatching_card_approx_real_proof
      (A := A) (B := B) hprior E OPT hOPT ε hε0 hε1 Ns hlen hmax

#modelClosureOfType runMatching_card_approx_real
#print axioms runMatching_card_approx_real

/-- **The approximation guarantee at the exact paper budget.**
(main.tex:242-269). The real-error guarantee `(1 - ε) · |OPT| ≤ |M_out|` holds
from the rounded-down budget `⌊49/ε²⌋` onwards. The thresholds
`2/ε` and `6/ε` are rounded to `⌈2/ε⌉` and `⌈6/ε⌉` only inside the phase
potentials; the resulting counting bound is strictly below `49/ε²`. -/
theorem runMatching_card_approx_real_exact {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B)))
    (hlen : ⌊(49 : ℝ) / ε ^ 2⌋₊ ≤ Ns.length)
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (1 - ε) * (OPT.card : ℝ) ≤
        (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
    exact Formalization3KonradEsa26Matchin.Analysis.runMatching_card_approx_floor_proof
      (A := A) (B := B) hprior E OPT hOPT ε hε0 hε1 Ns hlen hmax

/-- Original real-valued length threshold, as a specialization. -/
theorem runMatching_card_approx_real_ceiling {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hprior : Prior) (E : Finset (A × B)) (OPT : Finset (A × B))
    (hOPT : IsMatching E OPT) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (Ns : List (Finset (A × B)))
    (hlen : (49 : ℝ) / ε ^ 2 ≤ (Ns.length : ℝ))
    (hmax : ∀ (r : ℕ) (hr : r < Ns.length),
      IsMaximalIn (Demand E (Program.run Program.initialState (Ns.take r)).1
        (Program.run Program.initialState (Ns.take r)).2) Ns[r]) :
    (1 - ε) * (OPT.card : ℝ) ≤
        (Program.runMatching Program.initialState Ns).card ∧
      IsMatching E (Program.runMatching Program.initialState Ns) := by
    exact Formalization3KonradEsa26Matchin.Analysis.runMatching_card_approx_exact_proof
      (A := A) (B := B) hprior E OPT hOPT ε hε0 hε1 Ns hlen hmax

#modelClosureOfType runMatching_card_approx_real_exact
#print axioms runMatching_card_approx_real_exact

end Formalization3KonradEsa26Matchin
#surplusIn Formalization3KonradEsa26Matchin.Model from Formalization3KonradEsa26Matchin.lem_aug_path_length Formalization3KonradEsa26Matchin.opt_card_le_card_add_starts_card Formalization3KonradEsa26Matchin.cor_approx Formalization3KonradEsa26Matchin.runMatching_card_approx Formalization3KonradEsa26Matchin.runMatching_card_approx_real Formalization3KonradEsa26Matchin.runMatching_card_approx_real_exact

/-!
HANDOFF NOTES
The reciprocal-integer result is an intermediate specialization. The headline
runMatching_card_approx_real_exact includes matching validity and the weight-free
cardinality guarantee for all real 0 < ε < 1 from length ⌊49/ε²⌋ onwards.
Analysis.runMatching_card_approx_floor_proof also proves both conclusions at
the rounded-down budget. Thus either rounding convention suffices.
-/
