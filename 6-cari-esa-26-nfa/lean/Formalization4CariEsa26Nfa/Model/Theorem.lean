import Formalization4CariEsa26Nfa.Model.Prelude
import Formalization4CariEsa26Nfa.Model.Prior
import Formalization4CariEsa26Nfa.Meta.ModelClosure
import Formalization4CariEsa26Nfa.Analysis.FrameworkAccepts
import Formalization4CariEsa26Nfa.Analysis.RestrictReachable
import Formalization4CariEsa26Nfa.Model.Program
import Formalization4CariEsa26Nfa.Analysis.CfUnambiguous
import Formalization4CariEsa26Nfa.Analysis.CfPartition
import Formalization4CariEsa26Nfa.Analysis.CfIsomorphism
import Formalization4CariEsa26Nfa.Analysis.CfProgramCorrect
import Formalization4CariEsa26Nfa.Analysis.CfProgramTime
import Formalization4CariEsa26Nfa.Analysis.TheoremProof
import Formalization4CariEsa26Nfa.Model.Subroutines
import Formalization4CariEsa26Nfa.Analysis.CfOracleProgram

/-!
# `prop:frameworkEquivalence` — `L(𝒜) = L(𝒜_𝒪)` for every partition oracle `𝒪`

Paper: sections/framework.tex:43-45 (statement), sections/app-framework.tex:19-46 (proof).

> For every partition oracle `𝒪` of `𝒜`, it holds that `L(𝒜) = L(𝒜_𝒪)`.

## What is stated

The paper defines `𝒜_𝒪` on all of `2^Q` (framework.tex:31-37) and then says it is
"trimmed after construction by keeping only the states reachable from `𝒪(I)`"
(framework.tex:39). Both readings are covered, one part theorem each:

* `framework_accepts_eq` — the language of the full construction `framework M O`
  equals the language of `M`;
* `framework_restrictReachable_accepts_eq` — the language of its restriction to the
  states reachable from `𝒪(I)` equals the language of `M`;

and the capstone `framework_language_eq` is their conjunction.

Both are deterministic set equalities of type `Language α` (Mathlib `NFA.accepts`, which
includes the empty word; see the Prelude for the bridge to the paper's run-based
language, Mathlib `NFA.accepts_iff_exists_path`). There is no probability and no
resource claim, so no cost currency appears.

## Hypotheses, checked against the paper

* **Partition oracle** (framework.tex:29, 44): `hO : ∀ S, IsPartitionOf S (O S)` —
  quantified over *every* `S : Set σ`, with the full partition notion (nonempty blocks,
  blocks `⊆ S`, unique covering block). The only hypothesis on `O`.
* **No trim hypothesis on `M`.** The paper's global convention that all NFAs are trimmed
  (preliminaries-new.tex:17) is deliberately absent: the proof never uses it, and the
  statement therefore covers every NFA, which is at least as strong as the paper's claim.
* **No finiteness / decidability hypothesis.** `Q` and `Σ` finite (preliminaries-new.tex:3)
  is unused; the statement is for arbitrary types, finite automata being an instance.
* **Nonempty blocks** is a modelling convention of `IsPartitionOf` (the paper is silent);
  the theorem does not depend on it — the proof uses only "blocks `⊆ S`" and "every
  element of `S` is in some block".
* `hprior : Prior` — the (currently empty) record of results borrowed from prior work.

## Not stated here (coverage, for later passes)

`lemma:predecessor` (app-framework.tex:7) is the paper's supporting lemma for the
reverse inclusion; it is proof content and belongs under `Analysis/`. Also out of this
milestone: the isomorphisms `𝒜_{𝒪_single} ≅ 𝒜` and `𝒜_{𝒪_full} ≅ 𝒜_det`
(framework.tex:48), the already-unambiguous isomorphism (framework.tex:58-61), efficiency
and time analysis (framework.tex:16-22, 50-67), common-future disambiguation, and the
co-reachability claim of framework.tex:13.
-/

namespace Formalization4CariEsa26Nfa

/-- `prop:frameworkEquivalence`, full construction: for every NFA `M` and every partition
oracle `O`, the framework automaton `𝒜_𝒪 = framework M O` (on all of `2^Q`) accepts exactly
the language of `M`. -/
theorem framework_accepts_eq (hprior : Prior) {α σ : Type*} (M : NFA α σ)
    (O : Set σ → Set (Set σ)) (hO : ∀ S, IsPartitionOf S (O S)) :
    (framework M O).accepts = M.accepts := by
    exact Formalization4CariEsa26Nfa.Analysis.framework_accepts_eq_proof hprior (α := α) (σ := σ) M O hO

/-- `prop:frameworkEquivalence`, trimmed reading (framework.tex:39): the restriction of
`𝒜_𝒪` to the subsets reachable from `𝒪(I)` also accepts exactly the language of `M`. -/
theorem framework_restrictReachable_accepts_eq (hprior : Prior) {α σ : Type*}
    (M : NFA α σ) (O : Set σ → Set (Set σ)) (hO : ∀ S, IsPartitionOf S (O S)) :
    (restrictReachable (framework M O)).accepts = M.accepts := by
    exact Formalization4CariEsa26Nfa.Analysis.framework_restrictReachable_accepts_eq_proof hprior (α := α) (σ := σ) M O hO

/-- **`prop:frameworkEquivalence`** (framework.tex:43-45). For every NFA `M` and every
partition oracle `O` of `M`, `L(M) = L(𝒜_𝒪)`, for `𝒜_𝒪` read both as the full
construction on `2^Q` and as its part reachable from `𝒪(I)`. -/
theorem framework_language_eq (hprior : Prior) {α σ : Type*} (M : NFA α σ)
    (O : Set σ → Set (Set σ)) (hO : ∀ S, IsPartitionOf S (O S)) :
    (framework M O).accepts = M.accepts ∧
      (restrictReachable (framework M O)).accepts = M.accepts :=
  ⟨framework_accepts_eq hprior M O hO, framework_restrictReachable_accepts_eq hprior M O hO⟩

/-! ## `theo:UFA-disambiguation` — the common-future scheme `𝒟_CF`

Paper: sections/disambiguationConditions-new.tex:44-47 (statement), proof at
sections/app-disambiguationConditions.tex:155-188.

> For every NFA `𝒜 = (Q, Σ, Δ, I, F)`: (1) `𝒜_{𝒪_CF}` is always unambiguous; (2) if `𝒜` is
> unambiguous, then `𝒜_{𝒪_CF}` and `𝒜` are isomorphic; and (3) the relation `CF_𝒜` can be
> computed in time `O(|𝒜|²)`. That is, the disambiguation scheme `𝒟_CF` that assigns the
> relational partition oracle `𝒪_CF` is an efficient UFA-disambiguation scheme.

### What is stated (one part theorem per claim, then the capstone)

* `cfFramework_isUnambiguous` — part (1), for both readings of `𝒜_{𝒪_CF}`: the full
  construction `framework M (cfOracle M)` and its part reachable from `𝒪_CF(I)`
  (`restrictReachable`, framework.tex:39).
* `cfFramework_iso_of_isUnambiguous` — part (2), for the reachable part only.
* `cfProgram_correct` — part (3), correctness: the run of `Program.cfProgram A L` returns
  exactly `CF_𝒜 = {(p, q) | commonFuture A.toNFA p q}` (both inclusions; the paper proves only
  "reachable from `F × F` ⇒ common future").
* `cfProgram_time` — part (3), time: one constant `C`, chosen before the types, the NFA and its
  listing, with `Charged.steps unitRate (cfProgram A L) ≤ C · |𝒜|² + C`.
* `ufa_disambiguation_cf` — the capstone, the conjunction (1) ∧ (2) ∧ (3), where (3) states
  correctness and time of the **same** run under one `∃ C`.

### Hypotheses, checked against the paper's trim convention (preliminaries-new.tex:17)

* Part (1): **no hypothesis on `M`** (no trim, finiteness, partition, symmetry or
  reflexivity hypothesis). That `cfOracle M` is a partition oracle is a proof obligation
  (from symmetry of `commonFuture`), not an assumption.
* Part (2): exactly `hU : IsUnambiguous M` (stated in the theorem) and
  `hreach : ∀ q, q ∈ reachableStates M`, the **reachability half** of the paper's global trim
  convention. Without `hreach` the unreachable states of `M` have no image in the reachable
  part of `𝒜_{𝒪_CF}`. Co-reachability, the other half, is not assumed: the paper uses it only
  to make `CF_𝒜` reflexive (disambiguationConditions-new.tex:34), which the `ReflTransGen`
  encoding of `κ` in `relOracle` makes unnecessary. Under the paper's convention the statement
  therefore implies the paper's part (2).
* Part (3): no trim hypothesis. The input is a finite explicit `FinNFA α σ` with
  `[Fintype σ] [DecidableEq σ] [DecidableEq α]` (no `Fintype α`; `|Σ|` is not part of
  `|𝒜| = |Q| + |Δ| = FinNFA.size`), presented to the computable program by a
  `Program.Listing A`, and the claim is for **every** listing (any input order). The
  universe of `α`, `σ` is `Type` (= `Type 0`), because arlib's charged carriers are stated
  for `Type`. Unit cost per paper-level operation (`Model/Operations.lean`, `unitRate`): pair
  inspection, letter comparison, `Visited` membership/insertion on `Q × Q`, adjacency
  lookup/insertion, worklist push/pop. This is the paper's own convention; no machine model.
* `hprior : Prior` — the same (field-less, hence inhabited by `⟨⟩`) record the theorems
  above take; this theorem borrows nothing from prior work.

### Correspondence ledger

* disambiguationConditions-new.tex:30-31 "common future", `CF_𝒜` → `commonFuture` (Prelude);
  the empty word is allowed.
* disambiguationConditions-new.tex:9-17, 35 `𝒪_R(S) = κ(R ∩ S×S)`, `𝒪_CF` → `relOracle`,
  `cfOracle` (Prelude). Represented differently (statement decision): blocks are
  `ReflTransGen`-classes of `R` restricted to `S`; equal to `κ(R ∩ S×S)` when `R` is reflexive
  on `S`, i.e. on trimmed NFAs for `CF_𝒜`; on other NFAs it adds singleton blocks, so it is a
  conservative extension.
* framework.tex:29-39 `𝒜_{𝒪_CF}` → `framework M (cfOracle M)`, trimmed reading
  `restrictReachable (framework M (cfOracle M))`.
* preliminaries-new.tex:3-8, 20 accepting run, UFA → `AcceptingRun`, `IsUnambiguous`
  (runs are state sequences; the empty word is included).
* preliminaries-new.tex:14 "isomorphic" → `NFAIso` (a bijection of states preserving and
  reflecting start, accept and step); the intended renaming is `q ↦ {q}`
  (app-disambiguationConditions.tex:29) — not fixed by the statement, which asks for some
  isomorphism.
* preliminaries-new.tex:14 `|𝒜| = |Q| + |Δ|` → `FinNFA.size`.
* app-disambiguationConditions.tex:186-187 (with :3-19) the `CF_𝒜` construction →
  `Program.cfProgram` (phases S1-S5, see `Model/Program.lean`); its output observation is
  `(cfProgram A L).val.toFinset`, its time `Charged.steps unitRate (cfProgram A L)`.
* "time `O(|𝒜|²)`" → `∃ C : ℕ, … ≤ C * A.size ^ 2 + C`, `C` uniform over `α`, `σ`, `A`, `L`;
  the additive `C` covers `|𝒜| = 0`, where the run still charges one empty `dequeue`.

### Paper issues recorded (not hypotheses)

* **Part (2) proof defect** (app-disambiguationConditions.tex:180-183): "`𝒪_CF` partitions the
  state set into singletons" is false for general `S ⊆ Q`. Counterexample:
  `Q = {p, q}`, `I = {p}`, `F = {p, q}`, `Δ = {(p, a, q)}` is trimmed and unambiguous, yet
  `CF(p, q)` holds via `ε`, so `𝒪_CF({p, q}) = {{p, q}}`. Only the *reachable* blocks are
  singletons; the theorem is unaffected, and the proof must go through reachable blocks
  (prop:frameworkIsomorphic read as "every reachable state of `𝒜_𝒪` is a singleton").
* **Part (1) proof**: the run labels `v_i` in `S_{i-1} →(a_i, v_i) S_i` are undefined for
  Boolean NFAs and are ignored; the divergence case `i = 0` and the shared parent set are
  proof obligations.
* **Part (3) proof**: only "reachable ⇒ common future" is argued; completeness (the converse)
  is part of `cfProgram_correct`.

### Efficiency of the common-future oracle

The theorem `cfOracle_efficient` below supplies the polynomial-time oracle required by
framework.tex:50-52. For an explicit finite automaton and a listing of the subset,
the same program returns the specified components and uses at most `C · |𝒜|² + C`
charged steps. The paper compares the cost of computing the common-future relation
with the classical unambiguity test (disambiguationConditions-new.tex:49).
-/

/-- **`theo:UFA-disambiguation`, part (1)** (disambiguationConditions-new.tex:45; proof
app-disambiguationConditions.tex:161-177). For every NFA `M`, the framework automaton
`𝒜_{𝒪_CF}` is unambiguous: every word has at most one accepting run. Stated for the full
construction `framework M (cfOracle M)` and for its part reachable from `𝒪_CF(I)`
(framework.tex:39). No hypothesis on `M`. -/
theorem cfFramework_isUnambiguous (hprior : Prior) {α σ : Type*} (M : NFA α σ) :
    IsUnambiguous (framework M (cfOracle M)) ∧
      IsUnambiguous (restrictReachable (framework M (cfOracle M))) := by
    exact Formalization4CariEsa26Nfa.Analysis.cfFramework_isUnambiguous_proof hprior (α := α) (σ := σ) M

/-- **`theo:UFA-disambiguation`, part (2)** (disambiguationConditions-new.tex:45; proof
app-disambiguationConditions.tex:180-183 via prop:frameworkIsomorphic). If `M` is unambiguous,
then the part of `𝒜_{𝒪_CF}` reachable from `𝒪_CF(I)` (framework.tex:39) is isomorphic to `M`.
`hreach` is the reachability half of the paper's trim convention (preliminaries-new.tex:17);
co-reachability is not needed. The full construction on `2^Q` is never isomorphic to `M`, so
the trimmed reading is the only one stated. -/
theorem cfFramework_iso_of_isUnambiguous (hprior : Prior) {α σ : Type*} (M : NFA α σ)
    (hU : IsUnambiguous M) (hreach : ∀ q, q ∈ reachableStates M) :
    Nonempty (NFAIso M (restrictReachable (framework M (cfOracle M)))) := by
    exact Formalization4CariEsa26Nfa.Analysis.cfFramework_iso_of_isUnambiguous_proof hprior (α := α) (σ := σ) M hU hreach

/-- **`theo:UFA-disambiguation`, part (3), correctness** (app-disambiguationConditions.tex:
186-187). For every finite explicit NFA `A` and every listing `L` of its data, the run of
`Program.cfProgram A L` returns exactly `CF_𝒜`: a pair `(p, q)` is in the returned `Visited`
set iff `p` and `q` share a common future in `A.toNFA` — the same relation that defines
`cfOracle`. Both inclusions are claimed; the converse is the direction the paper omits. -/
theorem cfProgram_correct (hprior : Prior) {α σ : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq α] (A : FinNFA α σ) (L : Program.Listing A) (p q : σ) :
    (p, q) ∈ (Program.cfProgram A L).val.toFinset ↔ commonFuture A.toNFA p q := by
    exact Formalization4CariEsa26Nfa.Analysis.cfProgram_correct_proof hprior (α := α) (σ := σ) A L p q

/-- **`theo:UFA-disambiguation`, part (3), time** (disambiguationConditions-new.tex:45; proof
app-disambiguationConditions.tex:186-187, product cost at :11-13). There is one constant `C`,
fixed before the types, the NFA and its listing, such that the run of `Program.cfProgram A L`
takes at most `C · |𝒜|² + C` unit-cost steps, `|𝒜| = |Q| + |Δ| = A.size`. -/
theorem cfProgram_time (hprior : Prior) :
    ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A),
      Arlib.Computation.Charged.steps Model.Operations.unitRate (Program.cfProgram A L) ≤
        C * A.size ^ 2 + C := by
    exact Formalization4CariEsa26Nfa.Analysis.cfProgram_time_proof hprior

/-- **`theo:UFA-disambiguation`** (disambiguationConditions-new.tex:44-47). For the
common-future oracle `𝒪_CF = cfOracle M`:

1. for every NFA `M`, `𝒜_{𝒪_CF}` is unambiguous, read both as the full construction and as
   its part reachable from `𝒪_CF(I)`;
2. for every unambiguous NFA `M` all of whose states are reachable (the paper's trim
   convention, reachability half), the reachable part of `𝒜_{𝒪_CF}` is isomorphic to `M`;
3. there is one constant `C` such that for every finite explicit NFA `A` and every listing `L`
   of it, the same run of `Program.cfProgram A L` returns exactly `CF_𝒜` and takes at most
   `C · |𝒜|² + C` unit-cost steps.

The separate theorem `cfOracle_efficient` gives the correctness and time bound for
computing the components `𝒪_CF(S)` used by this scheme. -/
theorem ufa_disambiguation_cf.{u, v} (hprior : Prior) :
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ),
      IsUnambiguous (framework M (cfOracle M)) ∧
        IsUnambiguous (restrictReachable (framework M (cfOracle M)))) ∧
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ), IsUnambiguous M →
      (∀ q, q ∈ reachableStates M) →
        Nonempty (NFAIso M (restrictReachable (framework M (cfOracle M))))) ∧
    (∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A),
      (∀ p q : σ, (p, q) ∈ (Program.cfProgram A L).val.toFinset ↔ commonFuture A.toNFA p q) ∧
        Arlib.Computation.Charged.steps Model.Operations.unitRate (Program.cfProgram A L) ≤
          C * A.size ^ 2 + C) := by
  exact Formalization4CariEsa26Nfa.Analysis.ufa_disambiguation_cf_proof hprior

/-- **The common-future oracle is computable: correctness** (framework.tex:50-52,
disambiguationConditions-new.tex:14, 35, 42). For every finite explicit NFA `A`, every listing
`L` of its data, every finite set of states `S` and every listing `LS` of `S`, the blocks
returned by the run of `Program.cfOracleProgram A L S LS` form exactly `𝒪_CF(S)`, i.e.
`cfOracle A.toNFA ↑S` (the same oracle as in `theo:UFA-disambiguation`). -/
theorem cfOracleProgram_correct (hprior : Prior) {α σ : Type} [DecidableEq σ] [DecidableEq α]
    (A : FinNFA α σ) (L : Program.Listing A) (S : Finset σ) (LS : Program.StateListing S) :
    {B : Set σ | ∃ R ∈ (Program.cfOracleProgram A L S LS).val.toList, B = ↑R.toFinset}
      = cfOracle A.toNFA ↑S := by
    exact Formalization4CariEsa26Nfa.Analysis.cfOracleProgram_correct_proof hprior (α := α) (σ := σ) A L S LS

/-- **The common-future oracle is computable: time** (framework.tex:50-52: polynomial in `|𝒜|`
and `|S|`). There is one constant `C`, fixed before the types, the NFA, the set `S` and the
listings, such that the run of `Program.cfOracleProgram A L S LS` takes at most
`C · |𝒜|² + C` unit-cost steps, `|𝒜| = |Q| + |Δ| = A.size`. -/
theorem cfOracleProgram_time (hprior : Prior) :
    ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A) (S : Finset σ) (LS : Program.StateListing S),
      Arlib.Computation.Charged.steps Model.Operations.unitRate
        (Program.cfOracleProgram A L S LS) ≤ C * A.size ^ 2 + C := by
    exact Formalization4CariEsa26Nfa.Analysis.cfOracleProgram_time_proof hprior

/-- **`𝒟_CF` is efficient** (framework.tex:50-52, disambiguationConditions-new.tex:46): one
constant `C` such that for every finite explicit NFA `A`, every finite `S ⊆ Q` and all
listings, the same run of `Program.cfOracleProgram A L S LS` returns exactly
`cfOracle A.toNFA ↑S` and takes at most `C · |𝒜|² + C` unit-cost steps. -/
theorem cfOracle_efficient (hprior : Prior) :
    ∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A) (S : Finset σ) (LS : Program.StateListing S),
      {B : Set σ | ∃ R ∈ (Program.cfOracleProgram A L S LS).val.toList, B = ↑R.toFinset}
          = cfOracle A.toNFA ↑S ∧
        Arlib.Computation.Charged.steps Model.Operations.unitRate
          (Program.cfOracleProgram A L S LS) ≤ C * A.size ^ 2 + C := by
  obtain ⟨C, hC⟩ := cfOracleProgram_time hprior
  exact ⟨C, fun α σ _ _ _ A L S LS =>
    ⟨cfOracleProgram_correct hprior A L S LS, hC α σ A L S LS⟩⟩

/-- Common-future disambiguation including the efficient-scheme conclusion
(sections/disambiguationConditions-new.tex, lines 44–47). The first three
conjuncts are the original numbered claims. The fourth computes the partition
of every input subset, charging for the entire oracle run as required in
sections/framework.tex, lines 50–52. The last conjunct gives the partition
property and language preservation for both readings of the construction. -/
theorem ufa_disambiguation_cf_full.{u, v} (hprior : Prior) :
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ),
      IsUnambiguous (framework M (cfOracle M)) ∧
        IsUnambiguous (restrictReachable (framework M (cfOracle M)))) ∧
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ), IsUnambiguous M →
      (∀ q, q ∈ reachableStates M) →
        Nonempty (NFAIso M (restrictReachable (framework M (cfOracle M))))) ∧
    (∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A),
      (∀ p q : σ, (p, q) ∈ (Program.cfProgram A L).val.toFinset ↔ commonFuture A.toNFA p q) ∧
        Arlib.Computation.Charged.steps Model.Operations.unitRate (Program.cfProgram A L) ≤
          C * A.size ^ 2 + C) ∧
    (∃ C : ℕ, ∀ (α σ : Type) [Fintype σ] [DecidableEq σ] [DecidableEq α]
      (A : FinNFA α σ) (L : Program.Listing A) (S : Finset σ) (LS : Program.StateListing S),
      {B : Set σ | ∃ R ∈ (Program.cfOracleProgram A L S LS).val.toList, B = ↑R.toFinset}
          = cfOracle A.toNFA ↑S ∧
        Arlib.Computation.Charged.steps Model.Operations.unitRate
          (Program.cfOracleProgram A L S LS) ≤ C * A.size ^ 2 + C) ∧
    (∀ {α : Type u} {σ : Type v} (M : NFA α σ),
      (∀ S, IsPartitionOf S (cfOracle M S)) ∧
        (framework M (cfOracle M)).accepts = M.accepts ∧
        (restrictReachable (framework M (cfOracle M))).accepts = M.accepts) := by
  have h := ufa_disambiguation_cf.{u, v} hprior
  exact ⟨h.1, h.2.1, h.2.2, cfOracle_efficient hprior, Analysis.cfOracle_language hprior⟩

end Formalization4CariEsa26Nfa

#modelClosureOfType Formalization4CariEsa26Nfa.framework_language_eq
#print axioms Formalization4CariEsa26Nfa.framework_language_eq
#surplusIn Formalization4CariEsa26Nfa.Model from Formalization4CariEsa26Nfa.framework_language_eq Formalization4CariEsa26Nfa.ufa_disambiguation_cf Formalization4CariEsa26Nfa.cfOracle_efficient Formalization4CariEsa26Nfa.ufa_disambiguation_cf_full

#modelClosureOfType Formalization4CariEsa26Nfa.ufa_disambiguation_cf
#print axioms Formalization4CariEsa26Nfa.ufa_disambiguation_cf

#modelClosureOfType Formalization4CariEsa26Nfa.cfOracle_efficient
#print axioms Formalization4CariEsa26Nfa.cfOracle_efficient

#modelClosureOfType Formalization4CariEsa26Nfa.ufa_disambiguation_cf_full
#print axioms Formalization4CariEsa26Nfa.ufa_disambiguation_cf_full
