import Formalization7KrapivinSat26Cnf.Model.Prelude
import Formalization7KrapivinSat26Cnf.Meta.CostSeal
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# The multipartite encoding `ME_n` and its sub-encodings, as executable Lean

This file transcribes the CNF constructions behind `thm:am1`:

* `PE` — Chen's product encoding (main.tex:306-310);
* `AMOInd` — the `AtMostOne'(x_1, …, x_m; z)` encoding of `lem-amo-indicator`
  (appendix/amo_proofs.tex:5-9);
* `GPE2` — the generalized product encoding of `AtMost_2` (main.tex:492-501);
* `ME` — the multipartite encoding of `AtMostOne(x_1, …, x_n)` (main.tex:355-359).

There is no resource claim of running time in the paper: the clause and auxiliary
counts are static read-offs of the returned formula (`Enc.clauseCount`,
`Enc.auxCount` in `Model/Prelude.lean`). So nothing here is charged and there is no
cost currency. Every definition is computable.

Every encoding is an `Enc X`: its own auxiliary type and a clause `Finset` over
`X ⊕ Aux`. A sub-encoding is embedded into a larger one by `rename` along an
injective map whose image on the sub-encoding's auxiliaries is a fresh summand of
the outer auxiliary type, so namespaces of different copies are disjoint by
construction (the paper assumes fresh auxiliaries silently).

## Correspondence ledger

Paper step → Lean:

* ME-1, main.tex:355 "`p := ⌈n^{1/6}⌉ + 1`, `q := ⌈√2·n^{1/3}⌉`" → `parts`, `partSize`.
  Computed exactly with natural numbers: `parts n - 1` is the least `k` with
  `n ≤ k^6`, and `partSize n` is the least `t` with `8 n² ≤ t^6`
  (`√2·n^{1/3} ≤ t ⟺ 8n² ≤ t^6`). *Representation choice*: real ceilings are not
  computable; the equalities with the paper's real formulas are the open
  obligations `Formalization7KrapivinSat26Cnf.parts_eq_paper` and
  `Formalization7KrapivinSat26Cnf.partSize_eq_paper` in `Model/Theorem.lean`.
* ME-1 "complete `p`-partite graph with `q` vertices within each part" →
  `Vertex p q = Fin p × Fin q` (part, position); its edges `crossEdges p q`, every
  unordered cross-part edge `{u, w}` listed once as the pair `(u, w)` with
  `u.1 < w.1` (diagonal and same-part pairs never occur). "`|E(G)| = C(p,2)q² ≥ n`"
  → the guard of `ME`, whose truth for every `n` is the open obligation
  `Formalization7KrapivinSat26Cnf.edge_capacity`.
* ME-2 "assign `x_1..x_n` to distinct edges" → `edgeOf`: input `a` gets the `a`-th
  cross-part edge (any injection is allowed by the paper; this one is fixed).
* ME-3 "discard any vertex not incident to an edge from `E`" → `UsedVertex`: only
  endpoints of assigned edges get a vertex variable.
* ME-4 "auxiliary variables `v_i` (`i ∈ V(G)`) and `z_k` (`k ∈ [p]`)" → `MEAux`:
  `v` for used vertices, `z_k` for **every** `k : Fin p` (also for parts with no
  used vertex), then the auxiliaries of each part's `AMOInd` copy (a `Sigma` over
  parts) and of the `GPE2` copy.
* ME-5 "`(¬x_{ij} ∨ v_i) ∧ (¬x_{ij} ∨ v_j)`" → `edgeClauses` (two clauses per input).
* ME-6 "`⋀_k AMO'({v_i | i ∈ P_k}; z_k)`" → `partClauses`: `AMOInd m_k` on the used
  vertices of part `k` (enumerated by `partVertices`), with `z_k` as its extra
  **input** (not an auxiliary).
* ME-7 "`AMT(z_1, …, z_p)` by the generalized product encoding" → `amtClauses`:
  `GPE2 p` on `z_1, …, z_p`.
* Returned value → `ME n : Enc (Fin n)`, built by `meLevel`.
* AMO'-1 (appendix/amo_proofs.tex:5-9): grid side `⌈√m⌉` → `ceilSqrt`; renaming into
  the grid → `gridCell`; `(¬x_{ij} ∨ r_i) ∧ (¬x_{ij} ∨ c_j) ∧ PE(r) ∧ PE(c)` →
  `productLevel`; `⋀_{i ∈ [p]} (¬r_i ∨ z)` → the second block of `AMOInd`.
* PE (main.tex:306-310): base case `m ≤ 4` direct pairwise → `directAMO`; otherwise
  `productLevel` with two recursive `PE (ceilSqrt m)` copies.
* GPE_2 (main.tex:492-501): cube side `⌈m^{1/3}⌉` → `ceilCbrt`; placement →
  `cubeCell`; "each variable implies the three rods it belongs to" → the first
  three blocks of `cubeLevel`; "`AMT(A_{y,z}) ∧ AMT(A_{x,z}) ∧ AMT(A_{x,y})`" → its
  three recursive `GPE2 (s*s)` copies.

Parameters → Lean: `n` is the index of `ME`; `p = parts n`, `q = partSize n`;
`m_k = (partVertices h k).length`; grid side `s = ceilSqrt m`; cube side
`s = ceilCbrt m`.

Lines represented differently, with their classification:

* **GPE_2 base case (model choice, not in the compiled paper).** The paper gives no
  base case for `k = 2`, and the recursion on `⌈m^{1/3}⌉²` rods does not shrink at
  `m ∈ {2, 3, 4, 9}`. `GPE2 m` uses the direct encoding `⋀_{a<b<c} (¬z_a ∨ ¬z_b ∨ ¬z_c)`
  (`directAMT`) for `m ≤ 9`; this changes only `O(1)` clauses and auxiliaries.
* **Grid and cube sides (representation choice).** `ceilSqrt m` and `ceilCbrt m` are
  the least `s ≤ m` with `m ≤ s²` (resp. `m ≤ s³`); their agreement with `⌈√m⌉₊` and
  `⌈m^{1/3}⌉₊`, including `m = 0`, is the open obligation
  `Formalization7KrapivinSat26Cnf.ceilSqrt_eq_paper` / `ceilCbrt_eq_paper`.
* **Never-taken guards (not in the paper).** To keep termination and edge-capacity
  proofs out of the definitions, `PE`, `AMOInd`, `GPE2` and `ME` test the arithmetic
  fact they need with a `dite` and fall back to a direct encoding when it fails
  (`directAMO`, `directAMOInd`, `directAMT`). Each fallback is itself a correct
  encoding. That the paper's branch is always taken is stated as the open
  obligations `Formalization7KrapivinSat26Cnf.pe_guard`, `amoInd_guard`,
  `gpe2_guard` and `edge_capacity` in `Model/Theorem.lean`.
* **Edges as ordered pairs (representation choice).** An unordered edge `{u, w}`
  with `u, w` in different parts is represented by its unique ordering with
  `u.1 < w.1`.

## Subroutines

All subroutines are same-paper constructions implemented here; none is borrowed and
nothing is assumed in `Model/Prior.lean`. Their correctness facts are internal proof
obligations for `Analysis/`, never hypotheses.

* `PE m : Enc (Fin m)` — main.tex:306-310 (cited to Chen). Input: `m`. Output:
  clauses over `Fin m ⊕ Aux`. Validity: none. Obligations: encodes `AMO m`;
  `PE m ∧ x_a ⊢₁ ¬x_b` for `a ≠ b`; `|PE m| ≤ 2m + C(√m + 1)`,
  `aux ≤ C(√m + 1)` uniformly in `m`.
* `AMOInd m : Enc (Fin m ⊕ Unit)` — lem-amo-indicator (main.tex:344-349,
  appendix/amo_proofs.tex:3-11). Inputs `x_1..x_m` (`Sum.inl`) and `z` (`Sum.inr ()`).
  Obligations: encodes `AMO(x) ∧ ⋀_i (x_i → z)`; `x_i ⊢₁ z`, `x_i ⊢₁ ¬x_{i'}`
  (`i ≠ i'`), `¬z ⊢₁ ¬x_i`; `|AMOInd m| ≤ 2m + C(√m + 1)`, `aux ≤ C(√m + 1)`, and the
  `2m` projection clauses are distinct (for the two-sided count).
* `GPE2 m : Enc (Fin m)` — main.tex:492-501 (cited to Frisch–Giannaros; its
  correctness follows from lem-project, appendix/dgpe.tex:1-9). Obligations: encodes
  `AtMost_2`; `z_a ∧ z_b ⊢₁ ¬z_c` for pairwise distinct `a, b, c`; `|GPE2 m|`,
  `aux ≤ C(m + 1)`. The sharp `3m + O(m^{2/3})` count is not needed for `thm:am1` and
  is not a target.
* `ME n : Enc (Fin n)` — the theorem's object; its claims are in `Model/Theorem.lean`.
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf.Program

open Formalization7KrapivinSat26Cnf

/-! ### Literals, renaming, arithmetic helpers -/

/-- The negative literal `¬v`. -/
def negLit {V : Type} (v : V) : Lit V := (v, false)

/-- The positive literal `v`. -/
def posLit {V : Type} (v : V) : Lit V := (v, true)

/-- Rename the variables of a CNF along `f` (used with injective `f` only). -/
def rename {V W : Type} [DecidableEq W] (f : V → W) (φ : CNF V) : CNF W :=
  φ.image fun C => C.image fun l => (f l.1, l.2)

/-- The least `k ≤ bound` satisfying `P`, or `bound` if there is none. -/
def leastUpTo (bound : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range (bound + 1)).find? P).getD bound

/-- `⌈√m⌉`: the least `s` with `m ≤ s²` (and `s ≤ m`). -/
def ceilSqrt (m : ℕ) : ℕ := leastUpTo m fun s => decide (m ≤ s * s)

/-- `⌈m^{1/3}⌉`: the least `s` with `m ≤ s³` (and `s ≤ m`). -/
def ceilCbrt (m : ℕ) : ℕ := leastUpTo m fun s => decide (m ≤ s * s * s)

/-- ME-1: the number of parts `p = ⌈n^{1/6}⌉ + 1` (main.tex:355), computed as one more
than the least `k` with `n ≤ k^6`. -/
def parts (n : ℕ) : ℕ := leastUpTo n (fun k => decide (n ≤ k ^ 6)) + 1

/-- ME-1: the number of vertices per part `q = ⌈√2 · n^{1/3}⌉` (main.tex:355), computed as
the least `t` with `8 n² ≤ t^6`. -/
def partSize (n : ℕ) : ℕ := leastUpTo (2 * n) fun t => decide (8 * n ^ 2 ≤ t ^ 6)

/-! ### Direct encodings (base cases and never-taken fallbacks) -/

/-- The direct (pairwise) encoding of `AtMostOne(x_1..x_m)`:
`⋀_{i<j} (¬x_i ∨ ¬x_j)` (main.tex:187-190, 310). No auxiliaries. -/
def directAMO (m : ℕ) : Enc (Fin m) where
  Aux := Empty
  cnf := (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 < ij.2).image fun ij =>
    ({negLit (Sum.inl ij.1), negLit (Sum.inl ij.2)} : Clause _)

/-- The direct encoding of `AtMostOne'(x_1..x_m; z)`:
`⋀_{i<j} (¬x_i ∨ ¬x_j) ∧ ⋀_i (¬x_i ∨ z)`. Used only as the never-taken fallback of
`AMOInd`. -/
def directAMOInd (m : ℕ) : Enc (Fin m ⊕ Unit) where
  Aux := Empty
  cnf :=
    ((Finset.univ.filter fun ij : Fin m × Fin m => ij.1 < ij.2).image fun ij =>
      ({negLit (Sum.inl (Sum.inl ij.1)), negLit (Sum.inl (Sum.inl ij.2))} : Clause _)) ∪
    (Finset.univ.image fun i : Fin m =>
      ({negLit (Sum.inl (Sum.inl i)), posLit (Sum.inl (Sum.inr ()))} : Clause _))

/-- The direct encoding of `AtMost_2(z_1..z_m)`: `⋀_{a<b<c} (¬z_a ∨ ¬z_b ∨ ¬z_c)`.
**Model choice:** this is the base case of `GPE2` for `m ≤ 9`, which the compiled
paper does not give. No auxiliaries. -/
def directAMT (m : ℕ) : Enc (Fin m) where
  Aux := Empty
  cnf := (Finset.univ.filter fun t : Fin m × Fin m × Fin m =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2).image fun t =>
    ({negLit (Sum.inl t.1), negLit (Sum.inl t.2.1), negLit (Sum.inl t.2.2)} : Clause _)

/-! ### Chen's product encoding and its `AtMostOne'` extension -/

/-- Auxiliaries of one product level with grid side `s` over a recursive encoding with
auxiliaries `A`: rows `r_i`, columns `c_j`, then the auxiliaries of `PE(r)` and of
`PE(c)`. -/
def ProductAux (s : ℕ) (A : Type) : Type := Fin s ⊕ Fin s ⊕ A ⊕ A

instance instFintypeProductAux (s : ℕ) (A : Type) [Fintype A] : Fintype (ProductAux s A) :=
  inferInstanceAs (Fintype (Fin s ⊕ Fin s ⊕ A ⊕ A))

instance instDecidableEqProductAux (s : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (ProductAux s A) :=
  inferInstanceAs (DecidableEq (Fin s ⊕ Fin s ⊕ A ⊕ A))

/-- Row variable `r_i`. -/
def prodRow {X A : Type} {s : ℕ} (i : Fin s) : X ⊕ ProductAux s A := Sum.inr (Sum.inl i)

/-- Column variable `c_j`. -/
def prodCol {X A : Type} {s : ℕ} (j : Fin s) : X ⊕ ProductAux s A :=
  Sum.inr (Sum.inr (Sum.inl j))

/-- Auxiliary of the row copy `PE(r_1..r_s)`. -/
def prodRowAux {X A : Type} {s : ℕ} (y : A) : X ⊕ ProductAux s A :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))

/-- Auxiliary of the column copy `PE(c_1..c_s)`. -/
def prodColAux {X A : Type} {s : ℕ} (y : A) : X ⊕ ProductAux s A :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))

/-- The renaming `x_1..x_m ↦ x_{i,j}`: input `a` sits in cell `(a / s, a % s)` of the
`s × s` grid; injective because `m ≤ s²`. -/
def gridCell {m s : ℕ} (h : m ≤ s * s) (a : Fin m) : Fin s × Fin s :=
  finProdFinEquiv.symm (Fin.castLE h a)

/-- One level of the product encoding (main.tex:308, appendix/amo_proofs.tex:7), for
grid inputs `x a` (`a : Fin m`) placed in the `s × s` grid and a recursive encoding `E`
on `s` inputs:
`⋀_a (¬x_a ∨ r_{row a}) ∧ ⋀_a (¬x_a ∨ c_{col a}) ∧ E(r_1..r_s) ∧ E(c_1..c_s)`. -/
def productLevel {X : Type} [DecidableEq X] {m s : ℕ} (x : Fin m → X) (h : m ≤ s * s)
    (E : Enc (Fin s)) : CNF (X ⊕ ProductAux s E.Aux) :=
  (Finset.univ.image fun a : Fin m =>
      ({negLit (Sum.inl (x a)), posLit (prodRow (gridCell h a).1)} : Clause _)) ∪
    (Finset.univ.image fun a : Fin m =>
      ({negLit (Sum.inl (x a)), posLit (prodCol (gridCell h a).2)} : Clause _)) ∪
    rename (Sum.elim prodRow prodRowAux) E.cnf ∪
    rename (Sum.elim prodCol prodColAux) E.cnf

/-- **Chen's product encoding** `PE(x_1..x_m)` (main.tex:306-310). For `m ≤ 4` the direct
encoding; otherwise one product level with side `s = ⌈√m⌉` and two recursive copies
`PE(r_1..r_s)`, `PE(c_1..c_s)`. The `dite` guard `s < m ∧ m ≤ s²` holds for every
`m ≥ 5` (open obligation `pe_guard`); its `else` branch is never taken. -/
def PE (m : ℕ) : Enc (Fin m) :=
  if m ≤ 4 then directAMO m
  else if h : ceilSqrt m < m ∧ m ≤ ceilSqrt m * ceilSqrt m then
    let E := PE (ceilSqrt m)
    { Aux := ProductAux (ceilSqrt m) E.Aux
      cnf := productLevel id h.2 E }
  else directAMO m
termination_by m
decreasing_by exact h.1

/-- **The `AtMostOne'(x_1..x_m; z)` encoding** of lem-amo-indicator
(appendix/amo_proofs.tex:5-9). Inputs: `x_a = Sum.inl a` and `z = Sum.inr ()`; `z` is
an input, not an auxiliary. Clauses: one product level with side `s = ⌈√m⌉`, two copies
of `PE` on `s` variables, and `(¬r_i ∨ z)` for every row `i ∈ [s]` (including empty
rows). The guard `m ≤ s²` always holds (open obligation `amoInd_guard`). -/
def AMOInd (m : ℕ) : Enc (Fin m ⊕ Unit) :=
  if h : m ≤ ceilSqrt m * ceilSqrt m then
    let E := PE (ceilSqrt m)
    { Aux := ProductAux (ceilSqrt m) E.Aux
      cnf := productLevel Sum.inl h E ∪
        Finset.univ.image fun i : Fin (ceilSqrt m) =>
          ({negLit (prodRow i), posLit (Sum.inl (Sum.inr ()))} : Clause _) }
  else directAMOInd m

/-! ### The generalized product encoding of `AtMost_2` -/

/-- Auxiliaries of one cube level with side `s`: the `s²` rods `r^x_{y,z}`, the `s²`
rods `r^y_{x,z}`, the `s²` rods `r^z_{x,y}`, then the auxiliaries of the three
recursive copies `AMT(A_{y,z})`, `AMT(A_{x,z})`, `AMT(A_{x,y})`. A rod is indexed by
`finProdFinEquiv` of its two coordinates. -/
def CubeAux (s : ℕ) (A : Type) : Type :=
  Fin (s * s) ⊕ Fin (s * s) ⊕ Fin (s * s) ⊕ A ⊕ A ⊕ A

instance instFintypeCubeAux (s : ℕ) (A : Type) [Fintype A] : Fintype (CubeAux s A) :=
  inferInstanceAs (Fintype (Fin (s * s) ⊕ Fin (s * s) ⊕ Fin (s * s) ⊕ A ⊕ A ⊕ A))

instance instDecidableEqCubeAux (s : ℕ) (A : Type) [DecidableEq A] :
    DecidableEq (CubeAux s A) :=
  inferInstanceAs (DecidableEq (Fin (s * s) ⊕ Fin (s * s) ⊕ Fin (s * s) ⊕ A ⊕ A ⊕ A))

/-- Rod `r^x_{y,z}` (visible from the `yz` face). -/
def rodX {m s : ℕ} {A : Type} (r : Fin (s * s)) : Fin m ⊕ CubeAux s A := Sum.inr (Sum.inl r)

/-- Rod `r^y_{x,z}` (visible from the `xz` face). -/
def rodY {m s : ℕ} {A : Type} (r : Fin (s * s)) : Fin m ⊕ CubeAux s A :=
  Sum.inr (Sum.inr (Sum.inl r))

/-- Rod `r^z_{x,y}` (visible from the `xy` face). -/
def rodZ {m s : ℕ} {A : Type} (r : Fin (s * s)) : Fin m ⊕ CubeAux s A :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))

/-- Auxiliary of the copy `AMT(A_{y,z})`. -/
def rodXAux {m s : ℕ} {A : Type} (y : A) : Fin m ⊕ CubeAux s A :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))

/-- Auxiliary of the copy `AMT(A_{x,z})`. -/
def rodYAux {m s : ℕ} {A : Type} (y : A) : Fin m ⊕ CubeAux s A :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))

/-- Auxiliary of the copy `AMT(A_{x,y})`. -/
def rodZAux {m s : ℕ} {A : Type} (y : A) : Fin m ⊕ CubeAux s A :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))

/-- The placement of `p_1..p_m` in the `s × s × s` grid: input `a` gets the coordinates
`(x, y, z)` of `a` in base `s`; injective because `m ≤ s³`. -/
def cubeCell {m s : ℕ} (h : m ≤ s * s * s) (a : Fin m) : Fin s × Fin s × Fin s :=
  let uz : Fin (s * s) × Fin s := finProdFinEquiv.symm (Fin.castLE h a)
  let xy : Fin s × Fin s := finProdFinEquiv.symm uz.1
  (xy.1, xy.2, uz.2)

/-- One level of the generalized product encoding for `k = 2` (main.tex:494-501):
`p_{x,y,z} → r^x_{y,z}`, `p_{x,y,z} → r^y_{x,z}`, `p_{x,y,z} → r^z_{x,y}` for every input,
and the recursive encoding `E` of `AtMost_2` on each face's `s²` rods. -/
def cubeLevel {m s : ℕ} (h : m ≤ s * s * s) (E : Enc (Fin (s * s))) :
    CNF (Fin m ⊕ CubeAux s E.Aux) :=
  (Finset.univ.image fun a : Fin m =>
      ({negLit (Sum.inl a),
        posLit (rodX (finProdFinEquiv ((cubeCell h a).2.1, (cubeCell h a).2.2)))} : Clause _)) ∪
    (Finset.univ.image fun a : Fin m =>
      ({negLit (Sum.inl a),
        posLit (rodY (finProdFinEquiv ((cubeCell h a).1, (cubeCell h a).2.2)))} : Clause _)) ∪
    (Finset.univ.image fun a : Fin m =>
      ({negLit (Sum.inl a),
        posLit (rodZ (finProdFinEquiv ((cubeCell h a).1, (cubeCell h a).2.1)))} : Clause _)) ∪
    rename (Sum.elim rodX rodXAux) E.cnf ∪
    rename (Sum.elim rodY rodYAux) E.cnf ∪
    rename (Sum.elim rodZ rodZAux) E.cnf

/-- **The generalized product encoding of `AtMost_2(z_1..z_m)`** (main.tex:492-501).
**Model choice (not in the compiled paper):** for `m ≤ 9` the direct encoding
`directAMT`. Otherwise one cube level with side `s = ⌈m^{1/3}⌉` and three recursive
copies `GPE2 (s²)`. The guard `s² < m ∧ m ≤ s³` holds for every `m ≥ 10` (open
obligation `gpe2_guard`); its `else` branch is never taken. -/
def GPE2 (m : ℕ) : Enc (Fin m) :=
  if m ≤ 9 then directAMT m
  else if h : ceilCbrt m * ceilCbrt m < m ∧ m ≤ ceilCbrt m * ceilCbrt m * ceilCbrt m then
    let E := GPE2 (ceilCbrt m * ceilCbrt m)
    { Aux := CubeAux (ceilCbrt m) E.Aux
      cnf := cubeLevel h.2 E }
  else directAMT m
termination_by m
decreasing_by exact h.1

/-! ### The multipartite encoding -/

/-- A vertex `(k, t)` of the complete `p`-partite graph with `q` vertices per part:
part `k ∈ [p]`, position `t ∈ [q]`; part `P_k = {(k, t) | t ∈ [q]}`. -/
abbrev Vertex (p q : ℕ) : Type := Fin p × Fin q

/-- All vertices, part by part. -/
def vertexList (p q : ℕ) : List (Vertex p q) :=
  (List.finRange p).flatMap fun k => (List.finRange q).map fun t => (k, t)

/-- ME-1: the edges of the complete `p`-partite graph, each unordered edge `{u, w}`
(`u, w` in different parts) listed once, as `(u, w)` with `u.1 < w.1`. -/
def crossEdges (p q : ℕ) : List (Vertex p q × Vertex p q) :=
  (vertexList p q).flatMap fun u =>
    ((vertexList p q).filter fun w => decide (u.1 < w.1)).map fun w => (u, w)

/-- ME-2: input `x_a` is assigned to the `a`-th cross-part edge. -/
def edgeOf {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (a : Fin n) :
    Vertex p q × Vertex p q :=
  (crossEdges p q).get (Fin.castLE h a)

/-- ME-3: the vertices kept after discarding those not incident to an assigned edge. -/
abbrev UsedVertex {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : Type :=
  {w : Vertex p q // ∃ a : Fin n, (edgeOf h a).1 = w ∨ (edgeOf h a).2 = w}

/-- The used vertices of part `P_k`, in order of position; `AMOInd` on part `k` gets
them as its inputs `x_1..x_{m_k}`. -/
def partVertices {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (k : Fin p) :
    List (UsedVertex h) :=
  (List.finRange q).filterMap fun t =>
    if hk : ∃ a : Fin n, (edgeOf h a).1 = (k, t) ∨ (edgeOf h a).2 = (k, t) then
      some ⟨(k, t), hk⟩
    else none

/-- ME-4: the auxiliary variables of `ME`: `v_w` for every used vertex `w`, `z_k` for
every part `k ∈ [p]`, the auxiliaries of each part's `AMOInd` copy, and those of the
`GPE2` copy on `z_1..z_p`. -/
def MEAux {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : Type :=
  UsedVertex h ⊕ Fin p ⊕ (Σ k : Fin p, (AMOInd (partVertices h k).length).Aux) ⊕
    (GPE2 p).Aux

instance instFintypeMEAux {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    Fintype (MEAux h) :=
  inferInstanceAs (Fintype (UsedVertex h ⊕ Fin p ⊕
    (Σ k : Fin p, (AMOInd (partVertices h k).length).Aux) ⊕ (GPE2 p).Aux))

instance instDecidableEqMEAux {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    DecidableEq (MEAux h) :=
  inferInstanceAs (DecidableEq (UsedVertex h ⊕ Fin p ⊕
    (Σ k : Fin p, (AMOInd (partVertices h k).length).Aux) ⊕ (GPE2 p).Aux))

/-- Vertex variable `v_w`. -/
def vtxVar {n p q : ℕ} {h : n ≤ (crossEdges p q).length} (w : UsedVertex h) :
    Fin n ⊕ MEAux h :=
  Sum.inr (Sum.inl w)

/-- Part variable `z_k`. -/
def partVar {n p q : ℕ} {h : n ≤ (crossEdges p q).length} (k : Fin p) : Fin n ⊕ MEAux h :=
  Sum.inr (Sum.inr (Sum.inl k))

/-- An auxiliary of part `k`'s `AMOInd` copy. -/
def amoAuxVar {n p q : ℕ} {h : n ≤ (crossEdges p q).length} (k : Fin p)
    (y : (AMOInd (partVertices h k).length).Aux) : Fin n ⊕ MEAux h :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, y⟩)))

/-- An auxiliary of the `GPE2` copy. -/
def gpeAuxVar {n p q : ℕ} {h : n ≤ (crossEdges p q).length} (y : (GPE2 p).Aux) :
    Fin n ⊕ MEAux h :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))

/-- ME-5: `⋀_{{i,j} ∈ E} (¬x_{ij} ∨ v_i) ∧ (¬x_{ij} ∨ v_j)` — two clauses per input. -/
def edgeClauses {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : CNF (Fin n ⊕ MEAux h) :=
  (Finset.univ.image fun a : Fin n =>
      ({negLit (Sum.inl a), posLit (vtxVar ⟨(edgeOf h a).1, a, Or.inl rfl⟩)} : Clause _)) ∪
    (Finset.univ.image fun a : Fin n =>
      ({negLit (Sum.inl a), posLit (vtxVar ⟨(edgeOf h a).2, a, Or.inr rfl⟩)} : Clause _))

/-- ME-6: `⋀_{k ∈ [p]} AMO'({v_i | i ∈ P_k}; z_k)`: for each part `k`, `AMOInd` on the
used vertices of `P_k`, its input `x_i` renamed to `v_{(partVertices h k)[i]}`, its input
`z` renamed to `z_k`, and its auxiliaries to the fresh copy `k`. -/
def partClauses {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : CNF (Fin n ⊕ MEAux h) :=
  Finset.univ.biUnion fun k : Fin p =>
    rename
      (Sum.elim (Sum.elim (fun i => vtxVar ((partVertices h k).get i)) fun _ => partVar k)
        (amoAuxVar k))
      (AMOInd (partVertices h k).length).cnf

/-- ME-7: `AMT(z_1..z_p)` by the generalized product encoding, on every part variable. -/
def amtClauses {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : CNF (Fin n ⊕ MEAux h) :=
  rename (Sum.elim partVar gpeAuxVar) (GPE2 p).cnf

/-- The multipartite encoding on a complete `p`-partite graph with `q` vertices per part
that has at least `n` edges. -/
def meLevel {n p q : ℕ} (h : n ≤ (crossEdges p q).length) : Enc (Fin n) where
  Aux := MEAux h
  cnf := edgeClauses h ∪ partClauses h ∪ amtClauses h

/-- **The multipartite encoding `ME_n` of `AtMostOne(x_1..x_n)`** (main.tex:355-359), with
`p = parts n`, `q = partSize n`. The guard `n ≤ |E(G)|` holds for every `n` (open
obligation `edge_capacity`, main.tex:355 "`|E(G)| = C(p,2)q² ≥ n`"); its `else` branch
(the direct encoding) is never taken. -/
def ME (n : ℕ) : Enc (Fin n) :=
  if h : n ≤ (crossEdges (parts n) (partSize n)).length then meLevel h
  else directAMO n

end Formalization7KrapivinSat26Cnf.Program

#executableModule Formalization7KrapivinSat26Cnf.Model.Program

#programSeal Formalization7KrapivinSat26Cnf.Program
