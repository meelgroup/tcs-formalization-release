import Formalization4CariEsa26Nfa.Interface.Encoding

/-!
# Pseudocode for part (3) of `theo:UFA-disambiguation`: computing `CF_𝒜` on `Finset`s

Paper: sections/disambiguationConditions-new.tex:45 (part (3): `CF_𝒜` is computable in time
`O(|𝒜|²)`), proof at sections/app-disambiguationConditions.tex:186-187, product construction
and its `O(|Δ|²)` cost at :3-17, reverse automaton at :19. The paper gives no listing. The
steps below are the restatement's `algorithmTranscript` S1–S5, written as mathematics on
`Finset`s.

```
S1  𝒜^R := (Q, Σ, Δ^R, F, I),  Δ^R = {(q,a,p) | (p,a,q) ∈ Δ}
S2  E   := {((p₁,p₂),(q₁,q₂)) | (p₁,a,q₁) ∈ Δ^R, (p₂,a,q₂) ∈ Δ^R}   -- edges of 𝒜^R × 𝒜^R, letters dropped
S3  X   := F × F                                                    -- initial states of 𝒜^R × 𝒜^R
S4  R   := {y | ∃ x ∈ X, x →*_E y}                                   -- reachable from X
S5  return R
```

## Why there are two definitions of the same algorithm

`Model/Program.lean` defines `Program.cfProgram A L`, a charged run over arlib's sealed
carriers. This file defines `cfPseudo A`, a `Finset`. Neither is dead weight, and the
difference is not computability: everything here is `noncomputable` anyway.

The carriers of the program hold **ordered structure**. The adjacency is a `Dict` of `Queue`s
filled in the order of the `Δ × Δ` scan, possibly with repeated targets. `Work` is a FIFO
queue. `Visited` is a `Roster` built by a particular insertion history. The order is not
incidental. The expensive operations of the algorithm are iterations over these structures:
the scan of `Δ × Δ`, the scan of an adjacency list, and the pops of the worklist. Those
iterations are what the time bound counts, and that bound stays on the program side, as
`Charged.steps unitRate (cfProgram A L)`.

The correctness argument is about **sets**. Two listings `L, L'` of the same `A`, given in
different orders, produce different adjacency dictionaries, different queues and different
rosters. These are different terms that hold the same sets. The analysis compares sets, and
it must not depend on the history. A sealed dictionary is not extensional. `Finset` is the
quotient the argument needs. Accordingly `cfPseudo A` does not mention a listing at all.

The two are related by the bridge, a later pass that is **not** stated here:
`Interface.cfAnswer A L = cfPseudo A` for every listing `L`. The bridge carries the worklist
invariants of `drain` and the fuel-sufficiency facts. The correctness proof is a separate
obligation for `Analysis/`: `x ∈ cfPseudo A ↔ x ∈ cfRel A.toNFA`. It needs both
soundness, the paper's direction, and completeness, the converse the paper omits. The
reversal step S1 is stated against Mathlib's `NFA.reverse` (`revFinNFA_toNFA`), so the
analysis can use Mathlib's reversal lemmas.

## Correspondence ledger

| transcript step | paper | pseudocode (this file) | program (`Model/Program.lean`) | view (`Interface/Encoding.lean`) |
|---|---|---|---|---|
| S1 reverse | app-disambiguationConditions.tex:19 | `revFinNFA` (`revFinNFA_toNFA`: equals Mathlib `NFA.reverse`) | no separate pass: the orientation `(q₁,q₂) → (p₁,p₂)` of the edge written by `scanTransPair` | — |
| S2 product edges | :3-13 (Δ×Δ scan, keep `a₁ = a₂`) | `prodEdges`, `revProdEdges` (`mem_revProdEdges`) | `buildAdjacency`, `scanTransPair`, `addEdge` | `adjTargets (builtAdj L) x`, `revProdEdge` |
| S3 initial set `F × F` | :186 | `seedPairs` (`mem_seedPairs`) | `seed`, `seedPair` | `visitedOf (seededState L)`, `workOf (seededState L)` |
| S4 reachability | :187 | `reachFrom` (`mem_reachFrom`) | `drain`, `scanOutEdges`, `visitSucc` (FIFO worklist + `Visited` roster) | `visitedOf`, `workOf` of intermediate states |
| S5 return | :187 | `cfPseudo` | `cfProgram` returns `Visited` | `cfAnswer A L` |

Notes on the correspondence:

* **S1+S2.** The transcript reverses first and then forms the product. The program does
  both in one `Δ × Δ` scan by writing the reversed edge. `revProdEdges` follows the
  transcript (`prodEdges (revFinNFA A) (revFinNFA A)`). `mem_revProdEdges` shows it is the
  program's edge relation `revProdEdge` of `Interface/Encoding.lean`. This is a representation
  choice and not a gap.
* **S2, repeated targets.** The program's adjacency lists may repeat a target, because two
  transition pairs with different letters can give the same product edge. `revProdEdges` is a
  `Finset`, so the repetition is quotiented away. That is the intended direction of the
  quotient. Repetitions matter only to the cost, which stays on the program.
* **S4.** The transcript's meaning of S4 is "the set of product states reachable (zero or
  more steps) from `F × F`". The worklist with a visited set is the means. The search order
  (FIFO in the program) is a free choice. `reachFrom` is that set, stated as the
  `Relation.ReflTransGen` closure of the edge relation. It only asks whether a pair is
  reachable, which is what the program's `Roster.mem` test decides. It reads nothing the
  program cannot see.
* **Input.** The program reads `Δ` and `F` through a `Program.Listing A`. The pseudocode reads
  the `Finset`s `A.trans` and `A.final` directly, so the listing order disappears. The
  initial states `I` are read by neither. Here they enter only as `(revFinNFA A).final`,
  which S2–S5 never use.
* **MODEL gaps.** None found. The program carries out S1–S5 as the transcript describes,
  builds the adjacency once in the `Δ × Δ` scan, and seeds with exactly `F × F`. Fuel
  sufficiency of `drain`/`scanOutEdges` is a proof obligation of the bridge. If the fuel ran
  out early, the bridge equation would fail; it is not assumed anywhere.
* **Not here.** This file defines no cost, time or space quantity, and it does not state the
  headline. It does not compute `𝒪_CF(S)`, which is omitted by the author resolution
  `efficient-scheme-coverage → record-partial`.
-/

namespace Formalization4CariEsa26Nfa.Interface

noncomputable section

/-! ## S1: the reverse automaton `𝒜^R` -/

section S1

variable {α σ : Type*}

/-- The reversal `(p, a, q) ↦ (q, a, p)` of a transition triple, as an embedding. -/
def revTriple : (σ × α × σ) ↪ (σ × α × σ) where
  toFun t := (t.2.2, t.2.1, t.1)
  inj' := by
    rintro ⟨p, a, q⟩ ⟨p', a', q'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- **Transcript S1** (app-disambiguationConditions.tex:19): the reverse automaton
`𝒜^R = (Q, Σ, Δ^R, F, I)` with `Δ^R = {(q, a, p) | (p, a, q) ∈ Δ}`. Initial and final states
are swapped. -/
def revFinNFA (A : FinNFA α σ) : FinNFA α σ where
  trans := A.trans.map revTriple
  init := A.final
  final := A.init

/-- A transition of `𝒜^R` is a reversed transition of `𝒜`. -/
theorem mem_revFinNFA_trans (A : FinNFA α σ) (p q : σ) (a : α) :
    (p, a, q) ∈ (revFinNFA A).trans ↔ (q, a, p) ∈ A.trans := by
  simp only [revFinNFA, Finset.mem_map]
  constructor
  · rintro ⟨⟨p', a', q'⟩, h, he⟩
    simp only [revTriple] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h
  · intro h
    exact ⟨(q, a, p), h, rfl⟩

/-- `𝒜^R` presents Mathlib's reversed NFA: `(revFinNFA A).toNFA = A.toNFA.reverse`. -/
theorem revFinNFA_toNFA (A : FinNFA α σ) : (revFinNFA A).toNFA = A.toNFA.reverse := by
  simp only [FinNFA.toNFA, NFA.reverse, NFA.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext p a
  ext q
  exact mem_revFinNFA_trans A p q a

end S1

/-! ## S2: the edges of the product `𝒜^R × 𝒜^R` -/

section S2

variable {α σ : Type*} [DecidableEq α] [DecidableEq σ]

/-- The edges of the product automaton `B × C` (app-disambiguationConditions.tex:3-13), with
letters dropped. Every ordered pair of transitions `((p₁,a₁,q₁), (p₂,a₂,q₂)) ∈ Δ_B × Δ_C` is
looked at. The edge `(p₁,p₂) → (q₁,q₂)` is kept iff `a₁ = a₂`. Only reachability in the
product is used later (:15), so the letter is not stored. -/
def prodEdges (B C : FinNFA α σ) : Finset ((σ × σ) × (σ × σ)) :=
  ((B.trans ×ˢ C.trans).filter (fun t => t.1.2.1 = t.2.2.1)).image
    (fun t => ((t.1.1, t.2.1), (t.1.2.2, t.2.2.2)))

/-- `(p₁,p₂) → (q₁,q₂)` is an edge of `B × C` iff some letter `a` has `(p₁,a,q₁) ∈ Δ_B` and
`(p₂,a,q₂) ∈ Δ_C`. -/
theorem mem_prodEdges (B C : FinNFA α σ) (x y : σ × σ) :
    (x, y) ∈ prodEdges B C ↔ ∃ a, (x.1, a, y.1) ∈ B.trans ∧ (x.2, a, y.2) ∈ C.trans := by
  simp only [prodEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨p₁, a₁, q₁⟩, ⟨p₂, a₂, q₂⟩⟩, ⟨⟨h₁, h₂⟩, ha⟩, he⟩
    simp only [Prod.mk.injEq] at he ha
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    subst ha
    exact ⟨a₁, h₁, h₂⟩
  · rintro ⟨a, h₁, h₂⟩
    exact ⟨((x.1, a, y.1), (x.2, a, y.2)), ⟨⟨h₁, h₂⟩, rfl⟩, rfl⟩

/-- **Transcript S2** (app-disambiguationConditions.tex:11-13, 19, 186): the edges of
`(𝒜^R) × (𝒜^R)`, with letters dropped. -/
def revProdEdges (A : FinNFA α σ) : Finset ((σ × σ) × (σ × σ)) :=
  prodEdges (revFinNFA A) (revFinNFA A)

end S2

/-- The S2 edges are the program's edge relation `revProdEdge` (`Interface/Encoding.lean`),
the relation the adjacency built by `Program.buildAdjacency` is meant to hold. -/
theorem mem_revProdEdges {α σ : Type} [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ)
    (x y : σ × σ) : (x, y) ∈ revProdEdges A ↔ revProdEdge A x y := by
  simp only [revProdEdges, mem_prodEdges, mem_revFinNFA_trans, revProdEdge]

/-! ## S3: the initial set `F × F` -/

section S3

variable {α σ : Type*}

/-- **Transcript S3** (app-disambiguationConditions.tex:186): the initial states of
`(𝒜^R) × (𝒜^R)`, namely `I_{𝒜^R} × I_{𝒜^R} = F × F`. -/
def seedPairs (A : FinNFA α σ) : Finset (σ × σ) :=
  (revFinNFA A).init ×ˢ (revFinNFA A).init

/-- The seeds are the pairs of final states of `𝒜`. -/
theorem mem_seedPairs (A : FinNFA α σ) (x : σ × σ) :
    x ∈ seedPairs A ↔ x.1 ∈ A.final ∧ x.2 ∈ A.final :=
  Finset.mem_product

end S3

/-! ## S4: reachability -/

section S4

variable {β : Type*} [DecidableEq β]

open Classical in
/-- **Transcript S4** (app-disambiguationConditions.tex:187): the vertices reachable, in zero
or more steps along the edges `E`, from some vertex of `X`. The candidates are `X` together
with all edge targets, which makes this a `Finset` without any finiteness of `β`. The test for
each candidate is the reflexive–transitive closure of `E`. -/
def reachFrom (E : Finset (β × β)) (X : Finset β) : Finset β :=
  (X ∪ E.image Prod.snd).filter
    (fun y => ∃ x ∈ X, Relation.ReflTransGen (fun a b => (a, b) ∈ E) x y)

/-- `y` is in `reachFrom E X` iff some `x ∈ X` reaches `y` along `E`. -/
theorem mem_reachFrom (E : Finset (β × β)) (X : Finset β) (y : β) :
    y ∈ reachFrom E X ↔ ∃ x ∈ X, Relation.ReflTransGen (fun a b => (a, b) ∈ E) x y := by
  simp only [reachFrom, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    and_iff_right_iff_imp]
  rintro ⟨x, hx, hxy⟩
  rcases hxy.cases_tail with rfl | ⟨c, -, hc⟩
  · exact Or.inl hx
  · exact Or.inr ⟨(c, y), hc, rfl⟩

end S4

/-! ## S5: the answer -/

/-- **Transcript S5** (app-disambiguationConditions.tex:187): the product states of
`(𝒜^R) × (𝒜^R)` reachable from `F × F`. This is the paper's computed `CF_𝒜` as a `Finset` of
pairs. It does not depend on any listing of the input. The bridge relates it to the program's
answer `cfAnswer A L`; the analysis relates it to `cfRel A.toNFA`. -/
def cfPseudo {α σ : Type*} [DecidableEq α] [DecidableEq σ] (A : FinNFA α σ) :
    Finset (σ × σ) :=
  reachFrom (revProdEdges A) (seedPairs A)

end

end Formalization4CariEsa26Nfa.Interface
