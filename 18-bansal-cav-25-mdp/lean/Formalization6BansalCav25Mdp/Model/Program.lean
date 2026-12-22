import Formalization6BansalCav25Mdp.Model.Prelude
import Formalization6BansalCav25Mdp.Meta.CostSeal

/-!
# MEC-Decomp-Interleave

The algorithmTranscript covers Section/interleave-algo.tex:18–52,55–77
(Algorithms 1–2) and Section/appendix1.tex:10–16,18–33,38–51 (Algorithms 3–5).
All implementations below are local. Their correctness and
the sufficiency of the finite iteration bounds are open proof obligations.
Theorem 2 specifies the returned graphs only, with no cost obligations.

The input `G` carries V and the labelled E of the sub-MDP (T,π) of M.
Finite sets retain all successors of each action for whole-pair removal
and allow extensional equality of the emitted graphs. The initial law and
transition masses enter only through the input specification. There are
no random draws, thresholds or repetition counts in the listings.

## Correspondence and proof obligations

* Section/prelims.tex:39–41 → `pre`, `post`, `pickFrom`. For U ⊆ V the projections
  must give the predecessors and successors inside V. The policy chooses a
  member of each nonempty operand. Its history includes all earlier picks,
  including those in completed siblings. Each call picks from V only for
  `start = none` (arb), then once from the last layer for either start.
  Nonemptiness at both sites must follow from the call and loop invariants.
* Algorithms 2, 4 and 5 → `loop`. At test k the state has undergone k updates.
  The initial test is at k = 0. A false guard returns that state even at the
  bound. A true guard there gives `none`, reported as `Failure.exhausted`.
* Algorithm 5 lines 1–8 → `forwardStep`, `fwdNewVertex`. From s ∈ V, return
  the reachable set and a member of the last nonempty shortest-distance layer.
  `Forward` starts at (∅, ∅, {s}). While pending is nonempty, save it and
  subtract the enlarged visited set from its successors. At most |V| updates
  suffice if each visits a new vertex.
* Algorithm 2 lines 1–5 → `sccFwdNewStart`. For the same input, return the SCC,
  reachable set and unchanged last pick. Grow C from {s} while Pre(C) ∩ F
  contains a new vertex. Strict growth within F must justify the |F| bound.
  The directions follow the listings where Section/prior-algos.tex:43 differs.
* Algorithm 3 line 1 → `rOut`. For W ⊆ V project exactly the pairs with an
  exit from W. Line 2 is implementation commentary. The model uses the exact
  finite projection in place of its suggested BDD representation.
* Algorithm 4 lines 1–9 → `attrStep`, `attr`. Given a seed among the graph's
  pairs, return removed vertices and pairs. `Snapshot` starts with old (∅,∅)
  and current (∅,X). While either component differs, copy current to old.
  Test exhaustion against old.X and propagate to pairs from old.U. The old
  snapshot must grow strictly on each taken iteration, bounded by |V| + |E|
  since each marked pair has an edge. Prove equality at stabilization
  with Section/prior-algos.tex:21–35 via least closure. The stages differ
  already at initialization for a seeded single loop. An empty seed exits
  immediately, so the closure argument there needs outgoing edges.
* Algorithm 1 lines 1–2 → `resolveStart`, `interleave`. Check singleton membership
  at each entry. Lines 4–10, 12–13 and 15–18 → `erasePairs`, `induce` and the
  three contributions in `interleave`. An empty X₁ emits the graph induced
  on C and continues. Otherwise remove every edge of X₁ before inducing on
  C ∖ U₁. Use unmodified E on F ∖ C. Independently remove every edge of X₃
  before inducing on (V ∖ F) ∖ U₃. Both attractors use the parent graph.
  Empty child regions contribute ∅. Nonempty children receive arb, some v′
  and arb respectively. Establish that the filters retain exactly the full
  labelled rows of each reconstructed child.
  Line 15 uses V ∖ F as in Section/appendix2.tex:146 despite the prose at
  Section/interleave-algo.tex:211. Lines 3, 11, 14 are branch comments.
* Algorithm 1 header and Section/appendix2.tex:178–188 → `run`. For an MEC-closed
  sub-MDP graph and legal start, `interleave` collects O₁ ∪ O₂ ∪ O₃ in listing
  order. `run` starts with empty history and depth |E| + 1, projects only the
  graph set on success and preserves errors. Prove strict edge descent, child
  validity, soundness and coverage by induction, including sufficiency of this
  depth for reaching either completion or a domain failure.

## Domain gap at Algorithm 1 line 13

With one action, edges s → a, s → t, a → b, b → s and t → t, the last
layer from s forces v′ = b inside C = {s,a,b}. Branch one removes all of C.
Branch two passes b to the loop on {t}. The listing specifies no outcome for
this input. `resolveStart` records `Failure.invalidStart` with that graph and
vertex. Propagation preserves the failed entry for a separate refutation of
successful totality. Edge descent alone cannot discharge this obligation.
-/

set_option autoImplicit false

namespace Formalization6BansalCav25Mdp.Program

variable {S A : Type*}

/-- The state is at the guard, after all previous updates. Fuel counts remaining
updates. A false guard succeeds even at zero, while a true guard then exhausts. -/
def loop {σ : Type*} (guard : σ → Bool) (step : σ → σ) : ℕ → σ → Option σ
  | 0, x => if guard x then none else some x
  | n + 1, x => if guard x then loop guard step n (step x) else some x

def pickFrom (pick : Pick S A) (h : History S A) (G : Graph S A)
    (site : Option S) (U : Finset S) : Except (Failure S A) (S × History S A) :=
  if hu : U.Nonempty then
    let x := (pick h G site U hu).val
    .ok (x, (G, site, U, x) :: h)
  else .error (.emptyPick G site)

variable [DecidableEq S] [DecidableEq A]

def pre (G : Graph S A) (U : Finset S) : Finset S :=
  G.V ∩ (G.E.filter fun e => e.2.2 ∈ U).image Prod.fst

def post (G : Graph S A) (U : Finset S) : Finset S :=
  G.V ∩ (G.E.filter fun e => e.1 ∈ U).image fun e => e.2.2

structure Forward (S : Type*) where
  visited : Finset S
  saved : Finset S
  pending : Finset S

/-- Algorithm 5 lines 5–7 subtract the updated visited set. -/
def forwardStep (G : Graph S A) (x : Forward S) : Forward S :=
  let F := x.visited ∪ x.pending
  ⟨F, x.pending, post G x.pending \ F⟩

def fwdNewVertex (pick : Pick S A) (h : History S A) (G : Graph S A) (s : S) :
    Except (Failure S A) (Finset S × S × History S A) :=
  match loop (fun x => decide (x.pending ≠ ∅)) (forwardStep G) G.V.card ⟨∅, ∅, {s}⟩ with
  | none => .error .exhausted
  | some x => do
    let (v', h') ← pickFrom pick h G (some s) x.saved
    return (x.visited, v', h')

/-- Algorithm 2 keeps the pick made before the backward closure. -/
def sccFwdNewStart (pick : Pick S A) (h : History S A) (G : Graph S A) (s : S) :
    Except (Failure S A) (Finset S × Finset S × S × History S A) := do
  let (F, v', h') ← fwdNewVertex pick h G s
  let incoming := fun C => pre G C ∩ F
  match loop (fun C => decide (¬ incoming C ⊆ C)) (fun C => C ∪ incoming C) F.card {s} with
  | none => .error .exhausted
  | some C => return (C, F, v', h')

/-- Algorithm 3. A single crossing successor marks the whole pair. -/
def rOut (G : Graph S A) (W : Finset S) : Finset (S × A) :=
  (G.E.filter fun e => e.1 ∈ W ∧ e.2.2 ∈ G.V ∧ e.2.2 ∉ W).image fun e => (e.1, e.2.1)

structure Marks (S A : Type*) where
  U : Finset S
  X : Finset (S × A)

structure Snapshot (S A : Type*) where
  old : Marks S A
  current : Marks S A

/-- Algorithm 4 lines 4–8. Neither update sees the other update. -/
def attrStep (G : Graph S A) (x : Snapshot S A) : Snapshot S A :=
  let old := x.current
  let live := (G.E.filter fun e => e.2.2 ∈ G.V ∧ (e.1, e.2.1) ∉ old.X).image Prod.fst
  let incoming := (G.E.filter fun e => e.1 ∈ G.V ∧ e.2.2 ∈ old.U).image fun e => (e.1, e.2.1)
  ⟨old, ⟨old.U ∪ (G.V \ live), old.X ∪ incoming⟩⟩

def attr (G : Graph S A) (X : Finset (S × A)) : Except (Failure S A) (Marks S A) :=
  let changed := fun x : Snapshot S A => decide (x.current.U ≠ x.old.U ∨ x.current.X ≠ x.old.X)
  match loop changed (attrStep G) (G.V.card + G.E.card) ⟨⟨∅, ∅⟩, ⟨∅, X⟩⟩ with
  | none => .error .exhausted
  | some x => .ok x.current

def erasePairs (E : Finset (S × A × S)) (X : Finset (S × A)) : Finset (S × A × S) :=
  E.filter fun e => (e.1, e.2.1) ∉ X

def induce (W : Finset S) (E : Finset (S × A × S)) : Graph S A :=
  ⟨W, E.filter fun e => e.1 ∈ W ∧ e.2.2 ∈ W⟩

/-- Algorithm 1 line 1. Only the marker triggers a pick. -/
def resolveStart (pick : Pick S A) (h : History S A) (G : Graph S A) (start : Option S) :
    Except (Failure S A) (S × History S A) :=
  match start with
  | none => pickFrom pick h G none G.V
  | some s => if s ∈ G.V then .ok (s, h) else .error (.invalidStart G s)

/-- Each depth unit permits one invocation on a root-to-leaf path. Successful
siblings pass on the choice history. An error propagates through the whole call. -/
def interleave (pick : Pick S A) :
    ℕ → Graph S A → Option S → History S A →
      Except (Failure S A) (Finset (Graph S A) × History S A)
  | 0, _, _, _ => .error .exhausted
  | depth + 1, G, start, h => do
    let (s, h₀) ← resolveStart pick h G start
    let (C, F, v', h₁) ← sccFwdNewStart pick h₀ G s
    -- Lines 4–10. Emission completes just the first contribution.
    let m₁ ← attr G (rOut G C)
    let (O₁, h₂) ←
      if m₁.X = ∅ then pure ({induce C G.E}, h₁)
      else
        let E₁ := erasePairs G.E m₁.X
        let V₁ := C \ m₁.U
        if V₁.Nonempty then interleave pick depth (induce V₁ E₁) none h₁
        else pure (∅, h₁)
    -- Lines 12–13. Forward the original singleton even when it lies in C.
    let V₂ := F \ C
    let (O₂, h₃) ←
      if V₂.Nonempty then interleave pick depth (induce V₂ G.E) (some v') h₂
      else pure (∅, h₂)
    -- Lines 15–18. Use the parent again, independently of the first removal.
    let W₃ := G.V \ F
    let m₃ ← attr G (rOut G W₃)
    let E₃ := erasePairs G.E m₃.X
    let V₃ := W₃ \ m₃.U
    let (O₃, h₄) ←
      if V₃.Nonempty then interleave pick depth (induce V₃ E₃) none h₃
      else pure (∅, h₃)
    return (O₁ ∪ O₂ ∪ O₃, h₄)

/-- Allow the root plus one level per lost edge. Discard only the final history. -/
def run (G : Graph S A) (start : Option S) (pick : Pick S A) : Outcome S A :=
  Except.map Prod.fst (interleave pick (G.E.card + 1) G start [])

end Formalization6BansalCav25Mdp.Program

#programSeal Formalization6BansalCav25Mdp.Program
#executableModule Formalization6BansalCav25Mdp.Model.Program
