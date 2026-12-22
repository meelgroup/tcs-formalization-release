import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Two deterministic policies under stochastic scheduling

The only randomness is the stream of selected indices. Keeping that stream separate
from the shared path lets the lock and block events of appendix1.tex live under one
law for a fixed scheduler, even when the policies are chosen using that law.
Finite histories store the current vertex first. Reversing the list gives precisely
the chronological chain by `List.isChain_reverse`. This makes a legal extension a
single cons and exposes the trailing run of an arm to a path-aware policy.
-/

namespace Formalization51AvniCav26Planning

open MeasureTheory ProbabilityTheory

/-! ## Vocabulary -/

/-- Indices 0 and 1 denote agents 1 and 2 respectively. -/
abbrev I := Fin 2

abbrev Word := List I
abbrev Schedule := ℕ → I

/-- Schedulers.tex, lines 46–56. This includes the empty word and all null histories. -/
abbrev Scheduler := Word → PMF I

/-- A finite directed graph with loops allowed and a distinguished start vertex. -/
structure InitializedDigraph where
  V : Type
  vertices : Fintype V
  D : Digraph V
  init : V

attribute [instance] InitializedDigraph.vertices

instance (G : InitializedDigraph) : MeasurableSpace G.V := ⊤

/-- A path of k edges contains the current vertex and k earlier vertices, newest first. -/
structure Hist (G : InitializedDigraph) where
  current : G.V
  earlier : List G.V
  start : (current :: earlier).getLast? = some G.init
  chain : (current :: earlier).IsChain (fun y x => G.D.Adj x y)

variable {G : InitializedDigraph}

def Hist.initial (G : InitializedDigraph) : Hist G :=
  ⟨G.init, [], rfl, List.isChain_singleton _⟩

/-- A legal deterministic proposal, including at histories that have probability zero. -/
abbrev Move (h : Hist G) := {w : G.V // G.D.Adj h.current w}

def Hist.extend (h : Hist G) (w : Move h) : Hist G :=
  ⟨w.val, h.current :: h.earlier, List.getLast?_cons_cons.trans h.start,
    List.isChain_cons_cons.mpr ⟨w.property, h.chain⟩⟩

/-- Each extension adds one past signal and one own proposal, including unused ones.
Only a selected proposal must coincide with the realized successor. The index keeps
the observations aligned with the k moves of a history of k+1 vertices
(Schedulers.tex, lines 71–94 and 117–135). -/
inductive Past {S : Type} (self : S → Prop) : Hist G → Type where
  | initial : Past self (Hist.initial G)
  | snoc {h : Hist G} (past : Past self h) (w : Move h) (signal : S) (own : G.V)
      (agree : self signal → own = w.val) : Past self (h.extend w)

abbrev PathPolicy (G : InitializedDigraph) := (h : Hist G) → Move h

/-- The policy fixes its observation class before play. Each choice is a total
successor function on all consistent histories of that class. -/
inductive DetPolicy (G : InitializedDigraph) (i : I) where
  | path (choose : PathPolicy G)
  | scheduled (choose : (h : Hist G) → Past (fun b : Bool => b = true) h → Move h)
  | full (choose : (h : Hist G) → Past (fun j : I => j = i) h → Move h)

/-- Forget the identities of past selections, retaining the agent's own proposals. -/
def Past.flags {i : I} {h : Hist G} (p : Past (fun j : I => j = i) h) :
    Past (fun b : Bool => b = true) h :=
  match p with
  | .initial => .initial
  | .snoc prev w j own agree =>
    .snoc prev.flags w (decide (j = i)) own (fun e => agree (of_decide_eq_true e))

def DetPolicy.propose {i : I} (π : DetPolicy G i) (h : Hist G)
    (past : Past (fun j : I => j = i) h) : Move h :=
  match π with
  | .path choose => choose h
  | .scheduled choose => choose h past.flags
  | .full choose => choose h past

/-- The shared path and each agent's private record after the same completed moves. -/
structure PlayState (G : InitializedDigraph) where
  hist : Hist G
  past : (i : I) → Past (fun j : I => j = i) hist

/-- Both proposals depend on the old state alone. -/
def proposals (π₁ : DetPolicy G 0) (π₂ : DetPolicy G 1) (q : PlayState G) :
    I → Move q.hist :=
  ![π₁.propose q.hist (q.past 0), π₂.propose q.hist (q.past 1)]

/-- The selected proposal extends the path. Each record receives its own proposal. -/
def PlayState.step (q : PlayState G) (moves : I → Move q.hist) (j : I) : PlayState G :=
  ⟨q.hist.extend (moves j), fun i =>
    (q.past i).snoc (moves j) j (moves i).val
      (fun e => congrArg (fun a => (moves a).val) e.symm)⟩

/-- Vertex time t follows exactly the draws with indices strictly less than t. -/
def play (π₁ : DetPolicy G 0) (π₂ : DetPolicy G 1) (s : Schedule) : ℕ → PlayState G
  | 0 => ⟨Hist.initial G, fun _ => .initial⟩
  | t + 1 =>
    let q := play π₁ π₂ s t
    q.step (proposals π₁ π₂ q) (s t)

def run (π₁ : DetPolicy G 0) (π₂ : DetPolicy G 1) (s : Schedule) (t : ℕ) : G.V :=
  (play π₁ π₂ s t).hist.current

/-- In solo play every past selection was self and every own proposal was realized.
This execution exists independently of the mass of the constant schedule. -/
def soloPlay {i : I} (π : DetPolicy G i) :
    ℕ → (h : Hist G) × Past (fun j : I => j = i) h
  | 0 => ⟨Hist.initial G, .initial⟩
  | t + 1 =>
    let q := soloPlay π t
    let w := π.propose q.1 q.2
    ⟨q.1.extend w, q.2.snoc w i w.val (fun _ => rfl)⟩

def solo {i : I} (π : DetPolicy G i) (t : ℕ) : G.V :=
  (soloPlay π t).1.current

/-- Infinite paths in the sense of 2prelims.tex, lines 7–9. -/
def Valid (G : InitializedDigraph) (x : ℕ → G.V) : Prop :=
  x 0 = G.init ∧ ∀ t, G.D.Adj (x t) (x (t + 1))

/-- By `Filter.frequently_atTop`, every time bound admits a visit at or after it. -/
def Φ (G : InitializedDigraph) (B : Set G.V) : Set (ℕ → G.V) :=
  {x | Valid G x ∧ ∃ᶠ t in Filter.atTop, x t ∈ B}

/-- Kernel n draws index n+1 given indices 0 through n in chronological order. -/
noncomputable def scheduleKernel (σ : Scheduler) (n : ℕ) :
    Kernel (↥(Finset.Iic n) → I) I :=
  Kernel.ofFunOfCountable fun h =>
    (σ (List.ofFn fun t : Fin (n + 1) =>
      h ⟨t.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp t.isLt)⟩)).toMeasure

instance (σ : Scheduler) (n : ℕ) : IsMarkovKernel (scheduleKernel σ n) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

/-- The initial draw uses the empty word. The intended cylinder recursion is
`μ(Cyl(u ++ [j])) = μ(Cyl(u)) * σ(u)(j)` even for null prefixes, with empty mass 1.
This follows the draws in Schedulers.tex, lines 46–49. The printed product at line 65
would give both disjoint one-letter cylinders mass 1. -/
noncomputable def scheduleMeasure (σ : Scheduler) : Measure Schedule :=
  Kernel.trajMeasure (X := fun _ => I) (σ []).toMeasure (scheduleKernel σ)

/-- Deterministic composition pushes the schedule law forward to the whole path.
The cylinder correspondence to verify for a k-edge prefix ρ is the sum of masses of
all k-letter words producing ρ. Each of the k proposal pairs has Dirac weight one
at its prescribed value. The k−1 indices printed in Schedulers.tex, line 147, omit
the final selection even when k = 1. -/
noncomputable def composedMeasure (σ : Scheduler) (π₁ : DetPolicy G 0) (π₂ : DetPolicy G 1) :
    Measure (ℕ → G.V) :=
  (scheduleMeasure σ).map (run π₁ π₂)

/-! ## The quantity -/

/-- Almost-sure satisfaction (Schedulers.tex, lines 150–151). For measurable A and
measurable run, the corresponding schedule failure event is `(run π₁ π₂ ⁻¹' A)ᶜ`. -/
def AS (σ : Scheduler) (π₁ : DetPolicy G 0) (π₂ : DetPolicy G 1) (A : Set (ℕ → G.V)) : Prop :=
  composedMeasure σ π₁ π₂ A = 1

end Formalization51AvniCav26Planning
