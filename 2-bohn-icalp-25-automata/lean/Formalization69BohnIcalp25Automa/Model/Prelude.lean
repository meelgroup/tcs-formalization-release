import Mathlib.Computability.DFA
import Mathlib.Data.Stream.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin

/-!
# FDFA representations and saturation

* sections/preliminaries.tex 4–10, 18–23, 32–36, 52–59 and 70 →
  `FDFA`, `FDFA.T`, `FDFA.D`, `Rep`, `denote`, `Accepts`. The alphabet parameters are
  supplied at the theorem. State identifiers index total tables. Starts witness
  nonemptiness. Renaming arbitrary finite states uses `DFA.evalFrom_reindex`,
  `DFA.eval_reindex` and `DFA.accepts_reindex` (preservation obligation).
* The original sizes n, k_q, k, s are `F.n`, `F.size q`, `F.k`, `Fintype.card α`.
  Reachable names and progress refinement are computed internally.
* sections/preliminaries.tex 72–74 and appendix/saturation.tex 6–7, 46–51 →
  `InRef` and `Sat`. Both endpoints must be eligible even when one rejects.
* sections/saturation.tex 14–18 → `Conflict` and `pairLen`. The length convention
  counts all symbols of one finite presentation. The full domain includes loops.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa

/-! ## Vocabulary -/

structure FDFA (α : Type) where
  n : ℕ
  start : Fin n
  step : Fin n → α → Fin n
  size : Fin n → ℕ
  initial : (q : Fin n) → Fin (size q)
  advance : (q : Fin n) → Fin (size q) → α → Fin (size q)
  final : (q : Fin n) → Fin (size q) → Bool

variable {α : Type}

def FDFA.T (F : FDFA α) : DFA α (Fin F.n) :=
  ⟨F.step, F.start, ∅⟩

def FDFA.D (F : FDFA α) (q : Fin F.n) : DFA α (Fin (F.size q)) :=
  ⟨F.advance q, F.initial q, {p | F.final q p = true}⟩

def FDFA.k (F : FDFA α) : ℕ :=
  Finset.univ.sup F.size

abbrev Rep (α : Type) := List α × {x : List α // x ≠ []}

def denote (r : Rep α) : Stream' α :=
  Stream'.appendStream' r.1 (Stream'.cycle r.2.val r.2.property)

def pairLen (r : Rep α) : ℕ := r.1.length + r.2.val.length

def Accepts (F : FDFA α) (r : Rep α) : Prop :=
  r.2.val ∈ (F.D (F.T.eval r.1)).accepts

inductive Mode where
  | ordinary
  | full
  deriving DecidableEq

def InRef (F : FDFA α) (m : Mode) (r : Rep α) : Prop :=
  m = .full ∨ F.T.evalFrom (F.T.eval r.1) r.2.val = F.T.eval r.1

def Conflict (F : FDFA α) (m : Mode) (r t : Rep α) : Prop :=
  InRef F m r ∧ InRef F m t ∧ denote r = denote t ∧ Accepts F r ∧ ¬ Accepts F t

inductive Result (α : Type) where
  | yes
  | no (accepted rejected : Rep α)

def Result.answer : Result α → Bool
  | .yes => true
  | .no _ _ => false

/-! ## The quantity -/

def Sat (F : FDFA α) (m : Mode) : Prop :=
  ∀ r t : Rep α, InRef F m r → InRef F m t → denote r = denote t →
    (Accepts F r ↔ Accepts F t)

end Formalization69BohnIcalp25Automa
