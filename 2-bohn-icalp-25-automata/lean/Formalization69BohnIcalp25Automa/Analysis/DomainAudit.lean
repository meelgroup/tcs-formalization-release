import Formalization69BohnIcalp25Automa.Model.Theorem
import Formalization69BohnIcalp25Automa.Model.Prelude
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! A presentation with reachable states and the paper's progress refinement.
Only the semantics of the input tables are used. -/
namespace DomainAudit
open Formalization69BohnIcalp25Automa
noncomputable section
open scoped Classical

abbrev Bit := Fin 2
abbrev W := List Bit

def PaperDomain (F : FDFA Bit) : Prop :=
  (∀ q, ∃ u, F.T.eval u = q) ∧
  (∀ q i, ∃ x, (F.D q).eval x = i) ∧
  ∀ u x y, (F.D (F.T.eval u)).eval x = (F.D (F.T.eval u)).eval y →
    F.T.eval (u ++ x) = F.T.eval (u ++ y)

variable {S : Type} [Fintype S] (f : W → S)

abbrev R := ↥(Set.range f)
def count := Fintype.card (R f)
def number : R f ≃ Fin (count f) := Fintype.equivFin _
def code (w : W) : Fin (count f) := number f ⟨f w, w, rfl⟩
def value (i : Fin (count f)) := ((number f).symm i).val

theorem decode (w : W) : value f (code f w) = f w := by
  simp [value, code]
theorem onto (i : Fin (count f)) : ∃ w, code f w = i := by
  obtain ⟨w, e⟩ := ((number f).symm i).property
  exact ⟨w, (number f).eq_symm_apply.mp (Subtype.ext e)⟩
theorem count_le : count f ≤ Fintype.card S :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

def go (step : S → Bit → S) (i : Fin (count f)) (a : Bit) : Fin (count f) :=
  if h : step (value f i) a ∈ Set.range f then number f ⟨_, h⟩ else i

theorem next (step : S → Bit → S)
    (hs : ∀ w a, f (w ++ [a]) = step (f w) a) (w : W) (a : Bit) :
    go f step (code f w) a = code f (w ++ [a]) := by
  unfold go
  rw [decode, ← hs]
  exact dite_eq_left ⟨_, rfl⟩

variable (F : FDFA Bit)
def pair (q : Fin F.n) (x : W) :=
  ((F.D q).eval x, F.T.evalFrom q x)
def pairStep (q : Fin F.n) (s : Fin (F.size q) × Fin F.n) (a : Bit) :=
  (F.advance q s.1 a, F.step s.2 a)
abbrev clean : FDFA Bit where
  n := count F.T.eval
  start := code F.T.eval []
  step := go F.T.eval F.step
  size q := count (pair F (@value (Fin F.n) _ F.T.eval q))
  initial q := code (pair F (@value (Fin F.n) _ F.T.eval q)) []
  advance q := go (pair F (@value (Fin F.n) _ F.T.eval q)) (pairStep F (@value (Fin F.n) _ F.T.eval q))
  final q i := F.final (@value (Fin F.n) _ F.T.eval q) (value (pair F (@value (Fin F.n) _ F.T.eval q)) i).1

theorem lead (u : W) : (clean F).T.eval u = code F.T.eval u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    exact next F.T.eval F.step F.T.eval_append_singleton w a

theorem prog (q : Fin (clean F).n) (x : W) :
    ((clean F).D q).eval x = code (pair F (@value (Fin F.n) _ F.T.eval q)) x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    apply next _ (pairStep F (@value (Fin F.n) _ F.T.eval q))
    intro t b
    unfold pair
    rw [DFA.eval_append_singleton, DFA.evalFrom_append_singleton]
    rfl

theorem clean_domain : PaperDomain (clean F) := by
  refine ⟨fun q => ?_, fun q i => ?_, ?_⟩
  · change Fin (count F.T.eval) at q
    obtain ⟨u,hu⟩ := @onto (Fin F.n) _ F.T.eval q
    exact ⟨u,(lead F u).trans hu⟩
  · obtain ⟨x,hx⟩ := onto (pair F (@value (Fin F.n) _ F.T.eval q)) i
    exact ⟨x,(prog F q x).trans hx⟩
  · intro u x y h
    rw [prog, prog, lead] at h
    have e := congrArg (value (pair F (@value (Fin F.n) _ F.T.eval (code F.T.eval u)))) h
    simp only [decode] at e
    rw [decode F.T.eval u] at e
    have same : F.T.eval (u ++ x) = F.T.eval (u ++ y) := by
      simp only [DFA.eval, DFA.evalFrom_of_append]
      exact congrArg Prod.snd e
    rw [lead, lead]
    unfold code
    exact congrArg _ (Subtype.ext same)

theorem accepts_iff (r : Rep Bit) : Accepts (clean F) r ↔ Accepts F r := by
  let q : Fin (count F.T.eval) := by exact (clean F).T.eval r.1
  change (clean F).final q (((clean F).D q).eval r.2.val) = true ↔
    F.final (F.T.eval r.1) ((F.D (F.T.eval r.1)).eval r.2.val) = true
  rw [prog]
  change F.final (@value (Fin F.n) _ F.T.eval q)
    (value (pair F (@value (Fin F.n) _ F.T.eval q)) (code (pair F (@value (Fin F.n) _ F.T.eval q)) r.2.val)).1 = true ↔ _
  rw [decode]
  have hq : @value (Fin F.n) _ F.T.eval q = F.T.eval r.1 := by
    unfold q
    rw [lead, decode]
  unfold pair
  rw [hq]

theorem size_le : (clean F).n + (clean F).k + 1 ≤ (F.n + F.k + 1)^2 := by
  have hn : (clean F).n ≤ F.n := by simpa using count_le F.T.eval
  have hk : (clean F).k ≤ F.k * F.n := by
    apply Finset.sup_le
    intro q _
    have h := count_le (pair F (@value (Fin F.n) _ F.T.eval q))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans (Nat.mul_le_mul_right _ (Finset.le_sup (f := F.size) (Finset.mem_univ _)))
  calc
    _ ≤ F.n + F.k * F.n + 1 := Nat.add_le_add_right (Nat.add_le_add hn hk) _
    _ ≤ F.n + F.k * F.n + 1 + (F.n^2 + F.k^2 + F.n * F.k + F.n + 2 * F.k) := Nat.le_add_right _ _
    _ = _ := by ring

theorem transfer (gap : ∀ B e : ℕ, ∃ F : FDFA Bit, ¬ Sat F .full ∧
    ∀ r t : Rep Bit, Conflict F .full r t → B * (F.n + F.k + 1)^e < pairLen t)
    (B e : ℕ) : ∃ G : FDFA Bit, PaperDomain G ∧ ¬ Sat G .full ∧
    ∀ r t : Rep Bit, Conflict G .full r t → B * (G.n + G.k + 1)^e < pairLen t := by
  obtain ⟨G, fail, large⟩ := gap B (2 * e)
  refine ⟨clean G, clean_domain G, ?_, ?_⟩
  · intro sat
    apply fail
    intro r t _ _ eq
    exact (accepts_iff G r).symm.trans ((sat r t (.inl rfl) (.inl rfl) eq).trans (accepts_iff G t))
  · rintro r t ⟨_, _, eq, yes, no⟩
    have h := large r t ⟨.inl rfl, .inl rfl, eq, (accepts_iff G r).mp yes, mt (accepts_iff G t).mpr no⟩
    rw [pow_mul] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size_le G) _)) h

end
end DomainAudit
#print axioms DomainAudit.transfer

open Formalization69BohnIcalp25Automa

theorem audited_saturation_refutation : ¬ saturationPublicType := by
  intro h
  obtain ⟨select, C, d, B, e, spec⟩ := h ⟨⟩
  apply Analysis.full_witness_proof_false
  refine ⟨B, e, ?_⟩
  intro α _ _ _ F
  exact (spec F .full).2.2
#print axioms Formalization69BohnIcalp25Automa.Analysis.FullGap.counterexample
#print axioms Formalization69BohnIcalp25Automa.Analysis.full_witness_proof_false
#print axioms audited_saturation_refutation

theorem audited_paper_witness_failure (B e : ℕ) :
    ∃ G : FDFA (Fin 2), DomainAudit.PaperDomain G ∧ ¬ Sat G .full ∧
      ∀ r t : Rep (Fin 2), Conflict G .full r t → B * (G.n + G.k + 1)^e < pairLen t :=
  DomainAudit.transfer Analysis.FullGap.counterexample B e
#print axioms audited_paper_witness_failure
