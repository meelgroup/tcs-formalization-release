import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Formalization7KrapivinSat26Cnf.Analysis.MECorrect

/-!
# Propagation completeness of the multipartite encoding (`thm:am1`, main.tex:363)

Proves `multipartite_propComplete_proof`: `ME n` is propagation complete with respect to
its input variables (main.tex:271-277), for every `n`.

* `propComplete_of_single_up` reduces propagation completeness of any `AtMostOne`
  encoding to the single case `x_a ⊢₁ ¬x_b` (`a ≠ b`), using correctness
  (`MECorrect.me_encodes`). The paper proves only this single case; the reduction over
  arbitrary sets of input literals is supplied here.
* The sub-encoding facts the paper takes from propagation completeness of its parts are
  proved for the concrete programs, every branch included, by unit-propagation chains
  rather than full propagation completeness: `pe_up` (`x_a ⊢₁ ¬x_b` for `PE`),
  `amoInd_up_z`, `amoInd_up_x`, `amoInd_up_neg` (`x_i ⊢₁ z`, `x_i ⊢₁ ¬x_{i'}`,
  `¬z ⊢₁ ¬x_i` for `AMOInd`), `gpe2_up` (`z_a ∧ z_b ⊢₁ ¬z_c` for `GPE2`).
* `up_transfer` lifts these derivations into `ME` along the renamings of `Model/Program`;
  `meLevel_single_up` is the paper's chain (main.tex:363).
* Both branches of `ME`'s capacity guard are covered, so nothing here depends on
  `edge_capacity_proof` or the `*_guard_proof` lemmas. `hprior` is not used.
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf.Analysis.MEPropComplete

open Formalization7KrapivinSat26Cnf Program

/-- INTERNAL: `Std.Sat.Literal.negate` flips the polarity and keeps the variable. -/
theorem negate_eq {V : Type} (l : Lit V) : Std.Sat.Literal.negate l = (l.1, !l.2) := rfl

/-- INTERNAL: unit propagation is monotone in the clause set and in the assumptions. -/
theorem up_mono {V : Type} {φ φ' : CNF V} {S S' : Finset (Lit V)} (hφ : φ ⊆ φ') (hSS : S ⊆ S')
    {l : Lit V} (h : UPDerives φ S l) : UPDerives φ' S' l := by
  induction h with
  | assumption hl => exact .assumption (hSS hl)
  | unit hC hl _ ih => exact .unit (hφ hC) hl ih

/-- INTERNAL: a derivation in a sub-encoding `ψ` lifts along a renaming `f` whose image
clauses all lie in `φ`, with the sub-derivation's assumptions supplied by derivations in
`φ` (cut). Injectivity of `f` is not needed. -/
theorem up_transfer {V W : Type} [DecidableEq W] {ψ : CNF V} {φ : CNF W} (f : V → W)
    (hsub : rename f ψ ⊆ φ) {T : Finset (Lit V)} {S : Finset (Lit W)}
    (hT : ∀ t ∈ T, UPDerives φ S (f t.1, t.2)) {l : Lit V} (h : UPDerives ψ T l) :
    UPDerives φ S (f l.1, l.2) := by
  induction h with
  | assumption hl => exact hT _ hl
  | @unit C l hC hl _ ih =>
    refine .unit (C := C.image fun l => (f l.1, l.2)) (hsub ?_) (Finset.mem_image_of_mem _ hl) ?_
    · exact Finset.mem_image_of_mem _ hC
    · intro l'' hl'' hne
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl''
      exact ih l' hl' (fun h => hne (by rw [h]))

/-- INTERNAL: one unit step on a two-literal clause `{u, w}`, deriving `u`. -/
theorem up_unit2 {V : Type} [DecidableEq V] {φ : CNF V} {S : Finset (Lit V)} {u w : Lit V}
    (hC : ({u, w} : Clause V) ∈ φ) (hw : UPDerives φ S (Std.Sat.Literal.negate w)) :
    UPDerives φ S u := by
  refine .unit hC (by simp) fun l' hl' hne => ?_
  rcases Finset.mem_insert.mp hl' with rfl | h
  · exact absurd rfl hne
  · rw [Finset.mem_singleton.mp h]; exact hw

/-- INTERNAL: one unit step on a two-literal clause `{u, w}`, deriving `w`. -/
theorem up_unit2' {V : Type} [DecidableEq V] {φ : CNF V} {S : Finset (Lit V)} {u w : Lit V}
    (hC : ({u, w} : Clause V) ∈ φ) (hu : UPDerives φ S (Std.Sat.Literal.negate u)) :
    UPDerives φ S w := by
  rw [Finset.pair_comm] at hC
  exact up_unit2 hC hu

/-- INTERNAL: the indicator of one input satisfies `AMO`. -/
theorem amo_indicator (n : ℕ) (a : Fin n) : AMO n (fun x => decide (x = a)) := by
  rw [MECorrect.amo_iff]; intro i j hi hj; simp at hi hj; rw [hi, hj]

/-- INTERNAL: the all-false assignment satisfies `AMO`. -/
theorem amo_zero (n : ℕ) : AMO n (fun _ => false) := by
  rw [MECorrect.amo_iff]; intro i j hi; simp at hi

/-- INTERNAL: for an encoding of `AtMostOne`, propagation completeness over all sets of
input literals (main.tex:271-277) follows from `x_a ⊢₁ ¬x_b` for all `a ≠ b`. The paper
proves only this single-literal case (main.tex:363); the case split on `S` (complementary
pair, two positive literals, one positive literal, none) is supplied here. Only the
`AMO ⇒ satisfiable` direction of `Encodes` is used.
TEXLINE: main.tex:363 -/
theorem propComplete_of_single_up {n : ℕ} {Aux : Type} [DecidableEq Aux] (φ : CNF (Fin n ⊕ Aux))
    (henc : Encodes (AMO n) φ)
    (hup : ∀ a b : Fin n, a ≠ b →
      UPDerives φ {((Sum.inl a : Fin n ⊕ Aux), true)} (Sum.inl b, false)) :
    PropComplete φ := by
  intro S l hS hl hent
  -- semantic consequence for an AMO input assignment satisfying S
  have hsem : ∀ τ : Fin n → Bool, AMO n τ →
      (∀ s ∈ S, ∀ x : Fin n, s.1 = Sum.inl x → τ x = s.2) →
      ∀ c : Fin n, l.1 = Sum.inl c → τ c = l.2 := by
    intro τ hτ hτS c hc
    obtain ⟨σ, hσ⟩ := (henc τ).mp hτ
    have := hent (Sum.elim τ σ) hσ (fun s hs => by
      obtain ⟨v, b⟩ := s
      cases v with
      | inl x => exact hτS _ hs x rfl
      | inr y => exact absurd (hS _ hs) (by simp))
    unfold LitSat at this; rw [hc] at this; exact this
  obtain ⟨v, β⟩ := l
  cases v with
  | inr y => simp at hl
  | inl c =>
  have hsem' := fun τ hτ hτS => hsem τ hτ hτS c rfl
  simp only at hsem'
  by_cases hA : ∃ a : Fin n, ((Sum.inl a : Fin n ⊕ Aux), true) ∈ S
  · obtain ⟨a, ha⟩ := hA
    have hsub : ({((Sum.inl a : Fin n ⊕ Aux), true)} : Finset _) ⊆ S :=
      Finset.singleton_subset_iff.mpr ha
    by_cases hB : ∃ b : Fin n, b ≠ a ∧ ((Sum.inl b : Fin n ⊕ Aux), true) ∈ S
    · obtain ⟨b, hba, hb⟩ := hB
      exact Or.inr (Or.inr ⟨_, hb, up_mono subset_rfl hsub (hup a b (Ne.symm hba))⟩)
    by_cases hC : ((Sum.inl a : Fin n ⊕ Aux), false) ∈ S
    · exact Or.inr (Or.inr ⟨_, hC, .assumption ha⟩)
    have key := hsem' (fun x => decide (x = a)) (amo_indicator n a) (by
      rintro ⟨v', b'⟩ hs x hx
      simp only at hx; subst hx
      cases b' with
      | false =>
        simp only [decide_eq_false_iff_not]
        rintro rfl; exact hC hs
      | true =>
        simp only [decide_eq_true_eq]
        by_contra hxa; exact hB ⟨x, hxa, hs⟩)
    by_cases hca : c = a
    · subst hca; simp at key; subst key; exact Or.inl (.assumption ha)
    · simp [hca] at key; subst key
      exact Or.inl (up_mono subset_rfl hsub (hup a c (Ne.symm hca)))
  · simp only [not_exists] at hA
    have hneg : ∀ s ∈ S, ∀ x : Fin n, s.1 = Sum.inl x → s.2 = false := by
      rintro ⟨v', b'⟩ hs x hx
      simp only at hx; subst hx
      cases b' with
      | false => rfl
      | true => exact absurd hs (hA x)
    have key := hsem' (fun _ => false) (amo_zero n) (fun s hs x hx => (hneg s hs x hx).symm)
    subst key
    by_cases hC : ((Sum.inl c : Fin n ⊕ Aux), false) ∈ S
    · exact Or.inl (.assumption hC)
    exfalso
    have key2 := hsem' (fun x => decide (x = c)) (amo_indicator n c) (by
      rintro ⟨v', b'⟩ hs x hx
      simp only at hx; subst hx
      have hb' := hneg _ hs x rfl
      simp only at hb'; subst hb'
      simp only [decide_eq_false_iff_not]
      rintro rfl; exact hC hs)
    simp at key2

/-- INTERNAL: in the pairwise encoding, `x_a ⊢₁ ¬x_b` for `a ≠ b` (one unit step). -/
theorem directAMO_up (m : ℕ) (a b : Fin m) (hab : a ≠ b) :
    UPDerives (directAMO m).cnf {((Sum.inl a : Fin m ⊕ (directAMO m).Aux), true)}
      (Sum.inl b, false) := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hC : ({negLit (Sum.inl a), negLit (Sum.inl b)} : Clause (Fin m ⊕ (directAMO m).Aux)) ∈
        (directAMO m).cnf :=
      Finset.mem_image.mpr ⟨(a, b), by simp [h], rfl⟩
    exact up_unit2' hC (.assumption (Finset.mem_singleton_self _))
  · have hC : ({negLit (Sum.inl b), negLit (Sum.inl a)} : Clause (Fin m ⊕ (directAMO m).Aux)) ∈
        (directAMO m).cnf :=
      Finset.mem_image.mpr ⟨(b, a), by simp [h], rfl⟩
    exact up_unit2 hC (.assumption (Finset.mem_singleton_self _))

/-- INTERNAL: one product level propagates `x_a ⊢₁ ¬x_b` whenever its recursive encoding
does: `x_a` gives its row and column, the recursive copy refutes the other rows (or
columns), and `b` differs from `a` in row or column.
TEXLINE: main.tex:306-310 -/
theorem productLevel_up {X : Type} [DecidableEq X] {m s : ℕ} (x : Fin m → X) (h : m ≤ s * s)
    (E : Enc (Fin s))
    (hE : ∀ a b : Fin s, a ≠ b →
      UPDerives E.cnf {((Sum.inl a : Fin s ⊕ E.Aux), true)} (Sum.inl b, false))
    (a b : Fin m) (hab : a ≠ b) :
    UPDerives (productLevel x h E) {((Sum.inl (x a) : X ⊕ ProductAux s E.Aux), true)}
      (Sum.inl (x b), false) := by
  have hrowC : ∀ c : Fin m, ({negLit (Sum.inl (x c)), posLit (prodRow (gridCell h c).1)} :
      Clause (X ⊕ ProductAux s E.Aux)) ∈ productLevel x h E := fun c =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
  have hcolC : ∀ c : Fin m, ({negLit (Sum.inl (x c)), posLit (prodCol (gridCell h c).2)} :
      Clause (X ⊕ ProductAux s E.Aux)) ∈ productLevel x h E := fun c =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
  have hsubR : rename (Sum.elim prodRow prodRowAux) E.cnf ⊆ productLevel x h E :=
    fun C hC => Finset.mem_union_left _ (Finset.mem_union_right _ hC)
  have hsubC : rename (Sum.elim prodCol prodColAux) E.cnf ⊆ productLevel x h E :=
    fun C hC => Finset.mem_union_right _ hC
  have hrow := up_unit2' (hrowC a) (.assumption (Finset.mem_singleton_self _))
  have hcol := up_unit2' (hcolC a) (.assumption (Finset.mem_singleton_self _))
  by_cases hi : (gridCell h a).1 = (gridCell h b).1
  · have hj : (gridCell h a).2 ≠ (gridCell h b).2 := fun hj =>
      hab (MECorrect.gridCell_injective h (Prod.ext hi hj))
    have := up_transfer (Sum.elim prodCol prodColAux) hsubC
      (T := {((Sum.inl (gridCell h a).2 : Fin s ⊕ E.Aux), true)})
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hcol) (hE _ _ hj)
    exact up_unit2 (hcolC b) this
  · have := up_transfer (Sum.elim prodRow prodRowAux) hsubR
      (T := {((Sum.inl (gridCell h a).1 : Fin s ⊕ E.Aux), true)})
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hrow) (hE _ _ hi)
    exact up_unit2 (hrowC b) this

/-- INTERNAL: Chen's product encoding (every branch of the concrete `PE`) satisfies
`x_a ⊢₁ ¬x_b` for `a ≠ b`. The paper cites its propagation completeness to
[Chen2010ANS]; only this consequence is needed, and it is proved here.
TEXLINE: main.tex:306-310 -/
theorem pe_up : ∀ (m : ℕ) (a b : Fin m), a ≠ b →
    UPDerives (PE m).cnf {((Sum.inl a : Fin m ⊕ (PE m).Aux), true)} (Sum.inl b, false) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [PE]
  by_cases h1 : m ≤ 4
  · rw [if_pos h1]; exact directAMO_up m
  rw [if_neg h1]
  by_cases h2 : ceilSqrt m < m ∧ m ≤ ceilSqrt m * ceilSqrt m
  · rw [dif_pos h2]
    exact productLevel_up id h2.2 (PE (ceilSqrt m)) (ih _ h2.1)
  · rw [dif_neg h2]; exact directAMO_up m

/-- INTERNAL: `AMO'(x; z)` (concrete `AMOInd`, both branches) propagates `x_i ⊢₁ z`.
TEXLINE: appendix/amo_proofs.tex:3-11 -/
theorem amoInd_up_z (m : ℕ) (i : Fin m) :
    UPDerives (AMOInd m).cnf {((Sum.inl (Sum.inl i) : (Fin m ⊕ Unit) ⊕ (AMOInd m).Aux), true)}
      (Sum.inl (Sum.inr ()), true) := by
  rw [AMOInd]
  by_cases h : m ≤ ceilSqrt m * ceilSqrt m
  · rw [dif_pos h]
    have hrowC : ({negLit (Sum.inl (Sum.inl i)), posLit (prodRow (gridCell h i).1)} :
        Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)) ∈
        productLevel Sum.inl h (PE (ceilSqrt m)) :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun a : Fin m =>
          ({negLit (Sum.inl (Sum.inl a)), posLit (prodRow (gridCell h a).1)} :
            Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)))
          (Finset.mem_univ i))))
    exact up_unit2' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (up_unit2' (Finset.mem_union_left _ hrowC) (.assumption (Finset.mem_singleton_self _)))
  · rw [dif_neg h]
    exact up_unit2' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (.assumption (Finset.mem_singleton_self _))

/-- INTERNAL: `AMO'(x; z)` propagates `x_i ⊢₁ ¬x_{i'}` for `i ≠ i'`.
TEXLINE: appendix/amo_proofs.tex:3-11 -/
theorem amoInd_up_x (m : ℕ) (i i' : Fin m) (hii : i ≠ i') :
    UPDerives (AMOInd m).cnf {((Sum.inl (Sum.inl i) : (Fin m ⊕ Unit) ⊕ (AMOInd m).Aux), true)}
      (Sum.inl (Sum.inl i'), false) := by
  rw [AMOInd]
  by_cases h : m ≤ ceilSqrt m * ceilSqrt m
  · rw [dif_pos h]
    exact up_mono Finset.subset_union_left subset_rfl
      (productLevel_up Sum.inl h (PE (ceilSqrt m)) (pe_up _) i i' hii)
  · rw [dif_neg h]
    rcases lt_or_gt_of_ne hii with hl | hl
    · exact up_unit2' (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, i'), by simp [hl], rfl⟩))
        (.assumption (Finset.mem_singleton_self _))
    · exact up_unit2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i', i), by simp [hl], rfl⟩))
        (.assumption (Finset.mem_singleton_self _))

/-- INTERNAL: `AMO'(x; z)` propagates `¬z ⊢₁ ¬x_i`.
TEXLINE: appendix/amo_proofs.tex:3-11 -/
theorem amoInd_up_neg (m : ℕ) (i : Fin m) :
    UPDerives (AMOInd m).cnf {((Sum.inl (Sum.inr ()) : (Fin m ⊕ Unit) ⊕ (AMOInd m).Aux), false)}
      (Sum.inl (Sum.inl i), false) := by
  rw [AMOInd]
  by_cases h : m ≤ ceilSqrt m * ceilSqrt m
  · rw [dif_pos h]
    have hrowC : ({negLit (Sum.inl (Sum.inl i)), posLit (prodRow (gridCell h i).1)} :
        Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)) ∈
        productLevel Sum.inl h (PE (ceilSqrt m)) :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun a : Fin m =>
          ({negLit (Sum.inl (Sum.inl a)), posLit (prodRow (gridCell h a).1)} :
            Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)))
          (Finset.mem_univ i))))
    exact up_unit2 (Finset.mem_union_left _ hrowC)
      (up_unit2 (Finset.mem_union_right _ (Finset.mem_image_of_mem
        (fun r : Fin (ceilSqrt m) =>
          ({negLit (prodRow r), posLit (Sum.inl (Sum.inr ()))} :
            Clause ((Fin m ⊕ Unit) ⊕ ProductAux (ceilSqrt m) (PE (ceilSqrt m)).Aux)))
        (Finset.mem_univ (gridCell h i).1)))
        (.assumption (Finset.mem_singleton_self _)))
  · rw [dif_neg h]
    exact up_unit2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (.assumption (Finset.mem_singleton_self _))

/-- INTERNAL: the direct `AtMost_2` encoding propagates `z_a ∧ z_b ⊢₁ ¬z_c` for pairwise
distinct `a, b, c` (one unit step on the sorted triple's clause). -/
theorem directAMT_up (m : ℕ) (a b c : Fin m) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    UPDerives (directAMT m).cnf
      {((Sum.inl a : Fin m ⊕ (directAMT m).Aux), true), (Sum.inl b, true)} (Sum.inl c, false) := by
  have hfin : ∀ x y z : Fin m, x < y → y < z → (c = x ∨ c = y ∨ c = z) →
      (∀ t, (t = x ∨ t = y ∨ t = z) → t ≠ c → t = a ∨ t = b) →
      UPDerives (directAMT m).cnf
        {((Sum.inl a : Fin m ⊕ (directAMT m).Aux), true), (Sum.inl b, true)}
        (Sum.inl c, false) := by
    intro x y z hxy hyz hc ht
    refine .unit (C := ({negLit (Sum.inl x), negLit (Sum.inl y), negLit (Sum.inl z)} :
      Clause (Fin m ⊕ (directAMT m).Aux)))
      (Finset.mem_image.mpr ⟨(x, y, z), by simp [hxy, hyz], rfl⟩) ?_ ?_
    · rcases hc with rfl | rfl | rfl <;> simp [negLit]
    · intro l' hl' hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
      have key : ∀ t, (t = x ∨ t = y ∨ t = z) → l' = negLit (Sum.inl t) →
          UPDerives (directAMT m).cnf
            {((Sum.inl a : Fin m ⊕ (directAMT m).Aux), true), (Sum.inl b, true)}
            (Std.Sat.Literal.negate l') := by
        intro t htm hl
        subst hl
        have htc : t ≠ c := by rintro rfl; exact hne rfl
        apply UPDerives.assumption
        rcases ht t htm htc with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases hl' with hl | hl | hl
      · exact key x (Or.inl rfl) hl
      · exact key y (Or.inr (Or.inl rfl)) hl
      · exact key z (Or.inr (Or.inr rfl)) hl
  have hab' := Fin.val_ne_of_ne hab
  have hca' := Fin.val_ne_of_ne hca
  have hcb' := Fin.val_ne_of_ne hcb
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hca with h2 | h2 <;>
    rcases lt_or_gt_of_ne hcb with h3 | h3 <;>
    simp only [Fin.lt_def] at h1 h2 h3 <;>
    first
    | exact hfin a b c (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by tauto) (by tauto)
    | exact hfin a c b (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by tauto) (by tauto)
    | exact hfin b a c (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by tauto) (by tauto)
    | exact hfin b c a (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by tauto) (by tauto)
    | exact hfin c a b (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by tauto) (by tauto)
    | exact hfin c b a (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) (by tauto) (by tauto)

/-- INTERNAL: one cube level propagates `z_a ∧ z_b ⊢₁ ¬z_c` whenever its recursive
encoding does, using a face on which the three cells project to pairwise distinct rods
(`MECorrect.three_points_proj`, the projection fact behind lem-project).
TEXLINE: main.tex:494-501, appendix/dgpe.tex:1-9 -/
theorem cubeLevel_up {m s : ℕ} (h : m ≤ s * s * s) (E : Enc (Fin (s * s)))
    (hE : ∀ a b c : Fin (s * s), a ≠ b → c ≠ a → c ≠ b →
      UPDerives E.cnf {((Sum.inl a : Fin (s * s) ⊕ E.Aux), true), (Sum.inl b, true)}
        (Sum.inl c, false))
    (a b c : Fin m) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    UPDerives (cubeLevel h E)
      {((Sum.inl a : Fin m ⊕ CubeAux s E.Aux), true), (Sum.inl b, true)} (Sum.inl c, false) := by
  have ha : UPDerives (cubeLevel h E)
      {((Sum.inl a : Fin m ⊕ CubeAux s E.Aux), true), (Sum.inl b, true)}
      (Std.Sat.Literal.negate (negLit (Sum.inl a))) :=
    .assumption (Finset.mem_insert_self _ _)
  have hb : UPDerives (cubeLevel h E)
      {((Sum.inl a : Fin m ⊕ CubeAux s E.Aux), true), (Sum.inl b, true)}
      (Std.Sat.Literal.negate (negLit (Sum.inl b))) :=
    .assumption (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hP := MECorrect.cubeCell_injective h
  have hfe := (finProdFinEquiv (m := s) (n := s)).injective
  rcases MECorrect.three_points_proj (cubeCell h a) (cubeCell h b) (cubeCell h c)
      (fun e => hab (hP e)) (fun e => hca (hP e).symm) (fun e => hcb (hP e).symm) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hC : ∀ t : Fin m, ({negLit (Sum.inl t),
        posLit (rodX (finProdFinEquiv ((cubeCell h t).2.1, (cubeCell h t).2.2)))} :
        Clause (Fin m ⊕ CubeAux s E.Aux)) ∈ cubeLevel h E := fun t =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ t))))))
    have hsub : rename (Sum.elim rodX rodXAux) E.cnf ⊆ cubeLevel h E := fun C hC =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hC))
    have := up_transfer (Sum.elim rodX rodXAux) hsub
      (T := {((Sum.inl (finProdFinEquiv ((cubeCell h a).2.1, (cubeCell h a).2.2)) :
          Fin (s * s) ⊕ E.Aux), true),
        (Sum.inl (finProdFinEquiv ((cubeCell h b).2.1, (cubeCell h b).2.2)), true)})
      (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact up_unit2' (hC a) ha
        · rw [Finset.mem_singleton.mp ht]; exact up_unit2' (hC b) hb)
      (hE _ _ _ (fun e => h1 (hfe e)) (fun e => h2 (hfe e).symm) (fun e => h3 (hfe e).symm))
    exact up_unit2 (hC c) this
  · have hC : ∀ t : Fin m, ({negLit (Sum.inl t),
        posLit (rodY (finProdFinEquiv ((cubeCell h t).1, (cubeCell h t).2.2)))} :
        Clause (Fin m ⊕ CubeAux s E.Aux)) ∈ cubeLevel h E := fun t =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ t))))))
    have hsub : rename (Sum.elim rodY rodYAux) E.cnf ⊆ cubeLevel h E := fun C hC =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hC)
    have := up_transfer (Sum.elim rodY rodYAux) hsub
      (T := {((Sum.inl (finProdFinEquiv ((cubeCell h a).1, (cubeCell h a).2.2)) :
          Fin (s * s) ⊕ E.Aux), true),
        (Sum.inl (finProdFinEquiv ((cubeCell h b).1, (cubeCell h b).2.2)), true)})
      (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact up_unit2' (hC a) ha
        · rw [Finset.mem_singleton.mp ht]; exact up_unit2' (hC b) hb)
      (hE _ _ _ (fun e => h1 (hfe e)) (fun e => h2 (hfe e).symm) (fun e => h3 (hfe e).symm))
    exact up_unit2 (hC c) this
  · have hC : ∀ t : Fin m, ({negLit (Sum.inl t),
        posLit (rodZ (finProdFinEquiv ((cubeCell h t).1, (cubeCell h t).2.1)))} :
        Clause (Fin m ⊕ CubeAux s E.Aux)) ∈ cubeLevel h E := fun t =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))))
    have hsub : rename (Sum.elim rodZ rodZAux) E.cnf ⊆ cubeLevel h E := fun C hC =>
      Finset.mem_union_right _ hC
    have := up_transfer (Sum.elim rodZ rodZAux) hsub
      (T := {((Sum.inl (finProdFinEquiv ((cubeCell h a).1, (cubeCell h a).2.1)) :
          Fin (s * s) ⊕ E.Aux), true),
        (Sum.inl (finProdFinEquiv ((cubeCell h b).1, (cubeCell h b).2.1)), true)})
      (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact up_unit2' (hC a) ha
        · rw [Finset.mem_singleton.mp ht]; exact up_unit2' (hC b) hb)
      (hE _ _ _ (fun e => h1 (hfe e)) (fun e => h2 (hfe e).symm) (fun e => h3 (hfe e).symm))
    exact up_unit2 (hC c) this

/-- INTERNAL: the generalized product encoding (every branch of the concrete `GPE2`)
propagates `z_a ∧ z_b ⊢₁ ¬z_c` for pairwise distinct `a, b, c`. The paper cites its
propagation completeness to [product-k]; only this consequence is needed, and it is
proved here.
TEXLINE: main.tex:492-505 -/
theorem gpe2_up : ∀ (m : ℕ) (a b c : Fin m), a ≠ b → c ≠ a → c ≠ b →
    UPDerives (GPE2 m).cnf
      {((Sum.inl a : Fin m ⊕ (GPE2 m).Aux), true), (Sum.inl b, true)} (Sum.inl c, false) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [GPE2]
  by_cases h1 : m ≤ 9
  · rw [if_pos h1]; exact directAMT_up m
  rw [if_neg h1]
  by_cases h2 : ceilCbrt m * ceilCbrt m < m ∧ m ≤ ceilCbrt m * ceilCbrt m * ceilCbrt m
  · rw [dif_pos h2]
    exact cubeLevel_up h2.2 (GPE2 (ceilCbrt m * ceilCbrt m)) (ih _ h2.1)
  · rw [dif_neg h2]; exact directAMT_up m

/-- PAPER: main.tex:363 — `ME ∧ x_{i,j} ⊢₁ ¬x_{i',j'}` for every other assigned edge.
`x_a` gives `v_u, v_w` for its edge `(u, w)` with `u ∈ P_k`, `w ∈ P_ℓ`; `AMO'` in parts
`k, ℓ` gives `z_k, z_ℓ` and refutes the other vertices of `P_k ∪ P_ℓ` (the paper's
`P_k ∪ P_ℓ ∖ {v_i, v_j}` read as `∖ {u, w}`); `AMT` refutes `z_c` for every other part
and `AMO'` then refutes its vertices; the edge of `b ≠ a` has an endpoint outside
`{u, w}`, and its edge clause refutes `x_b`. -/
theorem meLevel_single_up {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (a b : Fin n)
    (hab : a ≠ b) :
    UPDerives (meLevel h).cnf {((Sum.inl a : Fin n ⊕ MEAux h), true)} (Sum.inl b, false) := by
  set S : Finset (Lit (Fin n ⊕ MEAux h)) := {((Sum.inl a : Fin n ⊕ MEAux h), true)} with hS
  have hφ : (meLevel h).cnf = edgeClauses h ∪ partClauses h ∪ amtClauses h := rfl
  rw [hφ]
  set φ := edgeClauses h ∪ partClauses h ∪ amtClauses h with hφdef
  have hE1 : ∀ c : Fin n, ({negLit (Sum.inl c), posLit (vtxVar ⟨(edgeOf h c).1, c, Or.inl rfl⟩)} :
      Clause (Fin n ⊕ MEAux h)) ∈ φ := fun c =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
  have hE2 : ∀ c : Fin n, ({negLit (Sum.inl c), posLit (vtxVar ⟨(edgeOf h c).2, c, Or.inr rfl⟩)} :
      Clause (Fin n ⊕ MEAux h)) ∈ φ := fun c =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
  have hsubP : ∀ k : Fin p, rename
      (Sum.elim (Sum.elim (fun i => vtxVar ((partVertices h k).get i)) fun _ => partVar k)
        (amoAuxVar k))
      (AMOInd (partVertices h k).length).cnf ⊆ φ := fun k C hC =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hC⟩))
  have hsubA : rename (Sum.elim partVar gpeAuxVar) (GPE2 p).cnf ⊆ φ := fun C hC =>
    Finset.mem_union_right _ hC
  -- AMO' facts in part `k`, lifted into `ME`
  have in_part : ∀ (k : Fin p) (y x : UsedVertex h), y ∈ partVertices h k →
      x ∈ partVertices h k → y ≠ x → UPDerives φ S (vtxVar x, true) →
      UPDerives φ S (vtxVar y, false) := by
    intro k y x hy hx hyx hvx
    obtain ⟨iy, rfl⟩ := List.mem_iff_get.mp hy
    obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
    have hne : ix ≠ iy := fun e => hyx (by rw [e])
    exact up_transfer _ (hsubP k)
      (T := {((Sum.inl (Sum.inl ix) : (Fin (partVertices h k).length ⊕ Unit) ⊕
        (AMOInd (partVertices h k).length).Aux), true)})
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hvx)
      (amoInd_up_x _ ix iy hne)
  have z_of : ∀ (k : Fin p) (x : UsedVertex h), x ∈ partVertices h k →
      UPDerives φ S (vtxVar x, true) → UPDerives φ S (partVar k, true) := by
    intro k x hx hvx
    obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
    exact up_transfer _ (hsubP k)
      (T := {((Sum.inl (Sum.inl ix) : (Fin (partVertices h k).length ⊕ Unit) ⊕
        (AMOInd (partVertices h k).length).Aux), true)})
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hvx)
      (amoInd_up_z _ ix)
  have neg_of_z : ∀ (k : Fin p) (y : UsedVertex h), y ∈ partVertices h k →
      UPDerives φ S (partVar k, false) → UPDerives φ S (vtxVar y, false) := by
    intro k y hy hz
    obtain ⟨iy, rfl⟩ := List.mem_iff_get.mp hy
    exact up_transfer _ (hsubP k)
      (T := {((Sum.inl (Sum.inr ()) : (Fin (partVertices h k).length ⊕ Unit) ⊕
        (AMOInd (partVertices h k).length).Aux), false)})
      (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hz)
      (amoInd_up_neg _ iy)
  -- AMT fact on the part variables, lifted into `ME`
  have amt : ∀ k l c : Fin p, k ≠ l → c ≠ k → c ≠ l → UPDerives φ S (partVar k, true) →
      UPDerives φ S (partVar l, true) → UPDerives φ S (partVar c, false) := by
    intro k l c hkl hck hcl hk hl
    exact up_transfer _ hsubA
      (T := {((Sum.inl k : Fin p ⊕ (GPE2 p).Aux), true), (Sum.inl l, true)})
      (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hk
        · rw [Finset.mem_singleton.mp ht]; exact hl)
      (gpe2_up p k l c hkl hck hcl)
  -- the endpoints of `a`'s edge
  let uU : UsedVertex h := ⟨(edgeOf h a).1, a, Or.inl rfl⟩
  let wU : UsedVertex h := ⟨(edgeOf h a).2, a, Or.inr rfl⟩
  have hvu : UPDerives φ S (vtxVar uU, true) :=
    up_unit2' (hE1 a) (.assumption (Finset.mem_singleton_self _))
  have hvw : UPDerives φ S (vtxVar wU, true) :=
    up_unit2' (hE2 a) (.assumption (Finset.mem_singleton_self _))
  have hlt := MECorrect.edgeOf_lt h a
  -- every other used vertex is refuted
  have hneg_v : ∀ y : UsedVertex h, y ≠ uU → y ≠ wU → UPDerives φ S (vtxVar y, false) := by
    intro y hyu hyw
    have hy := MECorrect.mem_partVertices h y
    by_cases hc1 : uU.1.1 = y.1.1
    · exact in_part _ y uU hy (hc1 ▸ MECorrect.mem_partVertices h uU) hyu hvu
    by_cases hc2 : wU.1.1 = y.1.1
    · exact in_part _ y wU hy (hc2 ▸ MECorrect.mem_partVertices h wU) hyw hvw
    have zk := z_of _ uU (MECorrect.mem_partVertices h uU) hvu
    have zl := z_of _ wU (MECorrect.mem_partVertices h wU) hvw
    exact neg_of_z _ y hy (amt _ _ _ (ne_of_lt hlt) (Ne.symm hc1) (Ne.symm hc2) zk zl)
  -- the edge of `b` has an endpoint outside `{u, w}`
  have hba : edgeOf h b ≠ edgeOf h a := fun e => hab (MECorrect.edgeOf_injective h e).symm
  have hlt' := MECorrect.edgeOf_lt h b
  by_cases hu' : (edgeOf h b).1 = (edgeOf h a).1 ∨ (edgeOf h b).1 = (edgeOf h a).2
  · have hw1 : (edgeOf h b).2 ≠ (edgeOf h a).1 := by
      intro e
      rcases hu' with e' | e'
      · rw [e, e'] at hlt'; exact lt_irrefl _ hlt'
      · rw [e, e'] at hlt'; exact lt_asymm hlt hlt'
    have hw2 : (edgeOf h b).2 ≠ (edgeOf h a).2 := by
      intro e
      rcases hu' with e' | e'
      · exact hba (Prod.ext e' e)
      · rw [e, e'] at hlt'; exact lt_irrefl _ hlt'
    exact up_unit2 (hE2 b) (hneg_v _ (fun e => hw1 (congrArg Subtype.val e))
      (fun e => hw2 (congrArg Subtype.val e)))
  · simp only [not_or] at hu'
    exact up_unit2 (hE1 b) (hneg_v _ (fun e => hu'.1 (congrArg Subtype.val e))
      (fun e => hu'.2 (congrArg Subtype.val e)))

/-- INTERNAL: `x_a ⊢₁ ¬x_b` for `ME n`, on both branches of its capacity guard (so it does
not use `edge_capacity_proof`).
TEXLINE: main.tex:363 -/
theorem me_single_up (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    UPDerives (ME n).cnf {((Sum.inl a : Fin n ⊕ (ME n).Aux), true)} (Sum.inl b, false) := by
  rw [ME]
  by_cases h : n ≤ (crossEdges (parts n) (partSize n)).length
  · rw [dif_pos h]; exact meLevel_single_up h a b hab
  · rw [dif_neg h]; exact directAMO_up n a b hab

/-- INTERNAL: `ME n` is propagation complete with respect to its inputs.
TEXLINE: main.tex:361-363 -/
theorem me_propComplete (n : ℕ) : PropComplete (ME n).cnf :=
  propComplete_of_single_up _ (MECorrect.me_encodes n) (me_single_up n)

end Formalization7KrapivinSat26Cnf.Analysis.MEPropComplete

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.multipartite_propComplete`; its statement is fixed by the proof charter. -/
theorem Formalization7KrapivinSat26Cnf.Analysis.multipartite_propComplete_proof (hprior : Prior) (n : ℕ) : Formalization7KrapivinSat26Cnf.PropComplete (Formalization7KrapivinSat26Cnf.Program.ME n).cnf := by
  exact Formalization7KrapivinSat26Cnf.Analysis.MEPropComplete.me_propComplete n

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `multipartite_propComplete_proof` via `propComplete_of_single_up` and
  `me_single_up`; PE/AMOInd/GPE2 unit-propagation chains proved by strong induction
-/
