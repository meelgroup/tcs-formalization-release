import Formalization7KrapivinSat26Cnf.Model.Prior
import Formalization7KrapivinSat26Cnf.Model.Program
import Formalization7KrapivinSat26Cnf.Meta.ModelClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Correctness of the multipartite encoding (`thm:am1`, main.tex:361-363)

Proves `multipartite_correct_proof`: `ME n` encodes `AtMostOne(x_1..x_n)`, in both
directions, for every `n`.

* Component correctness, for the concrete programs of `Model/Program.lean`, every branch
  of their definitions included: `pe_encodes` (Chen's product encoding encodes `AMO`),
  `amoInd_encodes` (`AMOInd m` encodes `AMO'(x; z)` as `AMOIndSpec`: at most one `x_i`
  and `x_i → z`), `gpe2_encodes` (`GPE2 m` encodes "at most two", via the projection
  fact `three_points_proj`). The paper cites the first and third and only sketches the
  second; here they are proved.
* `meLevel_complete` is the paper's satisfiable direction (main.tex:361) with the
  sub-encodings' auxiliaries supplied by their correctness lemmas; `meLevel_sound` is
  the unsatisfiable direction, which the paper leaves to the unit-propagation argument.
* `me_encodes` covers both branches of `ME`'s capacity guard, so the result does not
  depend on `edge_capacity_proof` or on any of the `*_guard_proof` lemmas.
* `hprior` is not used.
-/

set_option autoImplicit false

namespace Formalization7KrapivinSat26Cnf.Analysis.MECorrect

open Formalization7KrapivinSat26Cnf Program

/-- INTERNAL: a union of clause sets is satisfied iff both parts are. -/
theorem cnfSat_union {V : Type} [DecidableEq V] (a : V → Bool) (φ ψ : CNF V) :
    CNFSat a (φ ∪ ψ) ↔ CNFSat a φ ∧ CNFSat a ψ := by
  unfold CNFSat; simp only [Finset.mem_union, or_imp, forall_and]

/-- INTERNAL: satisfying an image of clauses, clause by clause. -/
theorem cnfSat_image {V β : Type} [DecidableEq V] (a : V → Bool) (s : Finset β) (f : β → Clause V) :
    CNFSat a (s.image f) ↔ ∀ x ∈ s, ClauseSat a (f x) := by
  unfold CNFSat; simp

/-- INTERNAL: satisfying a `biUnion` of clause sets, block by block. -/
theorem cnfSat_biUnion {V β : Type} [DecidableEq V] (a : V → Bool) (s : Finset β) (f : β → CNF V) :
    CNFSat a (s.biUnion f) ↔ ∀ x ∈ s, CNFSat a (f x) := by
  unfold CNFSat; simp only [Finset.mem_biUnion]; aesop

/-- INTERNAL: a renamed CNF is satisfied iff the original is satisfied by the composed
assignment. Every sub-encoding copy in `Program` is a renamed block. -/
theorem cnfSat_rename {V W : Type} [DecidableEq W] (f : V → W) (a : W → Bool) (φ : CNF V) :
    CNFSat a (rename f φ) ↔ CNFSat (a ∘ f) φ := by
  unfold rename CNFSat ClauseSat LitSat; simp

/-- INTERNAL: the clause `¬u ∨ v` is the implication `u → v`. -/
theorem clauseSat_negPos {V : Type} [DecidableEq V] (a : V → Bool) (u v : V) :
    ClauseSat a ({negLit u, posLit v} : Clause V) ↔ (a u = true → a v = true) := by
  unfold ClauseSat LitSat negLit posLit; simp
  cases a u <;> simp

/-- INTERNAL: the clause `¬u ∨ ¬v` forbids `u ∧ v`. -/
theorem clauseSat_negNeg {V : Type} [DecidableEq V] (a : V → Bool) (u v : V) :
    ClauseSat a ({negLit u, negLit v} : Clause V) ↔ ¬ (a u = true ∧ a v = true) := by
  unfold ClauseSat LitSat negLit; simp
  cases a u <;> simp

/-- INTERNAL: the clause `¬u ∨ ¬v ∨ ¬w` forbids `u ∧ v ∧ w`. -/
theorem clauseSat_negNegNeg {V : Type} [DecidableEq V] (a : V → Bool) (u v w : V) :
    ClauseSat a ({negLit u, negLit v, negLit w} : Clause V) ↔
      ¬ (a u = true ∧ a v = true ∧ a w = true) := by
  unfold ClauseSat LitSat negLit; simp
  cases a u <;> cases a v <;> simp

/-- INTERNAL: `AMO` in pointwise form: two true inputs coincide. -/
theorem amo_iff {n : ℕ} (τ : Fin n → Bool) :
    AMO n τ ↔ ∀ i j, τ i = true → τ j = true → i = j := by
  unfold AMO; rw [Finset.card_le_one]; simp
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩


/-- INTERNAL: satisfaction of the pairwise `AtMostOne` encoding. -/
theorem directAMO_sat (m : ℕ) (a : Fin m ⊕ (directAMO m).Aux → Bool) :
    CNFSat a (directAMO m).cnf ↔
      ∀ i j : Fin m, i < j → ¬ (a (Sum.inl i) = true ∧ a (Sum.inl j) = true) := by
  show CNFSat a (Finset.image _ _) ↔ _
  erw [cnfSat_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  exact clauseSat_negNeg a _ _

/-- INTERNAL: the pairwise encoding `directAMO m` encodes `AMO m` (base case of `PE`,
fallback of `ME`).
TEXLINE: main.tex:187-190 -/
theorem directAMO_encodes (m : ℕ) : Encodes (AMO m) (directAMO m).cnf := by
  intro τ
  rw [amo_iff]
  constructor
  · intro h
    refine ⟨fun e => (e : Empty).elim, ?_⟩
    rw [directAMO_sat]
    rintro i j hij ⟨hi, hj⟩
    exact absurd (h i j hi hj) (ne_of_lt hij)
  · rintro ⟨σ, hσ⟩ i j hi hj
    rw [directAMO_sat] at hσ
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd ⟨hi, hj⟩ (hσ i j hij)
    · exact hij
    · exact absurd ⟨hj, hi⟩ (hσ j i hij)

/-- INTERNAL: the grid placement of the product encoding is injective. -/
theorem gridCell_injective {m s : ℕ} (h : m ≤ s * s) : Function.Injective (gridCell h) := by
  intro i j hij
  unfold gridCell at hij
  exact Fin.castLE_injective h (finProdFinEquiv.symm.injective hij)

/-- INTERNAL: satisfaction of one product level, split into its four clause families.
TEXLINE: main.tex:306-310 -/
theorem productLevel_sat {X : Type} [DecidableEq X] {m s : ℕ} (x : Fin m → X) (h : m ≤ s * s)
    (E : Enc (Fin s)) (a : X ⊕ ProductAux s E.Aux → Bool) :
    CNFSat a (productLevel x h E) ↔
      (∀ i, a (Sum.inl (x i)) = true → a (prodRow (gridCell h i).1) = true) ∧
      (∀ i, a (Sum.inl (x i)) = true → a (prodCol (gridCell h i).2) = true) ∧
      CNFSat (a ∘ Sum.elim prodRow prodRowAux) E.cnf ∧
      CNFSat (a ∘ Sum.elim prodCol prodColAux) E.cnf := by
  unfold productLevel
  simp only [cnfSat_union, cnfSat_image, cnfSat_rename, clauseSat_negPos, Finset.mem_univ,
    true_implies, and_assoc]

/-- INTERNAL: if `φ` encodes `f` and `b` satisfies `φ`, then `f` holds of `b`'s inputs. -/
theorem encodes_of_sat {X A : Type} {f : (X → Bool) → Prop} {φ : CNF (X ⊕ A)}
    (hE : Encodes f φ) (b : X ⊕ A → Bool) (hb : CNFSat b φ) : f (b ∘ Sum.inl) := by
  refine (hE _).mpr ⟨b ∘ Sum.inr, ?_⟩
  have : Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) = b := by
    funext y; cases y <;> rfl
  rw [this]; exact hb

/-- INTERNAL: under at most one true input, the set of rows (or columns) hit by a true
input also has at most one element. -/
theorem amo_image {m s : ℕ} (τ : Fin m → Bool) (f : Fin m → Fin s)
    (hamo : ∀ i j, τ i = true → τ j = true → i = j) :
    AMO s (fun r => decide (∃ i, τ i = true ∧ f i = r)) := by
  rw [amo_iff]
  intro r r' hr hr'
  simp only [decide_eq_true_eq] at hr hr'
  obtain ⟨i, hi, rfl⟩ := hr
  obtain ⟨j, hj, rfl⟩ := hr'
  rw [hamo i j hi hj]

/-- INTERNAL: soundness of one product level: a model forces at most one true grid input.
TEXLINE: main.tex:306-310 -/
theorem productLevel_sound {X : Type} [DecidableEq X] {m s : ℕ} (x : Fin m → X)
    (h : m ≤ s * s) (E : Enc (Fin s)) (hE : Encodes (AMO s) E.cnf)
    (a : X ⊕ ProductAux s E.Aux → Bool) (ha : CNFSat a (productLevel x h E)) :
    ∀ i j, a (Sum.inl (x i)) = true → a (Sum.inl (x j)) = true → i = j := by
  rw [productLevel_sat] at ha
  obtain ⟨hr, hc, hR, hC⟩ := ha
  have aR := (amo_iff _).mp (encodes_of_sat hE _ hR)
  have aC := (amo_iff _).mp (encodes_of_sat hE _ hC)
  intro i j hi hj
  apply gridCell_injective h
  exact Prod.ext (aR _ _ (hr i hi) (hr j hj)) (aC _ _ (hc i hi) (hc j hj))

/-- INTERNAL: completeness of one product level: if at most one grid input is true, set
`r_i` (resp. `c_j`) to whether some true input lies in row `i` (column `j`) and
complete the two recursive copies. True rows are witnessed by true inputs.
TEXLINE: main.tex:306-310 -/
theorem productLevel_complete {X : Type} [DecidableEq X] {m s : ℕ} (x : Fin m → X)
    (h : m ≤ s * s) (E : Enc (Fin s)) (hE : Encodes (AMO s) E.cnf)
    (τ : X → Bool) (hamo : ∀ i j, τ (x i) = true → τ (x j) = true → i = j) :
    ∃ σ : ProductAux s E.Aux → Bool, CNFSat (Sum.elim τ σ) (productLevel x h E) ∧
      ∀ r, σ (Sum.inl r) = true → ∃ i, τ (x i) = true := by
  let r : Fin s → Bool := fun r => decide (∃ i, τ (x i) = true ∧ (gridCell h i).1 = r)
  let c : Fin s → Bool := fun c => decide (∃ i, τ (x i) = true ∧ (gridCell h i).2 = c)
  obtain ⟨σr, hσr⟩ := (hE r).mp (amo_image (τ ∘ x) _ hamo)
  obtain ⟨σc, hσc⟩ := (hE c).mp (amo_image (τ ∘ x) _ hamo)
  refine ⟨(Sum.elim r (Sum.elim c (Sum.elim σr σc)) : Fin s ⊕ Fin s ⊕ E.Aux ⊕ E.Aux → Bool),
    ?_, ?_⟩
  · rw [productLevel_sat]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      show decide _ = true
      exact decide_eq_true ⟨i, hi, rfl⟩
    · intro i hi
      show decide _ = true
      exact decide_eq_true ⟨i, hi, rfl⟩
    · have : (Sum.elim τ (Sum.elim r (Sum.elim c (Sum.elim σr σc)) :
          ProductAux s E.Aux → Bool) ∘ Sum.elim prodRow prodRowAux) = Sum.elim r σr := by
        funext y; cases y <;> rfl
      convert hσr using 1
      funext y; cases y <;> rfl
    · have : (Sum.elim τ (Sum.elim r (Sum.elim c (Sum.elim σr σc)) :
          ProductAux s E.Aux → Bool) ∘ Sum.elim prodCol prodColAux) = Sum.elim c σc := by
        funext y; cases y <;> rfl
      convert hσc using 1
      funext y; cases y <;> rfl
  · intro r' hr'
    obtain ⟨i, hi, -⟩ := of_decide_eq_true hr'
    exact ⟨i, hi⟩

/-- INTERNAL: Chen's product encoding `PE m` encodes `AMO m` (every branch of its `dite`,
including the never-taken fallback). The paper cites this [Chen2010ANS]; it is proved
here for the concrete program.
TEXLINE: main.tex:306-310 -/
theorem pe_encodes : ∀ m, Encodes (AMO m) (PE m).cnf := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [PE]
  by_cases h1 : m ≤ 4
  · rw [if_pos h1]; exact directAMO_encodes m
  rw [if_neg h1]
  by_cases h2 : ceilSqrt m < m ∧ m ≤ ceilSqrt m * ceilSqrt m
  · rw [dif_pos h2]
    show Encodes (AMO m) (productLevel id h2.2 (PE (ceilSqrt m)))
    have hE := ih _ h2.1
    intro τ
    constructor
    · intro hτ
      obtain ⟨σ, hσ, -⟩ := productLevel_complete id h2.2 _ hE τ ((amo_iff τ).mp hτ)
      exact ⟨σ, hσ⟩
    · rintro ⟨σ, hσ⟩
      exact (amo_iff τ).mpr (productLevel_sound id h2.2 _ hE _ hσ)
  · rw [dif_neg h2]; exact directAMO_encodes m


/-- INTERNAL: the predicate encoded by `AMOInd m`: at most one `x_i` is true, and every
true `x_i` forces `z`. (`z` true with no `x_i` true is allowed.)
TEXLINE: main.tex:342 -/
def AMOIndSpec (m : ℕ) (τ : Fin m ⊕ Unit → Bool) : Prop :=
  (∀ i j, τ (Sum.inl i) = true → τ (Sum.inl j) = true → i = j) ∧
    ∀ i, τ (Sum.inl i) = true → τ (Sum.inr ()) = true

/-- INTERNAL: satisfaction of the direct `AtMostOne'` encoding. -/
theorem directAMOInd_sat (m : ℕ) (a : (Fin m ⊕ Unit) ⊕ (directAMOInd m).Aux → Bool) :
    CNFSat a (directAMOInd m).cnf ↔
      (∀ i j : Fin m, i < j →
        ¬ (a (Sum.inl (Sum.inl i)) = true ∧ a (Sum.inl (Sum.inl j)) = true)) ∧
      ∀ i : Fin m, a (Sum.inl (Sum.inl i)) = true → a (Sum.inl (Sum.inr ())) = true := by
  show CNFSat a (Finset.image _ _ ∪ Finset.image _ _) ↔ _
  erw [cnfSat_union, cnfSat_image, cnfSat_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, true_implies]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
    exact clauseSat_negNeg a _ _
  · refine forall_congr' fun i => ?_
    exact clauseSat_negPos a _ _

/-- INTERNAL: the fallback `directAMOInd m` encodes `AMOIndSpec m`. -/
theorem directAMOInd_encodes (m : ℕ) : Encodes (AMOIndSpec m) (directAMOInd m).cnf := by
  intro τ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => (e : Empty).elim, ?_⟩
    rw [directAMOInd_sat]
    refine ⟨?_, h2⟩
    rintro i j hij ⟨hi, hj⟩
    exact absurd (h1 i j hi hj) (ne_of_lt hij)
  · rintro ⟨σ, hσ⟩
    rw [directAMOInd_sat] at hσ
    refine ⟨fun i j hi hj => ?_, hσ.2⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd ⟨hi, hj⟩ (hσ.1 i j hij)
    · exact hij
    · exact absurd ⟨hj, hi⟩ (hσ.1 j i hij)

/-- INTERNAL: correctness half of lem-amo-indicator for the concrete program: `AMOInd m`
encodes `AMO'(x_1..x_m; z)` read as `AMOIndSpec m`.
TEXLINE: appendix/amo_proofs.tex:3-11 -/
theorem amoInd_encodes (m : ℕ) : Encodes (AMOIndSpec m) (AMOInd m).cnf := by
  rw [AMOInd]
  by_cases h : m ≤ ceilSqrt m * ceilSqrt m
  · rw [dif_pos h]
    show Encodes (AMOIndSpec m) (productLevel Sum.inl h (PE (ceilSqrt m)) ∪
        Finset.univ.image fun i : Fin (ceilSqrt m) =>
          ({negLit (prodRow i), posLit (Sum.inl (Sum.inr ()))} : Clause _))
    have hE := pe_encodes (ceilSqrt m)
    intro τ
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨σ, hσ, hr⟩ := productLevel_complete Sum.inl h _ hE τ h1
      refine ⟨σ, ?_⟩
      rw [cnfSat_union, cnfSat_image]
      refine ⟨hσ, fun i _ => ?_⟩
      rw [clauseSat_negPos]
      intro hi
      obtain ⟨j, hj⟩ := hr i hi
      exact h2 j hj
    · rintro ⟨σ, hσ⟩
      rw [cnfSat_union, cnfSat_image] at hσ
      obtain ⟨hP, hZ⟩ := hσ
      refine ⟨productLevel_sound Sum.inl h _ hE _ hP, fun i hi => ?_⟩
      have hrow := ((productLevel_sat Sum.inl h _ _).mp hP).1 i hi
      exact (clauseSat_negPos (Sum.elim τ σ) _ _).mp (hZ _ (Finset.mem_univ _)) hrow
  · rw [dif_neg h]; exact directAMOInd_encodes m

/-- INTERNAL: "at most two inputs true" in pointwise form. -/
def AM2 {m : ℕ} (τ : Fin m → Bool) : Prop :=
  ∀ a b c, τ a = true → τ b = true → τ c = true → a = b ∨ a = c ∨ b = c

/-- INTERNAL: satisfaction of the direct `AtMost_2` encoding. -/
theorem directAMT_sat (m : ℕ) (a : Fin m ⊕ (directAMT m).Aux → Bool) :
    CNFSat a (directAMT m).cnf ↔
      ∀ i j k : Fin m, i < j → j < k →
        ¬ (a (Sum.inl i) = true ∧ a (Sum.inl j) = true ∧ a (Sum.inl k) = true) := by
  show CNFSat a (Finset.image _ _) ↔ _
  erw [cnfSat_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, and_imp]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  exact clauseSat_negNegNeg a _ _ _

/-- INTERNAL: the direct encoding `directAMT m` encodes `AM2` (model base case of `GPE2`). -/
theorem directAMT_encodes (m : ℕ) : Encodes AM2 (directAMT m).cnf := by
  intro τ
  constructor
  · intro h
    refine ⟨fun e => (e : Empty).elim, ?_⟩
    rw [directAMT_sat]
    rintro i j k hij hjk ⟨hi, hj, hk⟩
    rcases h i j k hi hj hk with e | e | e
    · exact absurd e (ne_of_lt hij)
    · exact absurd e (ne_of_lt (hij.trans hjk))
    · exact absurd e (ne_of_lt hjk)
  · rintro ⟨σ, hσ⟩ a b c ha hb hc
    rw [directAMT_sat] at hσ
    have hσ' : ∀ x y z : Fin m, x < y ∧ y < z → ¬ (Sum.elim τ σ (Sum.inl x) = true ∧
        Sum.elim τ σ (Sum.inl y) = true ∧ Sum.elim τ σ (Sum.inl z) = true) :=
      fun x y z hxyz => hσ x y z hxyz.1 hxyz.2
    simp only [Sum.elim_inl] at hσ'
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨hab, hac, hbc⟩ := hne
    rcases lt_trichotomy a b with h1 | h1 | h1 <;>
    rcases lt_trichotomy a c with h2 | h2 | h2 <;>
    rcases lt_trichotomy b c with h3 | h3 | h3 <;>
    first
    | exact absurd h1 hab | exact absurd h2 hac | exact absurd h3 hbc
    | exact hσ' a b c ⟨h1, h3⟩ ⟨ha, hb, hc⟩
    | exact hσ' a c b ⟨h2, h3⟩ ⟨ha, hc, hb⟩
    | exact hσ' b a c ⟨h1, h2⟩ ⟨hb, ha, hc⟩
    | exact hσ' b c a ⟨h3, h2⟩ ⟨hb, hc, ha⟩
    | exact hσ' c a b ⟨h2, h1⟩ ⟨hc, ha, hb⟩
    | exact hσ' c b a ⟨h3, h1⟩ ⟨hc, hb, ha⟩


/-- INTERNAL: three distinct points of a cube stay pairwise distinct under one of the
three coordinate-dropping projections (the projection fact behind lem-project).
TEXLINE: appendix/dgpe.tex:1-9 -/
theorem three_points_proj {α : Type} (P Q R : α × α × α) (hPQ : P ≠ Q) (hPR : P ≠ R)
    (hQR : Q ≠ R) :
    ((P.2.1, P.2.2) ≠ (Q.2.1, Q.2.2) ∧ (P.2.1, P.2.2) ≠ (R.2.1, R.2.2) ∧
        (Q.2.1, Q.2.2) ≠ (R.2.1, R.2.2)) ∨
      ((P.1, P.2.2) ≠ (Q.1, Q.2.2) ∧ (P.1, P.2.2) ≠ (R.1, R.2.2) ∧
        (Q.1, Q.2.2) ≠ (R.1, R.2.2)) ∨
      ((P.1, P.2.1) ≠ (Q.1, Q.2.1) ∧ (P.1, P.2.1) ≠ (R.1, R.2.1) ∧
        (Q.1, Q.2.1) ≠ (R.1, R.2.1)) := by
  obtain ⟨p1, p2, p3⟩ := P
  obtain ⟨q1, q2, q3⟩ := Q
  obtain ⟨r1, r2, r3⟩ := R
  simp only [ne_eq, Prod.mk.injEq] at *
  rcases Classical.em ((p2 = q2 ∧ p3 = q3) ∨ (p2 = r2 ∧ p3 = r3) ∨ (q2 = r2 ∧ q3 = r3))
    with H1 | H1
  swap
  · left; tauto
  rcases Classical.em ((p1 = q1 ∧ p3 = q3) ∨ (p1 = r1 ∧ p3 = r3) ∨ (q1 = r1 ∧ q3 = r3))
    with H2 | H2
  swap
  · right; left; tauto
  rcases Classical.em ((p1 = q1 ∧ p2 = q2) ∨ (p1 = r1 ∧ p2 = r2) ∨ (q1 = r1 ∧ q2 = r2))
    with H3 | H3
  swap
  · right; right; tauto
  exfalso
  rcases H1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases H2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases H3 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  (subst_vars; simp_all)

/-- INTERNAL: the cube placement of the generalized product encoding is injective. -/
theorem cubeCell_injective {m s : ℕ} (h : m ≤ s * s * s) : Function.Injective (cubeCell h) := by
  intro i j hij
  unfold cubeCell at hij
  simp only [Prod.mk.injEq] at hij
  have h1 : finProdFinEquiv.symm (finProdFinEquiv.symm (Fin.castLE h i)).1 =
      finProdFinEquiv.symm (finProdFinEquiv.symm (Fin.castLE h j)).1 :=
    Prod.ext hij.1 hij.2.1
  have h2 : (finProdFinEquiv.symm (Fin.castLE h i)).2 =
      (finProdFinEquiv.symm (Fin.castLE h j)).2 := hij.2.2
  have h3 := finProdFinEquiv.symm.injective h1
  have h4 : finProdFinEquiv.symm (Fin.castLE h i) = finProdFinEquiv.symm (Fin.castLE h j) :=
    Prod.ext h3 h2
  exact Fin.castLE_injective h (finProdFinEquiv.symm.injective h4)

/-- INTERNAL: satisfaction of one cube level, split into its six clause families.
TEXLINE: main.tex:494-501 -/
theorem cubeLevel_sat {m s : ℕ} (h : m ≤ s * s * s) (E : Enc (Fin (s * s)))
    (a : Fin m ⊕ CubeAux s E.Aux → Bool) :
    CNFSat a (cubeLevel h E) ↔
      (∀ i, a (Sum.inl i) = true →
        a (rodX (finProdFinEquiv ((cubeCell h i).2.1, (cubeCell h i).2.2))) = true) ∧
      (∀ i, a (Sum.inl i) = true →
        a (rodY (finProdFinEquiv ((cubeCell h i).1, (cubeCell h i).2.2))) = true) ∧
      (∀ i, a (Sum.inl i) = true →
        a (rodZ (finProdFinEquiv ((cubeCell h i).1, (cubeCell h i).2.1))) = true) ∧
      CNFSat (a ∘ Sum.elim rodX rodXAux) E.cnf ∧
      CNFSat (a ∘ Sum.elim rodY rodYAux) E.cnf ∧
      CNFSat (a ∘ Sum.elim rodZ rodZAux) E.cnf := by
  unfold cubeLevel
  simp only [cnfSat_union, cnfSat_image, cnfSat_rename, clauseSat_negPos, Finset.mem_univ,
    true_implies, and_assoc]

/-- INTERNAL: under at most two true inputs, the set of rods hit by a true input has at
most two elements. -/
theorem am2_image {m t : ℕ} (τ : Fin m → Bool) (f : Fin m → Fin t) (h2 : AM2 τ) :
    AM2 (fun r => decide (∃ i, τ i = true ∧ f i = r)) := by
  intro r1 r2 r3 hr1 hr2 hr3
  simp only [decide_eq_true_eq] at hr1 hr2 hr3
  obtain ⟨i1, hi1, rfl⟩ := hr1
  obtain ⟨i2, hi2, rfl⟩ := hr2
  obtain ⟨i3, hi3, rfl⟩ := hr3
  rcases h2 i1 i2 i3 hi1 hi2 hi3 with e | e | e <;> rw [e] <;> simp

/-- INTERNAL: soundness of one cube level: a model forces at most two true inputs, by the
projection fact `three_points_proj`.
TEXLINE: main.tex:494-501 -/
theorem cubeLevel_sound {m s : ℕ} (h : m ≤ s * s * s) (E : Enc (Fin (s * s)))
    (hE : Encodes AM2 E.cnf) (a : Fin m ⊕ CubeAux s E.Aux → Bool)
    (ha : CNFSat a (cubeLevel h E)) : AM2 (a ∘ Sum.inl) := by
  rw [cubeLevel_sat] at ha
  obtain ⟨hx, hy, hz, hX, hY, hZ⟩ := ha
  have aX := encodes_of_sat hE _ hX
  have aY := encodes_of_sat hE _ hY
  have aZ := encodes_of_sat hE _ hZ
  intro i j k hi hj hk
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hij, hik, hjk⟩ := hne
  have inj := cubeCell_injective h
  rcases three_points_proj (cubeCell h i) (cubeCell h j) (cubeCell h k)
      (fun e => hij (inj e)) (fun e => hik (inj e)) (fun e => hjk (inj e)) with
    ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
  · rcases aX _ _ _ (hx i hi) (hx j hj) (hx k hk) with e | e | e
    · exact d1 (finProdFinEquiv.injective e)
    · exact d2 (finProdFinEquiv.injective e)
    · exact d3 (finProdFinEquiv.injective e)
  · rcases aY _ _ _ (hy i hi) (hy j hj) (hy k hk) with e | e | e
    · exact d1 (finProdFinEquiv.injective e)
    · exact d2 (finProdFinEquiv.injective e)
    · exact d3 (finProdFinEquiv.injective e)
  · rcases aZ _ _ _ (hz i hi) (hz j hj) (hz k hk) with e | e | e
    · exact d1 (finProdFinEquiv.injective e)
    · exact d2 (finProdFinEquiv.injective e)
    · exact d3 (finProdFinEquiv.injective e)

/-- INTERNAL: completeness of one cube level: set each rod to whether a true input lies on
it and complete the three recursive copies.
TEXLINE: main.tex:494-501 -/
theorem cubeLevel_complete {m s : ℕ} (h : m ≤ s * s * s) (E : Enc (Fin (s * s)))
    (hE : Encodes AM2 E.cnf) (τ : Fin m → Bool) (hτ : AM2 τ) :
    ∃ σ : CubeAux s E.Aux → Bool, CNFSat (Sum.elim τ σ) (cubeLevel h E) := by
  let rx : Fin (s * s) → Bool := fun r =>
    decide (∃ i, τ i = true ∧ finProdFinEquiv ((cubeCell h i).2.1, (cubeCell h i).2.2) = r)
  let ry : Fin (s * s) → Bool := fun r =>
    decide (∃ i, τ i = true ∧ finProdFinEquiv ((cubeCell h i).1, (cubeCell h i).2.2) = r)
  let rz : Fin (s * s) → Bool := fun r =>
    decide (∃ i, τ i = true ∧ finProdFinEquiv ((cubeCell h i).1, (cubeCell h i).2.1) = r)
  obtain ⟨σx, hσx⟩ := (hE rx).mp (am2_image τ _ hτ)
  obtain ⟨σy, hσy⟩ := (hE ry).mp (am2_image τ _ hτ)
  obtain ⟨σz, hσz⟩ := (hE rz).mp (am2_image τ _ hτ)
  refine ⟨(Sum.elim rx (Sum.elim ry (Sum.elim rz (Sum.elim σx (Sum.elim σy σz)))) :
    Fin (s * s) ⊕ Fin (s * s) ⊕ Fin (s * s) ⊕ E.Aux ⊕ E.Aux ⊕ E.Aux → Bool), ?_⟩
  rw [cubeLevel_sat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show decide _ = true
    exact decide_eq_true ⟨i, hi, rfl⟩
  · intro i hi
    show decide _ = true
    exact decide_eq_true ⟨i, hi, rfl⟩
  · intro i hi
    show decide _ = true
    exact decide_eq_true ⟨i, hi, rfl⟩
  · convert hσx using 1
    funext y; cases y <;> rfl
  · convert hσy using 1
    funext y; cases y <;> rfl
  · convert hσz using 1
    funext y; cases y <;> rfl

/-- INTERNAL: the generalized product encoding `GPE2 m` encodes `AtMost_2` (every branch
of its definition). The paper cites this [product-k]; it is proved here for the
concrete program.
TEXLINE: main.tex:492-505 -/
theorem gpe2_encodes : ∀ m, Encodes AM2 (GPE2 m).cnf := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [GPE2]
  by_cases h1 : m ≤ 9
  · rw [if_pos h1]; exact directAMT_encodes m
  rw [if_neg h1]
  by_cases h2 : ceilCbrt m * ceilCbrt m < m ∧ m ≤ ceilCbrt m * ceilCbrt m * ceilCbrt m
  · rw [dif_pos h2]
    show Encodes AM2 (cubeLevel h2.2 (GPE2 (ceilCbrt m * ceilCbrt m)))
    have hE := ih _ h2.1
    intro τ
    constructor
    · intro hτ
      exact cubeLevel_complete h2.2 _ hE τ hτ
    · rintro ⟨σ, hσ⟩
      exact cubeLevel_sound h2.2 _ hE _ hσ
  · rw [dif_neg h2]; exact directAMT_encodes m

/-- INTERNAL: the vertex list has no duplicates. (Same statement as
`MEAuxCount.vertexList_nodup`; restated here so this file does not import that one.) -/
theorem vertexList_nodup (p q : ℕ) : (vertexList p q).Nodup :=
  (List.nodup_finRange p).product (List.nodup_finRange q)

/-- INTERNAL: every cross-part edge is listed once. (Duplicate of
`MEAuxCount.crossEdges_nodup`.) -/
theorem crossEdges_nodup (p q : ℕ) : (crossEdges p q).Nodup := by
  unfold crossEdges
  rw [List.nodup_flatMap]
  constructor
  · intro u _
    exact ((vertexList_nodup p q).filter _).map (fun a b hab => by simpa using hab)
  · refine (vertexList_nodup p q).imp ?_
    intro u u' huu' e he he'
    simp only [List.mem_map] at he he'
    obtain ⟨w, -, rfl⟩ := he
    obtain ⟨w', -, hw'⟩ := he'
    exact huu' (congrArg Prod.fst hw').symm

/-- INTERNAL: a listed edge `(u, w)` has `u` in an earlier part than `w`. (Duplicate of
`MEAuxCount.crossEdges_lt`.) -/
theorem crossEdges_lt {p q : ℕ} {e : Vertex p q × Vertex p q} (he : e ∈ crossEdges p q) :
    e.1.1 < e.2.1 := by
  unfold crossEdges at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨u, -, w, ⟨-, hw⟩, rfl⟩ := he
  exact hw

/-- INTERNAL: the endpoints of an assigned edge lie in different parts, ordered. -/
theorem edgeOf_lt {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (a : Fin n) :
    (edgeOf h a).1.1 < (edgeOf h a).2.1 :=
  crossEdges_lt (List.get_mem _ _)

/-- INTERNAL: distinct inputs get distinct edges (main.tex:355, "distinct edges"). -/
theorem edgeOf_injective {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    Function.Injective (edgeOf h) := by
  intro a b hab
  unfold edgeOf at hab
  rw [(crossEdges_nodup p q).get_inj_iff] at hab
  exact Fin.castLE_injective h hab

/-- INTERNAL: every used vertex is listed among the used vertices of its own part. -/
theorem mem_partVertices {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (w : UsedVertex h) :
    w ∈ partVertices h w.1.1 := by
  obtain ⟨⟨k, t⟩, hw⟩ := w
  unfold partVertices
  rw [List.mem_filterMap]
  exact ⟨t, List.mem_finRange t, by rw [dif_pos hw]⟩

/-- INTERNAL: a vertex listed for part `k` lies in part `k`. -/
theorem part_of_mem_partVertices {n p q : ℕ} (h : n ≤ (crossEdges p q).length) {k : Fin p}
    {w : UsedVertex h} (hw : w ∈ partVertices h k) : w.1.1 = k := by
  unfold partVertices at hw
  rw [List.mem_filterMap] at hw
  obtain ⟨t, -, ht⟩ := hw
  split at ht
  · cases ht; rfl
  · cases ht

/-- INTERNAL: the used vertices of a part are listed once each. -/
theorem partVertices_nodup {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (k : Fin p) :
    (partVertices h k).Nodup := by
  unfold partVertices
  refine List.Nodup.filterMap ?_ (List.nodup_finRange q)
  intro t t' w hw hw'
  split at hw
  · split at hw'
    · cases hw; cases hw'; rfl
    · cases hw'
  · cases hw

/-- INTERNAL: satisfaction of `ME`'s clause set, split into edge clauses, the per-part
`AMO'` copies and the `AMT` copy.
TEXLINE: main.tex:357 -/
theorem meLevel_sat {n p q : ℕ} (h : n ≤ (crossEdges p q).length)
    (a : Fin n ⊕ MEAux h → Bool) :
    CNFSat a (meLevel h).cnf ↔
      (∀ i, a (Sum.inl i) = true → a (vtxVar ⟨(edgeOf h i).1, i, Or.inl rfl⟩) = true) ∧
      (∀ i, a (Sum.inl i) = true → a (vtxVar ⟨(edgeOf h i).2, i, Or.inr rfl⟩) = true) ∧
      (∀ k, CNFSat (a ∘ Sum.elim
        (Sum.elim (fun j => vtxVar ((partVertices h k).get j)) fun _ => partVar k)
        (amoAuxVar k)) (AMOInd (partVertices h k).length).cnf) ∧
      CNFSat (a ∘ Sum.elim partVar gpeAuxVar) (GPE2 p).cnf := by
  show CNFSat a (edgeClauses h ∪ partClauses h ∪ amtClauses h) ↔ _
  unfold edgeClauses partClauses amtClauses
  simp only [cnfSat_union, cnfSat_image, cnfSat_biUnion, cnfSat_rename, clauseSat_negPos,
    Finset.mem_univ, true_implies, and_assoc]

/-- INTERNAL: the direction the paper leaves implicit: a model of `ME` has at most one
true input. Two true inputs make all four endpoints' `v` and their parts' `z` true;
`AMT` on `z` pins both edges to the same pair of parts, and `AMO'` in each part pins
the endpoints.
TEXLINE: main.tex:361-363 -/
theorem meLevel_sound {n p q : ℕ} (h : n ≤ (crossEdges p q).length)
    (a : Fin n ⊕ MEAux h → Bool) (ha : CNFSat a (meLevel h).cnf) :
    ∀ i j, a (Sum.inl i) = true → a (Sum.inl j) = true → i = j := by
  rw [meLevel_sat] at ha
  obtain ⟨hE1, hE2, hP, hG⟩ := ha
  -- facts from the per-part `AMO'` copies
  have spec : ∀ k, AMOIndSpec _ _ := fun k => encodes_of_sat (amoInd_encodes _) _ (hP k)
  have F1 : ∀ w : UsedVertex h, a (vtxVar w) = true → a (partVar w.1.1) = true := by
    intro w hw
    obtain ⟨j, hj⟩ := List.get_of_mem (mem_partVertices h w)
    have := (spec w.1.1).2 j
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr] at this
    exact this (by rw [hj]; exact hw)
  have F2 : ∀ w w' : UsedVertex h, w.1.1 = w'.1.1 → a (vtxVar w) = true →
      a (vtxVar w') = true → w = w' := by
    intro w w' hk hw hw'
    obtain ⟨j, hj⟩ := List.get_of_mem (mem_partVertices h w)
    have hm' : w' ∈ partVertices h w.1.1 := hk ▸ mem_partVertices h w'
    obtain ⟨j', hj'⟩ := List.get_of_mem hm'
    have := (spec w.1.1).1 j j'
    simp only [Function.comp_apply, Sum.elim_inl] at this
    rw [← hj, ← hj', this (by rw [hj]; exact hw) (by rw [hj']; exact hw')]
  have G : AM2 (fun k => a (partVar k)) := encodes_of_sat (gpe2_encodes p) _ hG
  intro i j hi hj
  have vu := hE1 i hi
  have vw := hE2 i hi
  have vu' := hE1 j hj
  have vw' := hE2 j hj
  have zu := F1 _ vu
  have zw := F1 _ vw
  have zu' := F1 _ vu'
  have zw' := F1 _ vw'
  simp only at zu zw zu' zw'
  have l1 := edgeOf_lt h i
  have l2 := edgeOf_lt h j
  have A := G _ _ _ zu zw zu'
  have B := G _ _ _ zu zw zw'
  have hparts : (edgeOf h j).1.1 = (edgeOf h i).1.1 ∧ (edgeOf h j).2.1 = (edgeOf h i).2.1 := by
    rw [Fin.lt_def] at l1 l2
    rcases A with e | e | e <;> rcases B with e' | e' | e' <;>
    (rw [Fin.ext_iff] at e e'; constructor <;> rw [Fin.ext_iff] <;> omega)
  have eu := F2 _ _ hparts.1.symm vu vu'
  have ew := F2 _ _ hparts.2.symm vw vw'
  apply edgeOf_injective h
  exact Prod.ext (congrArg Subtype.val eu) (congrArg Subtype.val ew)

/-- INTERNAL: the satisfiable direction (main.tex:361), done uniformly: `v_w` is true iff
`w` is an endpoint of the true input's edge, `z_k` iff such an endpoint lies in part
`k`; the auxiliaries of the `AMO'` and `AMT` copies come from their correctness lemmas
(the paper leaves those values unstated).
TEXLINE: main.tex:361 -/
theorem meLevel_complete {n p q : ℕ} (h : n ≤ (crossEdges p q).length) (τ : Fin n → Bool)
    (hamo : ∀ i j, τ i = true → τ j = true → i = j) :
    ∃ σ : MEAux h → Bool, CNFSat (Sum.elim τ σ) (meLevel h).cnf := by
  let vσ : UsedVertex h → Bool := fun w =>
    decide (∃ i, τ i = true ∧ ((edgeOf h i).1 = w.1 ∨ (edgeOf h i).2 = w.1))
  let zσ : Fin p → Bool := fun k =>
    decide (∃ i, τ i = true ∧ ((edgeOf h i).1.1 = k ∨ (edgeOf h i).2.1 = k))
  let τk : (k : Fin p) → Fin (partVertices h k).length ⊕ Unit → Bool := fun k =>
    Sum.elim (fun j => vσ ((partVertices h k).get j)) (fun _ => zσ k)
  have hspec : ∀ k, AMOIndSpec _ (τk k) := by
    intro k
    refine ⟨fun j j' hj hj' => ?_, fun j hj => ?_⟩
    · simp only [τk, Sum.elim_inl, vσ, decide_eq_true_eq] at hj hj'
      obtain ⟨i, hi, hie⟩ := hj
      obtain ⟨i', hi', hie'⟩ := hj'
      obtain rfl := hamo i i' hi hi'
      have pk := part_of_mem_partVertices h (List.get_mem (partVertices h k) j)
      have pk' := part_of_mem_partVertices h (List.get_mem (partVertices h k) j')
      have l := edgeOf_lt h i
      have hv : ((partVertices h k).get j).1 = ((partVertices h k).get j').1 := by
        rcases hie with e | e <;> rcases hie' with e' | e'
        · rw [← e, ← e']
        · exfalso
          have a1 : (edgeOf h i).1.1 = k := by rw [e]; exact pk
          have a2 : (edgeOf h i).2.1 = k := by rw [e']; exact pk'
          exact absurd (a1.trans a2.symm) (ne_of_lt l)
        · exfalso
          have a1 : (edgeOf h i).2.1 = k := by rw [e]; exact pk
          have a2 : (edgeOf h i).1.1 = k := by rw [e']; exact pk'
          exact absurd (a2.trans a1.symm) (ne_of_lt l)
        · rw [← e, ← e']
      exact (partVertices_nodup h k).get_inj_iff.mp (Subtype.ext hv)
    · simp only [τk, Sum.elim_inl, Sum.elim_inr, vσ, zσ, decide_eq_true_eq] at hj ⊢
      obtain ⟨i, hi, hie⟩ := hj
      have pk := part_of_mem_partVertices h (List.get_mem (partVertices h k) j)
      refine ⟨i, hi, ?_⟩
      rcases hie with e | e
      · left; rw [e]; exact pk
      · right; rw [e]; exact pk
  choose σk hσk using fun k => (amoInd_encodes _ (τk k)).mp (hspec k)
  have hz : AM2 zσ := by
    intro k1 k2 k3 h1 h2 h3
    simp only [zσ, decide_eq_true_eq] at h1 h2 h3
    obtain ⟨i1, hi1, e1⟩ := h1
    obtain ⟨i2, hi2, e2⟩ := h2
    obtain ⟨i3, hi3, e3⟩ := h3
    obtain rfl := hamo i1 i2 hi1 hi2
    obtain rfl := hamo i1 i3 hi1 hi3
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;> simp
  obtain ⟨σg, hσg⟩ := (gpe2_encodes p zσ).mp hz
  refine ⟨(Sum.elim vσ (Sum.elim zσ (Sum.elim (fun s => σk s.1 s.2) σg)) :
    UsedVertex h ⊕ Fin p ⊕ (Σ k : Fin p, (AMOInd (partVertices h k).length).Aux) ⊕
      (GPE2 p).Aux → Bool), ?_⟩
  rw [meLevel_sat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    show decide _ = true
    exact decide_eq_true ⟨i, hi, Or.inl rfl⟩
  · intro i hi
    show decide _ = true
    exact decide_eq_true ⟨i, hi, Or.inr rfl⟩
  · intro k
    convert hσk k using 1
    funext y
    rcases y with (y | y) | y <;> rfl
  · convert hσg using 1
    funext y
    cases y <;> rfl

/-- INTERNAL: `meLevel h` encodes `AMO n` for any capacity proof `h`.
TEXLINE: main.tex:355-363 -/
theorem meLevel_encodes {n p q : ℕ} (h : n ≤ (crossEdges p q).length) :
    Encodes (AMO n) (meLevel h).cnf := by
  intro τ
  rw [amo_iff]
  constructor
  · intro hτ
    exact meLevel_complete h τ hτ
  · rintro ⟨σ, hσ⟩
    exact meLevel_sound h _ hσ

/-- INTERNAL: `ME n` encodes `AMO n`, on both branches of its capacity `dite` (so this does
not use `edge_capacity_proof`).
TEXLINE: main.tex:361-363 -/
theorem me_encodes (n : ℕ) : Encodes (AMO n) (ME n).cnf := by
  rw [ME]
  by_cases h : n ≤ (crossEdges (parts n) (partSize n)).length
  · rw [dif_pos h]; exact meLevel_encodes h
  · rw [dif_neg h]; exact directAMO_encodes n

end Formalization7KrapivinSat26Cnf.Analysis.MECorrect

section
open scoped Filter

/-- Proof-side owner for `Formalization7KrapivinSat26Cnf.multipartite_correct`; its statement is fixed by the proof charter. -/
theorem Formalization7KrapivinSat26Cnf.Analysis.multipartite_correct_proof (hprior : Prior) (n : ℕ) : Formalization7KrapivinSat26Cnf.Encodes (Formalization7KrapivinSat26Cnf.AMO n) (Formalization7KrapivinSat26Cnf.Program.ME n).cnf := by
  exact Formalization7KrapivinSat26Cnf.Analysis.MECorrect.me_encodes n

end

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `multipartite_correct_proof` from `MECorrect.me_encodes`; component
  encodings (PE, AMOInd, GPE2) proved by strong induction over every branch
-/
