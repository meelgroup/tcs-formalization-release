import Formalization31DuretlutzCav26Ltl.Model.Run
import Formalization31DuretlutzCav26Ltl.Analysis.WeakProof

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl

universe u v
variable {P : Type u} {T : Type v}

namespace MTBDD

attribute [local instance] diagramDecEq

section Reduction

variable [DecidableEq P] [DecidableEq T]

-- Suppressing the inner test exposes a second redundant test at the root.
omit [DecidableEq P] [DecidableEq T] in
example : (test false (test true (leaf 0) (leaf 0)) (leaf 0)).reduce = leaf (0 : ℕ) := rfl

theorem eval_reduce (t : MTBDD P T) (v : Letter P) :
    t.reduce.eval v = t.eval v := by
  induction t with
  | leaf => rfl
  | test p l h il ih =>
    simp only [reduce, eval, ← il, ← ih]
    split
    · next e => simp [e]
    · rfl

theorem reduced_reduce (t : MTBDD P T) : t.reduce.Reduced := by
  induction t with
  | leaf => trivial
  | test p l h il ih =>
    rw [reduce]
    split
    · exact il
    · next e => exact ⟨e, il, ih⟩

theorem Reduced.reduce_eq {t : MTBDD P T} (ht : t.Reduced) : t.reduce = t := by
  induction t with
  | leaf => rfl
  | test p l h il ih =>
    simp only [reduce, il ht.2.1, ih ht.2.2, ite_eq_right ht.1]

theorem reduce_idem (t : MTBDD P T) : t.reduce.reduce = t.reduce :=
  (reduced_reduce t).reduce_eq

/-- No terminal value is lost or introduced, even for unordered inputs. -/
theorem leaf_mem_reduce (t : MTBDD P T) (x : T) :
    leaf x ∈ t.reduce.subtrees ↔ leaf x ∈ t.subtrees := by
  induction t with
  | leaf => rfl
  | test p l h il ih =>
    simp only [reduce, subtrees, Set.mem_insert_iff, Set.mem_union, reduceCtorEq,
      false_or, ← il, ← ih]
    split
    · next e => simp [e]
    · simp [subtrees]

omit [DecidableEq P] [DecidableEq T] in
theorem mem_subtrees_self (t : MTBDD P T) : t ∈ t.subtrees := by
  cases t <;> simp [subtrees]

/-- Every old node has a reduced image. When a test disappears, its image
is already a node of the common child. -/
theorem subtrees_reduce (t : MTBDD P T) :
    t.reduce.subtrees = reduce '' t.subtrees := by
  induction t with
  | leaf => simp [reduce, subtrees]
  | test p l h il ih =>
    rw [subtrees, Set.image_insert_eq, Set.image_union, ← il, ← ih, reduce]
    split
    · next e => rw [e, Set.union_self, Set.insert_eq_of_mem (mem_subtrees_self _)]
    · rfl

end Reduction

variable [LinearOrder P]

/-- Forget the lower bound at the root, keeping the strict order below it. -/
theorem ordered_top {a : P → Prop} {t : MTBDD P T} (ht : t.ordered a) :
    t.ordered (fun _ => True) := by
  cases t with
  | leaf => trivial
  | test => exact ⟨trivial, ht.2⟩

/-- A promoted child still satisfies any upward-closed bound on the root. -/
theorem ordered_reduce_of [DecidableEq T] {a : P → Prop} {t : MTBDD P T}
    (ht : t.ordered a) (ha : ∀ p q, a p → p < q → a q) : t.reduce.ordered a := by
  induction t generalizing a with
  | leaf => trivial
  | test p l h il ih =>
    have hl := il ht.2.1 (fun _ _ => lt_trans)
    have hh := ih ht.2.2 (fun _ _ => lt_trans)
    rw [reduce]
    split
    · cases e : l.reduce with
      | leaf => trivial
      | test q x y =>
        rw [e] at hl
        exact ⟨ha p q ht.1 hl.1, hl.2⟩
    · exact ⟨ht.1, hl, hh⟩

theorem ordered_reduce [DecidableEq T] {t : MTBDD P T}
    (ht : t.ordered (fun _ => True)) : t.reduce.ordered (fun _ => True) :=
  ordered_reduce_of ht (by simp)

/-- Once all tests are above `p`, changing its bit is immaterial. -/
theorem eval_update_below {t : MTBDD P T} {p : P} (ht : t.ordered (p < ·))
    (v : Letter P) (b : Bool) : t.eval (Function.update v p b) = t.eval v := by
  induction t generalizing p with
  | leaf => rfl
  | test q l h il ih =>
    have lower {s : MTBDD P T} (hs : s.ordered (q < ·)) : s.ordered (p < ·) := by
      cases s with
      | leaf => trivial
      | test => exact ⟨lt_trans ht.1 hs.1, hs.2⟩
    rw [eval, eval, Function.update_of_ne (ne_of_gt ht.1), il (lower ht.2.1),
      ih (lower ht.2.2)]

private theorem eval_low {p : P} {l h : MTBDD P T}
    (ht : (test p l h).ordered (fun _ => True)) (v : Letter P) :
    (test p l h).eval (Function.update v p false) = l.eval v := by
  simp [eval, eval_update_below ht.2.1]

private theorem eval_high {p : P} {l h : MTBDD P T}
    (ht : (test p l h).ordered (fun _ => True)) (v : Letter P) :
    (test p l h).eval (Function.update v p true) = h.eval v := by
  simp [eval, eval_update_below ht.2.2]

/-- If the second diagram skips the first test, the two branches of the
first diagram must themselves agree on every letter. -/
private theorem skipped_test {p : P} {l h s : MTBDD P T}
    (ht : (test p l h).ordered (fun _ => True)) (hs : s.ordered (p < ·))
    (e : ∀ v, (test p l h).eval v = s.eval v) (v : Letter P) :
    l.eval v = h.eval v := by
  rw [← eval_low ht v, ← eval_high ht v, e, e, eval_update_below hs,
    eval_update_below hs]

/-- Extensionality for arbitrary terminal types and any linearly ordered
variables. No finiteness, decidable terminal equality or realizability
hypothesis is needed. The measure decreases even when comparing siblings. -/
theorem reduced_ext {s t : MTBDD P T}
    (os : s.ordered (fun _ => True)) (ot : t.ordered (fun _ => True))
    (rs : s.Reduced) (rt : t.Reduced) (e : ∀ v, s.eval v = t.eval v) : s = t := by
  cases s with
  | leaf x =>
    cases t with
    | leaf y => exact congrArg leaf (show x = y from e (fun _ => false))
    | test q a b =>
      exact (rt.1 (reduced_ext (ordered_top ot.2.1) (ordered_top ot.2.2)
        rt.2.1 rt.2.2 (skipped_test ot (s := leaf x) trivial (fun v => (e v).symm)))).elim
  | test p l h =>
    cases t with
    | leaf y =>
      exact (rs.1 (reduced_ext (ordered_top os.2.1) (ordered_top os.2.2)
        rs.2.1 rs.2.2 (skipped_test os (s := leaf y) trivial e))).elim
    | test q a b =>
      rcases lt_trichotomy p q with hp | rfl | hq
      · have later : (test q a b).ordered (p < ·) := ⟨hp, ot.2⟩
        exact (rs.1 (reduced_ext (ordered_top os.2.1) (ordered_top os.2.2)
          rs.2.1 rs.2.2 (skipped_test os later e))).elim
      · have lo := reduced_ext (ordered_top os.2.1) (ordered_top ot.2.1) rs.2.1 rt.2.1
          (fun v => by rw [← eval_low os v, ← eval_low ot v, e])
        have hi := reduced_ext (ordered_top os.2.2) (ordered_top ot.2.2) rs.2.2 rt.2.2
          (fun v => by rw [← eval_high os v, ← eval_high ot v, e])
        rw [lo, hi]
      · have later : (test p l h).ordered (q < ·) := ⟨hq, os.2⟩
        exact (rt.1 (reduced_ext (ordered_top ot.2.1) (ordered_top ot.2.2)
          rt.2.1 rt.2.2 (skipped_test ot later (fun v => (e v).symm)))).elim
termination_by max (sizeOf s) (sizeOf t)
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

/-- For ordered diagrams, reduction computes a complete invariant of evaluation. -/
theorem reduce_eq_iff [DecidableEq T] {s t : MTBDD P T}
    (os : s.ordered (fun _ => True)) (ot : t.ordered (fun _ => True)) :
    s.reduce = t.reduce ↔ ∀ v, s.eval v = t.eval v := by
  constructor
  · intro h v
    rw [← eval_reduce s v, ← eval_reduce t v, h]
  · intro e
    apply reduced_ext (ordered_reduce os) (ordered_reduce ot) (reduced_reduce s)
      (reduced_reduce t)
    intro v
    rw [eval_reduce, eval_reduce, e]

theorem ordered_subtree {t s : MTBDD P T} {a : P → Prop} (ht : t.ordered a)
    (hs : s ∈ t.subtrees) : s.ordered (fun _ => True) := by
  induction t generalizing a with
  | leaf =>
    obtain rfl := Set.mem_singleton_iff.mp hs
    trivial
  | test p l h il ih =>
    rcases Set.mem_insert_iff.mp hs with rfl | hl | hh
    · exact ordered_top ht
    · exact il ht.2.1 hl
    · exact ih ht.2.2 hh

end MTBDD

namespace Automaton

section Reduction

variable [DecidableEq P] (D : Automaton P)

theorem eval_reduce (q : Formula P) (v : Letter P) :
    (D.reduce.root q).eval v = (D.root q).eval v :=
  MTBDD.eval_reduce _ _

theorem edge_reduce : D.reduce.edge = D.edge := by
  funext q r
  simp only [edge, eval_reduce]

theorem Q_reduce : D.reduce.Q = D.Q := by
  unfold Q
  rw [edge_reduce]
  rfl

theorem sameSCC_reduce (q r : Formula P) : SameSCC D.reduce q r ↔ SameSCC D q r := by
  simp only [SameSCC, edge_reduce]

/-- All finite prefix runs agree, including the empty prefix. -/
theorem asDFA_reduce : D.reduce.asDFA = D.asDFA := by
  have step : (fun q => (D.reduce.root q).eval) = fun q => (D.root q).eval :=
    funext fun q => funext (eval_reduce D q)
  unfold asDFA
  rw [step]
  rfl

theorem autLang_reduce : autLang D.reduce = autLang D := by
  unfold autLang
  rw [asDFA_reduce]
  rfl

/-- The shared forest is the image of the old forest, including all internal nodes. -/
theorem nodes_reduce : D.reduce.nodes = MTBDD.reduce '' D.nodes := by
  ext t
  change (∃ q ∈ D.reduce.Q, t ∈ (D.root q).reduce.subtrees) ↔ _
  simp only [Q_reduce, MTBDD.subtrees_reduce, Set.mem_image]
  constructor
  · rintro ⟨q, hq, s, hs, rfl⟩
    exact ⟨s, ⟨q, hq, hs⟩, rfl⟩
  · rintro ⟨s, ⟨q, hq, hs⟩, rfl⟩
    exact ⟨q, hq, s, hs, rfl⟩

theorem leaf_mem_nodes_reduce (r : Formula P) :
    MTBDD.leaf r ∈ D.reduce.nodes ↔ MTBDD.leaf r ∈ D.nodes := by
  change (∃ q ∈ D.reduce.Q, MTBDD.leaf r ∈ (D.root q).reduce.subtrees) ↔ _
  simp only [Q_reduce, MTBDD.leaf_mem_reduce]
  rfl

end Reduction

variable [LinearOrder P] {D : Automaton P}

theorem terminal_reduce (hD : IsMTDBA D) (r : Formula P)
    (hr : MTBDD.leaf r ∈ D.reduce.nodes) : r ∈ D.reduce.Q := by
  rw [Q_reduce]
  exact hD.2.2.2.2.1 r ((leaf_mem_nodes_reduce D r).mp hr)

theorem isMTDBA_reduce (hD : IsMTDBA D) : IsMTDBA D.reduce := by
  have terminals := terminal_reduce hD
  obtain ⟨hp, hq, hi, hn, _, roots⟩ := hD
  refine ⟨hp, by rw [Q_reduce]; exact hq, ?_, ?_, terminals, ?_⟩
  · rw [Q_reduce]
    exact hi
  · rw [nodes_reduce]
    exact hn.image _
  · intro q h
    rw [Q_reduce] at h
    obtain ⟨ho, hord, hstep⟩ := roots q h
    refine ⟨ho, MTBDD.ordered_reduce hord, ?_⟩
    simp only [Q_reduce, eval_reduce]
    exact hstep

theorem isMTDWA_reduce (hD : IsMTDWA D) : IsMTDWA D.reduce := by
  refine ⟨isMTDBA_reduce hD.1, ?_⟩
  simp only [Q_reduce, sameSCC_reduce]
  exact hD.2

theorem canonical_node (hD : IsMTDBA D) {t : MTBDD P (Formula P)}
    (ht : t ∈ D.reduce.nodes) : t.ordered (fun _ => True) ∧ t.Reduced := by
  rw [nodes_reduce] at ht
  obtain ⟨s, ⟨q, hq, hs⟩, rfl⟩ := ht
  have ho := (hD.2.2.2.2.2 q hq).2.1
  exact ⟨MTBDD.ordered_reduce (MTBDD.ordered_subtree ho hs), MTBDD.reduced_reduce s⟩

/-- Sharing holds for all nodes of the reduced forest, across all states. -/
theorem node_ext (hD : IsMTDBA D) {s t : MTBDD P (Formula P)}
    (hs : s ∈ D.reduce.nodes) (ht : t ∈ D.reduce.nodes)
    (e : ∀ v, s.eval v = t.eval v) : s = t := by
  obtain ⟨os, rs⟩ := canonical_node hD hs
  obtain ⟨ot, rt⟩ := canonical_node hD ht
  exact MTBDD.reduced_ext os ot rs rt e

/-- Equal transitions suffice even when the states have different labels. -/
theorem root_ext (hD : IsMTDBA D) {q r : Formula P}
    (hq : q ∈ D.reduce.Q) (hr : r ∈ D.reduce.Q)
    (e : ∀ v, (D.reduce.root q).eval v = (D.reduce.root r).eval v) :
    D.reduce.root q = D.reduce.root r :=
  node_ext hD ⟨q, hq, MTBDD.mem_subtrees_self _⟩ ⟨r, hr, MTBDD.mem_subtrees_self _⟩ e

end Automaton

/-! ## Translation with canonical transition roots -/

private theorem leaf_map_iff (f : T → T) (t : MTBDD P T) (y : T) :
    MTBDD.leaf y ∈ (Program.mapLeaves f t).subtrees ↔
      ∃ x, MTBDD.leaf x ∈ t.subtrees ∧ f x = y := by
  induction t with
  | leaf x => simp [Program.mapLeaves, MTBDD.subtrees, eq_comm]
  | test p l h il ih =>
    simp only [Program.mapLeaves, MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union,
      reduceCtorEq, false_or, il, ih, or_and_right, exists_or]

section Translation

variable [Fintype P] [LinearOrder P]

theorem canonical_eval (ι q : Formula P) (v : Letter P) :
    ((canonicalTranslation ι).root q).eval v =
      Program.select ι ((Program.rawTr q).eval v) := by
  rw [canonicalTranslation, Automaton.eval_reduce]
  exact Analysis.LanguageRun.evalMapL (Program.select ι) (Program.rawTr q) v

/-- Exact terminal correspondence at each root, including when selection
identifies several different raw leaves. -/
theorem canonical_leaf_iff (ι q r : Formula P) :
    MTBDD.leaf r ∈ ((canonicalTranslation ι).root q).subtrees ↔
      ∃ x, MTBDD.leaf x ∈ (Program.rawTr q).subtrees ∧ Program.select ι x = r := by
  change MTBDD.leaf r ∈ (Program.mapLeaves (Program.select ι) (Program.rawTr q)).reduce.subtrees ↔ _
  rw [MTBDD.leaf_mem_reduce, leaf_map_iff]

/-- The selector preserves the full delayed propositional function and is
constant on each encountered class. Every selected value really is a state. -/
theorem canonical_representatives (ι : Formula P) (hι : IsO ι) :
    let D := canonicalTranslation ι
    let leaf := fun r => ∃ q ∈ D.Q, MTBDD.leaf r ∈ (Program.rawTr q).subtrees
    let choose := Program.select ι
    ∀ r, leaf r → IsO r ∧ IsO (choose r) ∧ choose r ∈ D.Q ∧
      Program.propValue (choose r) 0 = Program.propValue r 0 ∧
      ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r := by
  have reps := Analysis.representativesProof ⟨⟩ P ι hι
  have valid := (Analysis.weakProof ⟨⟩ P ι hι).1
  dsimp only
  rintro r ⟨q, hq, hr⟩
  have eqQ : (canonicalTranslation ι).Q = (Program.translation ι).Q :=
    Automaton.Q_reduce _
  obtain ⟨ho, hs, he, hc⟩ := reps r ⟨q, eqQ ▸ hq, hr⟩
  refine ⟨ho, hs, ?_, he, ?_⟩
  · apply Automaton.terminal_reduce valid
    exact ⟨q, hq, (canonical_leaf_iff ι q _).mpr ⟨r, hr, rfl⟩⟩
  · rw [eqQ]
    exact hc

end Translation

/-- Main result for main.tex 658–661, with the sharing property at 454–460.
The same reduced automaton satisfies both correctness conclusions. All its
nodes are reduced and ordered, and its transitions implement the disclosed
completion on raw leaves. See `canonical_representatives` for the selector's
full propositional guarantee. The imported empty `Prior` is discharged here. -/
theorem formalization31duretlutzcav26ltl_canonical_main
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    let D := canonicalTranslation ι
    IsMTDWA D ∧ formulaLang ι = autLang D ∧
    (∀ t ∈ D.nodes, t.ordered (fun _ => True) ∧ t.Reduced) ∧
    (∀ q ∈ D.Q, ∀ r ∈ D.Q,
      (∀ v, (D.root q).eval v = (D.root r).eval v) → D.root q = D.root r) ∧
    (∀ q v, (D.root q).eval v = Program.select ι ((Program.rawTr q).eval v)) ∧
    (let leaf := fun r => ∃ q ∈ D.Q, MTBDD.leaf r ∈ (Program.rawTr q).subtrees
     let choose := Program.select ι
     ∀ r, leaf r → IsO r ∧ IsO (choose r) ∧ choose r ∈ D.Q ∧
       Program.propValue (choose r) 0 = Program.propValue r 0 ∧
       ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r) := by
  obtain ⟨weak, lang⟩ := And.intro (Analysis.weakProof ⟨⟩ P ι hι) (Analysis.languageProof ⟨⟩ P ι hι)
  exact ⟨Automaton.isMTDWA_reduce weak, lang.trans (Automaton.autLang_reduce _).symm,
    fun _ ht => Automaton.canonical_node weak.1 ht,
    fun _ hq _ hr => Automaton.root_ext weak.1 hq hr, canonical_eval ι,
    canonical_representatives ι hι⟩

#print axioms MTBDD.reduce
#print axioms MTBDD.eval_reduce
#print axioms MTBDD.ordered_reduce
#print axioms MTBDD.reduced_ext
#print axioms MTBDD.reduce_eq_iff
#print axioms Automaton.terminal_reduce
#print axioms Automaton.node_ext
#print axioms canonical_leaf_iff
#print axioms canonical_representatives
#print axioms formalization31duretlutzcav26ltl_canonical_main

end Formalization31DuretlutzCav26Ltl
