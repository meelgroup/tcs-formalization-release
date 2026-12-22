import Formalization31DuretlutzCav26Ltl.Model.Prior
import Formalization31DuretlutzCav26Ltl.Model.Program
import Formalization31DuretlutzCav26Ltl.Meta.ModelClosure

/-- INTERNAL: A fixed table of propositionally equivalent representatives can give
opposite labels in one SCC and accept a word that violates the input formula.
TEXLINE: main.tex:609-623,646-665
Proof-side owner for `Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_unrestricted_counterexample`; its statement is fixed by the proof charter. -/
theorem Formalization31DuretlutzCav26Ltl.Analysis.unrestrictedCounterexampleProof (hprior : Prior) :
    let H : Formula Bool := .eventually (.bin .conj (.atom false) (.next (.atom true)))
    let C : Formula Bool := .bin .imp (.bin .imp (.atom true) H) H
    let ι := Formula.next C
    let table := [C, H, Formula.tt, Formula.ff]
    let choose := Program.prefer ι table
    let D := Program.translateWith ι choose
    let leaf := fun r => ∃ q ∈ D.Q, MTBDD.leaf r ∈ (Program.rawTr q).subtrees
    let w : Word Bool := fun _ p => !p
    IsO ι ∧ IsMTDBA D ∧
    (∀ r, leaf r → choose r ∈ table ∧ Program.propValue (choose r) 0 = Program.propValue r 0 ∧
      ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r) ∧
    C ∈ D.Q ∧ H ∈ D.Q ∧ SameSCC D C H ∧ D.acc C ≠ D.acc H ∧
    w ∈ autLang D ∧ w ∉ formulaLang ι ∧
    ¬ IsMTDWA D ∧ formulaLang ι ≠ autLang D := by
  intro H C ι table choose D leaf w
  have accC : D.acc C = true := rfl
  have accH : D.acc H = false := rfl
  let R := Formula.bin .disj (.atom true) H
  let taut := fun y : Formula Bool => Formula.bin .imp y y
  have rawH : Program.rawTr H = .test false (.leaf H) (.leaf R) := rfl
  have rawC : Program.rawTr C = .test false
      (.test true (.leaf H) (.leaf (taut H)))
      (.test true (.leaf R) (.leaf (taut R))) := rfl
  have valR : Program.propValue R 0 = Program.propValue C 0 := by
    funext ρ
    change (ρ (.atom true, 0) || ρ (H, 0)) = (!(!ρ (.atom true, 0) || ρ (H, 0)) || ρ (H, 0))
    cases ρ (.atom true, 0) <;> cases ρ (H, 0) <;> rfl
  let s := Program.support ι
  let k := Program.key s
  let lookup := fun q => table.find? fun r => Program.sameKey (k r) (k q)
  have lookup_congr {q r : Formula Bool}
      (h : Program.propValue q 0 = Program.propValue r 0) : lookup q = lookup r := by
    have e : k q = k r := funext fun ρ => congrFun h (Program.extend ρ)
    unfold lookup
    rw [e]
  have first (q : Formula Bool) : Program.sameKey (k q) (k q) = true :=
    List.all_eq_true.mpr fun _ _ => beq_iff_eq.mpr rfl
  have findC : lookup C = some C := by
    unfold lookup table
    rw [List.find?_cons, first]
  have pickR : choose R = C := by
    change (lookup R).getD R = C
    rw [lookup_congr valR, findC]
    rfl
  -- Every assignment occurs, since the row at the head overrides only that coordinate.
  have cover (ρ : {c // c ∈ s} → Bool) (xs : List {c // c ∈ s}) :
      ∃ σ ∈ Program.rows xs, ∀ x ∈ xs, σ x = ρ x := by
    induction xs with
    | nil => exact ⟨fun _ => false, by simp [Program.rows], by simp⟩
    | cons a xs ih =>
      obtain ⟨σ, hs, ha⟩ := ih
      refine ⟨Function.update σ a (ρ a), ?_, ?_⟩
      · rw [Program.rows]
        exact List.mem_flatMap.mpr ⟨ρ a, by cases ρ a <;> simp,
          List.mem_map.mpr ⟨σ, hs, rfl⟩⟩
      · intro x hx
        by_cases e : x = a
        · subst x
          exact Function.update_self _ _ _
        rw [Function.update_of_ne e]
        exact ha x ((List.mem_cons.mp hx).resolve_left e)
  have agree {x y : Key s} (he : Program.sameKey x y = true) (ρ : {c // c ∈ s} → Bool) :
      x ρ = y ρ := by
    obtain ⟨σ, hs, ha⟩ := cover ρ s.attach
    have eq : σ = ρ := funext fun c => ha c (List.mem_attach s c)
    subst σ
    exact beq_iff_eq.mp (List.all_eq_true.mp he ρ hs)
  have hb : (Formula.atom true, 0) ∈ s := by decide
  have hH : (H, 0) ∈ s := by decide
  have sepCH : ¬ Program.sameKey (k C) (k H) = true := by
    intro he
    let ρ : {c // c ∈ s} → Bool := fun c => decide (c.val.1 = .atom true)
    have e := agree he ρ
    change (!(!(Program.extend ρ (.atom true, 0)) || Program.extend ρ (H, 0)) ||
      Program.extend ρ (H, 0)) = Program.extend ρ (H, 0) at e
    simp only [Program.extend, dif_pos hb, dif_pos hH] at e
    exact Bool.noConfusion e
  have findH : lookup H = some H := by
    unfold lookup table
    rw [List.find?_cons_of_neg (p := fun r => Program.sameKey (k r) (k H)) sepCH]
    exact List.find?_cons_of_pos (p := fun r => Program.sameKey (k r) (k H)) (first H)
  have findT : lookup .tt = some .tt := by
    have sepCT : ¬ Program.sameKey (k C) (k .tt) = true :=
      fun he => Bool.noConfusion (agree he (fun _ => false))
    have sepHT : ¬ Program.sameKey (k H) (k .tt) = true :=
      fun he => Bool.noConfusion (agree he (fun _ => false))
    unfold lookup table
    rw [List.find?_cons_of_neg (p := fun r => Program.sameKey (k r) (k .tt)) sepCT,
      List.find?_cons_of_neg (p := fun r => Program.sameKey (k r) (k .tt)) sepHT]
    exact List.find?_cons_of_pos (p := fun r => Program.sameKey (k r) (k .tt)) (first .tt)
  have valT (y : Formula Bool) : Program.propValue (taut y) 0 =
      Program.propValue (Formula.tt : Formula Bool) 0 := by
    funext ρ
    change (!Program.propValue y 0 ρ || Program.propValue y 0 ρ) = true
    cases Program.propValue y 0 ρ <;> rfl
  have chosen {x y : Formula Bool} (h : lookup x = some y) : choose x = y := by
    change (lookup x).getD x = y
    rw [h]
    rfl
  have pickT (y : Formula Bool) : choose (taut y) = .tt :=
    chosen ((lookup_congr (valT y)).trans findT)
  -- Apply the certified replacements only after constructing each entire diagram.
  have rootI : D.root ι = .leaf C :=
    congrArg MTBDD.leaf (chosen findC)
  have rootT : D.root .tt = .leaf .tt :=
    congrArg MTBDD.leaf (chosen findT)
  have rootH : D.root H = .test false (.leaf H) (.leaf C) := by
    change Program.mapLeaves choose (Program.rawTr H) = _
    rw [rawH]
    simp only [Program.mapLeaves, chosen findH, pickR]
  have rootC : D.root C = .test false
      (.test true (.leaf H) (.leaf .tt))
      (.test true (.leaf C) (.leaf .tt)) := by
    change Program.mapLeaves choose (Program.rawTr C) = _
    rw [rawC]
    simp only [Program.mapLeaves, chosen findH, pickR, pickT]
  have fromI (v : Letter Bool) : (D.root ι).eval v = C := by rw [rootI]; rfl
  have toH : D.edge C H := ⟨fun _ => false, by rw [rootC]; rfl⟩
  have toC : D.edge H C := ⟨w.head, by rw [rootH]; rfl⟩
  have scc : SameSCC D C H := ⟨.single toH, .single toC⟩
  have memI : ι ∈ D.Q := Relation.ReflTransGen.refl
  have step {x y : Formula Bool} (hx : x ∈ D.Q) (e : D.edge x y) : y ∈ D.Q :=
    Relation.ReflTransGen.tail hx e
  have memC := step memI (y := C) ⟨w.head, fromI _⟩
  have memH := step memC toH
  have memT := step memC (y := .tt) ⟨fun _ => true, by rw [rootC]; rfl⟩
  have states {q : Formula Bool} (hq : q ∈ D.Q) :
      q = ι ∨ q = C ∨ q = H ∨ q = .tt := by
    change Relation.ReflTransGen D.edge D.start q at hq
    induction hq with
    | refl => exact .inl rfl
    | tail _ e ih =>
      obtain ⟨v, rfl⟩ := e
      rcases ih with rfl | rfl | rfl | rfl
      · exact .inr (.inl (fromI v))
      · rw [rootC]
        cases hf : v false <;> cases ht : v true <;> simp [MTBDD.eval, hf, ht]
      · rw [rootH]
        cases hf : v false <;> simp [MTBDD.eval, hf]
      · rw [rootT]
        exact .inr (.inr (.inr rfl))
  have hQ : D.Q = {ι, C, H, Formula.tt} := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨states, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact memI
    · exact memC
    · exact memH
    · exact memT
  -- A successful search also rules out the identity fallback in prefer.
  have rows (r : Formula Bool) (hr : leaf r) :
      ∃ x, lookup r = some x ∧ Program.propValue x 0 = Program.propValue r 0 := by
    have rawI : Program.rawTr ι = .leaf C := rfl
    have rawT : Program.rawTr (Formula.tt : Formula Bool) = .leaf .tt := rfl
    have rowR : lookup R = some C := (lookup_congr valR).trans findC
    have rowT (y) : lookup (taut y) = some .tt := (lookup_congr (valT y)).trans findT
    obtain ⟨q, hq, hm⟩ := hr
    rcases states hq with rfl | rfl | rfl | rfl
    · simp [rawI, MTBDD.subtrees] at hm
      subst r
      exact ⟨C, findC, rfl⟩
    · simp only [rawC, MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union,
        Set.mem_singleton_iff, MTBDD.leaf.injEq, reduceCtorEq, false_or] at hm
      rcases hm with (rfl | rfl) | (rfl | rfl)
      · exact ⟨H, findH, rfl⟩
      · exact ⟨.tt, rowT H, (valT H).symm⟩
      · exact ⟨C, rowR, valR.symm⟩
      · exact ⟨.tt, rowT R, (valT R).symm⟩
    · simp only [rawH, MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union,
        Set.mem_singleton_iff, MTBDD.leaf.injEq, reduceCtorEq, false_or] at hm
      rcases hm with rfl | rfl
      · exact ⟨H, findH, rfl⟩
      · exact ⟨C, rowR, valR.symm⟩
    · simp [rawT, MTBDD.subtrees] at hm
      subst r
      exact ⟨.tt, findT, rfl⟩
  have valid (r : Formula Bool) (hr : leaf r) :
      choose r ∈ table ∧ Program.propValue (choose r) 0 = Program.propValue r 0 ∧
      ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r := by
    obtain ⟨x, hx, hv⟩ := rows r hr
    rw [chosen hx]
    refine ⟨?_, hv, fun t _ eq => chosen ((lookup_congr eq).trans hx)⟩
    unfold lookup at hx
    exact List.mem_of_find?_eq_some hx
  have treeFin (t : MTBDD Bool (Formula Bool)) : t.subtrees.Finite := by
    induction t with
    | leaf x => exact Set.finite_singleton _
    | test p l h il ih =>
      rw [MTBDD.subtrees]
      exact (il.union ih).insert _
  have nodesFin : D.nodes.Finite := by
    refine ((treeFin (D.root ι)).union ((treeFin (D.root C)).union
      ((treeFin (D.root H)).union (treeFin (D.root .tt))))).subset ?_
    rintro t ⟨q, hq, ht⟩
    rcases states hq with rfl | rfl | rfl | rfl
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr ht))
  have terminals : ∀ r, MTBDD.leaf r ∈ D.nodes → r ∈ D.Q := by
    rintro r ⟨q, hq, hr⟩
    rcases states hq with rfl | rfl | rfl | rfl
    · simp [rootI, MTBDD.subtrees] at hr
      exact hr.symm ▸ memC
    · simp only [rootC, MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union,
        Set.mem_singleton_iff, MTBDD.leaf.injEq, reduceCtorEq, false_or] at hr
      rcases hr with (rfl | rfl) | (rfl | rfl)
      · exact memH
      · exact memT
      · exact memC
      · exact memT
    · simp only [rootH, MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union,
        Set.mem_singleton_iff, MTBDD.leaf.injEq, reduceCtorEq, false_or] at hr
      rcases hr with rfl | rfl
      · exact memH
      · exact memC
    · simp [rootT, MTBDD.subtrees] at hr
      exact hr.symm ▸ memT
  have obH : IsO H :=
    .guarantee (.eventually (.bottom (.bin .conj (.atom false) (.next (.atom true)))))
  have obC : IsO C :=
    .bin .imp (.bin .imp (.guarantee (.bottom (.atom true))) obH) obH
  have obI : IsO ι := .next obC
  have dba : IsMTDBA D := by
    have finiteQ : D.Q.Finite := by
      rw [hQ]
      exact (((Set.finite_singleton Formula.tt).insert H).insert C).insert ι
    refine ⟨inferInstance, finiteQ, memI, nodesFin, terminals, ?_⟩
    intro q hq
    have spec : IsO q ∧ (D.root q).ordered (fun _ => True) := by
      rcases states hq with rfl | rfl | rfl | rfl
      · rw [rootI]
        exact ⟨obI, trivial⟩
      · rw [rootC]
        exact ⟨obC, trivial, ⟨Bool.false_lt_true, trivial, trivial⟩,
          ⟨Bool.false_lt_true, trivial, trivial⟩⟩
      · rw [rootH]
        exact ⟨obH, trivial, trivial, trivial⟩
      · rw [rootT]
        exact ⟨.guarantee (.bottom .tt), trivial⟩
    refine ⟨spec.1, spec.2, fun v => ?_⟩
    exact ⟨(D.root q).eval v, ⟨step hq ⟨v, rfl⟩, rfl⟩, fun _ h => h.2.symm⟩
  -- The first letter reaches C. Every later letter takes its high-low branch.
  have evalStep (q : Formula Bool) (v : Letter Bool) :
      D.asDFA.step q v = (D.root q).eval v := rfl
  have run (n : ℕ) : D.asDFA.eval (w.take (n + 1)) = C := by
    induction n with
    | zero =>
      rw [Stream'.take_succ', Stream'.take_zero, DFA.eval_append_singleton, DFA.eval_nil,
        show D.asDFA.start = ι from rfl, evalStep, fromI]
    | succ n ih =>
      rw [Stream'.take_succ', DFA.eval_append_singleton, ih, evalStep, rootC]
      rfl
  have accepted : w ∈ autLang D := by
    intro N
    refine ⟨N + 1, Nat.le_succ N, ?_⟩
    rw [run N]
    exact accC
  -- The atom indexed by true never holds, including at any proposed next position.
  have noH (i : ℕ) : ¬ Sat H w i := by
    change ¬ ∃ j ≥ i, w.get j false = true ∧ w.get (j + 1) true = true
    rintro ⟨j, _, _, hj⟩
    exact Bool.noConfusion hj
  have rejected : w ∉ formulaLang ι := by
    intro h
    change ((false = true → Sat H w 1) → Sat H w 1) at h
    exact noH 1 (h (fun e => by cases e))
  have diff : D.acc C ≠ D.acc H := by
    rw [accC, accH]
    decide
  refine ⟨obI, dba, valid, memC, memH, scc, diff, accepted, rejected, ?_, ?_⟩
  · exact fun weak => diff (weak.2 C memC H memH scc)
  · intro eq
    rw [eq] at rejected
    exact rejected accepted

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* Completed the four-state MTDBA certificate and separated the languages by the constant word.
* The direct base case `exact fromI w.head` timed out during reduction of DFA evaluation.
-/
