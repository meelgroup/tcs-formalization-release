import Formalization31DuretlutzCav26Ltl.Model.ProblemSetting
import Formalization31DuretlutzCav26Ltl.Analysis.WeakProof

/-!
* `main` proves both conclusions for every `Policy`. `select_main` recovers
  the explicit completion for every input, including the empty alphabet of atoms.
* `policy_iff` proves necessity as well, relative to `Faithful`.
* `encode_policy` gives a construction from truth tables. `paint_main` and
  `transient_choice` exhibit different syntax and different transient labels.
* `sameValue_iff` and `Faithful.finite_leaves` explain the finite checks.
-/

set_option autoImplicit false

namespace Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies

open Program LanguageRun
universe u
variable {P : Type u} [Fintype P] [LinearOrder P]
variable {ι q r : Formula P} {choose : Formula P → Formula P}

open Stream'

/-- The executable version uses the same exhaustive comparison as the
reference search. -/
def returnsB {s : List (Coordinate P)} (k : Key s) : Bool :=
  let l := returnWord k
  !l.isEmpty && sameKey (l.foldl progress k) k

theorem returnsB_iff {s : List (Coordinate P)} (k : Key s) :
    returnsB k = true ↔ Returns k := by
  simp [returnsB, Returns, sameL]

omit [Fintype P] [LinearOrder P] in
theorem key_eq [DecidableEq P] (s : List (Coordinate P))
    (e : propValue q 0 = propValue r 0) : key s q = key s r := by
  unfold key
  rw [e]

omit [Fintype P] [LinearOrder P] in
theorem pathFrom (D : Automaton P) (q : Formula P) (l : List (Letter P)) :
    Relation.ReflTransGen D.edge q (D.asDFA.evalFrom q l) := by
  induction l generalizing q with
  | nil => exact .refl
  | cons v l ih => exact .head ⟨v, rfl⟩ (ih (D.asDFA.step q v))

omit [Fintype P] [LinearOrder P] in
theorem reached (D : Automaton P) (l : List (Letter P)) : D.asDFA.eval l ∈ D.Q :=
  pathFrom D D.start l

omit [Fintype P] in
theorem rawOrdered (q : Formula P) : (rawTr q).ordered (fun _ => True) := by
  induction q with
  | ff | tt | next => trivial
  | atom => exact ⟨trivial, trivial, trivial⟩
  | neg _ ih => exact weakMap _ ih
  | bin _ _ _ il ir => exact weakApply _ il ir
  | eventually _ ih | always _ ih =>
    rw [rawTr]
    exact weakApply _ ih trivial
  | «until» _ _ il ir | weakUntil _ _ il ir | strongRelease _ _ il ir | release _ _ il ir =>
    rw [rawTr]
    exact weakApply _ ir (weakApply _ il trivial)

omit [Fintype P] in
/-- A stored raw leaf can supply the chosen state at the end of a nonempty prefix. -/
theorem RawLeaf.prefix (hr : RawLeaf ι choose r) :
    ∃ l : List (Letter P), l ≠ [] ∧ (translateWith ι choose).asDFA.eval l = choose r := by
  obtain ⟨q, hq, hr⟩ := hr
  obtain ⟨l, hl⟩ := weakPath hq
  obtain ⟨v, hv, _⟩ := weakLeaf (rawOrdered q) hr (fun _ => false) (by simp)
  refine ⟨l ++ [v], by simp, ?_⟩
  rw [DFA.eval_append_singleton, show (translateWith ι choose).asDFA.eval l = q from hl]
  exact (evalMapL choose (rawTr q) v).trans (congrArg choose hv)

omit [Fintype P] in
/-- Substitution at one letter respects the full Boolean function, even
when the two formulas have different syntax and different sets of bases. -/
theorem raw_congr (v : Letter P) (h : propValue q 0 = propValue r 0) :
    propValue ((rawTr q).eval v) 0 = propValue ((rawTr r).eval v) 0 := by
  funext ρ
  rw [← substValueL, ← substValueL, h]

/-- The two runs agree on the entire residual after each prefix. At positive
lengths both endpoints come from their respective representative passes. -/
theorem Faithful.run (h : Faithful ι choose) (hi : IsO ι) (l : List (Letter P)) :
    let x := (translateWith ι choose).asDFA.eval l
    let y := (translation ι).asDFA.eval l
    propValue x 0 = propValue y 0 ∧
      (l ≠ [] → SelectedL ι y ∧ ∃ r, RawLeaf ι choose r ∧ x = choose r) := by
  dsimp only
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, fun hn => (hn rfl).elim⟩
  | append_singleton l v ih =>
    let x := (translateWith ι choose).asDFA.eval l
    let y := (translation ι).asDFA.eval l
    have hr : RawLeaf ι choose ((rawTr x).eval v) :=
      ⟨x, reached _ l, leafL _ v⟩
    have hx : (translateWith ι choose).asDFA.step x v = choose ((rawTr x).eval v) :=
      evalMapL _ _ _
    have hy := selectedStepL ⟨⟩ hi (reached (translation ι) l) v
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hx]
    refine ⟨?_, fun _ => ⟨hy, _, hr, rfl⟩⟩
    rw [h.preserves _ hr, raw_congr v ih.1]
    funext ρ
    rw [stepValueL ⟨⟩ hi (reached (translation ι) l), substValueL]

/-- After a nonempty prefix the reference state is the representative of
the full residual, even when the candidate reintroduces irrelevant symbols. -/
theorem Faithful.reference (h : Faithful ι choose) (hi : IsO ι)
    (hr : RawLeaf ι choose r) :
    SelectedL ι (select ι r) ∧ propValue (select ι r) 0 = propValue r 0 := by
  obtain ⟨l, hn, hl⟩ := hr.prefix
  obtain ⟨he, hs⟩ := h.run hi l
  have sel := (hs hn).1
  rw [hl, h.preserves _ hr] at he
  have eq : select ι r = (translation ι).asDFA.eval l :=
    (congrArg represent (key_eq (support ι) he)).trans sel.2.2
  rw [eq]
  exact ⟨sel, he.symm⟩

omit [Fintype P] in
theorem Faithful.unique (h : Faithful ι choose) (hr : RawLeaf ι choose r)
    (ht : RawLeaf ι choose q) (he : propValue (choose q) 0 = propValue (choose r) 0) :
    choose q = choose r := by
  rw [h.preserves _ ht, h.preserves _ hr] at he
  exact h.consistent r hr q ht he

/-- The finite key is injective on the chosen syntax. The start is kept
separate because it need not be the chosen representative of its key. -/
theorem Faithful.finite (h : Faithful ι choose) (hi : IsO ι) :
    (translateWith ι choose).Q.Finite := by
  classical
  let S := {x | ∃ r, RawLeaf ι choose r ∧ x = choose r}
  have inj : Set.InjOn (key (support ι)) S := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ he
    rw [key_eq _ (h.preserves _ ht), key_eq _ (h.preserves _ hr)] at he
    have eq : select ι t = select ι r := congrArg represent he
    apply h.consistent r hr t ht
    rw [← (h.reference hi ht).2, ← (h.reference hi hr).2, eq]
  have fin : S.Finite := Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) inj
    (Set.finite_univ (α := Key (support ι)))
  apply (fin.insert ι).subset
  intro x hx
  change Relation.ReflTransGen (translateWith ι choose).edge ι x at hx
  cases hx with
  | refl => exact Set.mem_insert _ _
  | @tail p _ hp e =>
    obtain ⟨v, hv⟩ := e
    exact Set.mem_insert_of_mem _ ⟨_, ⟨p, hp, leafL _ v⟩,
      hv.symm.trans (evalMapL choose (rawTr p) v)⟩

/-- Finiteness, ordered roots, closure even for stored terminals, and
deterministic transitions require no label test. -/
theorem Faithful.valid (h : Faithful ι choose) (hi : IsO ι)
    (ho : ∀ r, RawLeaf ι choose r → IsO (choose r)) :
    IsMTDBA (translateWith ι choose) := by
  let D := translateWith ι choose
  have fin : D.Q.Finite := h.finite hi
  have ordered (x : Formula P) : (D.root x).ordered (fun _ => True) :=
    weakMap choose (rawOrdered x)
  refine ⟨inferInstance, fin, Relation.ReflTransGen.refl, ?_, ?_, ?_⟩
  · have sub (t : MTBDD P (Formula P)) : t.subtrees.Finite := by
      induction t with
      | leaf => exact Set.finite_singleton _
      | test _ _ _ il ir => exact (il.union ir).insert _
    apply (fin.biUnion (t := fun q => (D.root q).subtrees) (fun _ _ => sub _)).subset
    rintro t ⟨q, hq, ht⟩
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, ht⟩⟩
  · rintro r ⟨q, hq, hr⟩
    obtain ⟨v, hv, _⟩ := weakLeaf (ordered q) hr (fun _ => false) (by simp)
    exact Relation.ReflTransGen.tail hq ⟨v, hv⟩
  · intro q hq
    refine ⟨?_, ordered q, fun v =>
      ⟨_, ⟨Relation.ReflTransGen.tail hq ⟨v, rfl⟩, rfl⟩, fun _ h => h.2.symm⟩⟩
    change Relation.ReflTransGen D.edge ι q at hq
    cases hq with
    | refl => exact hi
    | @tail p _ hp e =>
      obtain ⟨v, hv⟩ := e
      rw [← hv, show (D.root p).eval v = choose ((rawTr p).eval v) from evalMapL _ _ _]
      exact ho _ ⟨p, hp, leafL _ v⟩

/-- A positive return on the finite table is a loop at its reference
representative. -/
theorem reference_loop (hi : IsO ι) (hs : SelectedL ι q)
    (hr : Returns (key (support ι) q)) :
    (translation ι).asDFA.evalFrom q (returnWord (key (support ι) q)) = q := by
  obtain ⟨hs', he⟩ := progressL ⟨⟩ hi hs (returnWord (key (support ι) q))
  exact hs'.2.2.symm.trans ((congrArg represent (he.trans hr.2)).trans hs.2.2)

/-- Repetition makes the loop long enough to read all delays. This justifies
the use of the syntax-independent read-off in the policy. -/
theorem reference_label (hi : IsO ι) (hs : SelectedL ι q)
    (hr : Returns (key (support ι) q)) :
    finalLabel q = readOff (key (support ι) q) := by
  let l := returnWord (key (support ι) q)
  let z := cycle l hr.1
  obtain ⟨n, hn, he, _⟩ := repeatL l hr.1 (reference_loop hi hs hr) z
    (cycle_eq l hr.1) (nextCount ι + 1)
  exact cyclicLabelL ⟨⟩ hi hs (z.take n) (by rw [length_take]; omega) he

/-- The reference completion satisfies the full local specification. -/
theorem select_policy (hi : IsO ι) : Policy ι (select ι) := by
  have spec := representativesProof ⟨⟩ P ι hi
  have h : Faithful ι (select ι) :=
    ⟨fun r hr => (spec r hr).2.2.1, fun r hr => (spec r hr).2.2.2⟩
  refine ⟨h, fun r hr => (spec r hr).2.1, ?_⟩
  intro r hr ret
  obtain ⟨hs, he⟩ := h.reference hi hr
  rw [← key_eq (support ι) he] at ret ⊢
  exact reference_label hi hs ret

/-- A finite set of keys suffices to discard all transient observations.
Even the empty-prefix label needs no comparison. -/
theorem Policy.settles (h : Policy ι choose) (hi : IsO ι) (w : Word P) :
    let D := translateWith ι choose
    ∃ K : ℕ, ∀ n ≥ K, D.acc (D.asDFA.eval (w.take n)) = true ↔ Sat ι w 0 := by
  let C := translation ι
  let y := fun n => C.asDFA.eval (w.take n)
  let k := fun n => key (support ι) (y n)
  obtain ⟨a, ha⟩ := settlesL ⟨⟩ hi w
  obtain ⟨b, hb⟩ := lateL k
  refine ⟨max a b + 1, fun n hn => ?_⟩
  have pos : w.take n ≠ [] := List.ne_nil_of_length_pos (by rw [length_take]; omega)
  obtain ⟨he, hs⟩ := h.run hi (w.take n)
  obtain ⟨sy, r, hr, hx⟩ := hs pos
  obtain ⟨m, hm, hk⟩ := hb n (by omega) (n+1)
  let l := (w.drop n).take (m-n)
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by unfold l; rw [length_take]; omega)
  have path : C.asDFA.evalFrom (y n) l = y m := by
    unfold y l DFA.eval
    rw [← DFA.evalFrom_of_append, ← take_add, show n + (m-n) = m by omega]
  have prog : key (support ι) (C.asDFA.evalFrom (y n) l) = l.foldl progress (k n) :=
    (progressL ⟨⟩ hi sy l).2
  rw [path] at prog
  have ret : Returns (k n) := returnL _ ⟨l, hl, prog.symm.trans hk⟩
  rw [hx, h.preserves _ hr] at he
  have kr : key (support ι) r = k n := key_eq _ he
  have lab := h.labels r hr (kr.symm ▸ ret)
  rw [kr] at lab
  change finalLabel _ = true ↔ Sat ι w 0
  rw [hx, lab, ← show finalLabel (y n) = readOff (k n) from reference_label hi sy ret]
  exact ha n (by omega)

/-- Generalized translation theorem (main.tex 658–661). The policy is
tested only on the candidate's own reachable raw leaves. -/
theorem main (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hi : IsO ι)
    (choose : Formula P → Formula P) (h : Policy ι choose) :
    let D := translateWith ι choose
    IsMTDWA D ∧ formulaLang ι = autLang D := by
  let D := translateWith ι choose
  refine ⟨⟨h.valid hi h.obligation, ?_⟩, ?_⟩
  · intro q hq r _ scc
    by_cases eq : q = r
    · rw [eq]
    obtain ⟨w, hw⟩ := weakRecur hq scc eq
    obtain ⟨k, hk⟩ := h.settles hi w
    obtain ⟨n, hn, m, hm, eq, er⟩ := hw k
    rw [← eq, ← er]
    exact Bool.eq_iff_iff.mpr ((hk n hn).trans (hk m hm).symm)
  · ext w
    obtain ⟨k, hk⟩ := h.settles hi w
    change Sat ι w 0 ↔ ∀ N : ℕ, ∃ n ≥ N, D.acc (D.asDFA.eval (w.take n)) = true
    constructor
    · exact fun sat N => ⟨max N k, le_max_left _ _, (hk _ (le_max_right _ _)).mpr sat⟩
    · intro acc
      obtain ⟨n, hn, ht⟩ := acc k
      exact (hk n hn).mp ht

/-- Recover the explicit deterministic completion as an instance. The
empty prior record has been discharged throughout. -/
theorem select_main (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hi : IsO ι) :
    let D := translation ι
    IsMTDWA D ∧ formulaLang ι = autLang D :=
  main P ι hi (select ι) (select_policy hi)

/-! ## Sharpness of the condition

For a faithful selector, the two conclusions together force the label test.
A positive table return gives a periodic continuation. Consistency makes
the candidate revisit the very same syntax on that continuation.
-/

omit [Fintype P] [LinearOrder P] in
theorem between (D : Automaton P) (w : Word P) {n m : ℕ} (hm : n ≤ m) :
    Relation.ReflTransGen D.edge (D.asDFA.eval (w.take n)) (D.asDFA.eval (w.take m)) := by
  have h := pathFrom D (D.asDFA.eval (w.take n)) ((w.drop n).take (m-n))
  unfold DFA.eval at *
  rwa [← DFA.evalFrom_of_append, ← take_add, show n+(m-n) = m by omega] at h

omit [Fintype P] in
/-- One recurrent state's label determines acceptance on a weak run. -/
theorem recurrent_label {D : Automaton P} (weak : IsMTDWA D) (w : Word P)
    (visit : ∀ N : ℕ, ∃ n ≥ N, D.asDFA.eval (w.take n) = q) :
    D.acc q = true ↔ w ∈ autLang D := by
  constructor
  · intro h N
    obtain ⟨n, hn, he⟩ := visit N
    exact ⟨n, hn, by rw [he, h]⟩
  · intro acc
    obtain ⟨i, _, hi⟩ := visit 0
    obtain ⟨j, hj, ha⟩ := acc i
    obtain ⟨k, hk, he⟩ := visit j
    have back := between D w hk
    rw [he, ← hi] at back
    rw [← hi, weak.2 _ (reached D (w.take i)) _ (reached D (w.take j))
      ⟨between D w hj, back⟩]
    exact ha

/-- The same infinite word witnesses recurrence in both translations for
a returning leaf. The word starts with a prefix realizing that exact leaf. -/
theorem Faithful.recurrence (h : Faithful ι choose) (hi : IsO ι)
    (hr : RawLeaf ι choose r) (ret : Returns (key (support ι) r)) :
    ∃ w : Word P, ∀ N : ℕ, ∃ n ≥ N,
      (translateWith ι choose).asDFA.eval (w.take n) = choose r ∧
      (translation ι).asDFA.eval (w.take n) = select ι r := by
  obtain ⟨u, hu, hx⟩ := hr.prefix
  obtain ⟨he, hs⟩ := h.run hi u
  have sy := (hs hu).1
  rw [hx, h.preserves _ hr] at he
  have hy : (translation ι).asDFA.eval u = select ι r :=
    sy.2.2.symm.trans (congrArg represent (key_eq _ he.symm))
  rw [hy] at sy he
  rw [key_eq _ he] at ret
  let l := returnWord (key (support ι) (select ι r))
  let z := cycle l ret.1
  refine ⟨u ++ₛ z, fun N => ?_⟩
  obtain ⟨m, hm, loop, _⟩ := repeatL l ret.1 (reference_loop hi sy ret)
    z (cycle_eq l ret.1) (N+1)
  refine ⟨u.length + m, by omega, ?_⟩
  rw [← append_take]
  have ref : (translation ι).asDFA.eval (u ++ z.take m) = select ι r := by
    unfold DFA.eval at hy ⊢
    rw [DFA.evalFrom_of_append, hy, loop]
  refine ⟨?_, ref⟩
  obtain ⟨hv, ht⟩ := h.run hi (u ++ z.take m)
  obtain ⟨_, t, raw, eq⟩ := ht (by simp [hu])
  rw [eq, ref] at hv
  rw [eq]
  apply h.unique hr raw
  rw [h.preserves _ hr, hv, he]

/-- Among consistent selectors preserving the full Boolean function, the
local grammar and label checks characterize the conjunction of the two
conclusions. The reverse implication uses both conclusions. -/
theorem policy_iff (hi : IsO ι) (h : Faithful ι choose) :
    Policy ι choose ↔
      IsMTDWA (translateWith ι choose) ∧ formulaLang ι = autLang (translateWith ι choose) := by
  refine ⟨main P ι hi choose, ?_⟩
  rintro ⟨weak, lang⟩
  refine ⟨h, ?_, ?_⟩
  · intro r hr
    obtain ⟨u, _, hu⟩ := hr.prefix
    rw [← hu]
    exact (weak.1.2.2.2.2.2 _ (reached _ u)).1
  · intro r hr ret
    obtain ⟨w, visit⟩ := h.recurrence hi hr ret
    have actual := recurrent_label (q := choose r) weak w (fun N => by
      obtain ⟨n, hn, hx, _⟩ := visit N
      exact ⟨n, hn, hx⟩)
    obtain ⟨base, spec⟩ := select_main P ι hi
    have reference := recurrent_label (q := select ι r) base w (fun N => by
      obtain ⟨n, hn, _, hy⟩ := visit N
      exact ⟨n, hn, hy⟩)
    rw [← lang] at actual
    rw [← spec] at reference
    exact (Bool.eq_iff_iff.mpr (actual.trans reference.symm)).trans
      (by
        obtain ⟨hs, he⟩ := h.reference hi hr
        rw [← key_eq _ he] at ret ⊢
        exact reference_label hi hs ret)

/-! ## Constructing other selectors

An encoder can work directly on the finite table. We verify its output on
all tables over the input support, without first enumerating its raw leaves.
-/

/-- Enough to realize each truth table on arbitrary valuations and assign
the prescribed bit only on tables that return. -/
theorem encode_policy (hi : IsO ι) (emit : Key (support ι) → Formula P)
    (grammar : ∀ k, IsO (emit k))
    (value : ∀ k ρ, propValue (emit k) 0 ρ = k (fun c => ρ c.val))
    (bit : ∀ k, Returns k → finalLabel (emit k) = readOff k) :
    Policy ι (fun r => emit (key (support ι) r)) := by
  let f := fun r => emit (key (support ι) r)
  have encode (r : Formula P) : propValue (f r) 0 = propValue (select ι r) 0 := by
    funext ρ
    exact (value _ ρ).trans (repValue _ ρ (fun c => (repDelayed_spec hi c).2 ρ)).symm
  refine ⟨⟨?_, fun r _ t _ e => congrArg emit (key_eq _ e)⟩,
    fun _ _ => grammar _, fun _ _ => bit _⟩
  -- Relate a raw leaf to a reference leaf before using its support.
  have matchState (x : Formula P) (hx : x ∈ (translateWith ι f).Q) :
      ∃ y ∈ (translation ι).Q, propValue x 0 = propValue y 0 := by
    change Relation.ReflTransGen (translateWith ι f).edge ι x at hx
    induction hx with
    | refl => exact ⟨ι, Relation.ReflTransGen.refl, rfl⟩
    | @tail x z _ edge ih =>
      obtain ⟨y, hy, e⟩ := ih
      obtain ⟨v, hv⟩ := edge
      refine ⟨_, Relation.ReflTransGen.tail hy ⟨v, rfl⟩, ?_⟩
      rw [← hv]
      change propValue ((mapLeaves f (rawTr x)).eval v) 0 =
        propValue ((mapLeaves (select ι) (rawTr y)).eval v) 0
      rw [evalMapL, evalMapL, encode]
      exact congrArg (fun k => propValue (represent k) 0) (key_eq _ (raw_congr v e))
  rintro r ⟨x, hx, hr⟩
  obtain ⟨y, hy, e⟩ := matchState x hx
  obtain ⟨v, hv, _⟩ := weakLeaf (rawOrdered x) hr (fun _ => false) (by simp)
  have er := raw_congr v e
  rw [hv] at er
  have eq : select ι r = select ι ((rawTr y).eval v) := congrArg represent (key_eq _ er)
  change propValue (f r) 0 = _
  rw [encode, eq, er]
  exact (select_policy hi).preserves _ ⟨y, hy, leafL _ v⟩

/-- A Boolean contradiction with label true. The wildcard in the left
conjunct is ignored. No constant folding is needed. -/
def mask (p : P) : Formula P :=
  .bin .conj (.bin .conj (.atom p) (.neg (.atom p))) (.always (.atom p))

/-- Add a redundant disjunct or conjunct to prescribe either Boolean label
without changing the full function. -/
def withBit (p : P) (b : Bool) (x : Formula P) : Formula P :=
  if b then .bin .disj x (mask p) else .bin .conj x (.neg (mask p))

omit [Fintype P] [LinearOrder P] in
theorem withBit_spec (p : P) (b : Bool) (hq : IsO q) :
    IsO (withBit p b q) ∧ propValue (withBit p b q) 0 = propValue q 0 ∧
    finalLabel (withBit p b q) = b ∧ withBit p b q ≠ q := by
  have atom : IsO (.atom p) := .guarantee (.bottom (.atom p))
  have hm : IsO (mask p) :=
    .bin _ (.bin _ atom (.neg atom)) (.safety (.always (.bottom (.atom p))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases b
    · exact .bin _ hq (.neg hm)
    · exact .bin _ hq hm
  · funext ρ
    cases b <;> cases h : ρ (.atom p, 0) <;> simp [withBit, mask, propValue, boolean, h]
  · cases b <;> rcases h : label q with _ | (_ | _) <;>
      simp [withBit, mask, finalLabel, label, combineStatus, boolean, h]
  · intro e
    have eq := congrArg sizeOf e
    cases b <;> simp [withBit] at eq <;> omega

/-- An executable family for any alphabet containing p. The caller may
choose *any* Boolean function of the table on transient residuals. -/
def paint (ι : Formula P) (p : P) (color : Key (support ι) → Bool)
    (k : Key (support ι)) : Formula P :=
  let b := if returnsB k then readOff k else color k
  withBit p b (represent k)

theorem paint_policy (hi : IsO ι) (p : P) (color : Key (support ι) → Bool) :
    Policy ι (fun r => paint ι p color (key (support ι) r)) := by
  have spec (k : Key (support ι)) (b : Bool) :=
    withBit_spec p b (repRepresent_ready hi k).1
  apply encode_policy hi (paint ι p color)
  · exact fun k => (spec k _).1
  · intro k ρ
    exact (congrFun (spec k _).2.1 ρ).trans
      (repValue k ρ fun c => (repDelayed_spec hi c).2 ρ)
  · intro k hk
    simp only [paint, (returnsB_iff k).mpr hk, ite_true]
    exact (spec k _).2.2.1

/-- These selectors change the syntax on every leaf, including recurrent
ones, and both conclusions still hold. -/
theorem paint_main (hi : IsO ι) (p : P) (color : Key (support ι) → Bool) :
    let choose := fun r => paint ι p color (key (support ι) r)
    let D := translateWith ι choose
    (∀ r, choose r ≠ select ι r) ∧ IsMTDWA D ∧ formulaLang ι = autLang D := by
  refine ⟨fun r => ?_, main P ι hi _ (paint_policy hi p color)⟩
  exact (withBit_spec p _ (repRepresent_ready hi (key (support ι) r)).1).2.2.2

/-- The projection onto the current bit becomes constant after one
letter, so it cannot return. -/
theorem atom_transient (p : P) :
    ¬ Returns (key (support (.next (.atom p))) (.atom p)) := by
  let s := support (.next (.atom p))
  let k := key s (.atom p)
  have mem : (Formula.atom p, 0) ∈ s :=
    repSupport_mem.mpr ⟨by simp [bases], Nat.zero_le _⟩
  have proj (ρ : {c // c ∈ s} → Bool) : k ρ = ρ ⟨(.atom p, 0), mem⟩ := by
    simp [k, key, propValue, extend, mem]
  have step (v : Letter P) : progress k v = fun _ => v p := by
    funext ρ
    unfold progress
    rw [proj]
    cases h : v p <;> simp [key, rawTr, MTBDD.eval, propValue, h]
  have fixed (b : Bool) (l : List (Letter P)) :
      l.foldl progress (fun _ => b : Key s) = (fun _ => b) := by
    induction l with
    | nil => rfl
    | cons v l ih => exact ih
  rintro ⟨hn, he⟩
  change (returnWord k).foldl progress k = k at he
  cases e : returnWord k with
  | nil => exact hn e
  | cons v l =>
    rw [e, List.foldl_cons, step, fixed] at he
    have bad := (congrFun he (fun _ => !(v p))).trans (proj _)
    exact (Bool.not_eq_self (v p)).mp bad.symm

/-- For X p, the very first transition can end in either an accepting or
a rejecting state, for the same input and letter. This witnesses freedom
beyond syntactic changes that preserve every label. -/
theorem transient_choice (p : P) (b : Bool) :
    let ι := Formula.next (.atom p)
    let choose := fun r => paint ι p (fun _ => b) (key (support ι) r)
    let D := translateWith ι choose
    RawLeaf ι choose (.atom p) ∧
      (∀ v, D.acc ((D.root ι).eval v) = b) ∧
      IsMTDWA D ∧ formulaLang ι = autLang D := by
  let a := Formula.atom p
  let ι := Formula.next a
  let k := key (support ι) a
  have hi : IsO ι := .next (.guarantee (.bottom (.atom p)))
  refine ⟨⟨ι, Relation.ReflTransGen.refl, Set.mem_singleton _⟩, fun v => ?_,
    (paint_main hi p (fun _ => b)).2⟩
  change finalLabel (paint ι p (fun _ => b) k) = b
  have fail : returnsB k ≠ true := fun h => atom_transient p ((returnsB_iff k).mp h)
  simp only [paint, ite_eq_right fail]
  exact (withBit_spec p b (repRepresent_ready hi k).1).2.2.1

/-! ## Finiteness of the local checks -/

/-- Compare over the union of the two syntactic supports. Using only the
input support here could miss new variables introduced by the selector. -/
def sameValue (x y : Formula P) : Bool :=
  let s := support x ++ support y
  sameKey (key s x) (key s y)

omit [Fintype P] in
theorem sameValue_iff :
    sameValue q r = true ↔ propValue q 0 = propValue r 0 := by
  let s := support q ++ support r
  change sameKey (key s q) (key s r) = true ↔ _
  rw [sameL]
  refine ⟨fun he => ?_, key_eq s⟩
  funext ρ
  have restrict (x : Formula P) (h : ∀ c ∈ support x, c ∈ s) :
      propValue x 0 ρ = key s x (fun c => ρ c.val) := by
    apply repBounded_eval
    intro y hy d hd
    have mem := h (y, d) (repSupport_mem.mpr ⟨hy, by simpa using hd⟩)
    rw [extend, dite_eq_left mem]
  rw [restrict q (fun _ hx => List.mem_append_left _ hx),
    restrict r (fun _ hx => List.mem_append_right _ hx), he]

/-- Only finitely many raw leaves have to be compared. This follows
already from preservation and consistency, before the label check. -/
theorem Faithful.finite_leaves (h : Faithful ι choose) (hi : IsO ι) :
    {r | RawLeaf ι choose r}.Finite := by
  classical
  apply ((h.finite hi).biUnion (t := fun x => Set.range (rawTr x).eval)
    (fun _ _ => Set.finite_range _)).subset
  rintro r ⟨x, hx, hr⟩
  obtain ⟨v, hv, _⟩ := weakLeaf (rawOrdered x) hr (fun _ => false) (by simp)
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, v, hv⟩⟩

/-- The unselected leaves themselves remain in the obligation grammar. -/
theorem Policy.raw_obligation (h : Policy ι choose) (hi : IsO ι)
    (hr : RawLeaf ι choose r) : IsO r := by
  obtain ⟨x, hx, ht⟩ := hr
  have ho := ((h.valid hi h.obligation).2.2.2.2.2 x hx).1
  have ready : repReady (support x) x :=
    repRaw ho (Nat.le_refl _) fun _ hy _ hd => repSupport_mem.mpr ⟨hy, hd⟩
  exact (ready.2 r ht).1

#print axioms main
#print axioms policy_iff
#print axioms select_main
#print axioms paint_main
#print axioms transient_choice
#print axioms returnsB_iff
#print axioms select_policy
#print axioms encode_policy
#print axioms sameValue_iff
#print axioms Faithful.finite_leaves
#print axioms Policy.raw_obligation

end Formalization31DuretlutzCav26Ltl.Analysis.RepresentativePolicies
