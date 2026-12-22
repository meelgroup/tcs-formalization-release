import Formalization31DuretlutzCav26Ltl.Model.Prior
import Formalization31DuretlutzCav26Ltl.Model.Program
import Formalization31DuretlutzCav26Ltl.Meta.ModelClosure

/-!
# Propositional representatives of completed leaves

The comparison in main.tex:609-623 and 1128-1144 treats each non-X temporal
head as a single variable and distributes X through Boolean operators.
The model supplies a deterministic syntax choice beyond that description.
It tabulates bounded delays, filters out inessential variables, and uses
`readOff` to choose between matching rows in DNF and excluding rows in CNF.
Both choices realize the same key, including the separate constant case.

The input and every reconstructed state have covered raw leaves. Hence extending
a restricted valuation by false outside the support cannot change a leaf's value.
This proves correspondence for all syntactic terminals, independently of the
return search's ordering or the acceptance labels.
-/

namespace Formalization31DuretlutzCav26Ltl.Analysis

open Program
universe u
variable {P : Type u} {s : List (Coordinate P)}

/-- INTERNAL: Enumeration covers every requested pattern, even with repetitions. -/
theorem repRows_cover {A : Type u} [DecidableEq A] (xs : List A) (ρ : A → Bool) :
    ∃ σ ∈ rows xs, ∀ x ∈ xs, σ x = ρ x := by
  induction xs with
  | nil => exact ⟨fun _ => false, by simp [rows], by simp⟩
  | cons a xs ih =>
    obtain ⟨σ, hs, ha⟩ := ih
    refine ⟨Function.update σ a (ρ a), ?_, ?_⟩
    · rw [rows]
      exact List.mem_flatMap.mpr ⟨ρ a, by cases ρ a <;> simp,
        List.mem_map.mpr ⟨σ, hs, rfl⟩⟩
    · intro x hx
      by_cases e : x = a
      · subst x
        exact Function.update_self _ _ _
      rw [Function.update_of_ne e]
      exact ha x ((List.mem_cons.mp hx).resolve_left e)

/-- INTERNAL: Coordinates outside the filter can be changed one at a time. -/
theorem repEssential_eq [DecidableEq P] (k : Key s) (ρ σ : {c // c ∈ s} → Bool)
    (h : ∀ x ∈ s.attach.filter (essential k), ρ x = σ x) : k ρ = k σ := by
  suffices ∀ xs : List {c // c ∈ s}, ∀ τ : {c // c ∈ s} → Bool,
      (∀ x, τ x ≠ σ x → x ∈ xs ∧ essential k x ≠ true) → k τ = k σ by
    exact this s.attach ρ fun x hx => ⟨List.mem_attach _ _, fun he =>
      hx (h x (List.mem_filter.mpr ⟨List.mem_attach _ _, he⟩))⟩
  intro xs
  induction xs with
  | nil =>
    intro τ ht
    apply congrArg k
    exact funext fun x => by
      by_contra hn
      exact List.not_mem_nil (ht x hn).1
  | cons a xs ih =>
    intro τ ht
    have step : k τ = k (Function.update τ a (σ a)) := by
      by_cases e : τ a = σ a
      · rw [← e, Function.update_eq_self]
      have same : k (Function.update τ a false) = k (Function.update τ a true) := by
        by_contra hn
        apply (ht a e).2
        obtain ⟨υ, hu, hv⟩ := repRows_cover s.attach τ
        have eq : υ = τ := funext fun x => hv x (List.mem_attach _ _)
        subst υ
        exact List.any_eq_true.mpr ⟨τ, hu, bne_iff_ne.mpr hn⟩
      calc
        k τ = k (Function.update τ a (τ a)) := by rw [Function.update_eq_self]
        _ = _ := by cases τ a <;> cases σ a <;> first | rfl | exact same | exact same.symm
    refine step.trans (ih _ ?_)
    intro x hx
    by_cases e : x = a
    · subst x
      exact (hx (Function.update_self _ _ _)).elim
    rw [Function.update_of_ne e] at hx
    exact ⟨(List.mem_cons.mp (ht x hx).1).resolve_left e, (ht x hx).2⟩

/-- INTERNAL: Folding a negative literal preserves its truth table. -/
theorem repFoldNeg_value (a : Formula P) (d : ℕ) (ρ : Coordinate P → Bool) :
    propValue (foldNeg a) d ρ = !(propValue a d ρ) := by
  unfold foldNeg
  split <;> rfl

/-- INTERNAL: Boolean constant folding evaluates pointwise. -/
theorem repFoldBin_value (op : BoolOp) (a c : Formula P) (d : ℕ) (ρ : Coordinate P → Bool) :
    propValue (foldBin op a c) d ρ = boolean op (propValue a d ρ) (propValue c d ρ) := by
  unfold foldBin
  split <;> first | rfl | simp [propValue, boolean, repFoldNeg_value]

/-- INTERNAL: A DNF row matches, or a CNF row is falsified, exactly on its pattern.
TEXLINE: main.tex:1128-1135 -/
theorem repRow_eval (b : Bool) (xs : List {c // c ∈ s}) (σ : {c // c ∈ s} → Bool)
    (ρ : Coordinate P → Bool)
    (hv : ∀ c : {c // c ∈ s}, propValue (delayed c.val.1 c.val.2) 0 ρ = ρ c.val) :
    propValue (rowFormula b xs σ) 0 ρ = b ↔ ∀ x ∈ xs, σ x = ρ x.val := by
  induction xs with
  | nil => cases b <;> simp [rowFormula, propValue]
  | cons c xs ih =>
    unfold rowFormula at ih ⊢
    rw [List.foldr_cons, repFoldBin_value, List.forall_mem_cons]
    have lit : propValue (if σ c == b then delayed c.val.1 c.val.2
        else foldNeg (delayed c.val.1 c.val.2)) 0 ρ = b ↔ σ c = ρ c.val := by
      cases b <;> cases σ c <;> cases e : ρ c.val <;> simp [repFoldNeg_value, hv, e]
    cases b
    · exact Bool.or_eq_false_iff.trans (and_congr lit ih)
    · exact Bool.and_eq_true_iff.trans (and_congr lit ih)

/-- INTERNAL: The outer fold takes its selected polarity iff a selected row matches. -/
theorem repOuter_eval (b : Bool) (xs : List {c // c ∈ s})
    (rs : List ({c // c ∈ s} → Bool)) (ρ : Coordinate P → Bool)
    (hv : ∀ c : {c // c ∈ s}, propValue (delayed c.val.1 c.val.2) 0 ρ = ρ c.val) :
    propValue (rs.foldr (fun σ rest =>
      foldBin (if b then .disj else .conj) (rowFormula b xs σ) rest)
      (if b then .ff else .tt)) 0 ρ = b ↔ ∃ σ ∈ rs, ∀ x ∈ xs, σ x = ρ x.val := by
  induction rs with
  | nil => cases b <;> simp [propValue]
  | cons σ rs ih =>
    rw [List.foldr_cons, repFoldBin_value, List.exists_mem_cons_iff]
    have hr := repRow_eval b xs σ ρ hv
    cases b
    · exact Bool.and_eq_false_iff.trans (or_congr hr ih)
    · exact (iff_of_eq (Bool.or_eq_true _ _)).trans (or_congr hr ih)

/-- INTERNAL: Reifying a finite key computes its value on the restricted valuation.
Both choices of polarity work, independently of how the return word is found.
TEXLINE: main.tex:609-623 -/
theorem repValue [Fintype P] [LinearOrder P] (k : Key s) (ρ : Coordinate P → Bool)
    (hv : ∀ c : {c // c ∈ s}, propValue (delayed c.val.1 c.val.2) 0 ρ = ρ c.val) :
    propValue (represent k) 0 ρ = k (fun c => ρ c.val) := by
  let xs := s.attach.filter (essential k)
  unfold represent
  dsimp only
  split
  · next h =>
      have e : xs = [] := List.isEmpty_iff.mp h
      have hc := repEssential_eq k (fun _ => false) (fun c => ρ c.val)
        (by change ∀ x ∈ xs, _; rw [e]; simp)
      rw [← hc]
      cases k (fun _ => false) <;> rfl
  · have extBool : ∀ x y b : Bool, (x = b ↔ y = b) → x = y := by decide
    apply extBool _ _ (readOff k)
    rw [repOuter_eval _ _ _ _ hv]
    constructor
    · rintro ⟨σ, hs, ha⟩
      rw [← repEssential_eq k σ (fun c => ρ c.val) ha]
      exact beq_iff_eq.mp (List.mem_filter.mp hs).2
    · intro hk
      obtain ⟨σ, hs, ha⟩ := repRows_cover xs (fun c => ρ c.val)
      exact ⟨σ, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr
        ((repEssential_eq k σ (fun c => ρ c.val) ha).trans hk)⟩, ha⟩

/-- INTERNAL: Leaf invariants concern every syntactic terminal of a diagram. -/
def repAll (p : Formula P → Prop) (t : MTBDD P (Formula P)) : Prop :=
  ∀ r, MTBDD.leaf r ∈ t.subtrees → p r

variable {p : Formula P → Prop} {a b : Formula P}
  {l h : MTBDD P (Formula P)}

/-- INTERNAL: A terminal has just its own label. -/
theorem repAll_leaf : repAll p (.leaf a) ↔ p a := by
  simp [repAll, MTBDD.subtrees]

/-- INTERNAL: A decision node contributes the leaves of its two children. -/
theorem repAll_test {x : P} : repAll p (.test x l h) ↔ repAll p l ∧ repAll p h := by
  simp only [repAll, MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union,
    reduceCtorEq, false_or, or_imp, forall_and]

/-- INTERNAL: Mapping terminals transports any pointwise invariant. -/
theorem repAll_map {q : Formula P → Prop} {f : Formula P → Formula P}
    (hf : ∀ x, p x → q (f x)) (hl : repAll p l) : repAll q (mapLeaves f l) := by
  induction l with
  | leaf x => exact repAll_leaf.mpr (hf x (repAll_leaf.mp hl))
  | test x l h il ih =>
    obtain ⟨h₁, h₂⟩ := repAll_test.mp hl
    exact repAll_test.mpr ⟨il h₁, ih h₂⟩

/-- INTERNAL: Earlier right tests recurse, while tied tests pair corresponding branches. -/
theorem repAll_merge [LinearOrder P] (x : P)
    (lo hi : MTBDD P (Formula P) → MTBDD P (Formula P))
    (hlo : ∀ t, repAll p t → repAll p (lo t)) (hhi : ∀ t, repAll p t → repAll p (hi t))
    (hl : repAll p l) : repAll p (mergeAt x lo hi l) := by
  induction l with
  | leaf a => exact repAll_test.mpr ⟨hlo _ hl, hhi _ hl⟩
  | test y l h il ih =>
    have ⟨h₁, h₂⟩ := repAll_test.mp hl
    rw [mergeAt]
    split
    · exact repAll_test.mpr ⟨hlo _ hl, hhi _ hl⟩
    split
    · exact repAll_test.mpr ⟨il h₁, ih h₂⟩
    · exact repAll_test.mpr ⟨hlo _ h₁, hhi _ h₂⟩

/-- INTERNAL: Binary lifting preserves closure under the terminal operation.
TEXLINE: main.tex:419-468 -/
theorem repAll_apply [LinearOrder P] {f : Formula P → Formula P → Formula P}
    (hf : ∀ x y, p x → p y → p (f x y)) (hl : repAll p l) (hh : repAll p h) :
    repAll p (applyLeaves f l h) := by
  induction l generalizing h with
  | leaf x => exact repAll_map (fun y => hf x y (repAll_leaf.mp hl)) hh
  | test x l r il ir =>
    obtain ⟨h₁, h₂⟩ := repAll_test.mp hl
    exact repAll_merge x _ _ (fun _ => il h₁) (fun _ => ir h₂) hh

/-- INTERNAL: Both support coverage and readiness for one expansion are Boolean closed. -/
def repClosed (p : Formula P → Prop) : Prop :=
  p .ff ∧ p .tt ∧ (∀ x, p x → p (.neg x)) ∧
    ∀ op x y, p x → p y → p (.bin op x y)

/-- INTERNAL: Boolean closure survives constant simplification of negations. -/
theorem repFoldNeg_closed (hp : repClosed p) (x : Formula P) (hx : p x) :
    p (foldNeg x) := by
  unfold foldNeg
  split <;> first | exact hp.1 | exact hp.2.1 | exact hp.2.2.1 _ hx

/-- INTERNAL: Every simplification returns a constant, an operand, its negation,
or the ordinary Boolean combination. -/
theorem repFoldBin_closed (hp : repClosed p) (op : BoolOp) (x y : Formula P)
    (hx : p x) (hy : p y) : p (foldBin op x y) := by
  unfold foldBin
  split <;> first
    | exact hp.1
    | exact hp.2.1
    | assumption
    | exact repFoldNeg_closed hp _ hx
    | exact repFoldNeg_closed hp _ hy
    | exact hp.2.2.2 _ _ _ hx hy

/-- INTERNAL: Full propositional evaluation factors through the support of the input. -/
def repCovered (s : List (Coordinate P)) (a : Formula P) : Prop :=
  IsO a ∧ ∀ ρ τ : Coordinate P → Bool, (∀ c ∈ s, ρ c = τ c) →
    propValue a 0 ρ = propValue a 0 τ

/-- INTERNAL: Boolean formulas inherit support from their operands. -/
theorem repCovered_closed (s : List (Coordinate P)) : repClosed (repCovered s) := by
  refine ⟨⟨.guarantee (.bottom .ff), fun _ _ _ => rfl⟩,
    ⟨.guarantee (.bottom .tt), fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨.neg hx.1, fun ρ τ e => congrArg Bool.not (hx.2 ρ τ e)⟩
  · intro op x y hx hy
    exact ⟨.bin op hx.1 hy.1, fun ρ τ e =>
      congrArg₂ (boolean op) (hx.2 ρ τ e) (hy.2 ρ τ e)⟩

/-- INTERNAL: A possible state must be an obligation whose raw leaves are covered. -/
def repReady [LinearOrder P] (s : List (Coordinate P)) (a : Formula P) : Prop :=
  IsO a ∧ repAll (repCovered s) (rawTr a)

/-- INTERNAL: The raw Boolean equations preserve the leaf invariant.
TEXLINE: main.tex:531-549 -/
theorem repReady_closed [LinearOrder P] (s : List (Coordinate P)) :
    repClosed (repReady s) := by
  have hc := repCovered_closed s
  refine ⟨⟨hc.1.1, repAll_leaf.mpr hc.1⟩, ⟨hc.2.1.1, repAll_leaf.mpr hc.2.1⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨.neg hx.1, repAll_map (repFoldNeg_closed hc) hx.2⟩
  · intro op x y hx hy
    exact ⟨.bin op hx.1 hy.1, repAll_apply (repFoldBin_closed hc op) hx.2 hy.2⟩

/-- INTERNAL: Invert all routes into the obligation grammar, including bottom formulas.
TEXLINE: main.tex:477-515 -/
theorem repChildren (ha : IsO a) :
    match a with
    | .ff | .tt | .atom _ => True
    | .next x | .neg x | .eventually x | .always x => IsO x
    | .bin _ x y | .until x y | .release x y | .weakUntil x y | .strongRelease x y =>
      IsO x ∧ IsO y := by
  cases ha
  case' guarantee hg => cases hg
  case' safety hs => cases hs
  all_goals try (cases_type IsB)
  all_goals
    repeat' first
      | exact True.intro
      | assumption
      | apply And.intro
      | exact IsO.guarantee (by assumption)
      | exact IsO.safety (by assumption)
      | exact IsO.guarantee (.bottom (by assumption))

/-- INTERNAL: A count of all X operators bounds every delay read during comparison.
TEXLINE: main.tex:617-619 -/
theorem repBounded_eval (a : Formula P) (d : ℕ) (ρ τ : Coordinate P → Bool)
    (hb : ∀ x ∈ bases a, ∀ j ≤ d + nextCount a, ρ (x, j) = τ (x, j)) :
    propValue a d ρ = propValue a d τ := by
  induction a generalizing d with
  | ff | tt => rfl
  | neg x ih => exact congrArg Bool.not (ih d hb)
  | next x ih =>
    apply ih (d + 1)
    intro y hy j hj
    exact hb y hy j (by rw [nextCount]; omega)
  | bin op x y ix iy =>
    apply congrArg₂ (boolean op)
    · apply ix d
      intro z hz j hj
      exact hb z (List.mem_append_left _ hz) j (by rw [nextCount]; omega)
    · apply iy d
      intro z hz j hj
      exact hb z (List.mem_append_right _ hz) j (by rw [nextCount]; omega)
  | atom | eventually | always | «until» | weakUntil | strongRelease | release =>
    exact hb _ (by simp [bases]) d (Nat.le_add_right _ _)

/-- INTERNAL: Original subformulas with bounded delays have covered raw terminals.
The retained temporal operand is covered as a whole, without expanding its interior.
TEXLINE: main.tex:531-549 -/
theorem repRaw [LinearOrder P] {N : ℕ} (ha : IsO a) (hn : nextCount a ≤ N)
    (hs : ∀ x ∈ bases a, ∀ d ≤ N, (x, d) ∈ s) : repReady s a := by
  have covered (x : Formula P) (hx : IsO x) (hc : nextCount x ≤ N)
      (hm : ∀ y ∈ bases x, ∀ d ≤ N, (y, d) ∈ s) : repCovered s x := by
    refine ⟨hx, fun ρ τ e => repBounded_eval x 0 ρ τ ?_⟩
    intro y hy j hj
    exact e _ (hm y hy j (by omega))
  have hc := repCovered_closed s
  have hr := repReady_closed s
  induction a with
  | ff => exact hr.1
  | tt => exact hr.2.1
  | atom x => exact ⟨ha, repAll_test.mpr ⟨repAll_leaf.mpr hc.1, repAll_leaf.mpr hc.2.1⟩⟩
  | neg x ix => exact hr.2.2.1 _ (ix (repChildren ha) hn hs)
  | next x =>
    rw [nextCount] at hn
    exact ⟨ha, repAll_leaf.mpr (covered x (repChildren ha) (by omega) hs)⟩
  | bin op x y ix iy =>
    rw [nextCount] at hn
    have hxy : IsO x ∧ IsO y := repChildren ha
    exact hr.2.2.2 op x y
      (ix hxy.1 (by omega) fun z hz => hs z (List.mem_append_left _ hz))
      (iy hxy.2 (by omega) fun z hz => hs z (List.mem_append_right _ hz))
  | eventually x ix | always x ix =>
    have hself := covered _ ha hn hs
    have hx := ix (repChildren ha) hn (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    refine ⟨ha, ?_⟩
    rw [rawTr]
    exact repAll_apply (repFoldBin_closed hc _) hx.2 (repAll_leaf.mpr hself)
  | «until» x y ix iy | weakUntil x y ix iy | strongRelease x y ix iy | release x y ix iy =>
    have hself := covered _ ha hn hs
    have hxy : IsO x ∧ IsO y := repChildren ha
    rw [nextCount] at hn
    have hx := ix hxy.1 (by omega) fun z hz =>
      hs z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
    have hy := iy hxy.2 (by omega) fun z hz =>
      hs z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
    refine ⟨ha, ?_⟩
    rw [rawTr]
    exact repAll_apply (repFoldBin_closed hc _) hy.2
      (repAll_apply (repFoldBin_closed hc _) hx.2 (repAll_leaf.mpr hself))

/-- INTERNAL: The preorder list visits only atoms and unchanged temporal heads.
Each one is itself eligible for expansion under the same support.
TEXLINE: main.tex:1128-1135 -/
theorem repBase_spec [LinearOrder P] {N : ℕ} (ha : IsO a) (hn : nextCount a ≤ N)
    (hs : ∀ x ∈ bases a, ∀ d ≤ N, (x, d) ∈ s) :
    ∀ b ∈ bases a, repReady s b ∧ ∀ d ρ, propValue b d ρ = ρ (b, d) := by
  induction a with
  | ff | tt => simp [bases]
  | atom x =>
    rw [bases, List.forall_mem_cons]
    exact ⟨⟨repRaw ha hn hs, fun _ _ => rfl⟩, by simp⟩
  | next x ix | neg x ix =>
    rw [nextCount] at hn
    exact ix (repChildren ha) (by omega) hs
  | eventually x ix | always x ix =>
    rw [bases, List.forall_mem_cons]
    exact ⟨⟨repRaw ha hn hs, fun _ _ => rfl⟩,
      ix (repChildren ha) hn (fun z hz => hs z (List.mem_cons_of_mem _ hz))⟩
  | bin _ x y ix iy | «until» x y ix iy | weakUntil x y ix iy
  | strongRelease x y ix iy | release x y ix iy =>
    have hxy : IsO x ∧ IsO y := repChildren ha
    have hself := repRaw ha hn hs
    rw [nextCount] at hn
    rw [bases]
    try
      rw [List.forall_mem_cons]
      refine ⟨⟨hself, fun _ _ => rfl⟩, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hl | hr
    · refine ix hxy.1 (by omega) ?_ z hl
      intro t ht
      apply hs
      simp [bases, ht]
    · refine iy hxy.2 (by omega) ?_ z hr
      intro t ht
      apply hs
      simp [bases, ht]

/-- INTERNAL: The support is the product of the base list with the bounded delays. -/
theorem repSupport_mem [DecidableEq P] {d : ℕ} :
    (b, d) ∈ support a ↔ b ∈ bases a ∧ d ≤ nextCount a := by
  simp [support, List.mem_flatMap, List.mem_map, Nat.lt_succ_iff]

/-- INTERNAL: Applying the delay constructor shifts the starting offset.
TEXLINE: main.tex:617-619 -/
theorem repDelayed_eval (b : Formula P) (n d : ℕ) (ρ : Coordinate P → Bool) :
    propValue (delayed b n) d ρ = propValue b (d + n) ρ := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have shift (x : Formula P) : propValue (foldNext x) d ρ = propValue x (d+1) ρ := by
      unfold foldNext
      split <;> rfl
    rw [delayed, shift, ih, show d + 1 + n = d + (n + 1) by omega]

/-- INTERNAL: Every literal available to the reifier is ready, and reads precisely
its tagged coordinate on an unrestricted assignment. -/
theorem repDelayed_spec [LinearOrder P] (ha : IsO a) (c : {x // x ∈ support a}) :
    repReady (support a) (delayed c.val.1 c.val.2) ∧
    ∀ ρ, propValue (delayed c.val.1 c.val.2) 0 ρ = ρ c.val := by
  rcases c with ⟨⟨x, n⟩, hm⟩
  obtain ⟨hx, hn⟩ := repSupport_mem.mp hm
  have hs : ∀ y ∈ bases a, ∀ d ≤ nextCount a, (y, d) ∈ support a :=
    fun _ hy _ hd => repSupport_mem.mpr ⟨hy, hd⟩
  obtain ⟨hr, hv⟩ := repBase_spec ha (Nat.le_refl _) hs x hx
  have val (j : ℕ) (ρ : Coordinate P → Bool) : propValue (delayed x j) 0 ρ = ρ (x, j) := by
    rw [repDelayed_eval, Nat.zero_add, hv]
  refine ⟨?_, val n⟩
  change repReady (support a) (delayed x n)
  clear hm
  induction n with
  | zero => exact hr
  | succ n ih =>
    have hle : n ≤ nextCount a := Nat.le_of_succ_le hn
    have hc : repCovered (support a) (delayed x n) := by
      refine ⟨(ih hle).1, ?_⟩
      intro ρ τ e
      rw [val, val]
      exact e _ (hs x hx n hle)
    have ready := repReady_closed (support a)
    have step (y : Formula P) (hy : repCovered (support a) y) :
        repReady (support a) (foldNext y) := by
      unfold foldNext
      split
      · exact ready.2.1
      · exact ready.1
      · exact ⟨.next hy.1, repAll_leaf.mpr hy⟩
    exact step _ hc

/-- INTERNAL: Every reconstructed key is an obligation with covered successors,
regardless of the formula whose table supplied the key.
TEXLINE: main.tex:609-623 -/
theorem repRepresent_ready [Fintype P] [LinearOrder P] (ha : IsO a) (k : Key (support a)) :
    repReady (support a) (represent k) := by
  have hp := repReady_closed (support a)
  have fold {A : Type u} (xs : List A) (op : BoolOp) (f : A → Formula P) (z : Formula P)
      (hf : ∀ x, repReady (support a) (f x)) (hz : repReady (support a) z) :
      repReady (support a) (xs.foldr (fun x y => foldBin op (f x) y) z) := by
    induction xs with
    | nil => exact hz
    | cons x xs ih => exact repFoldBin_closed hp op _ _ (hf x) ih
  have row (d : Bool) (xs : List {c // c ∈ support a}) (σ : {c // c ∈ support a} → Bool) :
      repReady (support a) (rowFormula d xs σ) := by
    unfold rowFormula
    refine fold xs _ (fun c => if σ c == d then delayed c.val.1 c.val.2
      else foldNeg (delayed c.val.1 c.val.2)) _ ?_ ?_
    · intro c
      have hl := (repDelayed_spec ha c).1
      split
      · exact hl
      · exact repFoldNeg_closed hp _ hl
    · split
      · exact hp.2.1
      · exact hp.1
  unfold represent
  dsimp only
  split
  · split
    · exact hp.2.1
    · exact hp.1
  · refine fold _ _ _ _ (row _ _) ?_
    split
    · exact hp.1
    · exact hp.2.1

/-- INTERNAL: The start keeps its original syntax. Every nonempty path ends at a
reconstructed key because the selector maps the entire completed root.
TEXLINE: main.tex:519-526,609-623 -/
theorem repReachable [Fintype P] [LinearOrder P] (ha : IsO a)
    (hb : b ∈ (translation a).Q) : repReady (support a) b := by
  change Relation.ReflTransGen (translation a).edge a b at hb
  cases hb with
  | refl =>
    exact repRaw ha (Nat.le_refl _) fun _ hx _ hd => repSupport_mem.mpr ⟨hx, hd⟩
  | @tail q _ _ step =>
    obtain ⟨v, hv⟩ := step
    have mapped (t : MTBDD P (Formula P)) :
        (mapLeaves (select a) t).eval v = select a (t.eval v) := by
      induction t with
      | leaf => rfl
      | test x l h il ih =>
        rw [mapLeaves, MTBDD.eval, MTBDD.eval]
        split <;> assumption
    change (mapLeaves (select a) (rawTr q)).eval v = b at hv
    rw [← hv, mapped]
    exact repRepresent_ready ha _

end Formalization31DuretlutzCav26Ltl.Analysis

/-- INTERNAL: Verify the model's deterministic completion of propositional replacement.
TEXLINE: main.tex:609-623
Proof-side owner for `Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_representatives`; its statement is fixed by the proof charter. -/
theorem Formalization31DuretlutzCav26Ltl.Analysis.representativesProof (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    let D := Program.translation ι
    let leaf := fun r => ∃ q ∈ D.Q, MTBDD.leaf r ∈ (Program.rawTr q).subtrees
    let choose := Program.select ι
    ∀ r, leaf r → IsO r ∧ IsO (choose r) ∧
      Program.propValue (choose r) 0 = Program.propValue r 0 ∧
      ∀ t, leaf t → Program.propValue t 0 = Program.propValue r 0 → choose t = choose r := by
  dsimp only
  rintro r ⟨q, hq, hr⟩
  have hc := (repReachable hι hq).2 r hr
  have hs := repRepresent_ready hι (Program.key (Program.support ι) r)
  refine ⟨hc.1, hs.1, ?_, ?_⟩
  · funext ρ
    unfold Program.select
    rw [repValue _ ρ (fun c => (repDelayed_spec hι c).2 ρ)]
    unfold Program.key
    apply hc.2
    intro c h
    rw [Program.extend, dif_pos h]
  · intro t _ h
    unfold Program.select
    apply congrArg Program.represent
    unfold Program.key
    rw [h]

/-! ### Run record

* Proved representative correspondence by support coverage and evaluation of both row folds.
* Literal simplification with equality commutation hit the recursion limit. Explicit bit cases closed it.
* Splitting a fixed operator left impossible branches. The general Boolean fold identity closed them.
-/
