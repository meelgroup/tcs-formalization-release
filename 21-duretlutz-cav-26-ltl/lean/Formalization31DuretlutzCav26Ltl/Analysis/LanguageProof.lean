import Formalization31DuretlutzCav26Ltl.Model.Prior
import Formalization31DuretlutzCav26Ltl.Model.Program
import Formalization31DuretlutzCav26Ltl.Meta.ModelClosure
import Formalization31DuretlutzCav26Ltl.Analysis.RepresentativesProof
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Infinite-word correctness for the deterministic selector

The finite observation at a prefix endpoint uses actual suffix letters for delayed
atoms and the strong or weak defaults for temporal heads. Structural induction
proves convergence, with one-sided bounds for the restricted operands of mixed
operators. This supplies the infinite-run step of main.tex:663-666.

Propositional equivalence transports substitutions, but syntax determines labels.
To compare a recurrent state's actual suffix with the selector's return stream,
alternate sufficiently long blocks of both loops. Convergence on this periodic word
forces both boundary observations to agree. For the chosen normal form a matching
row then forces the corresponding label. Only existence of a valid positive return
is used here, independently of shortest length or tie order.
-/

namespace Formalization31DuretlutzCav26Ltl.Analysis.LanguageRun

open Program
universe u v
variable {P : Type u} {T : Type v} {s : List (Coordinate P)}

/-- PAPER: main.tex:461-468. Unary lifting at the current letter. -/
theorem evalMapL (f : T → T) (t : MTBDD P T) (v : Letter P) :
    (mapLeaves f t).eval v = f (t.eval v) := by
  induction t with
  | leaf => rfl
  | test p l h il ih => cases e : v p <;> simp [mapLeaves, MTBDD.eval, e, il, ih]

/-- PAPER: main.tex:461-468. Binary lifting, merging earlier right tests first. -/
theorem evalApplyL [LinearOrder P] (f : T → T → T) (t r : MTBDD P T) (v : Letter P) :
    (applyLeaves f t r).eval v = f (t.eval v) (r.eval v) := by
  induction t generalizing r with
  | leaf => exact evalMapL _ _ _
  | test p l h il ih =>
    simp only [applyLeaves, MTBDD.eval]
    induction r with
    | leaf => cases e : v p <;> simp [mergeAt, MTBDD.eval, e, il, ih]
    | test q a b ia ib =>
      rw [mergeAt, MTBDD.eval]
      split
      · cases e : v p <;> simp [MTBDD.eval, e, il, ih]
      · split
        · cases e : v q <;> simp [MTBDD.eval, e, ia, ib]
        · have he : p = q := le_antisymm (le_of_not_gt ‹¬ q < p›) (le_of_not_gt ‹¬ p < q›)
          subst q
          cases e : v p <;> simp [MTBDD.eval, e, il, ih]

/-- INTERNAL: Constant folds preserve truth at every valuation. -/
theorem negValueL (a : Formula P) (d : ℕ) (ρ : Coordinate P → Bool) :
    propValue (foldNeg a) d ρ = !(propValue a d ρ) := by
  cases a <;> rfl

/-- INTERNAL: The expansion can fold either argument of any connective. -/
theorem binValueL (op : BoolOp) (a b : Formula P) (d : ℕ) (ρ : Coordinate P → Bool) :
    propValue (foldBin op a b) d ρ = boolean op (propValue a d ρ) (propValue b d ρ) := by
  unfold foldBin
  split <;> simp [propValue, negValueL, boolean]

/-- INTERNAL: Each substitution reads one letter and decreases every positive delay. -/
def substL [LinearOrder P] (v : Letter P) (ρ : Coordinate P → Bool) : Coordinate P → Bool
  | (b, 0) => propValue ((rawTr b).eval v) 0 ρ
  | (b, d+1) => ρ (b, d)

/-- INTERNAL: Passing the letter through the distributed X coordinates implements rawTr.
TEXLINE: main.tex:531-549 -/
theorem substValueL [LinearOrder P] (a : Formula P) (v : Letter P) (ρ : Coordinate P → Bool) :
    propValue a 0 (substL v ρ) = propValue ((rawTr a).eval v) 0 ρ := by
  have hd (b : Formula P) (d : ℕ) :
      propValue b (d+1) (substL v ρ) = propValue b d ρ := by
    induction b generalizing d <;> simp_all only [propValue, substL]
  induction a with
  | neg a ih => rw [propValue, rawTr, evalMapL, negValueL, ih]
  | bin op a b ia ib => rw [propValue, rawTr, evalApplyL, binValueL, ia, ib]
  | next a => exact hd a 0
  | _ => rfl

variable [LinearOrder P]

/-- INTERNAL: At the horizon read atoms from the actual suffix and give temporal
heads their prescribed strong or weak default. -/
def boundaryL (w : Word P) : Coordinate P → Bool
  | (.atom p, d) => w.get d p
  | (b, _) => finalLabel b

/-- INTERNAL: Iterate letter substitutions backwards from the horizon. -/
def valuesL (w : Word P) (i : ℕ) : ℕ → Coordinate P → Bool
  | 0 => boundaryL (w.drop i)
  | n+1 => substL (w.get i) (valuesL w (i+1) n)

/-- INTERNAL: Truth of the finite observation with horizon n from position i. -/
def obsL (a : Formula P) (w : Word P) (i n : ℕ) : Prop :=
  propValue a 0 (valuesL w i n) = true

/-- INTERNAL: General propositional connection for all five operators. -/
theorem holdsL (op : BoolOp) (a b : Bool) :
    boolean op a b = true ↔ op.holds (a = true) (b = true) := by
  cases op <;> cases a <;> cases b <;> simp [boolean, BoolOp.holds]

/-- INTERNAL: A delayed observation consumes one letter before observing its argument. -/
theorem nextL (a : Formula P) (w : Word P) (i n : ℕ) :
    obsL (.next a) w i (n+1) ↔ obsL a w (i+1) n := by
  unfold obsL
  rw [valuesL, substValueL]
  rfl

/-- INTERNAL: Agreement beyond a finite horizon, separately for each starting position. -/
def TracksL (a : Formula P) (w : Word P) : Prop :=
  ∀ i, ∃ K, ∀ n ≥ K, obsL a w i n ↔ Sat a w i

/-- INTERNAL: Convergence under all Boolean combinations. -/
theorem binTracksL {a b : Formula P} {w : Word P} (op : BoolOp)
    (ha : TracksL a w) (hb : TracksL b w) : TracksL (.bin op a b) w := by
  intro i
  obtain ⟨k, hk⟩ := ha i
  obtain ⟨l, hl⟩ := hb i
  refine ⟨max k l, fun n hn => ?_⟩
  unfold obsL
  rw [propValue, holdsL, Sat, ← hk n (by omega), ← hl n (by omega)]
  rfl

/-- INTERNAL: Negation is pointwise on observations. -/
theorem obsNegL (a : Formula P) (w : Word P) (i n : ℕ) :
    obsL (.neg a) w i n ↔ ¬ obsL a w i n := by
  simp [obsL, propValue]

/-- INTERNAL: Boolean operations are pointwise on observations. -/
theorem obsBinL (op : BoolOp) (a b : Formula P) (w : Word P) (i n : ℕ) :
    obsL (.bin op a b) w i n ↔ op.holds (obsL a w i n) (obsL b w i n) :=
  holdsL _ _ _

/-- INTERNAL: Even at a zero horizon X shifts the atom assignment. -/
theorem obsNextL (a : Formula P) (w : Word P) (i n : ℕ) :
    obsL (.next a) w i n ↔ obsL a w (i+1) (n-1) := by
  cases n with
  | succ n => exact nextL a w i n
  | zero =>
    have h (d : ℕ) : propValue a (d+1) (boundaryL (w.drop i)) =
        propValue a d (boundaryL (w.drop (i+1))) := by
      induction a generalizing d <;>
        simp_all only [propValue, boundaryL, Stream'.get_drop, Nat.add_assoc, Nat.add_comm 1]
    exact iff_of_eq (congrArg (· = true) (h 0))

/-- INTERNAL: Bottom formulas read only actual letters at every horizon. -/
theorem bottomL {a : Formula P} (h : IsB a) (w : Word P) (i n : ℕ) :
    obsL a w i n ↔ Sat a w i := by
  induction h generalizing i n with
  | ff => simp [obsL, propValue, Sat]
  | tt => simp [obsL, propValue, Sat]
  | atom p =>
    cases n with
    | zero => simp [obsL, propValue, valuesL, boundaryL, Sat]
    | succ n =>
      cases e : w.get i p <;>
        simp [obsL, propValue, valuesL, substL, rawTr, MTBDD.eval, Sat, e]
  | neg _ ih => rw [obsNegL, Sat, ih]
  | bin _ _ _ ia ib => rw [obsBinL, Sat, ia, ib]
  | next _ ih => rw [obsNextL, Sat, ih]

/-- INTERNAL: Eventual agreement passes through negation. -/
theorem negTracksL {a : Formula P} {w : Word P} (ha : TracksL a w) :
    TracksL (.neg a) w := by
  intro i
  obtain ⟨k, hk⟩ := ha i
  exact ⟨k, fun n hn => by rw [obsNegL, Sat, hk n hn]⟩

/-- INTERNAL: One additional letter suffices for X. -/
theorem nextTracksL {a : Formula P} {w : Word P} (ha : TracksL a w) :
    TracksL (.next a) w := by
  intro i
  obtain ⟨k, hk⟩ := ha (i+1)
  exact ⟨k+1, fun n hn => by rw [obsNextL, Sat, hk _ (by omega)]⟩

/-- INTERNAL: Common form for a finite witness or an indefinitely maintained guard.
The guard includes the initial position whenever the witness is later.
TEXLINE: main.tex:1201-1212 -/
def temporalL (a b : ℕ → Prop) (d : Prop) (i : ℕ) : Prop :=
  (∃ j ≥ i, b j ∧ ∀ k, i ≤ k → k < j → a k) ∨ (d ∧ ∀ j ≥ i, a j)

/-- INTERNAL: Split a witness at the first letter. -/
theorem unfoldTemporalL (a b : ℕ → Prop) (d : Prop) (i : ℕ) :
    temporalL a b d i ↔ b i ∨ (a i ∧ temporalL a b d (i+1)) := by
  constructor
  · rintro (⟨j, hj, hb, ha⟩ | ⟨hd, ha⟩)
    · by_cases e : i = j
      · exact .inl (e.symm ▸ hb)
      exact .inr ⟨ha i le_rfl (by omega), .inl ⟨j, by omega, hb,
        fun k hk => ha k (by omega)⟩⟩
    exact .inr ⟨ha i le_rfl, .inr ⟨hd, fun j hj => ha j (by omega)⟩⟩
  · rintro (hb | ⟨hi, (⟨j, hj, hb, ha⟩ | ⟨hd, ha⟩)⟩)
    · exact .inl ⟨i, le_rfl, hb, fun k hk hlt => by omega⟩
    · refine .inl ⟨j, by omega, hb, fun k hk hlt => ?_⟩
      by_cases e : k = i
      · exact e.symm ▸ hi
      exact ha k (by omega) hlt
    · refine .inr ⟨hd, fun k hk => ?_⟩
      by_cases e : k = i
      · exact e.symm ▸ hi
      exact ha k (by omega)

/-- INTERNAL: Factor the six expansions into guard, witness, and horizon default. -/
structure ExpansionL (f : Formula P) (w : Word P) (a b : ℕ → Prop)
    (A B : ℕ → ℕ → Prop) (d : Prop) : Prop where
  truth : ∀ i, Sat f w i ↔ temporalL a b d i
  zero : ∀ i, obsL f w i 0 ↔ d
  step : ∀ i n, obsL f w i (n+1) ↔ B i (n+1) ∨ (A i (n+1) ∧ obsL f w (i+1) n)

variable {f : Formula P} {w : Word P} {a b : ℕ → Prop} {A B : ℕ → ℕ → Prop} {d : Prop}

/-- INTERNAL: Back-propagate from any deciding position. When no position decides,
only the restricted operand needs a one-sided bound, with no uniform threshold.
TEXLINE: main.tex:663-666 -/
theorem temporalTracksL (e : ExpansionL f w a b A B d)
    (settle : ∀ i, ∃ k, ∀ n ≥ k, (A i n ↔ a i) ∧ (B i n ↔ b i))
    (pending : ∀ i n, a i → ¬ b i → ((B i n ∨ (A i n ∧ d)) ↔ d)) :
    TracksL f w := by
  intro i
  by_cases h : ∀ j ≥ i, a j ∧ ¬ b j
  · have fixed (n : ℕ) : obsL f w i n ↔ d := by
      induction n generalizing i with
      | zero => exact e.zero i
      | succ n ih =>
        rw [e.step, ih (i+1) (fun j hj => h j (by omega))]
        exact pending i _ (h i le_rfl).1 (h i le_rfl).2
    refine ⟨0, fun n _ => ?_⟩
    rw [fixed, e.truth]
    exact ⟨fun hd => .inr ⟨hd, fun j hj => (h j hj).1⟩,
      fun ht => ht.elim (fun ⟨j, hj, hb, _⟩ => ((h j hj).2 hb).elim) And.left⟩
  obtain ⟨j, hj⟩ := not_forall.mp h
  have hij : i ≤ j := le_of_not_gt fun hgt => hj fun he => by omega
  have dec : ¬ (a j ∧ ¬ b j) := fun hp => hj fun _ => hp
  clear hj h
  induction hij using Nat.decreasingInduction with
  | self =>
    obtain ⟨k, hk⟩ := settle j
    refine ⟨k+1, ?_⟩
    rintro (_ | n) hn
    · omega
    rw [e.step, (hk _ (by omega)).1, (hk _ (by omega)).2, e.truth, unfoldTemporalL]
    tauto
  | of_succ i _ ih =>
    obtain ⟨k, hk⟩ := settle i
    obtain ⟨l, hl⟩ := ih
    refine ⟨max k l + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    rw [e.step, (hk _ (by omega)).1, (hk _ (by omega)).2, hl n (by omega),
      e.truth, e.truth, unfoldTemporalL a b d i]

/-- INTERNAL: No finite observation of a guarantee can be a false positive. -/
def LowerL (q : Formula P) (x : Word P) : Prop :=
  ∀ i n, obsL q x i n → Sat q x i

/-- INTERNAL: No finite observation of a safety can be a false negative. -/
def UpperL (q : Formula P) (x : Word P) : Prop :=
  ∀ i n, Sat q x i → obsL q x i n

/-- INTERNAL: Lift lower bounds through a strong expansion. -/
theorem lowerTemporalL (e : ExpansionL f w a b A B False)
    (ha : ∀ i n, A i n → a i) (hb : ∀ i n, B i n → b i) : LowerL f w := by
  intro i n
  induction n generalizing i with
  | zero => exact fun h => ((e.zero i).mp h).elim
  | succ n ih =>
    rw [e.step, e.truth, unfoldTemporalL, ← e.truth]
    exact Or.imp (hb i _) (And.imp (ha i _) (ih _))

/-- INTERNAL: Lift upper bounds through a weak expansion. -/
theorem upperTemporalL (e : ExpansionL f w a b A B True)
    (ha : ∀ i n, a i → A i n) (hb : ∀ i n, b i → B i n) : UpperL f w := by
  intro i n
  induction n generalizing i with
  | zero => exact fun _ => (e.zero i).mpr trivial
  | succ n ih =>
    rw [e.step, e.truth, unfoldTemporalL, ← e.truth]
    exact Or.imp (hb i _) (And.imp (ha i _) (ih _))

variable {x y : Formula P}

/-- INTERNAL: Include the witness position in the right-hand release operand. -/
theorem throughL (i : ℕ) :
    (∃ j ≥ i, b j ∧ ∀ k, i ≤ k → k ≤ j → a k) ↔
    (∃ j ≥ i, (b j ∧ a j) ∧ ∀ k, i ≤ k → k < j → a k) := by
  constructor
  · rintro ⟨j, hj, h, p⟩
    exact ⟨j, hj, ⟨h, p j hj le_rfl⟩, fun k hk hkj => p k hk hkj.le⟩
  · rintro ⟨j, hj, ⟨h, q⟩, p⟩
    refine ⟨j, hj, h, fun k hk hkj => ?_⟩
    rcases hkj.eq_or_lt with rfl | hlt
    · exact q
    exact p k hk hlt

/-- INTERNAL: Horizon and suffix equations for eventually.
TEXLINE: main.tex:539-549 -/
theorem eventuallyExpL : ExpansionL (.eventually x) w
    (fun _ => True) (Sat x w) (fun _ _ => True) (obsL x w) False := by
  constructor
  · intro i
    simp [Sat, temporalL]
  · intro i
    simp [obsL, valuesL, propValue, boundaryL, finalLabel, label]
  · intro i n
    simp only [obsL, valuesL, substValueL, rawTr, evalApplyL, MTBDD.eval,
      binValueL, holdsL, BoolOp.holds]
    tauto

/-- INTERNAL: Horizon and suffix equations for always.
TEXLINE: main.tex:539-549 -/
theorem alwaysExpL : ExpansionL (.always x) w
    (Sat x w) (fun _ => False) (obsL x w) (fun _ _ => False) True := by
  constructor
  · intro i
    simp [Sat, temporalL]
  · intro i
    exact iff_of_true rfl trivial
  · intro i n
    simp only [obsL, valuesL, substValueL, rawTr, evalApplyL, MTBDD.eval,
      binValueL, holdsL, BoolOp.holds]
    tauto

/-- INTERNAL: Horizon and suffix equations for until.
TEXLINE: main.tex:539-549 -/
theorem untilExpL : ExpansionL (.until x y) w
    (Sat x w) (Sat y w) (obsL x w) (obsL y w) False := by
  constructor
  · intro i
    simp [Sat, temporalL]
  · intro i
    simp [obsL, valuesL, propValue, boundaryL, finalLabel, label]
  · intro i n
    simp only [obsL, valuesL, substValueL, rawTr, evalApplyL, MTBDD.eval,
      binValueL, holdsL, BoolOp.holds]
    -- Both recurrences are definitionally identical.

/-- INTERNAL: Horizon and suffix equations for weakUntil.
TEXLINE: main.tex:539-549 -/
theorem weakUntilExpL : ExpansionL (.weakUntil x y) w
    (Sat x w) (Sat y w) (obsL x w) (obsL y w) True := by
  constructor
  · intro i
    simp [Sat, temporalL]
  · intro i
    exact iff_of_true rfl trivial
  · intro i n
    simp only [obsL, valuesL, substValueL, rawTr, evalApplyL, MTBDD.eval,
      binValueL, holdsL, BoolOp.holds]
    -- Both recurrences are definitionally identical.

/-- INTERNAL: Horizon and suffix equations for strongRelease.
TEXLINE: main.tex:539-549 -/
theorem strongReleaseExpL : ExpansionL (.strongRelease x y) w
    (Sat y w) (fun i => Sat x w i ∧ Sat y w i)
    (obsL y w) (fun i n => obsL x w i n ∧ obsL y w i n) False := by
  constructor
  · intro i
    rw [Sat, throughL]
    simp [temporalL]
  · intro i
    simp [obsL, valuesL, propValue, boundaryL, finalLabel, label]
  · intro i n
    simp only [obsL, valuesL, substValueL, rawTr, evalApplyL, MTBDD.eval,
      binValueL, holdsL, BoolOp.holds]
    tauto

/-- INTERNAL: Horizon and suffix equations for release.
TEXLINE: main.tex:539-549 -/
theorem releaseExpL : ExpansionL (.release x y) w
    (Sat y w) (fun i => Sat x w i ∧ Sat y w i)
    (obsL y w) (fun i n => obsL x w i n ∧ obsL y w i n) True := by
  constructor
  · intro i
    rw [Sat, throughL]
    simp [temporalL]
  · intro i
    exact iff_of_true rfl trivial
  · intro i n
    simp only [obsL, valuesL, substValueL, rawTr, evalApplyL, MTBDD.eval,
      binValueL, holdsL, BoolOp.holds]
    tauto

/-- INTERNAL: Convergence for eventually using its restricted operand. -/
theorem eventuallyTracksL (hx : TracksL x w)
    (h : LowerL x w) : TracksL (.eventually x) w := by
  apply temporalTracksL eventuallyExpL
  · intro i
    obtain ⟨k, hk⟩ := hx i
    exact ⟨k, fun n hn => ⟨Iff.rfl, hk n hn⟩⟩
  · intro i n ha hb
    have hh := h i n
    tauto

/-- INTERNAL: Convergence for always using its restricted operand. -/
theorem alwaysTracksL (hx : TracksL x w)
    (h : UpperL x w) : TracksL (.always x) w := by
  apply temporalTracksL alwaysExpL
  · intro i
    obtain ⟨k, hk⟩ := hx i
    exact ⟨k, fun n hn => ⟨hk n hn, Iff.rfl⟩⟩
  · intro i n ha hb
    have hh := h i n
    tauto

/-- INTERNAL: Convergence for until using its restricted operand. -/
theorem untilTracksL (hx : TracksL x w) (hy : TracksL y w)
    (h : LowerL y w) : TracksL (.until x y) w := by
  apply temporalTracksL untilExpL
  · intro i
    obtain ⟨k, hk⟩ := hx i
    obtain ⟨l, hl⟩ := hy i
    refine ⟨max k l, fun n hn => ?_⟩
    rw [hk n (by omega), hl n (by omega)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro i n ha hb
    have hh := h i n
    tauto

/-- INTERNAL: Convergence for weakUntil using its restricted operand. -/
theorem weakUntilTracksL (hx : TracksL x w) (hy : TracksL y w)
    (h : UpperL x w) : TracksL (.weakUntil x y) w := by
  apply temporalTracksL weakUntilExpL
  · intro i
    obtain ⟨k, hk⟩ := hx i
    obtain ⟨l, hl⟩ := hy i
    refine ⟨max k l, fun n hn => ?_⟩
    rw [hk n (by omega), hl n (by omega)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro i n ha hb
    have hh := h i n
    tauto

/-- INTERNAL: Convergence for strongRelease using its restricted operand. -/
theorem strongReleaseTracksL (hx : TracksL x w) (hy : TracksL y w)
    (h : LowerL x w) : TracksL (.strongRelease x y) w := by
  apply temporalTracksL strongReleaseExpL
  · intro i
    obtain ⟨k, hk⟩ := hx i
    obtain ⟨l, hl⟩ := hy i
    refine ⟨max k l, fun n hn => ?_⟩
    rw [hk n (by omega), hl n (by omega)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro i n ha hb
    have hh := h i n
    tauto

/-- INTERNAL: Convergence for release using its restricted operand. -/
theorem releaseTracksL (hx : TracksL x w) (hy : TracksL y w)
    (h : UpperL y w) : TracksL (.release x y) w := by
  apply temporalTracksL releaseExpL
  · intro i
    obtain ⟨k, hk⟩ := hx i
    obtain ⟨l, hl⟩ := hy i
    refine ⟨max k l, fun n hn => ?_⟩
    rw [hk n (by omega), hl n (by omega)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro i n ha hb
    have hh := h i n
    tauto

/-- INTERNAL: Guarantees converge from below at every suffix. -/
theorem gmL {f : Formula P} (h : IsGm f) (w : Word P) : TracksL f w ∧ LowerL f w := by
  induction h using IsGm.rec (motive_2 := fun g _ => TracksL g w ∧ UpperL g w)
  · rename_i h
    exact ⟨fun i => ⟨0, fun n _ => bottomL h w i n⟩, fun i n => (bottomL h w i n).mp⟩
  · rename_i ih
    obtain ⟨t, p⟩ := ih
    refine ⟨negTracksL t, fun i n => ?_⟩
    rw [obsNegL, Sat]
    exact mt (p i n)
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    refine ⟨binTracksL .conj t u, fun i n => ?_⟩
    rw [obsBinL, Sat]
    exact And.imp (p i n) (q i n)
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    refine ⟨binTracksL .disj t u, fun i n => ?_⟩
    rw [obsBinL, Sat]
    exact Or.imp (p i n) (q i n)
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    refine ⟨binTracksL .imp t u, fun i n => ?_⟩
    rw [obsBinL, Sat]
    exact fun h z => q i n (h (p i n z))
  · rename_i ih
    obtain ⟨t, p⟩ := ih
    refine ⟨nextTracksL t, fun i n => ?_⟩
    rw [obsNextL, Sat]
    exact p _ _
  · rename_i ih
    obtain ⟨t, p⟩ := ih
    exact ⟨eventuallyTracksL t p,
      lowerTemporalL eventuallyExpL (fun _ _ => id) p⟩
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    exact ⟨untilTracksL t u q,
      lowerTemporalL untilExpL p q⟩
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    exact ⟨strongReleaseTracksL t u p,
      lowerTemporalL strongReleaseExpL q (fun i n => And.imp (p i n) (q i n))⟩
  · rename_i h
    exact ⟨fun i => ⟨0, fun n _ => bottomL h w i n⟩, fun i n => (bottomL h w i n).mpr⟩
  · rename_i ih
    obtain ⟨t, p⟩ := ih
    refine ⟨negTracksL t, fun i n => ?_⟩
    rw [obsNegL, Sat]
    exact mt (p i n)
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    refine ⟨binTracksL .conj t u, fun i n => ?_⟩
    rw [obsBinL, Sat]
    exact And.imp (p i n) (q i n)
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    refine ⟨binTracksL .disj t u, fun i n => ?_⟩
    rw [obsBinL, Sat]
    exact Or.imp (p i n) (q i n)
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    refine ⟨binTracksL .imp t u, fun i n => ?_⟩
    rw [obsBinL, Sat]
    exact fun h z => q i n (h (p i n z))
  · rename_i ih
    obtain ⟨t, p⟩ := ih
    refine ⟨nextTracksL t, fun i n => ?_⟩
    rw [obsNextL, Sat]
    exact p _ _
  · rename_i ih
    obtain ⟨t, p⟩ := ih
    exact ⟨alwaysTracksL t p,
      upperTemporalL alwaysExpL p (fun _ _ => id)⟩
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    exact ⟨releaseTracksL t u q,
      upperTemporalL releaseExpL q (fun i n => And.imp (p i n) (q i n))⟩
  · rename_i ix iy
    obtain ⟨t, p⟩ := ix
    obtain ⟨u, q⟩ := iy
    exact ⟨weakUntilTracksL t u p,
      upperTemporalL weakUntilExpL p q⟩

/-- INTERNAL: Safety bounds follow from the guarantee for the negation. -/
theorem sfL (h : IsS f) (w : Word P) : TracksL f w ∧ UpperL f w := by
  obtain ⟨t, p⟩ := gmL (.neg h) w
  constructor
  · intro i
    obtain ⟨k, hk⟩ := t i
    refine ⟨k, fun n hn => ?_⟩
    simpa only [obsNegL, Sat, not_iff_not] using hk n hn
  · intro i n
    simpa only [obsNegL, Sat, not_imp_not] using p i n

/-- INTERNAL: The structural induction needed for the infinite-word argument.
TEXLINE: main.tex:663-666 -/
theorem tracksL (h : IsO f) (w : Word P) : TracksL f w := by
  induction h with
  | guarantee h => exact (gmL h w).1
  | safety h => exact (sfL h w).1
  | neg _ t => exact negTracksL t
  | bin op _ _ t u => exact binTracksL op t u
  | next _ t => exact nextTracksL t
  | «until» _ h t => exact untilTracksL t (gmL h w).1 (gmL h w).2
  | release _ h t => exact releaseTracksL t (sfL h w).1 (sfL h w).2
  | weakUntil h _ t => exact weakUntilTracksL (sfL h w).1 t (sfL h w).2
  | strongRelease h _ t => exact strongReleaseTracksL (gmL h w).1 t (gmL h w).2

omit [LinearOrder P] in
/-- INTERNAL: An evaluated terminal belongs to the diagram. -/
theorem leafL (t : MTBDD P T) (v : Letter P) : MTBDD.leaf (t.eval v) ∈ t.subtrees := by
  induction t with
  | leaf => exact Set.mem_singleton _
  | test p l h il ih =>
    rw [MTBDD.subtrees, MTBDD.eval]
    split
    · exact Set.mem_insert_of_mem _ (Or.inr ih)
    · exact Set.mem_insert_of_mem _ (Or.inl il)

variable [Fintype P] {ι : Formula P}

/-- INTERNAL: The state after a selected transition realizes the entire substitution. -/
theorem stepValueL (hp : Prior) (hi : IsO ι) (hq : f ∈ (translation ι).Q)
    (v : Letter P) (ρ : Coordinate P → Bool) :
    propValue ((translation ι).asDFA.step f v) 0 ρ = propValue f 0 (substL v ρ) := by
  change propValue ((mapLeaves (select ι) (rawTr f)).eval v) 0 ρ = _
  rw [evalMapL, substValueL]
  exact congrFun (representativesProof hp P ι hi _ ⟨f, hq, leafL _ v⟩).2.2.1 ρ

/-- INTERNAL: Every prefix endpoint is reachable. -/
theorem reachL (hq : f ∈ (translation ι).Q) (l : List (Letter P)) :
    (translation ι).asDFA.evalFrom f l ∈ (translation ι).Q := by
  induction l generalizing f with
  | nil => exact hq
  | cons v l ih => exact ih (Relation.ReflTransGen.tail hq ⟨v, rfl⟩)

/-- INTERNAL: Iterate the selected transition identity through a finite prefix. -/
theorem runValueL (hp : Prior) (hi : IsO ι) (hq : f ∈ (translation ι).Q)
    (w : Word P) (i n : ℕ) : propValue f 0 (valuesL w i n) =
      propValue ((translation ι).asDFA.evalFrom f ((w.drop i).take n)) 0
        (boundaryL (w.drop (i+n))) := by
  induction n generalizing f i with
  | zero => rfl
  | succ n ih =>
    rw [valuesL, ← stepValueL hp hi hq, Stream'.take_succ, DFA.evalFrom_cons,
      Stream'.head_drop, Stream'.tail_drop', ih (f := (translation ι).asDFA.step f (w.get i))
        (Relation.ReflTransGen.tail hq ⟨_, rfl⟩),
      show i+1+n = i+n.succ by omega]

/-- INTERNAL: On the actual run the boundary observation eventually gives LTL truth. -/
theorem runTracksL (hp : Prior) (hi : IsO ι) (hq : f ∈ (translation ι).Q)
    (hf : IsO f) (w : Word P) :
    ∃ k, ∀ n ≥ k, propValue ((translation ι).asDFA.evalFrom f (w.take n)) 0
        (boundaryL (w.drop n)) = true ↔ Sat f w 0 := by
  obtain ⟨k, hk⟩ := tracksL hf w 0
  refine ⟨k, fun n hn => ?_⟩
  simpa only [obsL, runValueL hp hi hq, Stream'.drop_zero, zero_add] using hk n hn

omit [Fintype P] in
/-- INTERNAL: A support coordinate is a base with bounded delay. -/
theorem baseL (c : {z // z ∈ support ι}) :
    (∀ d ρ, propValue c.val.1 d ρ = ρ (c.val.1, d)) ∧
    (∀ w : Word P, label c.val.1 = some (boundaryL w c.val) ∨
      ∃ p, c.val.1 = .atom p) ∧ c.val.2 ≤ nextCount ι := by
  obtain ⟨⟨b, d⟩, hc⟩ := c
  simp only [support, List.mem_flatMap, List.mem_eraseDups, List.mem_map,
    List.mem_range, Prod.mk.injEq] at hc
  obtain ⟨z, hz, t, ht, rfl, rfl⟩ := hc
  refine ⟨?_, ?_, by dsimp; omega⟩
  all_goals
    dsimp
    clear ht hc
    induction ι generalizing z <;> simp only [bases, List.mem_append,
      List.mem_cons, List.not_mem_nil] at hz
    all_goals
      (repeat' cases_type Or) <;>
        first | contradiction | solve_by_elim | (subst z; simp [propValue, label, boundaryL, finalLabel])

omit [Fintype P] in
/-- INTERNAL: Delays keep labels and shift the valuation index. -/
theorem delayL (c : {z // z ∈ support ι}) (ρ : Coordinate P → Bool) :
    propValue (delayed c.val.1 c.val.2) 0 ρ = ρ c.val ∧
    label (delayed c.val.1 c.val.2) = label c.val.1 := by
  have h (n d : ℕ) : propValue (delayed c.val.1 n) d ρ = ρ (c.val.1, d+n) ∧
      label (delayed c.val.1 n) = label c.val.1 := by
    induction n generalizing d with
    | zero => exact ⟨(baseL c).1 d ρ, rfl⟩
    | succ n ih =>
      rw [delayed, show d+n.succ = d+1+n by omega, ← (ih (d+1)).1, ← (ih d).2]
      cases delayed c.val.1 n <;> exact ⟨rfl, rfl⟩
  simpa using h c.val.2 0

/-- INTERNAL: Only coordinates actually used by the normal form affect its value. -/
theorem reprCongrL (k : Key (support ι)) (ρ σ : Coordinate P → Bool)
    (h : ∀ c ∈ (support ι).attach.filter (essential k), ρ c.val = σ c.val) :
    propValue (represent k) 0 ρ = propValue (represent k) 0 σ := by
  let cs := (support ι).attach.filter (essential k)
  have row (b : Bool) (r : {z // z ∈ support ι} → Bool) (xs : List {z // z ∈ support ι})
      (hx : ∀ c ∈ xs, ρ c.val = σ c.val) :
      propValue (rowFormula b xs r) 0 ρ = propValue (rowFormula b xs r) 0 σ := by
    induction xs with
    | nil => cases b <;> rfl
    | cons c xs ih =>
      specialize ih (fun z hz => hx z (by simp [hz]))
      unfold rowFormula at ih ⊢
      rw [List.foldr_cons, binValueL, binValueL, ih]
      by_cases e : (r c == b) = true
      · rw [if_pos e, (delayL c ρ).1, (delayL c σ).1, hx c (by simp)]
      · rw [if_neg e, negValueL, negValueL, (delayL c ρ).1, (delayL c σ).1, hx c (by simp)]
  unfold represent
  dsimp only
  split
  · split <;> rfl
  · generalize List.filter (fun r => k r == readOff k) (rows cs) = rs
    induction rs with
    | nil => split <;> rfl
    | cons r rs ih =>
      rw [List.foldr_cons, binValueL, binValueL, ih, row _ r cs h]

/-- INTERNAL: Positive-time endpoints are canonical and remain obligations. -/
def SelectedL (ι q : Formula P) : Prop :=
  q ∈ (translation ι).Q ∧ IsO q ∧ represent (key (support ι) q) = q

/-- INTERNAL: Completed-leaf replacement installs the representative of its own key. -/
theorem selectedStepL (hp : Prior) (hi : IsO ι) (hq : f ∈ (translation ι).Q)
    (v : Letter P) : SelectedL ι ((translation ι).asDFA.step f v) := by
  refine ⟨Relation.ReflTransGen.tail hq ⟨v, rfl⟩, ?_⟩
  change IsO ((mapLeaves (select ι) (rawTr f)).eval v) ∧
    select ι ((mapLeaves (select ι) (rawTr f)).eval v) =
      (mapLeaves (select ι) (rawTr f)).eval v
  rw [evalMapL]
  obtain ⟨_, hs, he, _⟩ := representativesProof hp P ι hi _ ⟨f, hq, leafL _ v⟩
  refine ⟨hs, ?_⟩
  unfold Program.select key
  unfold Program.select key at he
  rw [he]

/-- INTERNAL: Reading a selected state on arbitrary coordinates restricts to its key. -/
theorem restrictL (hs : SelectedL ι f) (ρ : Coordinate P → Bool) :
    propValue f 0 ρ = key (support ι) f (fun c => ρ c.val) := by
  unfold key
  have he := reprCongrL (key (support ι) f) ρ
    (extend (s := support ι) (fun c => ρ c.val)) (by
      intro c _
      simp [extend, c.property])
  rwa [hs.2.2] at he

/-- INTERNAL: The finite key search follows the selected DFA exactly. -/
theorem progressL (hp : Prior) (hi : IsO ι) (hs : SelectedL ι f) (l : List (Letter P)) :
    SelectedL ι ((translation ι).asDFA.evalFrom f l) ∧
    key (support ι) ((translation ι).asDFA.evalFrom f l) =
      l.foldl progress (key (support ι) f) := by
  induction l generalizing f with
  | nil => exact ⟨hs, rfl⟩
  | cons v l ih =>
    have he : key (support ι) ((translation ι).asDFA.step f v) =
        progress (key (support ι) f) v := by
      funext ρ
      change propValue _ 0 (extend ρ) = _
      rw [stepValueL hp hi hs.1, restrictL hs]
      unfold progress
      apply congrArg (key (support ι) f)
      funext c
      obtain ⟨⟨b, _ | d⟩, _⟩ := c <;> rfl
    rw [DFA.evalFrom_cons, List.foldl_cons, ← he]
    exact ih (selectedStepL hp hi hs.1 v)

/-- INTERNAL: The row enumeration contains every total assignment when all inputs occur. -/
theorem rowsL {E : Type u} [DecidableEq E] (xs : List E) (full : ∀ x, x ∈ xs)
    (v : E → Bool) : v ∈ rows xs := by
  suffices ∀ ys : List E, ∃ r ∈ rows ys, ∀ z ∈ ys, r z = v z by
    obtain ⟨r, hr, he⟩ := this xs
    rwa [← show r = v from funext fun z => he z (full z)]
  intro ys
  induction ys with
  | nil => exact ⟨fun _ => false, by simp [rows], by simp⟩
  | cons y ys ih =>
    obtain ⟨r, hr, he⟩ := ih
    refine ⟨Function.update r y (v y), ?_, ?_⟩
    · rw [rows]
      exact List.mem_flatMap.mpr ⟨v y, by cases v y <;> simp,
        List.mem_map.mpr ⟨r, hr, rfl⟩⟩
    · intro z hz
      by_cases h : z = y
      · subst z
        exact Function.update_self _ _ _
      rw [Function.update_of_ne h]
      exact he z ((List.mem_cons.mp hz).resolve_left h)

omit [Fintype P] in
/-- INTERNAL: Exhaustive Boolean comparison reflects actual equality. -/
theorem sameL (k t : Key s) : sameKey k t = true ↔ k = t := by
  rw [sameKey, List.all_eq_true]
  constructor
  · intro h
    exact funext fun r => beq_iff_eq.mp (h r (rowsL _ (List.mem_attach s) r))
  · rintro rfl r _
    exact beq_iff_eq.mpr rfl

/-- INTERNAL: A frontier entry consists of the reached key and a word leading there. -/
abbrev PathL (s : List (Coordinate P)) := Key s × List (Letter P)

omit [Fintype P] in
/-- INTERNAL: Deduplication preserves exactly the fresh destinations and their witnesses. -/
theorem freshL (seen : List (Key s)) (ps : List (PathL s)) :
    (∀ p ∈ freshPaths seen ps, p ∈ ps ∧ p.1 ∉ seen) ∧
    ∀ p ∈ ps, p.1 ∈ seen ∨ p.1 ∈ (freshPaths seen ps).map Prod.fst := by
  let push := fun (acc : List (Key s) × List (PathL s)) (p : PathL s) =>
    if acc.1.any (sameKey p.1) then acc else (p.1 :: acc.1, p :: acc.2)
  have aux (l : List (PathL s)) (ks : List (Key s)) (rs : List (PathL s)) :
      let out := (l.foldl push (ks, rs)).2
      (∀ p ∈ out, p ∈ rs ∨ (p ∈ l ∧ p.1 ∉ ks)) ∧
      (∀ p ∈ l, p.1 ∈ ks ∨ p.1 ∈ out.map Prod.fst) ∧ (∀ p ∈ rs, p ∈ out) := by
    induction l generalizing ks rs with
    | nil => simp
    | cons p l ih =>
      have test : ks.any (sameKey p.1) = true ↔ p.1 ∈ ks := by
        simp [List.any_eq_true, sameL]
      simp only [List.foldl_cons, push, test]
      split
      · specialize ih ks rs
        simp only [List.mem_cons]
        grind
      · specialize ih (p.1 :: ks) (p :: rs)
        simp only [List.mem_cons, List.mem_map] at ih ⊢
        grind
  have h := aux ps seen []
  unfold freshPaths
  simpa only [List.mem_reverse, List.map_reverse, List.not_mem_nil, false_or] using
    And.intro h.1 h.2.1

omit [Fintype P] in
/-- INTERNAL: If there is a positive loop, some discovered state still needs exploration. -/
theorem frontierL (k : Key s) (loop : ∃ l : List (Letter P), l ≠ [] ∧ l.foldl progress k = k)
    (seen : List (Key s)) (front : List (PathL s)) (hk : k ∈ seen)
    (closed : ∀ t ∈ seen, t ∈ front.map Prod.fst ∨
      ∀ v, progress t v ∈ seen ∧ progress t v ≠ k) : front ≠ [] := by
  rintro rfl
  simp only [List.map_nil, List.not_mem_nil, false_or] at closed
  have aux (t : Key s) (ht : t ∈ seen) (l : List (Letter P)) (hl : l ≠ []) :
      l.foldl progress t ≠ k := by
    induction l generalizing t with
    | nil => contradiction
    | cons v l ih =>
      by_cases e : l = []
      · subst l
        exact (closed t ht v).2
      exact ih _ (closed t ht v).1 e
  obtain ⟨l, hl, he⟩ := loop
  exact aux k hk l hl he

omit [Fintype P] in
/-- INTERNAL: A positive return cannot be missed before the key space is exhausted. -/
theorem searchL (alphabet : List (Letter P)) (full : ∀ v, v ∈ alphabet) (k : Key s)
    (loop : ∃ l : List (Letter P), l ≠ [] ∧ l.foldl progress k = k)
    (n : ℕ) (seen : List (Key s)) (front : List (PathL s)) (hk : k ∈ seen)
    (valid : ∀ p ∈ front, p.2.foldl progress k = p.1)
    (closed : ∀ t ∈ seen, t ∈ front.map Prod.fst ∨
      ∀ v, progress t v ∈ seen ∧ progress t v ≠ k)
    (fuel : Fintype.card (Key s) < seen.toFinset.card + n) :
    let l := searchReturn alphabet k n seen front
    l ≠ [] ∧ l.foldl progress k = k := by
  classical
  induction n generalizing seen front with
  | zero =>
    have := Finset.card_le_univ seen.toFinset
    omega
  | succ n ih =>
    let ps := front.flatMap fun p => alphabet.map fun v => (progress p.1 v, p.2 ++ [v])
    have vp (p : PathL s) (h : p ∈ ps) : p.2 ≠ [] ∧ p.2.foldl progress k = p.1 := by
      obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      simp [List.foldl_append, valid q hq]
    have unfoldSearch : searchReturn alphabet k (n+1) seen front =
        match ps.find? (fun p => sameKey k p.1) with
        | some p => p.2
        | none => searchReturn alphabet k n ((freshPaths seen ps).map Prod.fst ++ seen)
            (freshPaths seen ps) := by
      have hn := frontierL k loop seen front hk closed
      cases front with
      | nil => contradiction
      | cons => rfl
    dsimp only
    rw [unfoldSearch]
    split
    · rename_i p he
      exact ⟨(vp p (List.mem_of_find?_eq_some he)).1,
        (vp p (List.mem_of_find?_eq_some he)).2.trans ((sameL _ _).mp (List.find?_some (p := fun p : PathL s => sameKey k p.1) he)).symm⟩
    · rename_i he
      let fs := freshPaths seen ps
      let more := fs.map Prod.fst ++ seen
      have hm : k ∈ more := List.mem_append_right _ hk
      have next : ∀ t ∈ more, t ∈ fs.map Prod.fst ∨
          ∀ v, progress t v ∈ more ∧ progress t v ≠ k := by
        intro t ht
        rcases List.mem_append.mp ht with hf | hs
        · exact .inl hf
        right
        intro v
        rcases closed t hs with hp | ho
        · obtain ⟨p, hfront, rfl⟩ := List.mem_map.mp hp
          have ht' : (progress p.1 v, p.2 ++ [v]) ∈ ps :=
            List.mem_flatMap.mpr ⟨p, hfront, List.mem_map.mpr ⟨v, full v, rfl⟩⟩
          exact ⟨List.mem_append.mpr ((freshL seen ps).2 _ ht').symm,
            fun e => (List.find?_eq_none.mp he _ ht') ((sameL _ _).mpr e.symm)⟩
        exact ⟨List.mem_append_right _ (ho v).1, (ho v).2⟩
      apply ih more fs hm (fun p h => (vp p ((freshL seen ps).1 p h).1).2) next
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil fs (frontierL k loop more fs hm next)
      have strict : seen.toFinset ⊂ more.toFinset := by
        constructor
        · intro t ht
          exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp ht))
        · intro sub
          apply ((freshL seen ps).1 p hp).2
          exact List.mem_toFinset.mp (sub (List.mem_toFinset.mpr
            (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))))
      have := Finset.card_lt_card strict
      omega

/-- INTERNAL: The prescribed search fuel suffices even with repeated coordinates. -/
theorem returnL (k : Key s)
    (loop : ∃ l : List (Letter P), l ≠ [] ∧ l.foldl progress k = k) :
    returnWord k ≠ [] ∧ (returnWord k).foldl progress k = k := by
  classical
  unfold returnWord
  refine searchL _ (fun v => rowsL _ (by intro z; simp) v) k loop _ _ _ (by simp)
    (by simp) (by simp) ?_
  have hcard : Fintype.card {c // c ∈ s} ≤ s.length := by
    rw [Fintype.card_of_subtype s.toFinset (by intro c; simp)]
    exact List.toFinset_card_le _
  have bound : Fintype.card (Key s) ≤ 2 ^ (2 ^ s.length) := by
    unfold Key
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hcard)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.card_singleton]
  omega

/-- INTERNAL: Return search yields a genuine loop of the selected automaton. -/
theorem selectedReturnL (hp : Prior) (hi : IsO ι) (hs : SelectedL ι f)
    (loop : ∃ l : List (Letter P), l ≠ [] ∧ (translation ι).asDFA.evalFrom f l = f) :
    let l := returnWord (key (support ι) f)
    l ≠ [] ∧ (translation ι).asDFA.evalFrom f l = f := by
  obtain ⟨l, hl, he⟩ := loop
  have hk := (progressL hp hi hs l).2
  rw [he] at hk
  obtain ⟨hn, hr⟩ := returnL _ ⟨l, hl, hk.symm⟩
  obtain ⟨hsel, hv⟩ := progressL hp hi hs (returnWord (key (support ι) f))
  exact ⟨hn, hsel.2.2.symm.trans ((congrArg represent (hv.trans hr)).trans hs.2.2)⟩

omit [Fintype P] [LinearOrder P] in
/-- INTERNAL: A matching nonconstant literal can join a matching row. Only the
empty row may be a neutral constant, which the fold removes. -/
theorem rowJoinL (op : BoolOp) (d : Bool) (x y : Formula P)
    (ho : op = if d then .conj else .disj) (xf : x ≠ .ff) (xt : x ≠ .tt)
    (hx : label x = none ∨ label x = some d) (hy : label y = none ∨ label y = some d) :
    let z := foldBin op x y
    (label z = none ∨ label z = some d) ∧
    (label x = some d ∨ (label y = some d ∧ y ≠ .ff ∧ y ≠ .tt) →
      label z = some d ∧ z ≠ .ff ∧ z ≠ .tt) := by
  dsimp only
  unfold foldBin
  split <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at ho <;>
    try contradiction
  all_goals
    subst_vars
    simp only [label] at *
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp_all [combineStatus, boolean]

omit [Fintype P] [LinearOrder P] in
/-- INTERNAL: A matching row forces the outer fold's label. -/
theorem outerJoinL (op : BoolOp) (d : Bool) (x y : Formula P)
    (ho : op = if d then .disj else .conj)
    (h : label x = some d ∨ label y = some d) : label (foldBin op x y) = some d := by
  unfold foldBin
  split <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at ho <;>
    try contradiction
  all_goals
    subst_vars
    simp only [label] at *
  all_goals
    rcases h with h | h <;> simp_all
  all_goals
    cases ex : label x <;> cases ey : label y <;> simp_all [combineStatus, boolean]

omit [Fintype P] in
/-- INTERNAL: On a matching row every known literal has the row polarity. -/
theorem literalL (c : {z // z ∈ support ι}) (w : Word P) (d t : Bool)
    (h : t = boundaryL w c.val) :
    let x := delayed c.val.1 c.val.2
    let y := if t == d then x else foldNeg x
    y ≠ .ff ∧ y ≠ .tt ∧ (label y = none ∨ label y = some d) ∧
      (label c.val.1 ≠ none → label y = some d) := by
  let x := delayed c.val.1 c.val.2
  have xf : x ≠ .ff := by
    intro e
    have ht : propValue x 0 (fun _ => true) = true := (delayL c _).1
    rw [e] at ht
    contradiction
  have xt : x ≠ .tt := by
    intro e
    have ht : propValue x 0 (fun _ => false) = false := (delayL c _).1
    rw [e] at ht
    contradiction
  have hn : foldNeg x = .neg x := by
    have aux (q : Formula P) (hf : q ≠ .ff) (ht : q ≠ .tt) : foldNeg q = .neg q := by
      cases q <;> first | contradiction | rfl
    exact aux x xf xt
  have hl : label x = label c.val.1 := (delayL c (boundaryL w)).2
  have hk : label c.val.1 = some t ∨ label c.val.1 = none := by
    rw [h]
    rcases (baseL c).2.1 w with e | ⟨p, e⟩
    · exact .inl e
    exact .inr (by rw [e]; rfl)
  dsimp only
  unfold x at *
  cases d <;> cases t <;> rcases hk with hk | hk <;> simp [xf, xt, hn, label, hl, hk]

omit [Fintype P] in
/-- INTERNAL: A matching row with a temporal literal has known status. -/
theorem rowLabelL (cs : List {z // z ∈ support ι}) (w : Word P) (d : Bool)
    (r : {z // z ∈ support ι} → Bool)
    (h : propValue (rowFormula d cs r) 0 (boundaryL w) = d) :
    let z := rowFormula d cs r
    (label z = none ∨ label z = some d) ∧
    ((∃ c ∈ cs, label c.val.1 ≠ none) → label z = some d ∧ z ≠ .ff ∧ z ≠ .tt) := by
  induction cs with
  | nil => cases d <;> simp [rowFormula, label]
  | cons c cs ih =>
    let x := delayed c.val.1 c.val.2
    let y := if r c == d then x else foldNeg x
    let z := rowFormula d cs r
    change propValue (foldBin (if d then .conj else .disj) y z) 0 (boundaryL w) = d at h
    rw [binValueL] at h
    have pair : propValue y 0 (boundaryL w) = d ∧ propValue z 0 (boundaryL w) = d := by
      cases d <;> simpa only [↓reduceIte, Bool.false_eq_true, boolean, Bool.and_eq_true,
        Bool.or_eq_false_iff] using h
    have he : r c = boundaryL w c.val := by
      have hl := pair.1
      unfold y x at hl
      cases d <;> cases er : r c <;>
        simp [er, negValueL, (delayL c (boundaryL w)).1] at hl ⊢ <;> exact hl
    obtain ⟨hf, ht, hd, hp⟩ := literalL c w d (r c) he
    obtain ⟨hz, hu⟩ := ih pair.2
    obtain ⟨hk, hm⟩ := rowJoinL _ d y z rfl hf ht hd hz
    refine ⟨hk, ?_⟩
    rintro ⟨b, hb, hl⟩
    apply hm
    rcases List.mem_cons.mp hb with rfl | ht
    · exact .inl (hp hl)
    exact .inr (hu ⟨b, ht, hl⟩)

omit [Fintype P] in
/-- INTERNAL: DNF truth or CNF falsity supplies a row forcing the label. -/
theorem outerLabelL (cs : List {z // z ∈ support ι}) (w : Word P) (d : Bool)
    (rs : List ({z // z ∈ support ι} → Bool)) (hk : ∃ c ∈ cs, label c.val.1 ≠ none) :
    let z := rs.foldr (fun r rest =>
      foldBin (if d then .disj else .conj) (rowFormula d cs r) rest)
      (if d then .ff else .tt)
    propValue z 0 (boundaryL w) = d → label z = some d := by
  induction rs with
  | nil => cases d <;> simp [propValue]
  | cons r rs ih =>
    dsimp only [List.foldr_cons] at *
    intro h
    rw [binValueL] at h
    apply outerJoinL _ d _ _ rfl
    have aux (x y : Bool) (h : boolean (if d then .disj else .conj) x y = d) :
        x = d ∨ y = d := by
      cases d <;> cases x <;> cases y <;> simp [boolean] at *
    rcases aux _ _ h with e | e
    · exact .inl (((rowLabelL cs w d r e).2 hk).1)
    exact .inr (ih e)

/-- INTERNAL: The substitution for a whole finite word. -/
def blockL (l : List (Letter P)) (ρ : Coordinate P → Bool) : Coordinate P → Bool :=
  l.foldr substL ρ

/-- INTERNAL: Read a whole block on the actual DFA, retaining arbitrary end valuations. -/
theorem blockValueL (hp : Prior) (hi : IsO ι) (hq : f ∈ (translation ι).Q)
    (l : List (Letter P)) (ρ : Coordinate P → Bool) :
    propValue ((translation ι).asDFA.evalFrom f l) 0 ρ = propValue f 0 (blockL l ρ) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    rw [DFA.evalFrom_cons, ih (f := (translation ι).asDFA.step f v)
      (Relation.ReflTransGen.tail hq ⟨v, rfl⟩), stepValueL hp hi hq]
    rfl

omit [Fintype P] in
/-- INTERNAL: A block outlasting an atom's delay fixes its value. -/
theorem atomBlockL (l : List (Letter P)) (ρ σ : Coordinate P → Bool)
    (p : P) (d : ℕ) (h : d < l.length) :
    blockL l ρ (.atom p, d) = blockL l σ (.atom p, d) := by
  induction l generalizing d with
  | nil => simp at h
  | cons v l ih =>
    cases d with
    | zero => cases e : v p <;> simp [blockL, substL, rawTr, MTBDD.eval, e, propValue]
    | succ d => exact ih d (Nat.lt_of_succ_lt_succ h)

/-- INTERNAL: A selected state with a long loop either has a known essential
coordinate or its key is constant. -/
theorem cyclicLabelL (hp : Prior) (hi : IsO ι) (hs : SelectedL ι f)
    (l : List (Letter P)) (hl : nextCount ι < l.length)
    (he : (translation ι).asDFA.evalFrom f l = f) :
    finalLabel f = readOff (key (support ι) f) := by
  let k := key (support ι) f
  let w := returnStream (returnWord k)
  have hv : propValue f 0 (boundaryL w) = readOff k := by
    rw [restrictL hs]
    apply congrArg k
    funext c
    obtain ⟨⟨b, d⟩, _⟩ := c
    cases b <;> rfl
  have hlab : label (represent k) = some (readOff k) := by
    by_cases ht : ∃ c ∈ (support ι).attach.filter (essential k), label c.val.1 ≠ none
    · have hrep : propValue (represent k) 0 (boundaryL w) = readOff k := by
        rw [show represent k = f from hs.2.2, hv]
      unfold represent at hrep ⊢
      dsimp only at hrep ⊢
      split at hrep
      · rename_i hem
        rw [List.isEmpty_iff.mp hem] at ht
        simp at ht
      · rename_i hne
        rw [if_neg hne]
        exact outerLabelL _ w _ _ ht hrep
    · have const (ρ σ : {z // z ∈ support ι} → Bool) : k ρ = k σ := by
        change propValue f 0 (extend ρ) = propValue f 0 (extend σ)
        have hb (τ : Coordinate P → Bool) := blockValueL hp hi hs.1 l τ
        rw [he] at hb
        rw [hb, hb (extend σ)]
        have hc := reprCongrL k (blockL l (extend ρ)) (blockL l (extend σ))
        rw [show represent k = f from hs.2.2] at hc
        apply hc
        intro c h
        rcases (baseL c).2.1 w with hknown | ⟨p, hbase⟩
        · exact (ht ⟨c, h, by rw [hknown]; simp⟩).elim
        have hat := atomBlockL l (extend ρ) (extend σ) p c.val.2
          (lt_of_le_of_lt (baseL c).2.2 hl)
        rw [← hbase] at hat
        exact hat
      have hem : (support ι).attach.filter (essential k) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro c hc
        obtain ⟨r, _, hne⟩ := List.any_eq_true.mp (List.mem_filter.mp hc).2
        exact bne_iff_ne.mp hne (const _ _)
      have ha : readOff k = k (fun _ => false) := const _ _
      unfold represent
      rw [hem, ha]
      cases k (fun _ => false) <;> rfl
  rw [show represent k = f from hs.2.2] at hlab
  unfold finalLabel
  rw [hlab]
  change (some (readOff k) == some true) = readOff k
  cases readOff k <;> rfl

open Stream'

/-- INTERNAL: A selected state's boundary test only reads a bounded prefix. -/
theorem prefixL (hs : SelectedL ι f) (l : List (Letter P)) (hl : nextCount ι < l.length)
    (w z : Word P) :
    propValue f 0 (boundaryL (l ++ₛ w)) = propValue f 0 (boundaryL (l ++ₛ z)) := by
  rw [restrictL hs, restrictL hs]
  apply congrArg (key (support ι) f)
  funext c
  have hn := lt_of_le_of_lt (baseL c).2.2 hl
  obtain ⟨⟨b, d⟩, hc⟩ := c
  change d < l.length at hn
  cases b <;> first | rfl | simp only [boundaryL, get_append_left d l _ hn]

omit [LinearOrder P] [Fintype P] in
/-- INTERNAL: Split a stream at the end of a finite block. -/
theorem cutL (l : List (Letter P)) (w : Word P) :
    (l ++ₛ w).take l.length = l := by
  rw [take_append_of_le_length _ _ _ le_rfl, List.take_length]

/-- INTERNAL: A periodic loop returns at arbitrarily large positions with the same suffix. -/
theorem repeatL (l : List (Letter P)) (hn : l ≠ [])
    (he : (translation ι).asDFA.evalFrom f l = f)
    (w : Word P) (hw : w = l ++ₛ w) (k : ℕ) :
    ∃ n ≥ k, (translation ι).asDFA.evalFrom f (w.take n) = f ∧ w.drop n = w := by
  have ht : w.take l.length = l := (congrArg (fun t : Word P => t.take l.length) hw).trans
    (cutL l w)
  have hd : w.drop l.length = w := (congrArg (fun t : Word P => t.drop l.length) hw).trans
    (drop_append_stream l w)
  induction k with
  | zero => exact ⟨0, le_rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn', hr, hs⟩ := ih
    have : 0 < l.length := List.length_pos_of_ne_nil hn
    refine ⟨n+l.length, by omega, ?_, ?_⟩
    · rw [take_add, DFA.evalFrom_of_append, hr, hs, ht, he]
    · rw [← drop_drop, hs, hd]

/-- INTERNAL: Compare two possible long return blocks by alternating them.
Convergence on the resulting periodic word forces both observations to agree.
TEXLINE: main.tex:1215-1230 -/
theorem loopAgreementL (hp : Prior) (hi : IsO ι) (hs : SelectedL ι f)
    (l r : List (Letter P)) (hl : nextCount ι < l.length) (hr : nextCount ι < r.length)
    (el : (translation ι).asDFA.evalFrom f l = f)
    (er : (translation ι).asDFA.evalFrom f r = f)
    (w z : Word P) :
    propValue f 0 (boundaryL (l ++ₛ w)) = propValue f 0 (boundaryL (r ++ₛ z)) := by
  have hn : l ++ r ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_append, List.length_nil] at this
    omega
  let t := Stream'.cycle (l ++ r) hn
  have ht : t = (l ++ r) ++ₛ t := cycle_eq _ hn
  have he : (translation ι).asDFA.evalFrom f (l ++ r) = f := by
    rw [DFA.evalFrom_of_append, el, er]
  obtain ⟨k, hk⟩ := runTracksL hp hi hs.1 hs.2.1 t
  obtain ⟨n, hnk, hrun, hdrop⟩ := repeatL _ hn he t ht k
  have first := hk n hnk
  have second := hk (n+l.length) (by omega)
  rw [hrun, hdrop] at first
  rw [append_append_stream] at ht
  rw [take_add, DFA.evalFrom_of_append, hrun, ← drop_drop, hdrop,
    ht, cutL, el, drop_append_stream, ← ht] at second
  rw [prefixL hs l hl w (r ++ₛ t), ← ht, prefixL hs r hr z t]
  exact Bool.eq_iff_iff.mpr (first.trans second.symm)

/-- INTERNAL: At a sufficiently long actual return the syntax label agrees with
the observation on the actual suffix, including all delayed atoms. -/
theorem returnLabelL (hp : Prior) (hi : IsO ι) (hs : SelectedL ι f)
    (w : Word P) (n : ℕ) (hn : nextCount ι < n)
    (he : (translation ι).asDFA.evalFrom f (w.take n) = f) :
    finalLabel f = propValue f 0 (boundaryL w) := by
  have hl : nextCount ι < (w.take n).length := by rwa [length_take]
  have hpos : w.take n ≠ [] := by
    intro h
    rw [h, List.length_nil] at hl
    omega
  let k := key (support ι) f
  let r := returnWord k
  let z := returnStream r
  obtain ⟨hr, er⟩ := selectedReturnL hp hi hs ⟨w.take n, hpos, he⟩
  have hz : z = r ++ₛ z := by
    unfold z returnStream
    erw [dite_eq_right (show r ≠ [] from hr)]
    exact cycle_eq r hr
  obtain ⟨m, hm, em, _⟩ := repeatL r hr er z hz (nextCount ι + 1)
  have hlen : nextCount ι < (z.take m).length := by rw [length_take]; omega
  have ha := loopAgreementL hp hi hs (w.take n) (z.take m) hl hlen he em (w.drop n) (z.drop m)
  rw [append_take_drop, append_take_drop] at ha
  rw [cyclicLabelL hp hi hs _ hl he, ha, restrictL hs]
  apply congrArg k
  funext c
  obtain ⟨⟨b, d⟩, _⟩ := c
  cases b <;> rfl

open Filter

/-- INTERNAL: Eventually every visited finite key returns arbitrarily late. -/
theorem lateL {E : Type u} [Finite E] (x : ℕ → E) :
    ∃ k, ∀ n ≥ k, ∀ b, ∃ m ≥ b, x m = x n := by
  have h : ∀ᶠ n in atTop, ∀ t, x n = t → ∀ b, ∃ m ≥ b, x m = t := by
    apply eventually_all.mpr
    intro t
    by_cases ht : ∀ b, ∃ m ≥ b, x m = t
    · exact Eventually.of_forall fun _ _ => ht
    obtain ⟨b, hb⟩ := not_forall.mp ht
    exact eventually_atTop.mpr ⟨b, fun n hn he => (hb ⟨n, hn, he⟩).elim⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact ⟨k, fun n hn => hk n hn _ rfl⟩

/-- INTERNAL: The selected run's labels stabilize to the truth of the original formula.
TEXLINE: main.tex:658-666 -/
theorem settlesL (hp : Prior) (hi : IsO ι) (w : Word P) :
    let D := translation ι
    ∃ K : ℕ, ∀ n ≥ K, D.acc (D.asDFA.eval (w.take n)) = true ↔ Sat ι w 0 := by
  let D := translation ι
  let q := fun n => D.asDFA.eval (w.take n)
  have h0 : ι ∈ D.Q := Relation.ReflTransGen.refl
  have sel (n : ℕ) (hn : 0 < n) : SelectedL ι (q n) := by
    cases n with
    | zero => omega
    | succ n =>
      unfold q
      rw [take_succ', DFA.eval_append_singleton]
      exact selectedStepL hp hi (reachL h0 (w.take n)) (w.get n)
  obtain ⟨k, hk⟩ := runTracksL hp hi h0 hi w
  obtain ⟨b, hb⟩ := lateL (fun n => key (support ι) (q n))
  refine ⟨max k b + 1, fun n hn => ?_⟩
  have sn := sel n (by omega)
  obtain ⟨m, hm, hkey⟩ := hb n (by omega) (n + nextCount ι + 1)
  have sm := sel m (by omega)
  have hq : q m = q n := sm.2.2.symm.trans ((congrArg represent hkey).trans sn.2.2)
  have he : D.asDFA.evalFrom (q n) ((w.drop n).take (m-n)) = q n := by
    unfold q at *
    unfold DFA.eval at *
    rw [← DFA.evalFrom_of_append, ← take_add, show n+(m-n) = m by omega, hq]
  change finalLabel (q n) = true ↔ Sat ι w 0
  rw [returnLabelL hp hi sn (w.drop n) (m-n) (by omega) he]
  exact hk n (by omega)

end Formalization31DuretlutzCav26Ltl.Analysis.LanguageRun

/-- PAPER: main.tex:658-666. Language equality for the chosen completion.
Proof-side owner for `Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_language`; its statement is fixed by the proof charter. -/
theorem Formalization31DuretlutzCav26Ltl.Analysis.languageProof (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    formulaLang ι = autLang (Program.translation ι) := by
  apply Set.ext
  intro w
  let D := Program.translation ι
  change Sat ι w 0 ↔ ∀ N : ℕ, ∃ n ≥ N, D.acc (D.asDFA.eval (w.take n)) = true
  suffices ∃ K : ℕ, ∀ n ≥ K, D.acc (D.asDFA.eval (w.take n)) = true ↔ Sat ι w 0 by
    obtain ⟨K, hk⟩ := this
    constructor
    · exact fun h N => ⟨max N K, le_max_left _ _, (hk _ (le_max_right _ _)).mpr h⟩
    · intro h
      obtain ⟨n, hn, ha⟩ := h K
      exact (hk n hn).mp ha
  exact LanguageRun.settlesL hprior hι w

/-! ### Run record

* Derived Büchi language equality from eventual agreement along the selected run.
* Compared return blocks using periodic convergence to avoid assuming label invariance.
* Used the mutual fragment recursor after structural recursion failed on negation.
* Explicit Boolean cases resolved the different simplifications of a false conjunction.
-/
