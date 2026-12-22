import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A lower bound on full-saturation witnesses

The assertion from sections/saturation.tex:14–18 is retained below. Its full-mode
length bound is contradicted by `full_witness_proof_false`. The proof uses only the
semantics of the original tables. It implies no time lower bound for a decision.

In appendix/saturation.tex:125 a shift is followed by reuse of the same progress
automaton. Full eligibility does not imply this return. In the binary family below,
each 1 advances a phase modulo a prime p. Each gap ending at a 1 must be a multiple
of the modulus at its entry phase. Acceptance requires a marker, a phase return,
and a successful cyclic gap check, including the gap across the cut.

For a rejected period with an accepted power, its phase change is nonzero.
Rotating the power by whole copies therefore tests the same gap at every phase.
For degree e we use 3e + 1 pairwise coprime moduli, each at least p and bounded by
a constant depending on e times p. Their product bounds the rejected period from
below, while the progress tables have size at most a constant times p³.
`FullGap.counterexample` gives the strict lower bound for arbitrary coefficients
and degrees over the fixed alphabet `Fin 2`.

The empty structure `Prior` has inhabitant `Prior.mk`. The theorem
`full_witness_with_prior_false` refutes the entire parameterized statement by
specializing it to this inhabitant and applying `full_witness_proof_false`. The same
obstruction applies to `formalization69bohnicalp25automa_main_proof` since its
third conjunct at `.full` supplies that bound with the same B and e for all F.
-/

namespace Formalization69BohnIcalp25Automa.Analysis.FullGap
noncomputable section
set_option autoImplicit false
variable {p : ℕ} (d : ZMod p → ℕ)

/-! ## Cyclic gap checks -/

/-- INTERNAL: Phase reached after reading the markers. -/
def phase (q : ZMod p) (w : List (Fin 2)) := q + (w.count 1 : ZMod p)

/-- INTERNAL: Concatenation composes phase changes. -/
theorem phase_append (q : ZMod p) (x y : List (Fin 2)) :
    phase q (x ++ y) = phase (phase q x) y := by
  simp [phase, List.count_append, add_assoc]

/-- INTERNAL: A marker checks the gap ending there, then resets the counter. -/
def Path (q : ZMod p) : List (Fin 2) → ℕ → ℕ → Prop
  | [], i, j => i % d q = j % d q
  | a :: w, i, j => if a = 1 then
      (i + 1) % d q = 0 ∧ Path (q + 1) w 0 j
    else Path q w (i + 1) j

/-- INTERNAL: Only the residue at the entry phase affects the run. -/
theorem input_eq (q : ZMod p) (w : List (Fin 2)) {i i' : ℕ}
    (h : i % d q = i' % d q) (j : ℕ) :
    Path d q w i j ↔ Path d q w i' j := by
  induction w generalizing q i i' with
  | nil => simp only [Path, h]
  | cons a w ih =>
    have hs : (i + 1) % d q = (i'+1) % d q := by
      rw [← Nat.mod_add_mod i, h, Nat.mod_add_mod]
    simp only [Path, hs, ih q hs]

/-- INTERNAL: Cut a gap check at any letter, carrying the current residue across it. -/
theorem path_append (q : ZMod p) (x y : List (Fin 2)) (i j : ℕ) :
    Path d q (x ++ y) i j ↔ ∃ k, Path d q x i k ∧ Path d (phase q x) y k j := by
  induction x generalizing q i with
  | nil =>
    simp only [List.nil_append, phase, List.count_nil, Nat.cast_zero, add_zero, Path]
    exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨k, hk, h⟩ => (input_eq d q y hk j).mpr h⟩
  | cons a x ih =>
    fin_cases a <;> simp [Path, ih, phase, add_assoc, add_comm, and_assoc, exists_and_left]

/-- INTERNAL: Closing the counter identifies the last and first parts of the wrap gap. -/
def Loop (q : ZMod p) (x : List (Fin 2)) :=
  1 ∈ x ∧ phase q x = q ∧ ∃ i, Path d q x i i

/-- INTERNAL: Moving a cut across a marker changes the entry phase by one.
TEXLINE: appendix/saturation.tex:50 -/
theorem rotate (q : ZMod p) (x y : List (Fin 2)) :
    Loop d q (x ++ y) ↔ Loop d (phase q x) (y ++ x) := by
  have he : phase (phase q x) (y ++ x) = phase q x ↔ phase q (x ++ y) = q := by
    simp [phase, List.count_append, add_assoc, add_comm, add_left_comm]
  unfold Loop
  rw [he, List.mem_append, List.mem_append, or_comm, phase_append]
  refine and_congr_right fun _ => and_congr_right fun hp => ?_
  simp only [path_append, hp]
  exact ⟨fun ⟨i, j, h, g⟩ => ⟨j, i, g, h⟩, fun ⟨i, j, h, g⟩ => ⟨j, i, g, h⟩⟩

/-- INTERNAL: A marked word determines both the first test and the final residue.
Their combined gap is positive and at most one period long. -/
theorem ends (w : List (Fin 2)) (hm : 1 ∈ w) :
    ∃ a b : ℕ, 0 < a ∧ b + a ≤ w.length ∧
      ∀ q i j, Path d q w i j →
        (i + a) % d q = 0 ∧ j % d (phase q w) = b % d (phase q w) := by
  induction w with
  | nil => simp at hm
  | cons c w ih =>
    by_cases h : 1 ∈ w
    · obtain ⟨a, b, ha, hb, H⟩ := ih h
      fin_cases c
      · refine ⟨a + 1, b, by omega, by simp only [List.length_cons]; omega, ?_⟩
        intro q i j hj
        have ht := H q (i + 1) j (by simpa [Path] using hj)
        simpa [phase, add_assoc, add_comm, add_left_comm] using ht
      · refine ⟨1, b, by omega, by simp only [List.length_cons]; omega, ?_⟩
        intro q i j hj
        simp [Path] at hj
        refine ⟨hj.1, ?_⟩
        simpa [phase, add_assoc, add_comm, add_left_comm] using (H (q + 1) 0 j hj.2).2
    · have hc : c = 1 := (List.mem_cons.mp hm).resolve_right h |>.symm
      subst c
      refine ⟨1, w.length, by omega, le_rfl, ?_⟩
      intro q i j hj
      simp [Path] at hj
      refine ⟨hj.1, ?_⟩
      have hz : ∀ (u : List (Fin 2)), 1 ∉ u → ∀ k, Path d (q + 1) u k j →
          j % d (q + 1) = (k + u.length) % d (q + 1) := by
        intro u
        induction u with
        | nil => exact fun _ k hk => Eq.symm hk
        | cons x xs ih' =>
          intro hx k hk
          simp only [List.mem_cons, not_or] at hx
          rw [Path, ite_eq_right (Ne.symm hx.1)] at hk
          simpa [add_assoc, add_comm, add_left_comm] using ih' hx.2 (k + 1) hk
      simpa [phase, List.count_eq_zero_of_not_mem h] using hz w h 0 hj.2

/-- INTERNAL: A finite power, with the zero power used only for recursion. -/
def copies (w : List (Fin 2)) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => w ++ copies w n

/-- INTERNAL: A block commutes with its copies. -/
theorem copies_snoc (w : List (Fin 2)) (n : ℕ) :
    copies w (n + 1) = copies w n ++ w := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change w ++ copies w (n + 1) = copies w (n + 1) ++ w
    conv => lhs; rw [ih, ← List.append_assoc]
    rfl

/-- INTERNAL: Count symbols in a finite power. -/
theorem copies_length (w : List (Fin 2)) (n : ℕ) :
    (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, add_comm]

/-- INTERNAL: A closed path can be traversed any number of times. -/
theorem repeat_loop {q : ZMod p} {w : List (Fin 2)} (h : Loop d q w) (n : ℕ) :
    Loop d q (copies w (n + 1)) := by
  obtain ⟨hm, hq, i, hi⟩ := h
  have aux (k : ℕ) : phase q (copies w k) = q ∧ Path d q (copies w k) i i := by
    induction k with
    | zero => simp [phase, copies, Path]
    | succ k ih =>
      rw [copies, phase_append, path_append, hq]
      exact ⟨ih.1, i, hi, ih.2⟩
  exact ⟨by rw [copies]; exact List.mem_append_left _ hm, (aux _).1, i, (aux _).2⟩

/-- INTERNAL: Reading two consecutive copies tests the intervening wrap gap. -/
theorem adjacent {q : ZMod p} {w : List (Fin 2)} {n : ℕ}
    (h : Loop d q (copies w (n + 1))) :
    ∃ i j k, Path d q w i j ∧ Path d (phase q w) w j k := by
  obtain ⟨_, _, i, hi⟩ := repeat_loop d h 1
  change Path d q (copies w (n + 1) ++ (copies w (n + 1) ++ [])) i i at hi
  rw [List.append_nil, copies, List.append_assoc, path_append] at hi
  obtain ⟨j, hj, hrest⟩ := hi
  refine ⟨i, j, ?_⟩
  rw [← List.append_assoc, ← copies_snoc, copies, List.append_assoc, path_append] at hrest
  exact ⟨_, hj, hrest.choose_spec.1⟩

/-- INTERNAL: A rejected base of a closed power has nonzero phase change.
Its copies therefore expose the same gap to every modulus. -/
theorem gap [Fact p.Prime] {q : ZMod p} {w : List (Fin 2)} {n : ℕ}
    (h : Loop d q (copies w (n + 1))) (hr : ¬ Loop d q w) :
    ∃ l : ℕ, 0 < l ∧ l ≤ w.length ∧ ∀ t, d t ∣ l := by
  have hm : 1 ∈ w := by
    by_contra hn
    have aux (k : ℕ) : 1 ∉ copies w k := by
      induction k with
      | zero => simp [copies]
      | succ k ih => simp [copies, hn, ih]
    exact aux _ h.1
  obtain ⟨a, b, ha, hb, H⟩ := ends d w hm
  let c : ZMod p := w.count 1
  have hc : c ≠ 0 := by
    intro hz
    have he : phase q w = q := add_eq_left.mpr hz
    obtain ⟨i, j, k, h₁, h₂⟩ := adjacent d h
    rw [he] at h₂
    have hj := (H q i j h₁).2
    have hk := (H q j k h₂).2
    rw [he] at hj hk
    apply hr
    refine ⟨hm, he, j, ?_⟩
    have hv := (path_append d q w [] j j).mpr ⟨k, h₂, by rw [he]; exact hk.trans hj.symm⟩
    simpa using hv
  have shift (m : ℕ) : Loop d (q + (m : ZMod p) * c) (copies w (n + 1)) := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [copies] at ih
      have ht := (rotate d _ _ _).mp ih
      rw [← copies_snoc] at ht
      simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc, phase, c] using ht
  refine ⟨b + a, by omega, hb, fun t => ?_⟩
  obtain ⟨m, hm'⟩ := ZMod.natCast_zmod_surjective ((t-q-c)/c)
  obtain ⟨i, j, k, h₁, h₂⟩ := adjacent d (shift m)
  have he : phase (q + (m : ZMod p) * c) w = t := by
    change q + (m : ZMod p) * c + c = t
    rw [hm', div_mul_cancel₀ _ hc]
    ring
  have hj := (H _ i j h₁).2
  rw [he] at hj h₂
  exact Nat.dvd_of_mod_eq_zero (by
    rw [← Nat.mod_add_mod b, ← hj, Nat.mod_add_mod, (H _ j k h₂).1])

/-! ## Equal streams and common powers -/

/-- INTERNAL: Unfold one cycle using the corecursor in the project's stream model. -/
theorem cycle_unroll (w : List (Fin 2)) (hw : w ≠ []) :
    Stream'.cycle w hw = w ++ₛ Stream'.cycle w hw := by
  have step {α : Type} (f : α → Fin 2) (g : α → α) (a : α) :
      Stream'.corec f g a = Stream'.cons (f a) (Stream'.corec f g (g a)) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change f (Stream'.iterate g a (n + 1)) = f (Stream'.iterate g (g a) n)
      congr 1
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg g ih
  obtain _ | ⟨a, l⟩ := w
  · contradiction
  have loop (v : List (Fin 2)) (b : Fin 2) :
      Stream'.corec Stream'.cycleF Stream'.cycleG (b, v, a, l) =
        (b :: v) ++ₛ Stream'.cycle (a :: l) (by simp) := by
    induction v generalizing b with
    | nil => rw [step]; rfl
    | cons c v ih =>
      rw [step]
      exact congrArg (Stream'.cons b) (ih c)
  exact loop l a

/-- INTERNAL: Concatenate finite prefixes before an infinite tail. -/
theorem join (x y : List (Fin 2)) (s : Stream' (Fin 2)) :
    (x ++ y) ++ₛ s = x ++ₛ (y ++ₛ s) := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (Stream'.cons a) ih

/-- INTERNAL: Cancel equal-length prefixes and recover their symbols. -/
theorem strip {x y : List (Fin 2)} {s t : Stream' (Fin 2)}
    (h : x ++ₛ s = y ++ₛ t) (hl : x.length = y.length) : x = y ∧ s = t := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Stream'.appendStream']
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      have he : a = b := congrArg Stream'.head h
      have ht : x ++ₛ s = y ++ₛ t := congrArg Stream'.tail h
      obtain ⟨rfl, rfl⟩ := ih ht (Nat.succ.inj hl)
      exact ⟨by rw [he], rfl⟩

/-- INTERNAL: A periodic tail starts with arbitrarily many whole copies. -/
theorem extend {x : List (Fin 2)} {s : Stream' (Fin 2)}
    (h : s = x ++ₛ s) (n : ℕ) : s = copies x n ++ₛ s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies, join]
    exact h.trans (congrArg (Stream'.appendStream' x) ih)

/-- INTERNAL: Whole positive powers give the same stream. -/
theorem cycle_unique {x : List (Fin 2)} (hx : x ≠ []) {s : Stream' (Fin 2)}
    (h : s = x ++ₛ s) : Stream'.cycle x hx = s := by
  have front (u : List (Fin 2)) (a b : Stream' (Fin 2)) (i : ℕ) (hi : i < u.length) :
      (u ++ₛ a) i = (u ++ₛ b) i := by
    induction u generalizing i with
    | nil => simp at hi
    | cons c v ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
  funext n
  have hl := List.length_pos_of_ne_nil hx
  have hg : n < (copies x (n + 1)).length := by
    rw [copies_length]
    exact Nat.le_mul_of_pos_right _ hl
  exact (congrFun (extend (cycle_unroll x hx) (n + 1)) n).trans
    ((front _ _ _ n hg).trans (congrFun (extend h (n + 1)) n).symm)

/-- INTERNAL: Advance the prefix while rotating the period and retaining its length.
TEXLINE: appendix/saturation.tex:64-77 -/
theorem align (u x : List (Fin 2)) (s : Stream' (Fin 2))
    (hx : x ≠ []) (hs : s = x ++ₛ s) (n : ℕ) :
    ∃ v y t, v.length = u.length + n ∧ y.length = x.length ∧
      u ++ₛ s = v ++ₛ t ∧ t = y ++ₛ t ∧
      (Loop d (phase 0 u) x ↔ Loop d (phase 0 v) y) := by
  induction n generalizing u x s with
  | zero => exact ⟨u, x, s, rfl, rfl, rfl, hs, Iff.rfl⟩
  | succ n ih =>
    obtain _ | ⟨a, x⟩ := x
    · contradiction
    have he : s = [a] ++ₛ (x ++ₛ s) := hs
    have ht : x ++ₛ s = (x ++ [a]) ++ₛ (x ++ₛ s) := by
      rw [join]
      exact congrArg (Stream'.appendStream' x) he
    obtain ⟨v, y, t, hl, hk, hu, hy, ho⟩ := ih (u ++ [a]) (x ++ [a]) _ (by simp) ht
    refine ⟨v, y, t, ?_, ?_, ?_, hy, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hl
      omega
    · simpa using hk
    · rw [join] at hu
      exact (congrArg (Stream'.appendStream' u) he).trans hu
    · rw [phase_append] at ho
      exact (rotate d _ [a] x).trans ho

/-- INTERNAL: The lower bound covers every rejected presentation of an accepted stream. -/
theorem stream_gap [Fact p.Prime] (r t : Rep (Fin 2)) (he : denote r = denote t)
    (hr : Loop d (phase 0 r.1) r.2.val) (ht : ¬ Loop d (phase 0 t.1) t.2.val) :
    ∃ l : ℕ, 0 < l ∧ l ≤ pairLen t ∧ ∀ q, d q ∣ l := by
  obtain ⟨u, x, s, hu, hx, h₁, hs, hr'⟩ :=
    align d r.1 _ _ r.2.property (cycle_unroll _ r.2.property) t.1.length
  obtain ⟨v, y, z, hv, hy, h₂, hz, ht'⟩ :=
    align d t.1 _ _ t.2.property (cycle_unroll _ t.2.property) r.1.length
  obtain ⟨rfl, rfl⟩ := strip (h₁.symm.trans (he.trans h₂)) (by omega)
  have hc := (strip ((extend hs y.length).symm.trans (extend hz x.length))
    (by rw [copies_length, copies_length, mul_comm])).1
  have hx' : 0 < x.length := hx.symm ▸ List.length_pos_of_ne_nil r.2.property
  have hy' : 0 < y.length := hy.symm ▸ List.length_pos_of_ne_nil t.2.property
  have ha : Loop d (phase 0 u) (copies y x.length) := by
    rw [← hc, ← Nat.sub_add_cancel hy']
    exact repeat_loop d (hr'.mp hr) _
  rw [← Nat.sub_add_cancel hx'] at ha
  obtain ⟨l, hl, hb, hd⟩ := gap d ha (fun h => ht (ht'.mpr h))
  exact ⟨l, hl, by unfold pairLen; omega, hd⟩

/-! ## Finite tables and their acceptance semantics -/

variable {M : ℕ} (pos : ∀ q, 0 < d q) (bound : ∀ q, d q ≤ M)

/-- INTERNAL: Store only a residue below the common bound. -/
def res (q : ZMod p) (i : ℕ) : Fin M :=
  ⟨i % d q, (Nat.mod_lt _ (pos q)).trans_le (bound q)⟩

/-- INTERNAL: Before the first marker retain a single residue. Thereafter
retain the phase even on failure. A live run has two residues. -/
abbrev State (p M : ℕ) := Fin M ⊕ ZMod p × Option (Fin M × Fin M)

/-- INTERNAL: The first marker saves the initial gap, later markers check completed gaps. -/
def step (q : ZMod p) (s : State p M) (a : Fin 2) : State p M :=
  match s with
  | .inl r => if a = 1 then .inr (q + 1, some (r, res d pos bound (q + 1) 0))
              else .inl (res d pos bound q (r.val + 1))
  | .inr (t, none) => .inr (phase t [a], none)
  | .inr (t, some (r, b)) =>
    if a = 1 then
      .inr (t + 1, if (b.val + 1) % d t = 0 then some (r, res d pos bound (t + 1) 0) else none)
    else .inr (t, some (r, res d pos bound t (b.val + 1)))

/-- INTERNAL: Acceptance after a further suffix, with the initial residue
tested against the final one at the original phase. -/
def suffixOK (q : ZMod p) (s : State p M) (w : List (Fin 2)) : Prop :=
  match s with
  | .inl r => 1 ∈ w ∧ phase q w = q ∧ ∃ i, Path d q w (i + r.val) i
  | .inr (_, none) => False
  | .inr (t, some (r, b)) =>
    phase t w = q ∧ ∃ i, (i + r.val + 1) % d q = 0 ∧ Path d t w b.val i

/-- INTERNAL: Taking one deterministic step preserves the residual language. -/
theorem step_ok (q : ZMod p) (s : State p M) (a : Fin 2) (w : List (Fin 2)) :
    suffixOK d q (step d pos bound q s a) w ↔ suffixOK d q s (a :: w) := by
  rcases s with r | ⟨t, _ | ⟨r, b⟩⟩
  · fin_cases a
    · simp [step, suffixOK, phase, Path, res]
      intro _ _
      refine exists_congr fun i => input_eq d _ _ ?_ _
      rw [Nat.add_mod_mod, add_assoc]
    · simp [step, suffixOK, phase, Path, res, add_assoc, add_comm]
  · simp [step, suffixOK]
  · fin_cases a
    · simp [step, suffixOK, phase, Path, res]
      intro _
      refine exists_congr fun i => and_congr_right fun _ => input_eq d _ _ ?_ _
      rw [Nat.mod_mod]
    · by_cases h : (b.val + 1) % d t = 0 <;>
        simp [step, suffixOK, phase, Path, res, h, add_assoc, add_comm]

/-- INTERNAL: The finite progress automaton starts with no accumulated zeros. -/
def progress (q : ZMod p) : DFA (Fin 2) (State p M) :=
  ⟨step d pos bound q, .inl (res d pos bound q 0), {s | suffixOK d q s []}⟩

/-- INTERNAL: The progress automaton recognizes exactly the cyclic predicate. -/
theorem read_progress (q : ZMod p) (w : List (Fin 2)) :
    w ∈ (progress d pos bound q).accepts ↔ Loop d q w := by
  let A := progress d pos bound q
  have aux (s : State p M) : A.evalFrom s w ∈ A.accept ↔ suffixOK d q s w := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      exact step_ok d pos bound q s a w
  rw [DFA.mem_accepts, DFA.eval, aux]
  simp [progress, suffixOK, res, Loop]

/-- INTERNAL: The leading automaton counts markers modulo the prime. -/
def leading (p : ℕ) : DFA (Fin 2) (ZMod p) :=
  ⟨fun q a => phase q [a], 0, ∅⟩

/-- INTERNAL: Compute the phase at a prefix. -/
theorem read_leading (w : List (Fin 2)) :
    (leading p).eval w = phase 0 w := by
  suffices ∀ q, (leading p).evalFrom q w = phase q w from this 0
  intro q
  induction w generalizing q with
  | nil => simp [phase]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    exact (phase_append q [a] w).symm

variable [NeZero p]

/-- INTERNAL: Reindex the leading phase by the input format's natural identifiers. -/
def leadTable (p : ℕ) [NeZero p] :=
  DFA.reindex (ZMod.finEquiv p).symm.toEquiv (leading p)

/-- INTERNAL: Reindex the gap automaton for the given phase. -/
def progTable (q : Fin p) :=
  DFA.reindex (Fintype.equivFin (State p M)) (progress d pos bound (ZMod.finEquiv p q))

/-- INTERNAL: Finality checks the one cyclic gap split by the ends of the word. -/
def finish (q : ZMod p) (s : State p M) : Bool :=
  match s with
  | .inr (t, some (r, b)) => decide (t = q ∧ (b.val + r.val + 1) % d q = 0)
  | _ => false

omit [NeZero p] in
/-- INTERNAL: This finite finality test evaluates the residual at the empty word. -/
theorem finish_ok (q : ZMod p) (s : State p M) : finish d q s = true ↔ suffixOK d q s [] := by
  rcases s with r | ⟨t, _ | ⟨r, b⟩⟩
  · simp [finish, suffixOK]
  · simp [finish, suffixOK]
  · simp [finish, suffixOK, phase, Path]
    intro ht
    subst t
    refine ⟨fun h => ⟨b.val, h, rfl⟩, fun ⟨i, hi, he⟩ => ?_⟩
    rw [add_assoc, ← Nat.mod_add_mod b.val, he, Nat.mod_add_mod, ← add_assoc, hi]

/-- INTERNAL: Binary input tables for the prime-phase family. -/
def family : FDFA (Fin 2) where
  n := p
  start := (leadTable p).start
  step := (leadTable p).step
  size := fun _ => Fintype.card (State p M)
  initial q := (progTable d pos bound q).start
  advance q := (progTable d pos bound q).step
  final q i := finish d (ZMod.finEquiv p q) ((Fintype.equivFin (State p M)).symm i)

/-- INTERNAL: Transfer both finite runs to the exact observation in the question. -/
theorem family_accepts (r : Rep (Fin 2)) :
    Accepts (family d pos bound) r ↔ Loop d (phase 0 r.1) r.2.val := by
  have ht : (family d pos bound).T.eval r.1 =
      (ZMod.finEquiv p).symm (phase 0 r.1) := by
    change (leadTable p).eval r.1 = _
    rw [leadTable, DFA.eval_reindex, read_leading]
    rfl
  have hd (q : Fin p) : r.2.val ∈ ((family d pos bound).D q).accepts ↔
      r.2.val ∈ (progTable d pos bound q).accepts :=
    finish_ok d (ZMod.finEquiv p q)
      ((Fintype.equivFin (State p M)).symm ((progTable d pos bound q).eval r.2.val))
  unfold Accepts
  rw [ht, hd, progTable, DFA.accepts_reindex, read_progress, RingEquiv.apply_symm_apply]

/-- INTERNAL: Count states in the original tables before any preparation. -/
theorem family_size :
    (family d pos bound).k ≤ M + p * (M * M + 1) := by
  have h : (family d pos bound).k ≤ Fintype.card (State p M) := Finset.sup_const_le
  simpa only [State, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    ZMod.card] using h

/-- INTERNAL: A single marker at a common multiple of all the moduli
fails to return, whereas its p-th power is a closed path. -/
theorem failure [Fact p.Prime] (L : ℕ) (hL : 0 < L) (hd : ∀ q, d q ∣ L) :
    ¬ Sat (family d pos bound) .full := by
  let z := List.replicate (L-1) (0 : Fin 2) ++ [1]
  have hz : z ≠ [] := by simp [z]
  have hz1 : 1 ∈ z := by simp [z]
  have hstep (q : ZMod p) : phase q z = q + 1 := by
    have hh : (1 : Fin 2) ∉ List.replicate (L-1) 0 := by simp
    simp [phase, z, List.count_append, List.count_eq_zero_of_not_mem hh]
  have hpath (q : ZMod p) : Path d q z 0 0 := by
    have aux (k i : ℕ) : Path d q (List.replicate k 0 ++ [1]) i 0 ↔
        (i + k+1) % d q = 0 := by
      induction k generalizing i with
      | zero => simp [Path]
      | succ k ih =>
        rw [List.replicate_succ, List.cons_append, Path, ite_eq_right (by decide), ih]
        rw [show i + 1+k = i + (k + 1) by omega]
    exact (aux _ _).mpr (by rw [zero_add, Nat.sub_add_cancel hL]; exact Nat.mod_eq_zero_of_dvd (hd q))
  have aux (m : ℕ) (q : ZMod p) :
      phase q (copies z m) = q + m ∧ Path d q (copies z m) 0 0 := by
    induction m generalizing q with
    | zero => simp [phase, copies, Path]
    | succ m ih =>
      rw [copies, phase_append, path_append, hstep]
      refine ⟨?_, 0, hpath q, (ih _).2⟩
      rw [(ih _).1, Nat.cast_succ, add_assoc, add_comm (1 : ZMod p)]
  have hp : p ≠ 0 := NeZero.ne p
  have hm : 1 ∈ copies z p := by
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hp), copies]
    exact List.mem_append_left _ hz1
  have hn : copies z p ≠ [] := by intro he; simp [he] at hm
  let r : Rep (Fin 2) := ([], ⟨copies z p, hn⟩)
  let t : Rep (Fin 2) := ([], ⟨z, hz⟩)
  have hr : Accepts (family d pos bound) r := by
    rw [family_accepts]
    exact ⟨hm, by rw [show r.2.val = copies z p from rfl, (aux _ _).1, ZMod.natCast_self, add_zero],
      0, (aux _ _).2⟩
  have ht : ¬ Accepts (family d pos bound) t := by
    rw [family_accepts]
    intro h
    have he := h.2.1
    rw [show t.2.val = z from rfl, hstep] at he
    exact one_ne_zero (add_left_cancel (he.trans (add_zero _).symm))
  intro hs
  have he : denote r = denote t := cycle_unique hn (extend (cycle_unroll z hz) p)
  exact ht ((hs r t (.inl rfl) (.inl rfl) he).mp hr)

/-! ## Growth of the minimum conflicting period -/

/-- INTERNAL: The first D phases use pairwise coprime moduli, each at least p. -/
def modulus (D p i : ℕ) := 1 + (i + 1) * D.factorial * p

/-- INTERNAL: A common factor divides the difference of the indices,
hence D!, and then also divides one. -/
theorem relatively_prime {D i j : ℕ} (p : ℕ) (h : i < j) (hj : j < D) :
    (modulus D p i).Coprime (modulus D p j) := by
  apply Nat.coprime_of_dvd'
  intro k _ hi hk
  have he : (j + 1) * modulus D p i = (i + 1) * modulus D p j + (j-i) := by
    unfold modulus
    calc
      _ = (i + 1) * (1 + (j + 1) * D.factorial * p) + j - i := by
        apply Nat.eq_sub_of_add_eq
        ring
      _ = _ := Nat.add_sub_assoc h.le _
  have hs : k ∣ (j + 1) * modulus D p i - (i + 1) * modulus D p j :=
    Nat.dvd_sub (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hk _)
  rw [he, Nat.add_sub_cancel_left] at hs
  have hf := hs.trans (Nat.dvd_factorial (by omega) (show j-i ≤ D by omega))
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf (i + 1)) p)).mpr hi

/-- INTERNAL: A simultaneous positive gap must accommodate the product. -/
theorem product_bound {D p : ℕ} (n : ℕ) (hn : n ≤ D) :
    p^n ≤ ∏ i ∈ Finset.range n, modulus D p i ∧
    ∀ l : ℕ, (∀ i < n, modulus D p i ∣ l) → (∏ i ∈ Finset.range n, modulus D p i) ∣ l := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    rw [Finset.prod_range_succ, pow_succ]
    constructor
    · have h : p ≤ (n + 1) * D.factorial * p :=
        Nat.le_mul_of_pos_left p (Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _))
      exact Nat.mul_le_mul h₁ (by unfold modulus; omega)
    · intro l hl
      have hc : (∏ i ∈ Finset.range n, modulus D p i).Coprime (modulus D p n) :=
        Nat.Coprime.prod_left fun i hi => relatively_prime p (Finset.mem_range.mp hi) hn
      exact hc.mul_dvd_of_dvd_of_dvd (h₂ l (fun i hi => hl i (by omega))) (hl n (by omega))

/-- INTERNAL: Compare the original state counts to the proposed polynomial. -/
theorem dominates {B e A p k : ℕ} (hA : 0 < A) (hp : 0 < p)
    (h : B * (3 + 2 * A^2)^e < p)
    (hk : k ≤ A * p + p * (A * p*(A * p) + 1)) :
    B * (p + k+1)^e < p^(3 * e + 1) := by
  have h₁ : p ≤ p^3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left p (pow_pos hp _)
  have h₂ : A * p ≤ A^2 * p^3 :=
    Nat.mul_le_mul (by rw [pow_two]; exact Nat.le_mul_of_pos_left A hA) h₁
  have h₃ : p + k+1 ≤ (3 + 2 * A^2) * p^3 := by
    calc
      _ ≤ p + (A * p + p * (A * p*(A * p) + 1)) + 1 := by omega
      _ = p + A * p + A^2 * p^3 + p + 1 := by ring
      _ ≤ p^3 + A^2 * p^3 + A^2 * p^3 + p^3 + p^3 := by omega
      _ = _ := by ring
  calc
    _ ≤ B * ((3 + 2 * A^2) * p^3)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ e)
    _ = B * (3 + 2 * A^2)^e * p^(3 * e) := by rw [mul_pow, pow_mul, mul_assoc]
    _ < p * p^(3 * e) := Nat.mul_lt_mul_of_pos_right h (pow_pos hp _)
    _ = _ := by rw [pow_succ, mul_comm]

/-- INTERNAL: A binary family violating any proposed uniform bound on the
rejected pair, independently of any search or decision procedure.
TEXLINE: sections/saturation.tex:14-18 -/
theorem counterexample (B e : ℕ) :
    ∃ F : FDFA (Fin 2), ¬ Sat F .full ∧
      ∀ r t : Rep (Fin 2), Conflict F .full r t → B * (F.n + F.k + 1)^e < pairLen t := by
  let D := 3 * e + 1
  let A := D * D.factorial + 1
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (D + B * (3 + 2 * A^2)^e + 1)
  have hpos := hprime.pos
  have hD : D < p := by omega
  let : Fact p.Prime := ⟨hprime⟩
  let d (q : ZMod p) := if q.val < D then modulus D p q.val else 1
  have pos (q : ZMod p) : 0 < d q := by
    unfold d modulus
    split <;> omega
  have bound (q : ZMod p) : d q ≤ A * p := by
    unfold d A
    rw [add_mul, one_mul]
    split
    · rename_i hi
      unfold modulus
      rw [add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ hi)) hpos
    · omega
  let F := family d pos bound
  let L := ∏ i ∈ Finset.range D, modulus D p i
  obtain ⟨hL, hprod⟩ := product_bound (D := D) (p := p) D le_rfl
  have hl : 0 < L := lt_of_lt_of_le (pow_pos hpos _) hL
  have hd (q : ZMod p) : d q ∣ L := by
    unfold d
    split
    · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by assumption))
    · exact one_dvd _
  refine ⟨F, failure d pos bound L hl hd, ?_⟩
  intro r t h
  obtain ⟨_, _, he, hr, ht⟩ := h
  obtain ⟨l, hl', hle, hdiv⟩ := stream_gap d r t he ((family_accepts d pos bound r).mp hr)
    (fun g => ht ((family_accepts d pos bound t).mpr g))
  have hd' (i : ℕ) (hi : i < D) : modulus D p i ∣ l := by
    have hh := hdiv (i : ZMod p)
    simpa only [d, ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans hD), ite_eq_left hi] using hh
  have hbig : B * (p + F.k + 1)^e < p^D :=
    dominates (A := A) (Nat.succ_pos _) hpos (by omega) (family_size d pos bound)
  exact hbig.trans_le (hL.trans ((Nat.le_of_dvd hl' (hprod l hd')).trans hle))

end
end Formalization69BohnIcalp25Automa.Analysis.FullGap

/-- INTERNAL: Direct negation of the claimed uniform full-mode length guarantee.
TEXLINE: sections/saturation.tex:14-18 -/
theorem Formalization69BohnIcalp25Automa.Analysis.full_witness_proof_false :
    ¬ (∃ B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      ¬ Sat F .full → ∃ r t : Rep α, Conflict F .full r t ∧
        pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e) := by
  rintro ⟨B, e, h⟩
  obtain ⟨F, hF, hl⟩ := FullGap.counterexample B e
  obtain ⟨r, t, hc, _, ht⟩ := h F hF
  exact (hl r t hc).not_ge ht

/-- INTERNAL: Refute the full statement including the outer hypothesis on prior results.
TEXLINE: sections/saturation.tex:14-18 -/
theorem Formalization69BohnIcalp25Automa.Analysis.full_witness_with_prior_false :
    ¬ (∀ _ : Prior, ∃ B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α]
      (F : FDFA α), ¬ Sat F .full → ∃ r t : Rep α, Conflict F .full r t ∧
        pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e) := by
  intro h
  exact full_witness_proof_false (h Prior.mk)
