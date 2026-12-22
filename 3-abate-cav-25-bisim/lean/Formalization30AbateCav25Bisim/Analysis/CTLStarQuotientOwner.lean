import Formalization30AbateCav25Bisim.Model.Prelude
import Formalization30AbateCav25Bisim.Model.Program
import Formalization30AbateCav25Bisim.Model.Prior
import Formalization30AbateCav25Bisim.Meta.ModelClosure
import Formalization30AbateCav25Bisim.Analysis.BisimulationOwner
import Mathlib.Data.Nat.Find

namespace Formalization30AbateCav25Bisim.Analysis

open Formalization30AbateCav25Bisim
open Classical

/-! ## Basic quotient and path helpers -/

/-- The quotient observation at the class of `s` is `obs s`.
INTERNAL: well-definedness of `QObs` on represented classes. -/
theorem ctlstarAux_qObs_class {S Pi C : Type} (obs : S -> Set Pi) (f : S -> C)
    (hLP : LabelPreserving obs (Kernel f)) (s : S) :
    QObs obs f ⟨f s, ⟨s, rfl⟩⟩ = obs s := by
  unfold QObs
  let s' := Classical.choose (show ∃ x : S, f x = f s from ⟨s, rfl⟩)
  have hs' : f s' = f s := Classical.choose_spec (show ∃ x : S, f x = f s from ⟨s, rfl⟩)
  exact hLP s' s hs'

/-- The quotient observation at any class represented by `s` is `obs s`.
INTERNAL: representative-independence of `QObs`. -/
theorem ctlstarAux_qObs_of_val {S Pi C : Type} (obs : S -> Set Pi) (f : S -> C)
    (hLP : LabelPreserving obs (Kernel f)) {c : QState f} {s : S}
    (hs : f s = c.val) : QObs obs f c = obs s := by
  unfold QObs
  let s' := Classical.choose c.property
  have hs' : f s' = c.val := Classical.choose_spec c.property
  exact hLP s' s (hs'.trans hs.symm)

/-- A represented quotient class with value `f s` equals the class constructor of `s`.
INTERNAL: subtype extensionality wrapper. -/
theorem ctlstarAux_qState_eq {S C : Type} {f : S -> C} {q : QState f} {s : S}
    (hs : f s = q.val) : q = ⟨f s, ⟨s, rfl⟩⟩ := by
  cases q with
  | mk c hc =>
      apply Subtype.ext
      exact hs.symm

/-- A positive branching index gives a total transition relation.
INTERNAL: extraction of non-blockingness from `0 < k`. -/
theorem ctlstarAux_trans_total {S : Type} {k : Nat} {sigma : Fin k -> S -> S}
    (hk : 0 < k) (s : S) : ∃ t : S, Trans sigma s t :=
  ⟨sigma ⟨0, hk⟩ s, ⟨⟨0, hk⟩, rfl⟩⟩

/-- A canonical infinite path starting at `start` in a total relation.
INTERNAL: choice-based infinite extension used in local transfer. -/
noncomputable def ctlstarAux_infinitePathFrom {S : Type} {R : S -> S -> Prop}
    (htotal : ∀ s : S, ∃ t : S, R s t) (start : S) : Nat -> S
  | 0 => start
  | n + 1 => Classical.choose (htotal (ctlstarAux_infinitePathFrom htotal start n))

/-- The canonical infinite path satisfies the intended step relation.
INTERNAL: specification of `ctlstarAux_infinitePathFrom`. -/
theorem ctlstarAux_infinitePathFrom_spec {S : Type} {R : S -> S -> Prop}
    (htotal : ∀ s : S, ∃ t : S, R s t) (start : S) :
    InfinitePath R start (ctlstarAux_infinitePathFrom htotal start) := by
  constructor
  · rfl
  · intro n
    exact Classical.choose_spec (htotal (ctlstarAux_infinitePathFrom htotal start n))

/-- A canonical infinite path starting with a prescribed first step `y -> y'`.
INTERNAL: infinite extension used to apply `StutterBisim` to a single transition. -/
noncomputable def ctlstarAux_pathAfterStep {S : Type} {R : S -> S -> Prop}
    (htotal : ∀ s : S, ∃ t : S, R s t) (y y' : S) : Nat -> S
  | 0 => y
  | n + 1 => ctlstarAux_infinitePathFrom htotal y' n

/-- The path-after-step construction is infinite and begins with the given step.
INTERNAL: specification of `ctlstarAux_pathAfterStep`. -/
theorem ctlstarAux_pathAfterStep_spec {S : Type} {R : S -> S -> Prop}
    (htotal : ∀ s : S, ∃ t : S, R s t) {y y' : S} (hstep : R y y') :
    InfinitePath R y (ctlstarAux_pathAfterStep htotal y y') := by
  constructor
  · rfl
  · intro n
    cases n with
    | zero =>
        simpa [ctlstarAux_pathAfterStep, ctlstarAux_infinitePathFrom] using hstep
    | succ n =>
        have h := (ctlstarAux_infinitePathFrom_spec htotal (R := R) y').2 n
        simpa [ctlstarAux_pathAfterStep] using h

/-- Every concrete index lies in a block of any block-cut decomposition.
INTERNAL: reuse of the block locator from `PsiStutterBisim`. -/
theorem ctlstarAux_block_exists {cut : Nat -> Nat} (hcut : BlockCuts cut) (m : Nat) :
    ∃ n, cut n ≤ m ∧ m < cut (n + 1) :=
  ⟨psiBlockOf cut m, psiBlockOf_spec hcut.1 hcut.2 m⟩

/-- Strictly increasing cuts reflect strict order of their indices.
INTERNAL: order reflection for block-cut sequences. -/
theorem ctlstarAux_lt_of_cut_lt {cut : Nat -> Nat} (hcut : BlockCuts cut)
    {i j : Nat} (h : cut i < cut j) : i < j := by
  by_contra hnot
  have hji : j ≤ i := Nat.le_of_not_lt hnot
  have hmono := psiPos_mono (fun m => Nat.le_of_lt (hcut.2 m)) hji
  omega

/-- A concrete step to a state in a different class transfers from a related
source state to a finite path with an intermediate block in the source class
and an endpoint in the target class.
INTERNAL: local block extraction from the path-matching definition of `StutterBisim`. -/
theorem ctlstarAux_transfer_distinct {S C : Type} {R : S -> S -> Prop} (f : S -> C)
    (hSB : StutterBisim R (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, R s t)
    {x y y' : S} (hxy : Kernel f y x) (hstep : R y y')
    (hne : f y' ≠ f y) :
    ∃ (L : Nat) (q : Nat -> S),
      1 ≤ L ∧ q 0 = x ∧
      (∀ m < L, R (q m) (q (m + 1))) ∧
      (∀ m < L, f (q m) = f y) ∧
      f (q L) = f y' := by
  classical
  let pi := ctlstarAux_pathAfterStep htotal (R := R) y y'
  have hpi : InfinitePath R y pi := ctlstarAux_pathAfterStep_spec htotal hstep
  have hpi1 : pi 1 = y' := rfl
  obtain ⟨pi', hpi', cut, cut', hcut, hcut', hrel⟩ := hSB y x hxy pi hpi
  have hc0 : cut 0 = 0 := hcut.1
  have hcs0 : cut 0 < cut 1 := hcut.2 0
  have hc'0 : cut' 0 = 0 := hcut'.1
  have hc's0 : cut' 0 < cut' 1 := hcut'.2 0
  have hcut1 : cut 1 = 1 := by
    have hpos : 0 < cut 1 := by omega
    have hle : cut 1 ≤ 1 := by
      by_contra hgt
      have h2 : 1 < cut 1 := by omega
      have ha0 : cut 0 ≤ 0 := by rw [hc0]
      have ha0' : cut 0 ≤ 1 := by rw [hc0]; exact Nat.zero_le 1
      have ha1 : 0 < cut 1 := by omega
      have ha2 : 1 < cut 1 := h2
      have hp0 : cut' 0 ≤ 0 := by rw [hc'0]
      have hp1 : 0 < cut' 1 := by omega
      have hrel0 : Kernel f (pi 0) (pi' 0) :=
        hrel 0 0 0 ha0 ha1 hp0 hp1
      have hrel1 : Kernel f (pi 1) (pi' 0) :=
        hrel 0 1 0 ha0' ha2 hp0 hp1
      have e0 : f (pi 0) = f (pi' 0) := hrel0
      have e1 : f (pi 1) = f (pi' 0) := hrel1
      have h0 : pi 0 = y := hpi.1
      have h1 : pi 1 = y' := hpi1
      rw [h0] at e0
      rw [h1] at e1
      have heq : f y = f y' := e0.trans e1.symm
      exact hne heq.symm
    omega
  refine ⟨cut' 1, pi', ?_, hpi'.1, ?_, ?_, ?_⟩
  · omega
  · intro m hm
    exact hpi'.2 m
  · intro m hm
    have ha0 : cut 0 ≤ 0 := by rw [hc0]
    have ha1 : 0 < cut 1 := by rw [hcut1]; exact Nat.zero_lt_one
    have hp0 : cut' 0 ≤ m := by rw [hc'0]; exact Nat.zero_le m
    have hrelm : Kernel f (pi 0) (pi' m) :=
      hrel 0 0 m ha0 ha1 hp0 hm
    have h0 : pi 0 = y := hpi.1
    rw [h0] at hrelm
    dsimp [Kernel] at hrelm
    exact hrelm.symm
  · have hcs1 : cut 1 < cut 2 := hcut.2 1
    have hc's1 : cut' 1 < cut' 2 := hcut'.2 1
    have hcut2 : 1 < cut 2 := by omega
    have hrele : Kernel f (pi 1) (pi' (cut' 1)) :=
      hrel 1 1 (cut' 1) (by omega) hcut2 (le_refl _) (by omega)
    have h1 : pi 1 = y' := hpi1
    rw [h1] at hrele
    dsimp [Kernel] at hrele
    exact hrele.symm

/-- If an infinite concrete path eventually stays in one class `c`, then every
state in that class has a successor in that class (the self-loop quotient query).
INTERNAL: extracting the universal self-loop property from path matching. -/
theorem ctlstarAux_qSelfLoop_of_constant_tail {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    {pi : Nat -> S} {a : Nat} {c : C}
    (hpi : ∀ t : Nat, Trans sigma (pi t) (pi (t + 1)))
    (hconst : ∀ t : Nat, f (pi (a + t)) = c) :
    ∀ z : S, f z = c -> ∃ i : Fin k, f (sigma i z) = c := by
  classical
  intro z hz
  let tail : Nat -> S := fun t => pi (a + t)
  have htail0 : tail 0 = pi a := by simp [tail]
  have htail : InfinitePath (Trans sigma) (pi a) tail := by
    constructor
    · exact htail0
    · intro t
      have heq : a + (t + 1) = (a + t) + 1 := by omega
      show Trans sigma (pi (a + t)) (pi (a + (t + 1)))
      rw [heq]
      exact hpi (a + t)
  have hrel : Kernel f (tail 0) z := by
    dsimp [Kernel, tail]
    have hca : f (pi a) = c := by simpa using hconst 0
    rw [hca, hz]
  obtain ⟨pi', hpi', cutTail, cutPi, hcutTail, hcutPi, hrelblocks⟩ :=
    hSB (tail 0) z hrel tail htail
  obtain ⟨n, hn1, hn2⟩ := ctlstarAux_block_exists hcutPi 1
  have hrel1 : Kernel f (tail (cutTail n)) (pi' 1) :=
    hrelblocks n (cutTail n) 1 (le_refl _)
      (by have := hcutTail.2 n; omega) hn1 hn2
  have htail_class : f (tail (cutTail n)) = c := hconst (cutTail n)
  have hpi'1 : f (pi' 1) = c := by
    dsimp [Kernel] at hrel1
    rw [htail_class] at hrel1
    exact hrel1.symm
  have hstep0 : Trans sigma z (pi' 1) := by
    have h0 : pi' 0 = z := hpi'.1
    have hs := hpi'.2 0
    rw [h0] at hs
    exact hs
  obtain ⟨i, hi⟩ := hstep0
  refine ⟨i, ?_⟩
  rw [hi]
  exact hpi'1

/-! Mutual formula sizes for `SForm` and `PForm`.
INTERNAL: well-founded measure for the mutual satisfaction induction. -/
mutual
/-- Size of a state formula, mutually with path-formula size.
INTERNAL: well-founded measure for the mutual satisfaction induction. -/
def ctlstarAux_sSize {Pi : Type} : SForm Pi -> Nat
  | .top => 1
  | .atom _ => 1
  | .conj a b => 1 + ctlstarAux_sSize a + ctlstarAux_sSize b
  | .neg a => 1 + ctlstarAux_sSize a
  | .exPath psi => 1 + ctlstarAux_pSize psi

/-- Size of a path formula, mutually with state-formula size.
INTERNAL: well-founded measure for the mutual satisfaction induction. -/
def ctlstarAux_pSize {Pi : Type} : PForm Pi -> Nat
  | .ofState phi => 1 + ctlstarAux_sSize phi
  | .conj a b => 1 + ctlstarAux_pSize a + ctlstarAux_pSize b
  | .neg a => 1 + ctlstarAux_pSize a
  | .until a b => 1 + ctlstarAux_pSize a + ctlstarAux_pSize b
end

/-! ## Forward path compression: concrete path to quotient path -/

/-- The next index after `a` whose class differs from the class at `a`, or
`a + 1` if none exists.
INTERNAL: compression of maximal constant-class runs for the forward path lift. -/
noncomputable def ctlstarAux_nextCut {S C : Type} (f : S -> C) (pi : Nat -> S) (a : Nat) : Nat :=
  if h : ∃ k : Nat, a < k ∧ f (pi k) ≠ f (pi a) then Nat.find h else a + 1

/-- The next cut strictly exceeds its starting index.
INTERNAL: strict increase of the compression cuts. -/
theorem ctlstarAux_nextCut_gt {S C : Type} (f : S -> C) (pi : Nat -> S) (a : Nat) :
    a < ctlstarAux_nextCut f pi a := by
  classical
  unfold ctlstarAux_nextCut
  split_ifs with h
  · exact (Nat.find_spec h).1
  · omega

/-- Before the next class change the class remains equal to the class at `a`.
INTERNAL: constancy of a compressed block. -/
theorem ctlstarAux_eq_of_lt_nextCut {S C : Type} (f : S -> C) (pi : Nat -> S)
    {a m : Nat} (ha : a ≤ m) (hm : m < ctlstarAux_nextCut f pi a) :
    f (pi m) = f (pi a) := by
  classical
  unfold ctlstarAux_nextCut at hm
  split_ifs at hm with h
  · by_contra hne
    have ham : a < m := by
      rcases Nat.eq_or_lt_of_le ha with heq | hlt
      · subst heq
        exact absurd rfl hne
      · exact hlt
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨ham, hne⟩
    omega
  · have hmle : m ≤ a := by omega
    have heq : m = a := by omega
    rw [heq]

/-- If no later state changes class, then the next cut is `a + 1` and the
class is constant on the tail.
INTERNAL: stabilized-tail clause of the compression construction. -/
theorem ctlstarAux_nextCut_no_change {S C : Type} (f : S -> C) (pi : Nat -> S)
    {a : Nat} (h : ¬ ∃ k : Nat, a < k ∧ f (pi k) ≠ f (pi a)) :
    ctlstarAux_nextCut f pi a = a + 1 ∧ ∀ k : Nat, a < k -> f (pi k) = f (pi a) := by
  constructor
  · simp [ctlstarAux_nextCut, h]
  · intro k hk
    by_contra hne
    exact h ⟨k, hk, hne⟩

/-- Recursive compression cuts obtained by repeatedly taking the next class-change
index.
INTERNAL: block-cut sequence for the forward concrete-to-quotient path map. -/
noncomputable def ctlstarAux_compressCut {S C : Type} (f : S -> C)
    (pi : Nat -> S) : Nat -> Nat
  | 0 => 0
  | n + 1 => ctlstarAux_nextCut f pi (ctlstarAux_compressCut f pi n)

/-- The compression cuts form a block-cut sequence.
INTERNAL: specification of `ctlstarAux_compressCut`. -/
theorem ctlstarAux_compressCut_blockCuts {S C : Type} (f : S -> C) (pi : Nat -> S) :
    BlockCuts (ctlstarAux_compressCut f pi) := by
  constructor
  · rfl
  · intro n
    exact ctlstarAux_nextCut_gt f pi (ctlstarAux_compressCut f pi n)

/-- Each compressed block is contained in a single class.
INTERNAL: block constancy for `ctlstarAux_compressCut`. -/
theorem ctlstarAux_compressCut_class {S C : Type} (f : S -> C) (pi : Nat -> S)
    (n m : Nat) (h1 : ctlstarAux_compressCut f pi n ≤ m)
    (h2 : m < ctlstarAux_compressCut f pi (n + 1)) :
    f (pi m) = f (pi (ctlstarAux_compressCut f pi n)) := by
  exact ctlstarAux_eq_of_lt_nextCut f pi h1 h2

/-- The quotient class sequence on compressed blocks.
INTERNAL: quotient path values for the forward lift. -/
def ctlstarAux_rhoOfCut {S C : Type} (f : S -> C) (pi : Nat -> S)
    (cut : Nat -> Nat) : Nat -> QState f :=
  fun n => ⟨f (pi (cut n)), ⟨pi (cut n), rfl⟩⟩

/-- Every infinite concrete path maps to an infinite quotient path with
constant-class blocks covering the concrete path.
INTERNAL: forward path lifting for the quotient transition relation. -/
theorem ctlstarAux_forward_lift {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    {s : S} {pi : Nat -> S}
    (hpi : InfinitePath (Trans sigma) s pi) :
    ∃ (rho : Nat -> QState f) (cut : Nat -> Nat),
      rho 0 = ⟨f s, ⟨s, rfl⟩⟩ ∧
      InfinitePath (QTrans sigma f) ⟨f s, ⟨s, rfl⟩⟩ rho ∧
      BlockCuts cut ∧
      (∀ n m, cut n ≤ m -> m < cut (n + 1) -> f (pi m) = (rho n).val) := by
  classical
  let cut := ctlstarAux_compressCut f pi
  let rho := ctlstarAux_rhoOfCut f pi cut
  have hcut : BlockCuts cut := ctlstarAux_compressCut_blockCuts f pi
  have hblock : ∀ n m, cut n ≤ m -> m < cut (n + 1) -> f (pi m) = (rho n).val := by
    intro n m h1 h2
    exact ctlstarAux_compressCut_class f pi n m h1 h2
  have hrho0 : rho 0 = ⟨f s, ⟨s, rfl⟩⟩ := by
    apply Subtype.ext
    change f (pi (cut 0)) = f s
    have hc0 : cut 0 = 0 := hcut.1
    rw [hc0, hpi.1]
  have hsteps : ∀ n : Nat, QTrans sigma f (rho n) (rho (n + 1)) := by
    intro n
    let a := cut n
    let b := cut (n + 1)
    have hab : a < b := hcut.2 n
    have hb_eq : b = ctlstarAux_nextCut f pi a := rfl
    by_cases h : ∃ k : Nat, a < k ∧ f (pi k) ≠ f (pi a)
    · have hfind : b = Nat.find h := by
        rw [hb_eq]
        simp [ctlstarAux_nextCut, h]
      have hfind_spec := Nat.find_spec h
      have hpi_a_eq : (rho n).val = f (pi a) := rfl
      have hpi_b_ne : (rho (n + 1)).val ≠ (rho n).val := by
        change f (pi b) ≠ f (pi a)
        rw [hfind]
        exact hfind_spec.2
      have hcd : rho n ≠ rho (n + 1) := by
        intro heq
        exact hpi_b_ne (congrArg Subtype.val heq).symm
      refine Or.inl ⟨hcd, ?_⟩
      refine ⟨pi (b - 1), ?_⟩
      have hb1 : 1 ≤ b := by omega
      have hbm1_ge : a ≤ b - 1 := by omega
      have hbm1_lt : b - 1 < b := by omega
      have hclass_prev : f (pi (b - 1)) = f (pi a) := by
        apply ctlstarAux_eq_of_lt_nextCut f pi hbm1_ge
        rw [hb_eq]
        exact hbm1_lt
      obtain ⟨i, hi⟩ : Trans sigma (pi (b - 1)) (pi b) := by
        have hsteprel := hpi.2 (b - 1)
        have heq : b - 1 + 1 = b := by omega
        simpa [heq] using hsteprel
      refine ⟨i, ?_, ?_⟩
      · simpa [rho, ctlstarAux_rhoOfCut, cut, a] using hclass_prev
      · rw [hi]
        rfl
    · have hno := ctlstarAux_nextCut_no_change f pi h
      have hb_succ : b = a + 1 := by
        rw [hb_eq]
        exact hno.1
      have hconst_tail : ∀ t : Nat, f (pi (a + t)) = f (pi a) := by
        intro t
        cases t with
        | zero => simp
        | succ t' =>
            have hgt : a < a + (t' + 1) := by omega
            exact hno.2 (a + (t' + 1)) hgt
      have hcd : rho n = rho (n + 1) := by
        apply Subtype.ext
        change f (pi a) = f (pi b)
        rw [hb_succ]
        exact (hconst_tail 1).symm
      have hself_base : ∀ z : S, f z = f (pi a) ->
          ∃ i : Fin k, f (sigma i z) = f (pi a) :=
        ctlstarAux_qSelfLoop_of_constant_tail hSB (pi := pi) (a := a)
          (c := f (pi a)) hpi.2 hconst_tail
      refine Or.inr ⟨hcd, ?_⟩
      intro z hz
      change f z = f (pi a) at hz
      exact hself_base z hz
  refine ⟨rho, cut, hrho0, ?_, hcut, hblock⟩
  constructor
  · exact hrho0
  · exact hsteps

/-! ## Backward path lifting: quotient path to concrete path -/

/-- Data for one concrete block realizing a single quotient transition.
INTERNAL: segment package for the quotient-to-concrete path lift. -/
structure ctlstarAux_QuotBlock {S C : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (f : S -> C) (rho : Nat -> QState f)
    (n : Nat) (x : S) where
  len : Nat
  hlen : 0 < len
  seg : Nat -> S
  hseg0 : seg 0 = x
  hstep : ∀ m < len, Trans sigma (seg m) (seg (m + 1))
  hseg_class : ∀ m < len, f (seg m) = (rho n).val
  hend_class : f (seg len) = (rho (n + 1)).val

/-- A single quotient transition from a class with concrete representative `x`
is realized by a positive-length concrete block staying in the source class
until its endpoint in the target class.
INTERNAL: one-step realization for backward path lifting. -/
theorem ctlstarAux_step_block {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {rho : Nat -> QState f}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t)
    {n : Nat} (hQ : QTrans sigma f (rho n) (rho (n + 1)))
    {x : S} (hx : f x = (rho n).val) :
    Nonempty (ctlstarAux_QuotBlock sigma f rho n x) := by
  classical
  rcases hQ with ⟨hne_cls, s, i, hs_class, hsi_class⟩ | ⟨heq_cls, hself⟩
  · let y := s
    let y' := sigma i s
    have hyx : Kernel f y x := hs_class.trans hx.symm
    have hstep : Trans sigma y y' := ⟨i, rfl⟩
    have hne_val : f y' ≠ f y := by
      intro heq
      apply hne_cls
      apply Subtype.ext
      exact hs_class.symm.trans (heq.symm.trans hsi_class)
    obtain ⟨L, q, hL, hq0, hqstep, hqclass, hqend⟩ :=
      ctlstarAux_transfer_distinct f hSB htotal hyx hstep hne_val
    refine ⟨{
      len := L
      hlen := hL
      seg := q
      hseg0 := hq0
      hstep := hqstep
      hseg_class := by
        intro m hm
        exact (hqclass m hm).trans hs_class
      hend_class := by
        rw [hqend]
        exact hsi_class
    }⟩
  · have hself_x := hself x hx
    obtain ⟨i, hi⟩ := hself_x
    have hi_target : f (sigma i x) = (rho (n + 1)).val := by
      have hval : (rho n).val = (rho (n + 1)).val := by rw [heq_cls]
      exact hi.trans hval
    let q : Nat -> S := fun m => match m with | 0 => x | _ + 1 => sigma i x
    refine ⟨{
      len := 1
      hlen := by omega
      seg := q
      hseg0 := rfl
      hstep := by
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨i, rfl⟩
      hseg_class := by
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        exact hx
      hend_class := hi_target
    }⟩

/-- Choice of a realizing block for each quotient transition.
INTERNAL: noncomputable block selector for backward path lifting. -/
noncomputable def ctlstarAux_blockOf {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {rho : Nat -> QState f}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t)
    (hQ : ∀ n : Nat, QTrans sigma f (rho n) (rho (n + 1)))
    (n : Nat) (x : S) (hx : f x = (rho n).val) :
    ctlstarAux_QuotBlock sigma f rho n x :=
  Classical.choice (ctlstarAux_step_block hSB htotal (hQ n) hx)

/-- Recursive sequence of block-start states, each in the class of the current
quotient position.
INTERNAL: state sequence for backward path lifting. -/
noncomputable def ctlstarAux_statePkg {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {rho : Nat -> QState f}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t)
    (hQ : ∀ n : Nat, QTrans sigma f (rho n) (rho (n + 1)))
    {s : S} (h0 : f s = (rho 0).val) :
    (n : Nat) -> {x : S // f x = (rho n).val}
  | 0 => ⟨s, h0⟩
  | n + 1 =>
      let p := ctlstarAux_statePkg hSB htotal hQ h0 n
      let blk := ctlstarAux_blockOf hSB htotal hQ n p.val p.property
      ⟨blk.seg blk.len, blk.hend_class⟩

/-- The chosen block between quotient positions `n` and `n + 1`.
INTERNAL: block selector assembled from `ctlstarAux_statePkg`. -/
noncomputable def ctlstarAux_blockAt {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {rho : Nat -> QState f}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t)
    (hQ : ∀ n : Nat, QTrans sigma f (rho n) (rho (n + 1)))
    {s : S} (h0 : f s = (rho 0).val) (n : Nat) :
    ctlstarAux_QuotBlock sigma f rho n
      (ctlstarAux_statePkg hSB htotal hQ h0 n).val :=
  ctlstarAux_blockOf hSB htotal hQ n
    (ctlstarAux_statePkg hSB htotal hQ h0 n).val
    (ctlstarAux_statePkg hSB htotal hQ h0 n).property

/-- The next block starts at the endpoint of the previous block.
INTERNAL: continuity of the recursively chosen block starts. -/
theorem ctlstarAux_statePkg_succ {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {rho : Nat -> QState f}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t)
    (hQ : ∀ n : Nat, QTrans sigma f (rho n) (rho (n + 1)))
    {s : S} (h0 : f s = (rho 0).val) (n : Nat) :
    (ctlstarAux_statePkg hSB htotal hQ h0 (n + 1)).val =
      (ctlstarAux_blockAt hSB htotal hQ h0 n).seg
        (ctlstarAux_blockAt hSB htotal hQ h0 n).len := by
  rfl

/-! ## Concatenating finite blocks into an infinite path -/

/-- Cumulative block lengths.
INTERNAL: concrete path cut positions from block lengths. -/
noncomputable def ctlstarAux_cumLen (len : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => ctlstarAux_cumLen len n + len n

/-- The concatenated path determined by a segment family and cumulative cuts.
INTERNAL: random-access concatenation of block segments. -/
noncomputable def ctlstarAux_concatPi {S : Type} (seg : Nat -> Nat -> S)
    (cut : Nat -> Nat) : Nat -> S :=
  fun m => seg (psiBlockOf cut m) (m - cut (psiBlockOf cut m))

/-- Positive block lengths yield a block-cut sequence for their cumulative sums.
INTERNAL: `BlockCuts` for cumulative lengths. -/
theorem ctlstarAux_cumLen_blockCuts {len : Nat -> Nat} (hlen : ∀ n, 0 < len n) :
    BlockCuts (ctlstarAux_cumLen len) := by
  constructor
  · rfl
  · intro n
    change ctlstarAux_cumLen len n < ctlstarAux_cumLen len n + len n
    have := hlen n
    omega

/-- Concatenation of positive finite blocks linked at endpoints is an infinite
path, and each block maps into the corresponding quotient class.
INTERNAL: arithmetic concatenation lemma for backward path lifting. -/
theorem ctlstarAux_concat_blocks {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C} {rho : Nat -> QState f}
    (len : Nat -> Nat) (seg : Nat -> Nat -> S)
    (hlen : ∀ n, 0 < len n)
    (hstep : ∀ n m, m < len n -> Trans sigma (seg n m) (seg n (m + 1)))
    (hclass : ∀ n m, m < len n -> f (seg n m) = (rho n).val)
    (hlink : ∀ n, seg (n + 1) 0 = seg n (len n)) :
    InfinitePath (Trans sigma) (seg 0 0)
        (ctlstarAux_concatPi seg (ctlstarAux_cumLen len)) ∧
      BlockCuts (ctlstarAux_cumLen len) ∧
      (∀ n m, ctlstarAux_cumLen len n ≤ m ->
        m < ctlstarAux_cumLen len (n + 1) ->
        f (ctlstarAux_concatPi seg (ctlstarAux_cumLen len) m) = (rho n).val) := by
  classical
  let cut := ctlstarAux_cumLen len
  have hcut : BlockCuts cut := ctlstarAux_cumLen_blockCuts hlen
  have hcut0 : cut 0 = 0 := rfl
  have hcutS : ∀ n, cut (n + 1) = cut n + len n := fun n => rfl
  have hcutStep : ∀ n, cut n < cut (n + 1) := hcut.2
  have hpi_of_bounds : ∀ {k m : Nat}, cut k ≤ m -> m < cut (k + 1) ->
      ctlstarAux_concatPi seg cut m = seg k (m - cut k) := by
    intro k m h1 h2
    have hk : psiBlockOf cut m = k :=
      psiBlockOf_eq_of_bounds hcut.1 hcut.2 h1 h2
    simp [ctlstarAux_concatPi, hk]
  have hpi0 : ctlstarAux_concatPi seg cut 0 = seg 0 0 := by
    have h1 : cut 0 ≤ 0 := by rw [hcut0]
    have h2 : 0 < cut 1 := by
      have hs : cut 0 < cut 1 := hcutStep 0
      rw [hcut0] at hs
      exact hs
    have h := hpi_of_bounds (k := 0) h1 h2
    rw [h, hcut0]
  have hsteps : ∀ m, Trans sigma (ctlstarAux_concatPi seg cut m)
      (ctlstarAux_concatPi seg cut (m + 1)) := by
    intro m
    let k := psiBlockOf cut m
    have hbounds : cut k ≤ m ∧ m < cut (k + 1) := by
      simpa [k] using psiBlockOf_spec hcut.1 hcut.2 m
    have hm1 : cut k ≤ m := hbounds.1
    have hm2 : m < cut (k + 1) := hbounds.2
    have hm_len : m - cut k < len k := by
      have hs := hcutS k
      omega
    have hpi_m : ctlstarAux_concatPi seg cut m = seg k (m - cut k) :=
      hpi_of_bounds hm1 hm2
    by_cases hsame : m + 1 < cut (k + 1)
    · have hpi_m1 : ctlstarAux_concatPi seg cut (m + 1) =
          seg k (m + 1 - cut k) :=
        hpi_of_bounds (by omega) hsame
      have hsub : m + 1 - cut k = (m - cut k) + 1 := by omega
      rw [hpi_m, hpi_m1, hsub]
      exact hstep k (m - cut k) hm_len
    · have heq : m + 1 = cut (k + 1) := by omega
      have hpi_m1_bounds : cut (k + 1) ≤ m + 1 ∧ m + 1 < cut (k + 1 + 1) := by
        constructor
        · omega
        · have hs := hcutStep (k + 1)
          exact lt_of_le_of_lt (by omega) hs
      have hpi_m1 : ctlstarAux_concatPi seg cut (m + 1) = seg (k + 1) 0 := by
        have h := hpi_of_bounds (k := k + 1) hpi_m1_bounds.1 hpi_m1_bounds.2
        rw [h]
        have hzero : m + 1 - cut (k + 1) = 0 := by omega
        rw [hzero]
      have hsub : (m - cut k) + 1 = len k := by
        have hs := hcutS k
        omega
      rw [hpi_m, hpi_m1, hlink k, ← hsub]
      exact hstep k (m - cut k) hm_len
  have hclass_pi : ∀ n m, cut n ≤ m -> m < cut (n + 1) ->
      f (ctlstarAux_concatPi seg cut m) = (rho n).val := by
    intro n m h1 h2
    have h := hpi_of_bounds h1 h2
    have hoff : m - cut n < len n := by
      have hs := hcutS n
      omega
    rw [h]
    exact hclass n (m - cut n) hoff
  exact ⟨⟨hpi0, hsteps⟩, hcut, hclass_pi⟩

/-- Every infinite quotient path from the class of `s` lifts to an infinite
concrete path from `s` with constant-class blocks covering the quotient path.
INTERNAL: backward path lifting using the stutter bisimulation and the
universal-existential self-loop clause. -/
theorem ctlstarAux_lift_quotient_path {S C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {f : S -> C}
    (hSB : StutterBisim (Trans sigma) (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t)
    {s : S} {rho : Nat -> QState f}
    (hrho : InfinitePath (QTrans sigma f) ⟨f s, ⟨s, rfl⟩⟩ rho) :
    ∃ (pi : Nat -> S) (cut : Nat -> Nat),
      InfinitePath (Trans sigma) s pi ∧
      BlockCuts cut ∧
      (∀ n m, cut n ≤ m -> m < cut (n + 1) -> f (pi m) = (rho n).val) := by
  classical
  have hQ : ∀ n : Nat, QTrans sigma f (rho n) (rho (n + 1)) := hrho.2
  have hval0 : (rho 0).val = f s := by
    have h := congrArg Subtype.val hrho.1
    simpa using h
  have h0 : f s = (rho 0).val := hval0.symm
  let len : Nat -> Nat := fun n =>
    (ctlstarAux_blockAt hSB htotal hQ h0 n).len
  let seg : Nat -> Nat -> S := fun n m =>
    (ctlstarAux_blockAt hSB htotal hQ h0 n).seg m
  have hlen : ∀ n, 0 < len n := fun n =>
    (ctlstarAux_blockAt hSB htotal hQ h0 n).hlen
  have hstep : ∀ n m, m < len n ->
      Trans sigma (seg n m) (seg n (m + 1)) := fun n m hm =>
    (ctlstarAux_blockAt hSB htotal hQ h0 n).hstep m hm
  have hclass : ∀ n m, m < len n -> f (seg n m) = (rho n).val := fun n m hm =>
    (ctlstarAux_blockAt hSB htotal hQ h0 n).hseg_class m hm
  have hlink : ∀ n, seg (n + 1) 0 = seg n (len n) := by
    intro n
    calc seg (n + 1) 0 =
          (ctlstarAux_statePkg hSB htotal hQ h0 (n + 1)).val :=
          (ctlstarAux_blockAt hSB htotal hQ h0 (n + 1)).hseg0
      _ = seg n (len n) :=
          (ctlstarAux_statePkg_succ hSB htotal hQ h0 n).symm
  obtain ⟨hinf, hcuts, hcls⟩ :=
    ctlstarAux_concat_blocks len seg hlen hstep hclass hlink
  have hstart : seg 0 0 = s := by
    have hs0 : seg 0 0 = (ctlstarAux_statePkg hSB htotal hQ h0 0).val :=
      (ctlstarAux_blockAt hSB htotal hQ h0 0).hseg0
    exact hs0
  refine ⟨ctlstarAux_concatPi seg (ctlstarAux_cumLen len),
    ctlstarAux_cumLen len, ?_, hcuts, hcls⟩
  constructor
  · exact hinf.1.trans hstart
  · exact hinf.2

/-! ## Satisfaction invariance under block correspondence -/

/-- Constructor for `InfinitePath` from a step property.
INTERNAL: convenience wrapper for tail paths. -/
theorem ctlstarAux_infinitePath_refl {S : Type} {R : S -> S -> Prop} {p : Nat -> S}
    (hsteps : ∀ n, R (p n) (p (n + 1))) : InfinitePath R (p 0) p :=
  ⟨rfl, hsteps⟩

/-- Steps of a tail of an infinite path.
INTERNAL: tail-path closure for path formulas. -/
theorem ctlstarAux_pathSteps_tail {S : Type} {R : S -> S -> Prop} {p : Nat -> S}
    (hsteps : ∀ n, R (p n) (p (n + 1))) (a : Nat) :
    ∀ t, R (p (a + t)) (p (a + (t + 1))) := by
  intro t
  have heq : a + (t + 1) = a + t + 1 := by omega
  rw [heq]
  exact hsteps (a + t)

/-- Cuts of a tail starting at a block boundary `cut k`.
INTERNAL: shifted block cuts for tail-path application. -/
def ctlstarAux_boundaryCuts (cut : Nat -> Nat) (k : Nat) : Nat -> Nat :=
  fun t => cut (k + t) - cut k

/-- Boundary-tail cuts remain a block-cut sequence.
INTERNAL: `BlockCuts` for `ctlstarAux_boundaryCuts`. -/
theorem ctlstarAux_boundaryCuts_blockCuts {cut : Nat -> Nat} (hcut : BlockCuts cut)
    (k : Nat) : BlockCuts (ctlstarAux_boundaryCuts cut k) := by
  constructor
  · simp [ctlstarAux_boundaryCuts]
  · intro t
    dsimp [ctlstarAux_boundaryCuts]
    have heq : k + (t + 1) = k + t + 1 := by omega
    rw [heq]
    have hstrict := hcut.2 (k + t)
    have hmono := psiPos_mono (fun i => Nat.le_of_lt (hcut.2 i))
      (show k ≤ k + t by omega)
    omega

/-- Block classes are preserved when starting a concrete path at a block boundary.
INTERNAL: class matching for boundary-tail cuts. -/
theorem ctlstarAux_boundaryCuts_class {S C : Type} (f : S -> C)
    {pi : Nat -> S} {rho : Nat -> QState f} {cut : Nat -> Nat}
    (hcut : BlockCuts cut)
    (hblock : ∀ n m, cut n ≤ m -> m < cut (n + 1) -> f (pi m) = (rho n).val)
    (k : Nat) :
    ∀ t m, ctlstarAux_boundaryCuts cut k t ≤ m ->
      m < ctlstarAux_boundaryCuts cut k (t + 1) ->
      f (pi (cut k + m)) = (rho (k + t)).val := by
  intro t m h1 h2
  dsimp [ctlstarAux_boundaryCuts] at h1 h2
  have hmono1 := psiPos_mono (fun i => Nat.le_of_lt (hcut.2 i))
    (show k ≤ k + t by omega)
  have hmono2 := psiPos_mono (fun i => Nat.le_of_lt (hcut.2 i))
    (show k ≤ k + (t + 1) by omega)
  have hlo : cut (k + t) ≤ cut k + m := by omega
  have hhi : cut k + m < cut (k + (t + 1)) := by omega
  exact hblock (k + t) (cut k + m) hlo hhi

/-- Cuts of a tail starting strictly inside block `k` at offset `b`.
INTERNAL: shifted and truncated cuts for an interior tail. -/
def ctlstarAux_insideCuts (cut : Nat -> Nat) (k b : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 => cut (k + t + 1) - b

/-- Interior-tail cuts remain a block-cut sequence inside a block.
INTERNAL: `BlockCuts` for `ctlstarAux_insideCuts`. -/
theorem ctlstarAux_insideCuts_blockCuts {cut : Nat -> Nat} (hcut : BlockCuts cut)
    {k b : Nat} (_hb1 : cut k ≤ b) (hb2 : b < cut (k + 1)) :
    BlockCuts (ctlstarAux_insideCuts cut k b) := by
  constructor
  · rfl
  · intro t
    cases t with
    | zero =>
        change 0 < cut (k + 0 + 1) - b
        have heq : k + 0 + 1 = k + 1 := by omega
        rw [heq]
        omega
    | succ t =>
        change cut (k + t + 1) - b < cut (k + (t + 1) + 1) - b
        have heq : k + (t + 1) + 1 = k + t + 1 + 1 := by omega
        rw [heq]
        have hstrict := hcut.2 (k + t + 1)
        have hmono := psiPos_mono (fun i => Nat.le_of_lt (hcut.2 i))
          (show k + 1 ≤ k + t + 1 by omega)
        have hb_le : b ≤ cut (k + t + 1) := le_trans (le_of_lt hb2) hmono
        omega

/-- Block classes are preserved when starting a concrete path inside block `k`
at index `b`, with the quotient tail starting at block `k`.
INTERNAL: class matching for interior-tail cuts. -/
theorem ctlstarAux_insideCuts_class {S C : Type} (f : S -> C)
    {pi : Nat -> S} {rho : Nat -> QState f} {cut : Nat -> Nat}
    (hcut : BlockCuts cut)
    (hblock : ∀ n m, cut n ≤ m -> m < cut (n + 1) -> f (pi m) = (rho n).val)
    {k b : Nat} (hb1 : cut k ≤ b) (hb2 : b < cut (k + 1)) :
    ∀ t m, ctlstarAux_insideCuts cut k b t ≤ m ->
      m < ctlstarAux_insideCuts cut k b (t + 1) ->
      f (pi (b + m)) = (rho (k + t)).val := by
  intro t m h1 h2
  cases t with
  | zero =>
      have h2' : m < cut (k + 1) - b := by
        simpa [ctlstarAux_insideCuts] using h2
      have hhi : b + m < cut (k + 1) := by omega
      have hlo : cut k ≤ b + m := by omega
      have h := hblock k (b + m) hlo hhi
      simpa using h
  | succ t =>
      have h1' : cut (k + t + 1) - b ≤ m := by
        simpa [ctlstarAux_insideCuts] using h1
      have h2' : m < cut (k + (t + 1) + 1) - b := by
        simpa [ctlstarAux_insideCuts] using h2
      have hmono := psiPos_mono (fun i => Nat.le_of_lt (hcut.2 i))
        (show k + 1 ≤ k + t + 1 by omega)
      have hb_le : b ≤ cut (k + t + 1) := le_trans (le_of_lt hb2) hmono
      have hlo : cut (k + t + 1) ≤ b + m := by omega
      have hhi : b + m < cut (k + (t + 1) + 1) := by omega
      have h := hblock (k + t + 1) (b + m) hlo hhi
      have hk : k + (t + 1) = k + t + 1 := by omega
      rw [hk]
      exact h

/-- Pointwise state-formula satisfaction is invariant under the quotient map.
INTERNAL: statement shape for the mutual structural induction. -/
def ctlstarAux_StateGood {S Pi C : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (obs : S -> Set Pi) (f : S -> C)
    (phi : SForm Pi) : Prop :=
  ∀ s : S, SatState (Trans sigma) obs s phi ↔
    SatState (QTrans sigma f) (QObs obs f) ⟨f s, ⟨s, rfl⟩⟩ phi

/-- Path-formula satisfaction is invariant for block-corresponding paths.
INTERNAL: statement shape for the mutual structural induction. -/
def ctlstarAux_PathGood {S Pi C : Type} {k : Nat}
    (sigma : Fin k -> S -> S) (obs : S -> Set Pi) (f : S -> C)
    (psi : PForm Pi) : Prop :=
  ∀ {pi : Nat -> S} {rho : Nat -> QState f} {cut : Nat -> Nat},
    InfinitePath (Trans sigma) (pi 0) pi ->
    InfinitePath (QTrans sigma f) (rho 0) rho ->
    BlockCuts cut ->
    (∀ n m, cut n ≤ m -> m < cut (n + 1) -> f (pi m) = (rho n).val) ->
    (SatPath (Trans sigma) obs pi psi ↔
      SatPath (QTrans sigma f) (QObs obs f) rho psi)

/-- Mutual structural induction on `SForm` and `PForm`: pointwise state
equivalence and block-corresponding path equivalence.
INTERNAL: CTL*-without-next stutter invariance. -/
theorem ctlstarAux_good_all {S Pi C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {obs : S -> Set Pi} {f : S -> C}
    (hB : StutterInsensitiveBisimulation (Trans sigma) obs (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t) :
    ∀ n : Nat,
      (∀ phi : SForm Pi, ctlstarAux_sSize phi = n ->
        ctlstarAux_StateGood sigma obs f phi) ∧
      (∀ psi : PForm Pi, ctlstarAux_pSize psi = n ->
        ctlstarAux_PathGood sigma obs f psi) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have getS : ∀ {phi : SForm Pi}, ctlstarAux_sSize phi < n ->
          ctlstarAux_StateGood sigma obs f phi :=
        fun h => (ih _ h).1 _ rfl
      have getP : ∀ {psi : PForm Pi}, ctlstarAux_pSize psi < n ->
          ctlstarAux_PathGood sigma obs f psi :=
        fun h => (ih _ h).2 _ rfl
      refine ⟨?_, ?_⟩
      · intro phi hsize
        cases phi with
        | top =>
            unfold ctlstarAux_StateGood
            intro s
            simp [SatState]
        | atom p =>
            unfold ctlstarAux_StateGood
            intro s
            simp only [SatState]
            rw [ctlstarAux_qObs_class obs f hB.2.1 s]
        | conj a b =>
            have hconj : ctlstarAux_sSize (SForm.conj a b) =
                1 + ctlstarAux_sSize a + ctlstarAux_sSize b := rfl
            have hsa : ctlstarAux_sSize a < n := by omega
            have hsb : ctlstarAux_sSize b < n := by omega
            have hIa : ctlstarAux_StateGood sigma obs f a :=
              getS (phi := a) hsa
            have hIb : ctlstarAux_StateGood sigma obs f b :=
              getS (phi := b) hsb
            unfold ctlstarAux_StateGood
            intro s
            simp only [SatState]
            exact and_congr (hIa s) (hIb s)
        | neg a =>
            have hneg : ctlstarAux_sSize (SForm.neg a) =
                1 + ctlstarAux_sSize a := rfl
            have hsa : ctlstarAux_sSize a < n := by omega
            have hIa : ctlstarAux_StateGood sigma obs f a :=
              getS (phi := a) hsa
            unfold ctlstarAux_StateGood
            intro s
            simp only [SatState]
            exact not_congr (hIa s)
        | exPath psi =>
            have hex : ctlstarAux_sSize (SForm.exPath psi) =
                1 + ctlstarAux_pSize psi := rfl
            have hsp : ctlstarAux_pSize psi < n := by omega
            have hIp : ctlstarAux_PathGood sigma obs f psi :=
              getP (psi := psi) hsp
            unfold ctlstarAux_StateGood
            intro s
            simp only [SatState]
            constructor
            · rintro ⟨pi, hpi, hsat⟩
              obtain ⟨rho, cut, hrho0, hrhoPath, hcut, hblock⟩ :=
                ctlstarAux_forward_lift (sigma := sigma) (f := f) hB.2.2 hpi
              have hpiRefl : InfinitePath (Trans sigma) (pi 0) pi := ⟨rfl, hpi.2⟩
              have hrhoRefl : InfinitePath (QTrans sigma f) (rho 0) rho :=
                ⟨rfl, hrhoPath.2⟩
              have hsatQ : SatPath (QTrans sigma f) (QObs obs f) rho psi :=
                (hIp (pi := pi) (rho := rho) (cut := cut)
                  hpiRefl hrhoRefl hcut hblock).mp hsat
              exact ⟨rho, ⟨hrho0, hrhoPath.2⟩, hsatQ⟩
            · rintro ⟨rho, hrho, hsatQ⟩
              obtain ⟨pi, cut, hpi, hcut, hblock⟩ :=
                ctlstarAux_lift_quotient_path hB.2.2 htotal hrho
              have hpiRefl : InfinitePath (Trans sigma) (pi 0) pi := ⟨rfl, hpi.2⟩
              have hrhoRefl : InfinitePath (QTrans sigma f) (rho 0) rho :=
                ⟨rfl, hrho.2⟩
              have hsatC : SatPath (Trans sigma) obs pi psi :=
                (hIp (pi := pi) (rho := rho) (cut := cut)
                  hpiRefl hrhoRefl hcut hblock).mpr hsatQ
              exact ⟨pi, hpi, hsatC⟩
      · intro psi hsize
        cases psi with
        | ofState phi =>
            have hof : ctlstarAux_pSize (PForm.ofState phi) =
                1 + ctlstarAux_sSize phi := rfl
            have hsp : ctlstarAux_sSize phi < n := by omega
            have hIs : ctlstarAux_StateGood sigma obs f phi :=
              getS (phi := phi) hsp
            unfold ctlstarAux_PathGood
            intro pi rho cut hpi hrho hcut hblock
            have hcut0 : cut 0 = 0 := hcut.1
            have hcut1 : 0 < cut 1 := by
              have hs := hcut.2 0
              rw [hcut0] at hs
              exact hs
            have hblock0 : f (pi 0) = (rho 0).val :=
              hblock 0 0 (by rw [hcut0]) hcut1
            have hq : rho 0 = ⟨f (pi 0), ⟨pi 0, rfl⟩⟩ :=
              ctlstarAux_qState_eq hblock0
            simp only [SatPath]
            rw [hq]
            exact hIs (pi 0)
        | conj a b =>
            have hconj : ctlstarAux_pSize (PForm.conj a b) =
                1 + ctlstarAux_pSize a + ctlstarAux_pSize b := rfl
            have hsa : ctlstarAux_pSize a < n := by omega
            have hsb : ctlstarAux_pSize b < n := by omega
            have hIa : ctlstarAux_PathGood sigma obs f a :=
              getP (psi := a) hsa
            have hIb : ctlstarAux_PathGood sigma obs f b :=
              getP (psi := b) hsb
            unfold ctlstarAux_PathGood
            intro pi rho cut hpi hrho hcut hblock
            simp only [SatPath]
            exact and_congr
              (hIa hpi hrho hcut hblock)
              (hIb hpi hrho hcut hblock)
        | neg a =>
            have hneg : ctlstarAux_pSize (PForm.neg a) =
                1 + ctlstarAux_pSize a := rfl
            have hsa : ctlstarAux_pSize a < n := by omega
            have hIa : ctlstarAux_PathGood sigma obs f a :=
              getP (psi := a) hsa
            unfold ctlstarAux_PathGood
            intro pi rho cut hpi hrho hcut hblock
            simp only [SatPath]
            exact not_congr (hIa hpi hrho hcut hblock)
        | «until» a b =>
            have hunt : ctlstarAux_pSize (PForm.until a b) =
                1 + ctlstarAux_pSize a + ctlstarAux_pSize b := rfl
            have hsa : ctlstarAux_pSize a < n := by omega
            have hsb : ctlstarAux_pSize b < n := by omega
            have hIa : ctlstarAux_PathGood sigma obs f a :=
              getP (psi := a) hsa
            have hIb : ctlstarAux_PathGood sigma obs f b :=
              getP (psi := b) hsb
            unfold ctlstarAux_PathGood
            intro pi rho cut hpi hrho hcut hblock
            simp only [SatPath]
            constructor
            · rintro ⟨n0, hb_n, ha_pre⟩
              let k := psiBlockOf cut n0
              have hbounds : cut k ≤ n0 ∧ n0 < cut (k + 1) := by
                simpa [k] using psiBlockOf_spec hcut.1 hcut.2 n0
              have hcutk : cut k ≤ n0 := hbounds.1
              have hcutk1 : n0 < cut (k + 1) := hbounds.2
              let piIn : Nat -> S := fun t => pi (n0 + t)
              let rhoK : Nat -> QState f := fun t => rho (k + t)
              let cutIn := ctlstarAux_insideCuts cut k n0
              have hpiIn : InfinitePath (Trans sigma) (piIn 0) piIn := by
                apply ctlstarAux_infinitePath_refl
                intro t
                have hsteps := ctlstarAux_pathSteps_tail hpi.2 n0 t
                simpa [piIn] using hsteps
              have hrhoK : InfinitePath (QTrans sigma f) (rhoK 0) rhoK := by
                apply ctlstarAux_infinitePath_refl
                intro t
                have hsteps := ctlstarAux_pathSteps_tail hrho.2 k t
                simpa [rhoK] using hsteps
              have hcutIn : BlockCuts cutIn :=
                ctlstarAux_insideCuts_blockCuts hcut hcutk hcutk1
              have hblockIn : ∀ t m, cutIn t ≤ m -> m < cutIn (t + 1) ->
                  f (piIn m) = (rhoK t).val := by
                intro t m h1 h2
                have h := ctlstarAux_insideCuts_class f hcut hblock hcutk hcutk1
                  t m h1 h2
                simpa [piIn, rhoK] using h
              have htailEq : (fun q => pi (q + n0)) = piIn := by
                funext q
                simp [piIn, Nat.add_comm]
              have hb_n' : SatPath (Trans sigma) obs piIn b := by
                rw [htailEq] at hb_n
                exact hb_n
              have hbK : SatPath (QTrans sigma f) (QObs obs f) rhoK b :=
                (hIb (pi := piIn) (rho := rhoK) (cut := cutIn)
                  hpiIn hrhoK hcutIn hblockIn).mp hb_n'
              refine ⟨k, ?_, ?_⟩
              · have hrhoEq : (fun q => rho (q + k)) = rhoK := by
                  funext q
                  simp [rhoK, Nat.add_comm]
                rw [hrhoEq]
                exact hbK
              · intro j hj
                have hjk : j < k := hj
                have hcut_lt : cut j < cut k :=
                  psiPos_strict_mono hcut.2 hjk
                have hcutj_lt_n0 : cut j < n0 := lt_of_lt_of_le hcut_lt hcutk
                have hAconcrete : SatPath (Trans sigma) obs
                    (fun q => pi (q + cut j)) a :=
                  ha_pre (cut j) hcutj_lt_n0
                let piB : Nat -> S := fun t => pi (cut j + t)
                let rhoJ : Nat -> QState f := fun t => rho (j + t)
                let cutB := ctlstarAux_boundaryCuts cut j
                have hpiB : InfinitePath (Trans sigma) (piB 0) piB := by
                  apply ctlstarAux_infinitePath_refl
                  intro t
                  have hsteps := ctlstarAux_pathSteps_tail hpi.2 (cut j) t
                  simpa [piB] using hsteps
                have hrhoJ : InfinitePath (QTrans sigma f) (rhoJ 0) rhoJ := by
                  apply ctlstarAux_infinitePath_refl
                  intro t
                  have hsteps := ctlstarAux_pathSteps_tail hrho.2 j t
                  simpa [rhoJ] using hsteps
                have hcutB : BlockCuts cutB :=
                  ctlstarAux_boundaryCuts_blockCuts hcut j
                have hblockB : ∀ t m, cutB t ≤ m -> m < cutB (t + 1) ->
                    f (piB m) = (rhoJ t).val := by
                  intro t m h1 h2
                  have h := ctlstarAux_boundaryCuts_class f hcut hblock j t m h1 h2
                  simpa [piB, rhoJ] using h
                have hAconcrete' : SatPath (Trans sigma) obs piB a := by
                  have heq : (fun q => pi (q + cut j)) = piB := by
                    funext q
                    simp [piB, Nat.add_comm]
                  rw [heq] at hAconcrete
                  exact hAconcrete
                have hAQJ : SatPath (QTrans sigma f) (QObs obs f) rhoJ a :=
                  (hIa (pi := piB) (rho := rhoJ) (cut := cutB)
                    hpiB hrhoJ hcutB hblockB).mp hAconcrete'
                have hrhoEqJ : (fun q => rho (q + j)) = rhoJ := by
                  funext q
                  simp [rhoJ, Nat.add_comm]
                rw [hrhoEqJ]
                exact hAQJ
            · rintro ⟨N, hbN, haPreQ⟩
              let n0 := cut N
              let piN : Nat -> S := fun t => pi (n0 + t)
              let rhoN : Nat -> QState f := fun t => rho (N + t)
              let cutN := ctlstarAux_boundaryCuts cut N
              have hpiN : InfinitePath (Trans sigma) (piN 0) piN := by
                apply ctlstarAux_infinitePath_refl
                intro t
                have hsteps := ctlstarAux_pathSteps_tail hpi.2 n0 t
                simpa [piN] using hsteps
              have hrhoN : InfinitePath (QTrans sigma f) (rhoN 0) rhoN := by
                apply ctlstarAux_infinitePath_refl
                intro t
                have hsteps := ctlstarAux_pathSteps_tail hrho.2 N t
                simpa [rhoN] using hsteps
              have hcutN : BlockCuts cutN :=
                ctlstarAux_boundaryCuts_blockCuts hcut N
              have hblockN : ∀ t m, cutN t ≤ m -> m < cutN (t + 1) ->
                  f (piN m) = (rhoN t).val := by
                intro t m h1 h2
                have h := ctlstarAux_boundaryCuts_class f hcut hblock N t m h1 h2
                simpa [piN, rhoN, n0] using h
              have hbN' : SatPath (QTrans sigma f) (QObs obs f) rhoN b := by
                have hrhoEqN : (fun q => rho (q + N)) = rhoN := by
                  funext q
                  simp [rhoN, Nat.add_comm]
                rw [← hrhoEqN]
                exact hbN
              have hbConcreteN : SatPath (Trans sigma) obs piN b :=
                (hIb (pi := piN) (rho := rhoN) (cut := cutN)
                  hpiN hrhoN hcutN hblockN).mpr hbN'
              refine ⟨n0, ?_, ?_⟩
              · have hpiEqN : (fun q => pi (q + n0)) = piN := by
                  funext q
                  simp [piN, Nat.add_comm]
                rw [hpiEqN]
                exact hbConcreteN
              · intro m hm
                let k := psiBlockOf cut m
                have hbounds : cut k ≤ m ∧ m < cut (k + 1) := by
                  simpa [k] using psiBlockOf_spec hcut.1 hcut.2 m
                have hm1 : cut k ≤ m := hbounds.1
                have hm2 : m < cut (k + 1) := hbounds.2
                have hklt : k < N := by
                  apply ctlstarAux_lt_of_cut_lt hcut
                  exact lt_of_le_of_lt hm1 hm
                have hAq : SatPath (QTrans sigma f) (QObs obs f)
                    (fun q => rho (q + k)) a :=
                  haPreQ k hklt
                let piM : Nat -> S := fun t => pi (m + t)
                let rhoK : Nat -> QState f := fun t => rho (k + t)
                let cutIn := ctlstarAux_insideCuts cut k m
                have hpiM : InfinitePath (Trans sigma) (piM 0) piM := by
                  apply ctlstarAux_infinitePath_refl
                  intro t
                  have hsteps := ctlstarAux_pathSteps_tail hpi.2 m t
                  simpa [piM] using hsteps
                have hrhoK : InfinitePath (QTrans sigma f) (rhoK 0) rhoK := by
                  apply ctlstarAux_infinitePath_refl
                  intro t
                  have hsteps := ctlstarAux_pathSteps_tail hrho.2 k t
                  simpa [rhoK] using hsteps
                have hcutIn : BlockCuts cutIn :=
                  ctlstarAux_insideCuts_blockCuts hcut hm1 hm2
                have hblockIn : ∀ t q, cutIn t ≤ q -> q < cutIn (t + 1) ->
                    f (piM q) = (rhoK t).val := by
                  intro t q h1 h2
                  have h := ctlstarAux_insideCuts_class f hcut hblock hm1 hm2
                    t q h1 h2
                  simpa [piM, rhoK] using h
                have hAq' : SatPath (QTrans sigma f) (QObs obs f) rhoK a := by
                  have hrhoEqK : (fun q => rho (q + k)) = rhoK := by
                    funext q
                    simp [rhoK, Nat.add_comm]
                  rw [← hrhoEqK]
                  exact hAq
                have hAconc : SatPath (Trans sigma) obs piM a :=
                  (hIa (pi := piM) (rho := rhoK) (cut := cutIn)
                    hpiM hrhoK hcutIn hblockIn).mpr hAq'
                have hpiEqM : (fun q => pi (q + m)) = piM := by
                  funext q
                  simp [piM, Nat.add_comm]
                rw [hpiEqM]
                exact hAconc

/-- A label-preserving stutter-insensitive bisimulation whose relation is the
kernel of `f` makes the extracted quotient preserve all CTL*-without-next state
formulas.
INTERNAL: generic quotient-preservation theorem assembled from the mutual
structural induction. -/
theorem ctlstarAux_quotientPreserves_of_bisim {S Pi C : Type} {k : Nat}
    {sigma : Fin k -> S -> S} {I : Set S} {obs : S -> Set Pi} {f : S -> C}
    (hB : StutterInsensitiveBisimulation (Trans sigma) obs (Kernel f))
    (htotal : ∀ s : S, ∃ t : S, Trans sigma s t) :
    QuotientPreservesCTLStar sigma I obs f := by
  unfold QuotientPreservesCTLStar
  intro phi
  have hgood : ctlstarAux_StateGood sigma obs f phi :=
    (ctlstarAux_good_all hB htotal (ctlstarAux_sSize phi)).1 phi rfl
  unfold SatSystem
  constructor
  · intro hL q hq
    unfold QInit QInitQuery at hq
    obtain ⟨s, hsI, hfs⟩ := hq
    have hqeq : q = ⟨f s, ⟨s, rfl⟩⟩ := ctlstarAux_qState_eq hfs
    rw [hqeq]
    exact (hgood s).mp (hL s hsI)
  · intro hQ s hsI
    have hqinit : QInit I f ⟨f s, ⟨s, rfl⟩⟩ := by
      unfold QInit QInitQuery
      exact ⟨s, hsI, rfl⟩
    exact (hgood s).mpr (hQ _ hqinit)

end Formalization30AbateCav25Bisim.Analysis

/-- Proof-side owner for `Formalization30AbateCav25Bisim.formalization30abatecav25bisim_ctlstar`; its statement is fixed by the proof charter.
PAPER: batch-root.tex:323-326; text/prelims.tex:331-334 -/
theorem Formalization30AbateCav25Bisim.Analysis.ctlstarQuotientOwner (hprior : Prior) {S Pi : Type} (M : LabelledTS S Pi) (c0 cfin : Program.CEGISState S) (hLP0 : TemplateLabelPreserving M.obs c0.template) (run : Program.CEGISRun M.sigma M.obs c0 cfin) (theta_hat : cfin.template.Theta) (eta_hat : cfin.template.C -> cfin.template.H) (hrun : Program.RunEndsUnsat run theta_hat eta_hat) : QuotientPreservesCTLStar M.sigma M.I M.obs (cfin.template.f theta_hat) := by
  have hB : StutterInsensitiveBisimulation (Trans M.sigma) M.obs
      (Kernel (cfin.template.f theta_hat)) :=
    Formalization30AbateCav25Bisim.Analysis.bisimulationOwner hprior M c0 cfin
      hLP0 run theta_hat eta_hat hrun
  have htotal : ∀ s : S, ∃ t : S, Trans M.sigma s t := by
    intro s
    have hne : Nonempty S := ⟨s⟩
    have hk : 0 < M.k := M.hk hne
    exact Formalization30AbateCav25Bisim.Analysis.ctlstarAux_trans_total hk s
  exact Formalization30AbateCav25Bisim.Analysis.ctlstarAux_quotientPreserves_of_bisim
    hB htotal

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · closed `ctlstarQuotientOwner` by generic quotient preservation from stutter-insensitive bisimulation: forward class compression, backward block lifting, and mutual `SForm`/`PForm` structural induction
-/
