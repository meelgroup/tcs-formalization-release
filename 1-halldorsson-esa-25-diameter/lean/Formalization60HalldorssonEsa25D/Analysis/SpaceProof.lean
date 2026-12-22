import Formalization60HalldorssonEsa25D.Model.Prior
import Formalization60HalldorssonEsa25D.Model.Program
import Formalization60HalldorssonEsa25D.Meta.ModelClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalization60HalldorssonEsa25D.Interface.Encoding
import Formalization60HalldorssonEsa25D.Interface.Pseudocode
import Formalization60HalldorssonEsa25D.Interface.ProgramModel
import Formalization60HalldorssonEsa25D.Analysis.ExponGrowth
import Formalization60HalldorssonEsa25D.Analysis.CountBound

/-!
# Analysis/SpaceProof — the cardinality half of `th:main`

This file proves the first claim of the paper's main theorem
(`th:main`, arxiv.tex:254): after every processed prefix the current cover holds at
most `1 + log(80/ε²)/log(1+ε²/8)` balls.

The argument is the paper's: line 3 keeps only balls whose radius is at least
`ε² r / 80` where `r` is the radius of the last created ball, and consecutive
created radii grow by a factor `1 + ε²/8` (`lm:expon`, proved in
`Analysis/ExponGrowth`).  A positive geometric progression whose smallest term is
`ε²/80` of its largest has at most `1 + log(80/ε²)/log(1+ε²/8)` terms; this is
`Analysis/CountBound.count_bound`.

To connect `lm:expon` to the run, the file carries a state invariant
`CardSpaceInv` recording:

* the current cover is a subset of the creation history, whose reverse satisfies
  `GrowDown (1+ε²/8)` (the `lm:expon` chain);
* every cover ball contains `p₁` and its own guard, and has radius at least the
  line-3 deletion threshold of `lastBall`;
* all history radii are non-negative;
* every deleted guard in `ghost` is within `ε² r(last)/40` of `p₁` (`lm:close`);
* `lastBall` is the exact MEB of `coreset ∪ ghost` (the ghost bridge used by
  `lm:expon`), or has radius `0` (the initial ball);
* either the history is the singleton initial ball, or `lastBall` has positive
  radius.

The single-step preservation is `sc_spaceInv_step`, the fold induction is
`sc_spaceInv_run`, and the cardinality assembly is `sc_cardBound`.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| state invariant behind the count (210–211, 226, 240) | `CardSpaceInv` |
| `lm:expon` growth of consecutive radii (202–231) | `Analysis.meb_radius_growth` |
| `lm:close` deleted guards within `ε²r/40` (182–197) | `CardSpaceInv.hghost` |
| ghost bridge `lastBall = MEB(Q ∪ D)` (210–211) | `CardSpaceInv.hbridge`, `sc_ghost_bridge` |
| count from `lm:expon` + line 3 (254, 257) | `sc_cardBound`, `Analysis.count_bound` |

No resource currency is introduced here: the file only proves the real inequality
`CardBound` about `State.cover`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Formalization60HalldorssonEsa25D
namespace Analysis

open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Interface
open Formalization60HalldorssonEsa25D.Program

attribute [local instance] Classical.decEq Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Definitional handles for the subroutines -/

/-- The coreset of line 4, as the explicit `insert`. -/
theorem sc_coreset_eq (p1 : E) (cover : Finset (Ball E)) :
    Model.coreset p1 cover = insert p1 (cover.image Ball.guard) := rfl

/-- `p₁` is always in the coreset. -/
theorem sc_p1_mem_coreset (p1 : E) (cover : Finset (Ball E)) :
    p1 ∈ Model.coreset p1 cover := by
  rw [sc_coreset_eq]; exact Finset.mem_insert_self _ _

/-- The center of the newly created ball is the exact-MEB center on `Q ∪ {p}`. -/
theorem sc_newBall_center (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    (Pseudocode.newBall meb p1 cover p).center =
      (meb.ball (Model.coreset p1 cover ∪ {p})).1 := by
  simp only [Pseudocode.newBall]

/-- The radius of the newly created ball is the exact-MEB radius on `Q ∪ {p}`. -/
theorem sc_newBall_radius (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    (Pseudocode.newBall meb p1 cover p).radius =
      (meb.ball (Model.coreset p1 cover ∪ {p})).2 := by
  simp only [Pseudocode.newBall]

/-- The guard of the newly created ball is the arriving point `p`. -/
theorem sc_newBall_guard (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    (Pseudocode.newBall meb p1 cover p).guard = p := rfl

/-- The new cover is the new ball inserted into the retained old balls. -/
theorem sc_nextCover_eq (ε : ℝ) (B : Ball E) (cover : Finset (Ball E)) :
    Pseudocode.nextCover ε B cover =
      insert B (cover.filter (fun D => Pseudocode.retained ε B.radius D)) := by
  simp only [Pseudocode.nextCover, Pseudocode.survived]

/-- The ghost set is the guards of the deleted old balls outside the new coreset. -/
theorem sc_nextGhost_eq (p1 : E) (old new : Finset (Ball E)) :
    Pseudocode.nextGhost p1 old new =
      ((old \ new).image Ball.guard) \ Model.coreset p1 new := by
  simp only [Pseudocode.nextGhost, Pseudocode.nextCoreset]

/-- The radius of the new ball is non-negative: it contains the arriving point. -/
theorem sc_newBall_radius_nonneg (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    0 ≤ (Pseudocode.newBall meb p1 cover p).radius := by
  rw [sc_newBall_radius]
  have hne : (Model.coreset p1 cover ∪ {p}).Nonempty :=
    ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self p)⟩
  have hp : p ∈ Model.coreset p1 cover ∪ {p} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self p)
  exact le_trans dist_nonneg (meb.contains _ hne hp)

/-- A newly created ball has strictly positive radius: otherwise `p` would coincide
with `p₁` and be covered. -/
theorem sc_newBall_radius_pos (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε)
    {p1 : E} {p : E} {cover : Finset (Ball E)}
    (hne : cover.Nonempty) (hallp1 : ∀ B ∈ cover, dist p1 B.center ≤ B.radius)
    (hnot : ¬ Pseudocode.covered ε cover p) :
    0 < (Pseudocode.newBall meb p1 cover p).radius := by
  rw [sc_newBall_radius]
  by_contra hle
  push_neg at hle
  set cr := meb.ball (Model.coreset p1 cover ∪ {p}) with hcr
  have hne' : (Model.coreset p1 cover ∪ {p}).Nonempty :=
    ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self p)⟩
  have hp1mem : p1 ∈ Model.coreset p1 cover ∪ {p} :=
    Finset.mem_union_left _ (sc_p1_mem_coreset p1 cover)
  have hpmem : p ∈ Model.coreset p1 cover ∪ {p} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self p)
  have hdp : dist p cr.1 ≤ cr.2 := meb.contains _ hne' hpmem
  have hdp1 : dist p1 cr.1 ≤ cr.2 := meb.contains _ hne' hp1mem
  have hzero : dist p p1 = 0 := by
    have hdp1' : dist cr.1 p1 ≤ cr.2 := by rw [dist_comm]; exact hdp1
    have h1 : dist p p1 ≤ dist p cr.1 + dist cr.1 p1 := dist_triangle p cr.1 p1
    have h2 : dist p cr.1 + dist cr.1 p1 ≤ 0 := by linarith
    exact le_antisymm (le_trans h1 h2) dist_nonneg
  have hpeq : p = p1 := dist_eq_zero.mp hzero
  rcases hne with ⟨B, hB⟩
  apply hnot
  refine ⟨B, hB, ?_⟩
  rw [hpeq]
  have hle1 : dist p1 B.center ≤ B.radius := hallp1 B hB
  have hrnn : 0 ≤ B.radius := le_trans dist_nonneg hle1
  calc dist p1 B.center ≤ B.radius := hle1
    _ ≤ (1 + ε) * B.radius := by nlinarith [hrnn, hε0]

/-! ## The ghost bridge -/

/-- The set identity behind the ghost bridge: after one creation, the new coreset
together with the new ghost set is the old coreset together with the arriving point.
This is `Q_new ∪ D = Q_pre ∪ {p}` (arxiv.tex:210–211, 226). -/
theorem sc_ghost_bridge (p1 : E) (B : Ball E) (ε : ℝ)
    (S : Finset (Ball E)) :
    Model.coreset p1 (Pseudocode.nextCover ε B S) ∪
        Pseudocode.nextGhost p1 S (Pseudocode.nextCover ε B S) =
      Model.coreset p1 S ∪ {(B.guard : E)} := by
  rw [sc_nextCover_eq, sc_nextGhost_eq]
  set K := S.filter (fun D => Pseudocode.retained ε B.radius D) with hK
  set NC := insert B K with hNC
  have hQold : Model.coreset p1 S = insert p1 (S.image Ball.guard) := sc_coreset_eq p1 S
  have hQnew : Model.coreset p1 NC = insert p1 (NC.image Ball.guard) := sc_coreset_eq p1 NC
  ext x
  constructor
  · intro hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [hQnew, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [hQold, Finset.mem_union]
        exact Or.inl (Finset.mem_insert_self _ _)
      · rw [Finset.mem_image] at hx
        obtain ⟨D, hD, rfl⟩ := hx
        rw [hNC, Finset.mem_insert] at hD
        rcases hD with rfl | hD
        · rw [Finset.mem_union]
          exact Or.inr (Finset.mem_singleton_self _)
        · rw [Finset.mem_union]
          refine Or.inl ?_
          rw [hQold, Finset.mem_insert]
          right
          rw [Finset.mem_image]
          exact ⟨D, (Finset.mem_filter.mp hD).1, rfl⟩
    · rw [Finset.mem_sdiff] at hx
      obtain ⟨hximg, _⟩ := hx
      rw [Finset.mem_image] at hximg
      obtain ⟨D, hD, rfl⟩ := hximg
      rw [Finset.mem_sdiff] at hD
      obtain ⟨hDS, _⟩ := hD
      rw [Finset.mem_union]
      refine Or.inl ?_
      rw [hQold, Finset.mem_insert]
      right
      rw [Finset.mem_image]
      exact ⟨D, hDS, rfl⟩
  · intro hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [hQold, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [Finset.mem_union]
        left
        rw [hQnew]
        exact Finset.mem_insert_self _ _
      · rw [Finset.mem_image] at hx
        obtain ⟨D, hDS, rfl⟩ := hx
        by_cases hDNC : D ∈ NC
        · rw [Finset.mem_union]
          left
          rw [hQnew, Finset.mem_insert]
          right
          rw [Finset.mem_image]
          exact ⟨D, hDNC, rfl⟩
        · rw [Finset.mem_union]
          by_cases hg : D.guard ∈ Model.coreset p1 NC
          · exact Or.inl hg
          · right
            rw [Finset.mem_sdiff]
            refine ⟨?_, hg⟩
            rw [Finset.mem_image]
            exact ⟨D, Finset.mem_sdiff.mpr ⟨hDS, hDNC⟩, rfl⟩
    · rw [Finset.mem_singleton] at hx
      subst hx
      rw [Finset.mem_union]
      left
      rw [hQnew, Finset.mem_insert]
      right
      rw [Finset.mem_image]
      exact ⟨B, Finset.mem_insert_self _ _, rfl⟩

/-! ## The state invariant -/

/-- The state invariant behind the cardinality bound of `th:main` (arxiv.tex:254).
The fields are described in the module docstring. -/
structure CardSpaceInv (meb : MEB E) (ε : ℝ) (p1 : E) (s : State E) : Prop where
  /-- The creation history is nonempty. -/
  hrev_ne : s.history.reverse ≠ []
  /-- The most recently created ball is the last entry of the history. -/
  hrev_head : s.history.reverse.head? = some s.lastBall
  /-- The last created ball is still in the cover. -/
  hlast_cover : s.lastBall ∈ s.cover
  /-- The cover is a subset of the creation history. -/
  hcover_hist : ∀ B ∈ s.cover, B ∈ s.history
  /-- Every cover ball contains `p₁`. -/
  hp1_ball : ∀ B ∈ s.cover, p1 ∈ B.carrier
  /-- Every cover ball contains its own guard. -/
  hguard_ball : ∀ B ∈ s.cover, B.guard ∈ B.carrier
  /-- Every cover ball meets the line-3 deletion threshold of `lastBall`. -/
  hthr : ∀ B ∈ s.cover, (ε ^ 2 / 80) * s.lastBall.radius ≤ B.radius
  /-- All creation-history radii are non-negative. -/
  hrad_nonneg : ∀ B ∈ s.history, 0 ≤ B.radius
  /-- Radius growth on the reversed creation history (`lm:expon`). -/
  hgrow : GrowDown (1 + ε ^ 2 / 8) s.history.reverse
  /-- Every deleted guard is within `ε² r(last)/40` of `p₁` (`lm:close`). -/
  hghost : ∀ x ∈ s.ghost, dist x p1 ≤ ε ^ 2 * s.lastBall.radius / 40
  /-- The ghost bridge: `lastBall` is the exact MEB of `coreset ∪ ghost`, or the
  initial radius-0 ball. -/
  hbridge : s.lastBall.radius = 0 ∨
    (s.lastBall.center, s.lastBall.radius) =
      meb.ball (Model.coreset p1 s.cover ∪ s.ghost)
  /-- Either the history is just the initial ball, or the last ball has positive
  radius. -/
  hsingle_or_pos : s.history.length = 1 ∨ 0 < s.lastBall.radius

/-- The initial state satisfies the invariant. -/
theorem sc_spaceInv_initial (meb : MEB E) (ε : ℝ) (p1 : E) :
    CardSpaceInv meb ε p1 (initialState p1) := by
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, by simp, by simp, ?_,
    by simp, Or.inl rfl, by simp⟩
  · intro B hB
    simp only [initialState_cover, Finset.mem_singleton] at hB
    subst hB; simp
  · intro B hB
    simp only [initialState_cover, Finset.mem_singleton] at hB
    subst hB; simp [Ball.carrier]
  · intro B hB
    simp only [initialState_cover, Finset.mem_singleton] at hB
    subst hB; simp [Ball.carrier]
  · simp [GrowDown]

/-! ## Radius growth across one creation (`lm:expon`) -/

/-- Prepending a larger ball to a `GrowDown q` list preserves `GrowDown q`. -/
theorem sc_growDown_cons {q : ℝ} {B L : Ball E} {l : List (Ball E)}
    (hhead : l.head? = some L) (hpair : q * L.radius ≤ B.radius)
    (hg : GrowDown q l) : GrowDown q (B :: l) := by
  cases l with
  | nil => exact trivial
  | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨hpair, hg⟩

/-- The paper's `lm:expon` in the form needed at a creation: the new ball has
radius at least `(1+ε²/8)` times the radius of the previous ball. -/
theorem sc_pair_growth (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {s : State E} {p : E} (h : CardSpaceInv meb ε p1 s)
    (hnot : ¬ Pseudocode.covered ε s.cover p) :
    (1 + ε ^ 2 / 8) * s.lastBall.radius ≤
      (Pseudocode.newBall meb p1 s.cover p).radius := by
  by_cases hz : s.lastBall.radius = 0
  · rw [hz, mul_zero]
    exact sc_newBall_radius_nonneg meb p1 s.cover p
  · have hbr := h.hbridge.resolve_left hz
    have hnneg : 0 ≤ s.lastBall.radius :=
      h.hrad_nonneg s.lastBall (h.hcover_hist s.lastBall h.hlast_cover)
    have hz' : 0 ≠ s.lastBall.radius := fun h0 => hz h0.symm
    have hr : 0 < s.lastBall.radius := lt_of_le_of_ne hnneg hz'
    have hfst : s.lastBall.center =
        (meb.ball (Model.coreset p1 s.cover ∪ s.ghost)).1 := congrArg Prod.fst hbr
    have hsnd : s.lastBall.radius =
        (meb.ball (Model.coreset p1 s.cover ∪ s.ghost)).2 := congrArg Prod.snd hbr
    have hB : (meb.ball (Model.coreset p1 s.cover ∪ s.ghost)).2 =
        s.lastBall.radius := hsnd.symm
    have hpc : (1 + ε) * s.lastBall.radius < dist p s.lastBall.center := by
      have h1 : ¬ dist p s.lastBall.center ≤ (1 + ε) * s.lastBall.radius :=
        fun hle => hnot ⟨s.lastBall, h.hlast_cover, hle⟩
      exact not_le.mp h1
    have hp : (1 + ε) * s.lastBall.radius <
        dist p (meb.ball (Model.coreset p1 s.cover ∪ s.ghost)).1 := by
      rw [← hfst]; exact hpc
    have hQ : (Model.coreset p1 s.cover).Nonempty :=
      ⟨p1, sc_p1_mem_coreset p1 s.cover⟩
    have hres := meb_radius_growth meb hε0 hε1 hQ (sc_p1_mem_coreset p1 s.cover)
      h.hghost hr hB hp
    rw [sc_newBall_radius]
    exact hres

/-! ## Single-step preservation -/

/-- One step preserves the invariant (`ardarxiv.tex:152-169`). -/
theorem sc_spaceInv_step (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {s : State E} {p : E} (h : CardSpaceInv meb ε p1 s) :
    CardSpaceInv meb ε p1
      (processOne meb ε (classicalDispatch (E := E) ε) p1 s p) := by
  rw [processOne_eq_pseudocode_step]
  by_cases hcov : ∃ B ∈ s.cover, dist p B.center ≤ (1 + ε) * B.radius
  · have hstep : Pseudocode.step meb ε p1 s p = s := by
      simp only [Pseudocode.step, Pseudocode.discard]
      rw [if_pos (show Pseudocode.covered ε s.cover p from hcov)]
    rw [hstep]; exact h
  · set B : Ball E := Pseudocode.newBall meb p1 s.cover p with hBdef
    set NC : Finset (Ball E) := Pseudocode.nextCover ε B s.cover with hNCdef
    set DG : Finset E := Pseudocode.nextGhost p1 s.cover NC with hDGdef
    have hstep : Pseudocode.step meb ε p1 s p =
        { cover := NC, ghost := DG, lastBall := B, history := s.history ++ [B] } := by
      simp only [Pseudocode.step, Pseudocode.discard, Pseudocode.nextHistory]
      rw [if_neg (show ¬ Pseudocode.covered ε s.cover p from hcov)]
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ?_, Or.inr ?_⟩
    · -- history nonempty in reverse
      simp
    · -- head of reversed history is the new last ball
      simp [List.reverse_append]
    · -- the new ball lies in the new cover
      rw [hNCdef, sc_nextCover_eq]
      exact Finset.mem_insert_self _ _
    · -- the cover is a subset of the history
      intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rw [List.mem_append]
      rcases hC with rfl | hC
      · exact Or.inr (List.mem_singleton_self B)
      · exact Or.inl (h.hcover_hist C (Finset.mem_filter.mp hC).1)
    · -- every cover ball contains `p₁`
      intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · rw [hBdef, Ball.carrier, sc_newBall_center, sc_newBall_radius]
        exact meb.contains _ ⟨p1, Finset.mem_union_left _
          (sc_p1_mem_coreset p1 s.cover)⟩
          (Finset.mem_union_left _ (sc_p1_mem_coreset p1 s.cover))
      · exact h.hp1_ball C (Finset.mem_filter.mp hC).1
    · -- every cover ball contains its own guard
      intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · rw [hBdef, Ball.carrier, sc_newBall_guard, sc_newBall_center, sc_newBall_radius]
        exact meb.contains _ ⟨p, Finset.mem_union_right _
          (Finset.mem_singleton_self p)⟩
          (Finset.mem_union_right _ (Finset.mem_singleton_self p))
      · exact h.hguard_ball C (Finset.mem_filter.mp hC).1
    · -- every cover ball meets the new deletion threshold
      intro C hC
      rw [hNCdef, sc_nextCover_eq, Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · rw [hBdef]
        have hr : 0 ≤ (Pseudocode.newBall meb p1 s.cover p).radius :=
          sc_newBall_radius_nonneg meb p1 s.cover p
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
        have hc : ε ^ 2 / 80 ≤ 1 := by nlinarith
        calc (ε ^ 2 / 80) * (Pseudocode.newBall meb p1 s.cover p).radius
            ≤ 1 * (Pseudocode.newBall meb p1 s.cover p).radius := by
              exact mul_le_mul_of_nonneg_right hc hr
          _ = (Pseudocode.newBall meb p1 s.cover p).radius := one_mul _
      · have hret := (Finset.mem_filter.mp hC).2
        have hret' : ε ^ 2 * B.radius / 80 ≤ C.radius := by
          simpa [Pseudocode.retained, deletionThreshold] using hret
        have heq : ε ^ 2 * B.radius / 80 = (ε ^ 2 / 80) * B.radius := by ring
        rwa [heq] at hret'
    · -- all history radii are non-negative
      intro C hC
      rw [List.mem_append] at hC
      rcases hC with hC | hC
      · exact h.hrad_nonneg C hC
      · rw [List.mem_singleton] at hC; subst hC
        exact sc_newBall_radius_nonneg meb p1 s.cover p
    · -- radius growth on the reversed history
      have hpair : (1 + ε ^ 2 / 8) * s.lastBall.radius ≤ B.radius := by
        rw [hBdef]
        exact sc_pair_growth meb hε0 hε1 h hcov
      have hrev : (s.history ++ [B]).reverse = B :: s.history.reverse := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hrev]
      exact sc_growDown_cons h.hrev_head hpair h.hgrow
    · -- ghost points are close to `p₁`
      intro x hx
      rw [hDGdef, sc_nextGhost_eq] at hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨hximg, _⟩ := hx
      rw [Finset.mem_image] at hximg
      obtain ⟨C, hCdel, rfl⟩ := hximg
      rw [Finset.mem_sdiff] at hCdel
      obtain ⟨hCold, hCnotNC⟩ := hCdel
      have hp1C : dist p1 C.center ≤ C.radius := by
        have hc := h.hp1_ball C hCold; simpa [Ball.carrier] using hc
      have hgC : dist C.guard C.center ≤ C.radius := by
        have hc := h.hguard_ball C hCold; simpa [Ball.carrier] using hc
      have hnotret : ¬ Pseudocode.retained ε B.radius C := by
        intro hret
        apply hCnotNC
        rw [hNCdef, sc_nextCover_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hCold, hret⟩)
      have hlt : C.radius < ε ^ 2 * B.radius / 80 := by
        have h := not_le.mp hnotret
        simpa [Pseudocode.retained, deletionThreshold] using h
      change dist C.guard p1 ≤ ε ^ 2 * B.radius / 40
      have htri : dist C.guard p1 ≤ dist C.guard C.center + dist C.center p1 :=
        dist_triangle ..
      nlinarith [htri, hp1C, hgC, hlt, dist_comm C.center p1]
    · -- the ghost bridge
      have hpair : ((Pseudocode.newBall meb p1 s.cover p).center,
          (Pseudocode.newBall meb p1 s.cover p).radius) =
          meb.ball (Model.coreset p1 s.cover ∪ {p}) := by
        rw [sc_newBall_center, sc_newBall_radius]
      have hgb := sc_ghost_bridge p1 B ε s.cover
      rw [← hNCdef, ← hDGdef] at hgb
      rw [hBdef]
      rw [hgb, sc_newBall_guard]
      exact hpair
    · -- the new ball has positive radius
      rw [hBdef]
      exact sc_newBall_radius_pos meb hε0 ⟨s.lastBall, h.hlast_cover⟩
        (fun C hC => by have hc := h.hp1_ball C hC; simpa [Ball.carrier] using hc)
        hcov

/-! ## Fold induction -/

/-- Folding the invariant-preserving step over the remaining stream preserves the
invariant. -/
theorem sc_spaceInv_fold (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (s : State E) (rest : List E) (h : CardSpaceInv meb ε p1 s) :
    CardSpaceInv meb ε p1
      (rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1) s) := by
  induction rest generalizing s with
  | nil => simpa using h
  | cons q qs ih =>
      rw [List.foldl_cons]
      exact ih (processOne meb ε (classicalDispatch (E := E) ε) p1 s q)
        (sc_spaceInv_step meb hε0 hε1 h)

/-- The invariant at the end of the fold over `rest` from the initial state. -/
theorem sc_spaceInv_cons (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (p1 : E) (rest : List E) :
    CardSpaceInv meb ε p1
      (rest.foldl (processOne meb ε (classicalDispatch (E := E) ε) p1)
        (initialState p1)) :=
  sc_spaceInv_fold meb hε0 hε1 p1 (initialState p1) rest
    (sc_spaceInv_initial meb ε p1)

/-! ## The cardinality assembly -/

/-- The count of `th:main` from the state invariant (`arxiv.tex:254, 257`):
`lm:expon` gives a geometric progression of created radii, line 3 keeps every
cover ball above `ε² r(last)/80`, and `Analysis.count_bound` converts that into the
closed-form bound. -/
theorem sc_cardBound (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p1 : E} {s : State E} (h : CardSpaceInv meb ε p1 s) :
    CardBound ε s.cover := by
  rw [Interface.cardBound_iff]
  rcases h.hsingle_or_pos with hlen | hpos
  · -- no creation yet: the cover is the single initial ball
    have hcard : s.cover.card ≤ 1 := by
      have hsub : s.cover ⊆ s.history.toFinset := by
        intro B hB; rw [List.mem_toFinset]; exact h.hcover_hist B hB
      have hle := Finset.card_le_card hsub
      have hlen' : s.history.toFinset.card ≤ s.history.length :=
        List.toFinset_card_le _
      rw [hlen] at hlen'
      omega
    have hratio : 0 ≤ Real.log (80 / ε ^ 2) / Real.log (1 + ε ^ 2 / 8) := by
      apply div_nonneg
      · apply Real.log_nonneg
        have hε2le : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
        have hε2pos : 0 < ε ^ 2 := by positivity
        rw [le_div_iff₀ hε2pos]
        nlinarith
      · apply Real.log_nonneg
        nlinarith [sq_nonneg ε]
    have hc1 : (s.cover.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  · -- at least one creation; count the geometric tail
    set r : ℝ := s.lastBall.radius with hrdef
    set t : ℝ := ε ^ 2 * r / 80 with htdef
    have ht : 0 < t := by
      rw [htdef]
      have hε2pos : 0 < ε ^ 2 := by positivity
      positivity
    have hq : 1 < 1 + ε ^ 2 / 8 := by
      have hε2pos : 0 < ε ^ 2 := by positivity
      nlinarith
    have hε2le : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
    have hLt : t ≤ s.lastBall.radius := by
      rw [htdef, hrdef]
      have hc : ε ^ 2 / 80 ≤ 1 := by nlinarith
      nlinarith [hpos]
    have hsub : s.cover ⊆ s.history.reverse.toFinset := by
      intro B hB
      rw [List.mem_toFinset, List.mem_reverse]
      exact h.hcover_hist B hB
    have hrad : ∀ B ∈ s.cover, t ≤ B.radius := by
      intro B hB
      have hthrB := h.hthr B hB
      have heq : ε ^ 2 * s.lastBall.radius / 80 =
          (ε ^ 2 / 80) * s.lastBall.radius := by ring
      rw [htdef, hrdef, heq]
      exact hthrB
    have hrad_rev : ∀ B ∈ s.history.reverse, 0 ≤ B.radius := by
      intro B hB; rw [List.mem_reverse] at hB; exact h.hrad_nonneg B hB
    have hcount := count_bound (E := E) hq ht s.history.reverse h.hgrow
      hrad_rev s.lastBall h.hrev_head hLt s.cover hsub hrad
    have hratio : s.lastBall.radius / t = 80 / ε ^ 2 := by
      have hrne : s.lastBall.radius ≠ 0 := ne_of_gt hpos
      have hεne : ε ≠ 0 := ne_of_gt hε0
      rw [htdef]
      field_simp
      ring
    rw [hratio] at hcount
    exact hcount

end Analysis
end Formalization60HalldorssonEsa25D

/-- Proof-side owner for `Formalization60HalldorssonEsa25D.formalization60halldorssonesa25d_space`; its statement is fixed by the proof charter. -/
theorem Formalization60HalldorssonEsa25D.Analysis.spaceProof.{u_1} : ∀ (_hprior : Formalization60HalldorssonEsa25D.Prior) {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 :
    @InnerProductSpace.{0, u_1} Real E Real.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
        (@InnerProductSpace.toNormedSpace.{0, u_1} Real E Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))]
  (meb : @Formalization60HalldorssonEsa25D.Model.MEB.{u_1} E inst inst_1) (ε : Real)
  (hε0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε)
  (hε1 : @LE.le.{0} Real Real.instLE ε (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (l : List.{u_1} E) (hl : @Ne.{u_1 + 1} (List.{u_1} E) l (@List.nil.{u_1} E)),
  @Formalization60HalldorssonEsa25D.Model.CardBound.{u_1} E ε
    (@Formalization60HalldorssonEsa25D.Model.State.cover.{u_1} E
      (@Formalization60HalldorssonEsa25D.Program.run.{u_1} E inst inst_1 meb ε l hl
        (@Formalization60HalldorssonEsa25D.Program.Dispatch.mk.{u_1} ε E inst inst_1 (Classical.decEq.{u_1 + 1} E)
          (Classical.decEq.{u_1 + 1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E))
          (fun (x : Real) (x_1 : Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E) =>
            Classical.propDecidable
              (@LE.le.{0} Real Real.instLE (Formalization60HalldorssonEsa25D.Model.deletionThreshold ε x)
                (@Formalization60HalldorssonEsa25D.Model.Ball.radius.{u_1} E x_1)))
          fun (x : Finset.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)) (x_1 : E) =>
          Classical.propDecidable
            (@Exists.{u_1 + 1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)
              fun (B : Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E) =>
              And
                (@Membership.mem.{u_1, u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)
                  (Finset.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E))
                  (@SetLike.instMembership.{u_1, u_1}
                    (Finset.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E))
                    (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)
                    (@Finset.instSetLike.{u_1} (Formalization60HalldorssonEsa25D.Model.Ball.{u_1} E)))
                  x B)
                (@LE.le.{0} Real Real.instLE
                  (@Dist.dist.{u_1} E
                    (@PseudoMetricSpace.toDist.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))
                    x_1 (@Formalization60HalldorssonEsa25D.Model.Ball.center.{u_1} E B))
                  (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) ε)
                    (@Formalization60HalldorssonEsa25D.Model.Ball.radius.{u_1} E B))))))) := by
  intro _hprior E inst inst1 inst2 meb ε hε0 hε1 l hl
  match l with
  | [] => exact absurd rfl hl
  | p1 :: rest =>
      have hinv := Formalization60HalldorssonEsa25D.Analysis.sc_spaceInv_cons
        (E := E) meb hε0 hε1 p1 rest
      change Formalization60HalldorssonEsa25D.Model.CardBound ε
        (Formalization60HalldorssonEsa25D.Program.run meb ε (p1 :: rest) hl).cover
      rw [Formalization60HalldorssonEsa25D.Interface.run_eq_run_classical,
        Formalization60HalldorssonEsa25D.Interface.run_cons]
      exact Formalization60HalldorssonEsa25D.Analysis.sc_cardBound
        (E := E) meb hε0 hε1 hinv
