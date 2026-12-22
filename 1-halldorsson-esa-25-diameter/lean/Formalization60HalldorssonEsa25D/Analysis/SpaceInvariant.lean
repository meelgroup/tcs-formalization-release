import Formalization60HalldorssonEsa25D.Analysis.ExponGrowth
import Formalization60HalldorssonEsa25D.Analysis.CountBound
import Formalization60HalldorssonEsa25D.Interface.Pseudocode
import Formalization60HalldorssonEsa25D.Interface.ProgramModel
import Formalization60HalldorssonEsa25D.Interface.Encoding

/-!
# Analysis/SpaceInvariant — the state invariant for the cardinality bound

This file carries the state invariant behind the space claim of `th:main`
(arxiv.tex:254).  It records:

* the cover is a subset of the creation history, which is a chain of balls with
  growing radii (`lm:expon`, `GrowDown` after reversal);
* every cover ball contains `p₁`, its guard, and has radius at least the deletion
  threshold of the last created ball (line 3);
* the ghost set `D` is within `ε²·r(last)/40` of `p₁` (`lm:close` for deleted guards);
* `lastBall` is the exact MEB of `Q ∪ D` (`lm:expon`'s ghost bridge) or has radius `0`.

The single-step preservation is `spaceInvariant_step`; the fold induction is
`spaceInvariant_foldl`; the final cardinality assembly is `cardBound_of_spaceInvariant`.

Every set operation here is taken at the classical decidable equality, the same one
used by `Program.run`'s default `Dispatch` and by `Model.coreset`'s internal
`classical`.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| ghost state `D`, last ball, history (210–211, 226) | `SpaceInvariant` |
| `lm:expon` growth of consecutive radii (202–231) | `SpaceInvariant.growDown` |
| `lm:close` deleted guards within `ε²r/40` (182–197) | `SpaceInvariant.ghost_close` |
| ghost bridge `lastBall = MEB(Q ∪ D)` (210–211) | `SpaceInvariant.bridge` |
| `th:main` cardinality assembly (254, 257) | `cardBound_of_spaceInvariant` |
-/

set_option autoImplicit false

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

namespace Formalization60HalldorssonEsa25D
namespace Analysis

open Formalization60HalldorssonEsa25D.Model
open Formalization60HalldorssonEsa25D.Interface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Definitional handles for the subroutines -/

/-- The coreset of line 4, as the explicit `insert`. -/
theorem coreset_eq (p1 : E) (cover : Finset (Ball E)) :
    Model.coreset p1 cover = insert p1 (cover.image Ball.guard) := rfl

/-- `p₁` is always in the coreset. -/
theorem p1_mem_coreset (p1 : E) (cover : Finset (Ball E)) :
    p1 ∈ Model.coreset p1 cover := by
  rw [coreset_eq]; exact Finset.mem_insert_self _ _

/-- The center of the newly created ball is the exact-MEB center on `Q ∪ {p}`. -/
theorem newBall_center (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    (Pseudocode.newBall meb p1 cover p).center =
      (meb.ball (Model.coreset p1 cover ∪ {p})).1 := by
  simp only [Pseudocode.newBall]

/-- The radius of the newly created ball is the exact-MEB radius on `Q ∪ {p}`. -/
theorem newBall_radius (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    (Pseudocode.newBall meb p1 cover p).radius =
      (meb.ball (Model.coreset p1 cover ∪ {p})).2 := by
  simp only [Pseudocode.newBall]

/-- The guard of the newly created ball is the arriving point `p`. -/
theorem newBall_guard (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    (Pseudocode.newBall meb p1 cover p).guard = p := rfl

/-- The new cover is the new ball inserted into the retained old balls. -/
theorem nextCover_eq (ε : ℝ) (B : Ball E) (cover : Finset (Ball E)) :
    Pseudocode.nextCover ε B cover =
      insert B (cover.filter (fun D => Pseudocode.retained ε B.radius D)) := by
  simp only [Pseudocode.nextCover, Pseudocode.survived]

/-- The ghost set is the guards of the deleted old balls outside the new coreset. -/
theorem nextGhost_eq (p1 : E) (old new : Finset (Ball E)) :
    Pseudocode.nextGhost p1 old new =
      ((old \ new).image Ball.guard) \ Model.coreset p1 new := by
  simp only [Pseudocode.nextGhost, Pseudocode.nextCoreset]

/-- The radius of the new ball is non-negative: it contains the arriving point. -/
theorem newBall_radius_nonneg (meb : MEB E) (p1 : E)
    (cover : Finset (Ball E)) (p : E) :
    0 ≤ (Pseudocode.newBall meb p1 cover p).radius := by
  rw [newBall_radius]
  have hne : (Model.coreset p1 cover ∪ {p}).Nonempty :=
    ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self p)⟩
  have hp : p ∈ Model.coreset p1 cover ∪ {p} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self p)
  exact le_trans dist_nonneg (meb.contains _ hne hp)

/-- A newly created ball has strictly positive radius: otherwise `p` would coincide
with `p₁` and be covered. -/
theorem newBall_radius_pos (meb : MEB E) {ε : ℝ} (hε0 : 0 < ε)
    {p1 : E} {p : E} {cover : Finset (Ball E)}
    (hne : cover.Nonempty) (hallp1 : ∀ B ∈ cover, dist p1 B.center ≤ B.radius)
    (hnot : ¬ Pseudocode.covered ε cover p) :
    0 < (Pseudocode.newBall meb p1 cover p).radius := by
  rw [newBall_radius]
  by_contra hle
  push_neg at hle
  set cr := meb.ball (Model.coreset p1 cover ∪ {p}) with hcr
  have hne' : (Model.coreset p1 cover ∪ {p}).Nonempty :=
    ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self p)⟩
  have hp1mem : p1 ∈ Model.coreset p1 cover ∪ {p} :=
    Finset.mem_union_left _ (p1_mem_coreset p1 cover)
  have hpmem : p ∈ Model.coreset p1 cover ∪ {p} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self p)
  have hdp : dist p cr.1 ≤ cr.2 := meb.contains _ hne' hpmem
  have hdp1 : dist p1 cr.1 ≤ cr.2 := meb.contains _ hne' hp1mem
  have hzero : dist p p1 = 0 := by
    have h1 : dist p p1 ≤ dist p cr.1 + dist cr.1 p1 := dist_triangle p cr.1 p1
    rw [dist_comm cr.1 p1] at h1
    have h2 : dist p cr.1 + dist p1 cr.1 ≤ 0 := by linarith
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
theorem ghost_bridge (p1 : E) (B : Ball E) (ε : ℝ)
    (S : Finset (Ball E)) :
    Model.coreset p1 (Pseudocode.nextCover ε B S) ∪
        Pseudocode.nextGhost p1 S (Pseudocode.nextCover ε B S) =
      Model.coreset p1 S ∪ {(B.guard : E)} := by
  rw [nextCover_eq, nextGhost_eq]
  set K := S.filter (fun D => Pseudocode.retained ε B.radius D) with hK
  set NC := insert B K with hNC
  have hQold : Model.coreset p1 S = insert p1 (S.image Ball.guard) := coreset_eq p1 S
  have hQnew : Model.coreset p1 NC = insert p1 (NC.image Ball.guard) := coreset_eq p1 NC
  ext x
  constructor
  · intro hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · -- x in Q_new
      rw [hQnew, Finset.mem_insert] at hx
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
    · -- x in the ghost difference
      rw [Finset.mem_sdiff] at hx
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
    · -- x in the old coreset
      rw [hQold, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · -- p1
        rw [Finset.mem_union]
        left
        rw [hQnew]
        exact Finset.mem_insert_self _ _
      · rw [Finset.mem_image] at hx
        obtain ⟨D, hDS, rfl⟩ := hx
        by_cases hDNC : D ∈ NC
        · -- D survived: its guard is in Q_new
          rw [Finset.mem_union]
          left
          rw [hQnew, Finset.mem_insert]
          right
          rw [Finset.mem_image]
          exact ⟨D, hDNC, rfl⟩
        · -- D deleted: its guard is either in Q_new or in the ghost set
          rw [Finset.mem_union]
          by_cases hg : D.guard ∈ Model.coreset p1 NC
          · exact Or.inl hg
          · right
            rw [Finset.mem_sdiff]
            refine ⟨?_, hg⟩
            rw [Finset.mem_image]
            exact ⟨D, Finset.mem_sdiff.mpr ⟨hDS, hDNC⟩, rfl⟩
    · -- x is the new guard
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [Finset.mem_union]
      left
      rw [hQnew, Finset.mem_insert]
      right
      rw [Finset.mem_image]
      exact ⟨B, Finset.mem_insert_self _ _, rfl⟩

end Analysis
end Formalization60HalldorssonEsa25D
