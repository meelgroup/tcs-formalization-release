import Formalization8ChechikIcalp26Stre.Model.Program

set_option autoImplicit false

namespace Formalization8ChechikIcalp26Stre.Analysis

open Program

theorem oneEdgeProof (η : ℝ) (hη : 0 < η ∧ η < 1) :
    let G : SimpleGraph (Fin 2) := ⊤
    let σ : List (Sym2 (Fin 2)) := [s(0, 1)]
    Presents G σ ∧ G.maxDegree = 1 ∧ palette η G.maxDegree = 1 ∧
    ∀ out, ¬ Success G (palette η G.maxDegree) out := by
  intro G σ
  have hG : G.maxDegree = 1 := by decide +kernel
  have hpal : palette η G.maxDegree = 1 := by
    rw [hG, palette, Nat.cast_one, mul_one, Nat.floor_eq_zero.mpr hη.2]
  refine ⟨?_, hG, hpal, ?_⟩
  · unfold Presents
    decide +kernel
  · rw [hpal]
    rintro out ⟨a, _, ha, proper⟩
    have h0 := ha 0
    have h1 := ha 1
    exact proper 0 1 (by decide) (by omega)

end Formalization8ChechikIcalp26Stre.Analysis
