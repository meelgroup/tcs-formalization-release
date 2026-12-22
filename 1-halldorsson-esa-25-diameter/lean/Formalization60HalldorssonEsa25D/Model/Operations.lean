import Formalization60HalldorssonEsa25D.Model.Prelude

/-!
# Model/Operations — the resource currency

The selected claim, `th:main` (arxiv.tex:254), bounds exactly one resource: the
number of guarded balls the cover currently holds.  The paper's own words are
"𝓑 contains `O((1/ε²) log(1/ε))` balls", and the space it measures is the one
guard point stored per ball together with its center and radius (AGENTS.md).
There is **no** time, instruction-count, word, address, bit-space or
oracle-scratch currency in the claim, and the paper's only remark on update
time is commented out.  Consequently this module exports the ball-count
quantity and the paper's exact closed-form bound, and nothing else.

`retainedBalls` is the paper's unit: one ball of the current cover.  It is
`Finset.card` of the retained cover, which is exactly `|𝓑|` (arxiv.tex:136,
254).  The proof-only state (`ghost`, `lastBall`, `history`) is deliberately not
visible here and never enters this count.

`cardBound` is the exact closed form required by the author:
`1 + log(80/ε²) / log(1+ε²/8)`, with the literal `80` of the deletion
threshold `ε² r / 80` (arxiv.tex:159).  The paper states only the asymptotic
`O(ε⁻² log(1/ε))`; the closed form is the author-fixed strengthening and the
asymptotic corollary is a separate proof obligation, not a replacement here.

## Correspondence ledger

| Paper (arxiv.tex) | Lean declaration |
|---|---|
| number of balls in the current cover (254) | `retainedBalls` |
| `1 + log(80/ε²)/log(1+ε²/8)` for `0 < ε ≤ 1` | `cardBound` |
| the `th:main` cardinality conclusion | `CardBound` |

No approximate-MEB factor is present: the `(1+ε²/16)` variant is out of scope.
-/

set_option autoImplicit false

namespace Formalization60HalldorssonEsa25D
namespace Model

/-- The paper's space measure: the number of guarded balls currently retained
in the cover.  One ball stores one guard point together with its center and
radius (arxiv.tex:136, 254). -/
def retainedBalls {E : Type*} (cover : Finset (Ball E)) : ℕ :=
  cover.card

/-- The exact closed-form cardinality bound of `th:main`,
`1 + log(80/ε²) / log(1+ε²/8)` (natural logarithm; AGENTS.md). -/
noncomputable def cardBound (ε : ℝ) : ℝ :=
  1 + Real.log (80 / ε ^ 2) / Real.log (1 + ε ^ 2 / 8)

/-- The cardinality conclusion of `th:main` (arxiv.tex:254): the current cover
holds at most `1 + log(80/ε²)/log(1+ε²/8)` balls.  The bound is over the
current surviving cover, not over all balls ever created. -/
noncomputable def CardBound {E : Type*} (ε : ℝ) (cover : Finset (Ball E)) : Prop :=
  (retainedBalls cover : ℝ) ≤ cardBound ε

end Model
end Formalization60HalldorssonEsa25D
