import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthPathBound

/-!
# Property P3 (main.tex:170) for a maximal round matching

The paper asserts P3 without proof: an unmatched `A`-vertex that is not matched
by `N_r` increases its minimum-neighbourhood cost by one. The literal statement
is false without (i) maximality of `N_r` and (ii) the vertex having a neighbour:
with a non-maximal matching a cheapest neighbour can stay uncovered, and an
isolated vertex has no cost to increase. This file states and proves the repaired
form:

If `N` is a maximal matching of `Demand E M c`, `a ∉ Averts M`, `a ∉ Averts N`,
and `a` has an `E`-neighbour, then `cmin (stepC c N) E a ≥ cmin c E a + 1`.

Maximality forces every cheapest neighbour `b` of `a` into `Bverts N` (the edge
`(a,b)` belongs to the demand graph), so its counter is incremented. Every other
neighbour already has cost at least `cmin + 1`. The `E`-neighbour hypothesis is
needed because `cmin` is totalized to `0` on an isolated vertex.

PAPER: main.tex:170 (P3, asserted there without proof; repaired hypotheses
recorded above).
-/

namespace Formalization3KonradEsa26Matchin.Analysis

open Formalization3KonradEsa26Matchin
open Formalization3KonradEsa26Matchin.Analysis.PathBound

set_option autoImplicit false

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- **Repaired P3.** If `N` is maximal in the demand subgraph and `a` is an
unmatched (in `M` and in `N`) vertex with a neighbour, then the minimum
neighbourhood cost at `a` increases by at least one in the round.
PAPER: main.tex:170. -/
theorem cmin_stepC_ge_of_maximal_unmatched {E M N : Finset (A × B)} {c : B → ℕ}
    (hN : IsMaximalIn (Demand E M c) N) {a : A}
    (haM : a ∉ Averts M) (haN : a ∉ Averts N)
    (hne : ∃ b, (a, b) ∈ E) :
    cmin c E a + 1 ≤ cmin (stepC c N) E a := by
  classical
  obtain ⟨b0, hb0⟩ := hne
  have hneN : (Nbrs E a).Nonempty := ⟨b0, mem_nbrs.mpr hb0⟩
  have hc : cmin c E a = (Nbrs E a).inf' hneN c := by
    unfold cmin
    rw [dif_pos hneN]
  have hc' : cmin (stepC c N) E a = (Nbrs E a).inf' hneN (stepC c N) := by
    unfold cmin
    rw [dif_pos hneN]
  rw [hc, hc']
  refine Finset.le_inf' hneN (stepC c N) ?_
  intro b hb
  have hE : (a, b) ∈ E := mem_nbrs.mp hb
  by_cases hceq : c b = (Nbrs E a).inf' hneN c
  · have hdem : (a, b) ∈ Demand E M c := by
      rw [Demand, Finset.mem_filter]
      exact ⟨hE, haM, hceq.trans hc.symm⟩
    rcases hN.2 (a, b) hdem with ha | hbN
    · exact absurd ha haN
    · rw [stepC_eq_of_mem hbN, hceq]
  · have hle : (Nbrs E a).inf' hneN c ≤ c b := Finset.inf'_le c hb
    have hlt : (Nbrs E a).inf' hneN c < c b :=
      lt_of_le_of_ne hle (Ne.symm hceq)
    have h1 : (Nbrs E a).inf' hneN c + 1 ≤ c b := Nat.succ_le_of_lt hlt
    have h2 : c b ≤ stepC c N b := stepC_mono c N b
    omega

end Formalization3KonradEsa26Matchin.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · repaired P3 `cmin_stepC_ge_of_maximal_unmatched`; maximality
  sends every cheapest neighbour into `Bverts N`, the neighbour hypothesis
  discharges the totalized-`cmin` fallback.
-/
