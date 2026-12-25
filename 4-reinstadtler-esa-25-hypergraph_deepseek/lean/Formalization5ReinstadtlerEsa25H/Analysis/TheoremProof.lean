import Formalization5ReinstadtlerEsa25H.Analysis.MatchingProof
import Formalization5ReinstadtlerEsa25H.Analysis.QualityProof

/-!
# `Formalization5ReinstadtlerEsa25H.Analysis.TheoremProof`

Proof-side owner for the paper's quality lemma capstone,
`Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main`
(paper.tex:698-706 with the constant at paper.tex:695 and paper.tex:752-754).

The capstone is the conjunction of the two headline claims whose proofs already
live in `Analysis/MatchingProof.lean` and `Analysis/QualityProof.lean`.  Its
proof is assembled here, outside the audit surface `Model/Theorem.lean`, which
now only states the result and names this lemma.  The last corollary converts the explicit bound to the multiplicative form.
-/

set_option autoImplicit false

open Formalization5ReinstadtlerEsa25H

/-- Proof-side owner for
`Formalization5ReinstadtlerEsa25H.formalization5reinstadtleresa25h_main`: the
returned matching's structural correctness together with the explicit quality
bound.  The proof is the pair of the two headline obligations. -/
theorem Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_main_proof
    (hprior : Formalization5ReinstadtlerEsa25H.Prior) {V I : Type} [DecidableEq V] [DecidableEq I]
    (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha)
    (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d)
    (wt : I → ℝ) (hw : ∀ i, 0 < wt i)
    (stream : List I) (hstream : stream.Nodup) :
    Formalization5ReinstadtlerEsa25H.IsMatchingOfStream edge stream
        (Formalization5ReinstadtlerEsa25H.Program.run edge wt alpha stream).M ∧
      ∀ Mstar : Finset I,
        Formalization5ReinstadtlerEsa25H.IsMatchingOfStream edge stream Mstar →
          Formalization5ReinstadtlerEsa25H.W wt Mstar ≤
            (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) *
              Formalization5ReinstadtlerEsa25H.W wt
                (Formalization5ReinstadtlerEsa25H.Program.run edge wt alpha stream).M :=
  ⟨Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_correct_matching_proof
      hprior (V := V) (I := I) d hd alpha halpha edge hne hcard wt hw stream hstream,
    Formalization5ReinstadtlerEsa25H.Analysis.formalization5reinstadtleresa25h_correct_quality_proof
      hprior (V := V) (I := I) d hd alpha halpha edge hne hcard wt hw stream hstream⟩

namespace Formalization5ReinstadtlerEsa25H.Analysis

/-- A single function of the two parameters, as in paper.tex:695–706. -/
noncomputable def qualityFactor (alpha : ℝ) (d : ℕ) : ℝ :=
  ((1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)))⁻¹

theorem qualityFactor_spec
    (hprior : Formalization5ReinstadtlerEsa25H.Prior) {V I : Type} [DecidableEq V] [DecidableEq I]
    (d : ℕ) (hd : 1 ≤ d) (alpha : ℝ) (halpha : 0 < alpha)
    (edge : I → Finset V) (hne : ∀ i, (edge i).Nonempty)
    (hcard : ∀ i, (edge i).card ≤ d)
    (wt : I → ℝ) (hw : ∀ i, 0 < wt i)
    (stream : List I) (hstream : stream.Nodup) :
    0 < qualityFactor alpha d ∧
      ∀ Mstar : Finset I, IsMatchingOfStream edge stream Mstar →
        qualityFactor alpha d * W wt Mstar ≤ W wt (Program.run edge wt alpha stream).M := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : (0 : ℝ) ≤ d - 1 := sub_nonneg.mpr hd'
  have hdpos : (0 : ℝ) < d := by linarith
  have hp : 0 < (1 + alpha) * (((d : ℝ) - 1) / alpha + (d : ℝ)) := by positivity
  refine ⟨inv_pos.mpr hp, ?_⟩
  intro Mstar hM
  exact (inv_mul_le_iff₀ hp).mpr
    ((formalization5reinstadtleresa25h_main_proof hprior d hd alpha halpha edge hne hcard
      wt hw stream hstream).2 Mstar hM)

end Formalization5ReinstadtlerEsa25H.Analysis
