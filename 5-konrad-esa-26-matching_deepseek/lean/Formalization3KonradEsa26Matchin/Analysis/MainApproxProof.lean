import Formalization3KonradEsa26Matchin.Model.Prelude
import Formalization3KonradEsa26Matchin.Model.Program
import Formalization3KonradEsa26Matchin.Model.Prior
import Formalization3KonradEsa26Matchin.Meta.ModelClosure
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthPathBound
import Formalization3KonradEsa26Matchin.Analysis.AugPathLengthCountBound
import Formalization3KonradEsa26Matchin.Analysis.OptCardStarts
import Formalization3KonradEsa26Matchin.Analysis.CorApproxProof
import Formalization3KonradEsa26Matchin.Analysis.RunPrefix
import Formalization3KonradEsa26Matchin.Analysis.P3
import Formalization3KonradEsa26Matchin.Analysis.HighRound
import Formalization3KonradEsa26Matchin.Analysis.LowRound
import Formalization3KonradEsa26Matchin.Analysis.GlobalCount

/-- Proof-side owner for `Formalization3KonradEsa26Matchin.runMatching_card_approx`; its statement is fixed by the proof charter.

PAPER: main.tex:242-269 (the main approximation theorem, assembled from the
large-round bound `high_global`, the small-round bound `low_global`, and the
cardinal partition of the `49n²` analysed rounds). -/
theorem Formalization3KonradEsa26Matchin.Analysis.runMatching_card_approx_proof {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (hprior : Formalization3KonradEsa26Matchin.Prior) (E : Finset (A × B)) (OPT : Finset (A × B)) (hOPT : Formalization3KonradEsa26Matchin.IsMatching E OPT) (n : ℕ) (hn : 1 ≤ n) (Ns : List (Finset (A × B))) (hlen : 49 * n ^ 2 ≤ Ns.length) (hmax : ∀ (r : ℕ) (hr : r < Ns.length), Formalization3KonradEsa26Matchin.IsMaximalIn (Formalization3KonradEsa26Matchin.Demand E (Formalization3KonradEsa26Matchin.Program.run Formalization3KonradEsa26Matchin.Program.initialState (Ns.take r)).1 (Formalization3KonradEsa26Matchin.Program.run Formalization3KonradEsa26Matchin.Program.initialState (Ns.take r)).2) Ns[r]) : (n - 1) * OPT.card ≤ n * (Formalization3KonradEsa26Matchin.Program.runMatching Formalization3KonradEsa26Matchin.Program.initialState Ns).card ∧ Formalization3KonradEsa26Matchin.IsMatching E (Formalization3KonradEsa26Matchin.Program.runMatching Formalization3KonradEsa26Matchin.Program.initialState Ns) := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases hgoal : (n - 1) * OPT.card ≤
        n * (Formalization3KonradEsa26Matchin.Program.runMatching
          Formalization3KonradEsa26Matchin.Program.initialState Ns).card
    · exact hgoal
    · exfalso
      have hbad := not_le.mp hgoal
      have hHigh := Formalization3KonradEsa26Matchin.Analysis.high_global
        hprior E OPT hOPT n hn Ns hlen hmax hbad
      have hLow := Formalization3KonradEsa26Matchin.Analysis.low_global
        hprior E OPT hOPT n hn Ns hlen hmax hbad
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.range (49 * n ^ 2))
        (fun r => OPT.card ≤ 3 * n *
          Formalization3KonradEsa26Matchin.Analysis.gcH OPT Ns r)
      have hcardrange : (Finset.range (49 * n ^ 2)).card = 49 * n ^ 2 :=
        Finset.card_range _
      rw [hcardrange] at hpart
      -- `hpart` is the cardinal partition `|High| + |Low| = 49n²`.
      have hkey : 49 * n ^ 2 ≤ 36 * n ^ 2 + 12 * n ^ 2 := by
        rw [← hpart]
        exact Nat.add_le_add hHigh hLow
      nlinarith [hkey, hn]
  · exact Formalization3KonradEsa26Matchin.Analysis.runMatching_isMatching E Ns hmax

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `runMatching_card_approx_proof` by the case split on whether the
  final matching already meets the bound; in the complement branch the
  `49n²`-round partition into `≤36n²` large and `≤12n²` small rounds
  (`high_global`, `low_global`) contradicts `36n² + 12n² < 49n²`.
-/
