/-!
# What this development assumes

The results this proof takes from prior work — cited, standard, or folklore —
stated as the hypotheses they are. `Prior` is a field per borrowed result, and the
theorem carries it as `(hprior : Prior)`, so what was granted is in the statement
rather than in a `sorry` somewhere under it.

When a later theorem needs assumptions the earlier theorems do not need, this
file may also hold another theorem-specific structure. Existing structures are
not widened just to state a new result.

## Survey for `lem:aug-path-length` (main.tex:200-217)

The target is the paper's own lemma, and its proof is attached in the paper, so
nothing is borrowed. The facts the proof leans on are either paper-level facts
the paper itself states and this development proves (P1 at main.tex:168, P2 at
main.tex:169, the last-match bound at main.tex:211, vertex-disjointness and
`|A(OPT)| = |OPT|` at main.tex:216) or elementary finite-minimum and counting
facts already available in the pinned library. The paper-level statement that
`OPT` is a maximum matching (main.tex:177) is a hypothesis of the paper's
theorem, not a borrowed result, and the target relaxes it to `OPT` being a
matching as the author directs.

Consequently `Prior` has no fields, and the theorem is stated under
`(hprior : Prior)` discharged by `⟨⟩` at the point where it is assembled.

The paper's Acknowledgements report an unlocalized gap in the analysis for
bipartite graphs without perfect matchings (main.tex:678-679). That concerns
`cor:approx` and the main theorem, both outside this target; it is recorded as a
paper-level risk rather than assumed away here.
-/

namespace Formalization3KonradEsa26Matchin

/-- Every result this development takes from prior work rather than proving. -/
-- TEX2LEAN: external-prior fields
structure Prior : Prop where

end Formalization3KonradEsa26Matchin
