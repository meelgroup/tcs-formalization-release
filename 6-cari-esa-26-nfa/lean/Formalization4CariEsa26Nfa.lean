/-
# Formalization4CariEsa26Nfa

Root module. Importing `Formalization4CariEsa26Nfa` must pull in the headline theorem, so that
`import Formalization4CariEsa26Nfa` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization4CariEsa26Nfa.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization4CariEsa26Nfa.Meta.Audit
