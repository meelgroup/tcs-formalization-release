/-
# Formalization20KonradEsa26Matchi

Root module. Importing `Formalization20KonradEsa26Matchi` must pull in the headline theorem, so that
`import Formalization20KonradEsa26Matchi` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization20KonradEsa26Matchi.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization20KonradEsa26Matchi.Meta.Audit
