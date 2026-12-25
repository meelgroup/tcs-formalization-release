/-
# Formalization30AbateCav25Bisim

Root module. Importing `Formalization30AbateCav25Bisim` must pull in the headline theorem, so that
`import Formalization30AbateCav25Bisim` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization30AbateCav25Bisim.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization30AbateCav25Bisim.Meta.Audit
