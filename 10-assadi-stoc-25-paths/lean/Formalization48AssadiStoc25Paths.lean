/-
# Formalization48AssadiStoc25Paths

Root module. Importing `Formalization48AssadiStoc25Paths` must pull in the headline theorem, so that
`import Formalization48AssadiStoc25Paths` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization48AssadiStoc25Paths.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization48AssadiStoc25Paths.Meta.Audit
