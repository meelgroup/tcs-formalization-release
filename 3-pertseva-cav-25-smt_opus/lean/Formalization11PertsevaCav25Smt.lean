/-
# Formalization11PertsevaCav25Smt

Root module. Importing `Formalization11PertsevaCav25Smt` must pull in the headline theorem, so that
`import Formalization11PertsevaCav25Smt` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization11PertsevaCav25Smt.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization11PertsevaCav25Smt.Meta.Audit
