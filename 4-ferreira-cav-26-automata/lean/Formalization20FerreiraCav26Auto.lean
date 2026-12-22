/-
# Formalization20FerreiraCav26Auto

Root module. Importing `Formalization20FerreiraCav26Auto` must pull in the headline theorem, so that
`import Formalization20FerreiraCav26Auto` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization20FerreiraCav26Auto.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization20FerreiraCav26Auto.Meta.Audit
