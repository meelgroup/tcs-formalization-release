/-
# Formalization15YangSat25Counting

Root module. Importing `Formalization15YangSat25Counting` must pull in the headline theorem, so that
`import Formalization15YangSat25Counting` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import Formalization15YangSat25Counting.Model.Theorem

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import Formalization15YangSat25Counting.Meta.Audit
