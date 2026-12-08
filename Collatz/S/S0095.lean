import Collatz.S.S0001
import Collatz.Known.Defs.Dichotomy

namespace Collatz.S

/-- The Coefficient Stopping Time Conjecture excludes nontrivial cycles: if `S0001` holds then
the only periodic positive integers of `T` are 1 and 2. (At the minimum `m ≥ 2` of a nontrivial
cycle of length `p` with `a` odd steps, `3^a < 2^p`, so `S0001` would force a drop below `m`.) -/
def S0095 : Prop := S0001 → Collatz.Loop.NoNontrivialCycle

end Collatz.S
