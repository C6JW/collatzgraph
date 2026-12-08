import Collatz.S.S0002
import Collatz.Known.Defs.Dichotomy

namespace Collatz.S

/-- Finite coefficient stopping time is exactly "no divergent orbit": `S0002` (every `n ≥ 2`
has some `k` with `3^a < 2^k`) holds if and only if every positive integer has a bounded
`T`-orbit (`Collatz.Loop.NoDivergent`). -/
def S0094 : Prop := S0002 ↔ Collatz.Loop.NoDivergent

end Collatz.S
