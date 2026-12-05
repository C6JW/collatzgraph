import Collatz.Defs
import Collatz.D.CarryLessFamily

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Similar world (carry-less "5n+1", multiplier `(x+1)^2` over GF(2)): the `CL5`-orbit of 9
is unbounded, i.e. for every bound `B` some iterate `CL5^[k] 9` exceeds `B`.
(The carry-less analogue of "5x+1 has a divergent orbit", which is open over ℤ.) -/
def S0017 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < CL5^[k] 9

end Collatz.S
