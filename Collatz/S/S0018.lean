import Collatz.Defs
import Collatz.D.CarryLessFamily

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Similar world (carry-less "7n+1", irreducible multiplier `x^2+x+1` over GF(2)): the
`CL7`-orbit of 71 is unbounded, i.e. for every bound `B` some iterate `CL7^[k] 71` exceeds `B`. -/
def S0018 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < CL7^[k] 71

end Collatz.S
