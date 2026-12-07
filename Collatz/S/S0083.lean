import Collatz.Defs
import Collatz.D.CarryLessFamily

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less "5n+1" (`CL5`, multiplier `(x+1)^2` over GF(2)) has infinitely many periodic
points: above every bound `B` there is some `n > B` with `CL5^[p] n = n` for some `p > 0`.
(Since every cycle is finite, this says `CL5` has infinitely many distinct cycles.) -/
def S0083 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ p : ℕ, 0 < p ∧ CL5^[p] n = n

end Collatz.S
