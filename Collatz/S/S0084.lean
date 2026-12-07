import Collatz.Defs
import Collatz.D.CarryLessFamily

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less "7n+1" (`CL7`, irreducible multiplier `x^2+x+1` over GF(2)) has infinitely many
periodic points: above every bound `B` there is some `n > B` with `CL7^[p] n = n` for some
`p > 0`. (Equivalently, `CL7` has infinitely many distinct cycles.) -/
def S0084 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ p : ℕ, 0 < p ∧ CL7^[p] n = n

end Collatz.S
