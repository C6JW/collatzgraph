import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- In the carry-less world `CLG 27` (multiplier `x^4+x^3+x+1`, low part `x^3+x+1`), every
positive periodic point has minimal period a power of 2: if `n > 0` and `(CLG 27)^[p] n = n`
with `p > 0`, then already `(CLG 27)^[2^j] n = n` for some `j`. (Equivalently, the number of
odd steps per cycle is a power of 2.) -/
def S0260 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → (CLG 27)^[p] n = n → ∃ j : ℕ, (CLG 27)^[2 ^ j] n = n

end Collatz.S
