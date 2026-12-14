import Collatz.Defs
import Collatz.D.CarryLessFamily

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less 5n+1: every cycle whose period is not divisible by 16 is one of the ten small
cycles of period 2, 4 or 8 (the cycles through 1, 7 and the eight period-8 cycles). Formally:
if `n > 0`, `p > 0`, `CL5^[p] n = n` and `16 ∤ p`, then `CL5^[8] n = n`. -/
def S0366 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → CL5^[p] n = n → ¬ 16 ∣ p → CL5^[8] n = n

end Collatz.S
