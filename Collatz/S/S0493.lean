import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Carry-less 5n+1 has no nonzero point with a tripled parity word: if the letters
`3i, 3i+1, 3i+2` of the `CLG 5`-parity sequence of `n` agree for every `i`, then `n = 0`.
(Here `5 = x^2+1` is not a polynomial in `x^3`, so no algebraic tripling map exists.) -/
def S0493 : Prop :=
  ∀ n : ℕ,
    (∀ i : ℕ, (CLG 5)^[3 * i] n % 2 = (CLG 5)^[3 * i + 1] n % 2 ∧
      (CLG 5)^[3 * i + 1] n % 2 = (CLG 5)^[3 * i + 2] n % 2) →
    n = 0

end Collatz.S
