import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Sharp detection bound for non-doubled words in carry-less 5n+1: if the letter pairs
`(2i, 2i+1)` of the `CLG 5`-parity sequence of `n` agree for every `i` with `4^i ≤ 2n`
(about half the bit length of `n` many pairs), then they agree for every `i`. -/
def S0359 : Prop :=
  ∀ n : ℕ,
    (∀ i : ℕ, 4 ^ i ≤ 2 * n → (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2) →
      ∀ i : ℕ, (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2

end Collatz.S
