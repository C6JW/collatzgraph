import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Exact prefix form of the doubling criterion in every carry-less world: for odd `m`, any `n`
and any `i`, the first `i` letter pairs `(2j, 2j+1)` of the `CLG m`-parity sequence of `n` agree
iff the odd-position bits `1, 3, …, 2i-1` of the GF(2)[x]-product `(m + x) · n` are all zero
(equivalently `x^(2i)` divides the derivative `((m + x) n)'`). -/
def S0488 : Prop :=
  ∀ m n i : ℕ, m % 2 = 1 →
    ((∀ j : ℕ, j < i → (CLG m)^[2 * j] n % 2 = (CLG m)^[2 * j + 1] n % 2) ↔
      ∀ j : ℕ, j < i → (clMulG (m ^^^ 2) n).testBit (2 * j + 1) = false)

end Collatz.S
