import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Exact characterisation of doubled parity words in every carry-less world: for odd `m`
and any `n`, the `CLG m`-parity sequence of `n` is doubled (letters `2i` and `2i+1` agree for
all `i`) iff `n / (m + x)` is a square in GF(2)(x), i.e. `n · b^2 = (m + x) · a^2` in GF(2)[x]
for some `a` and some nonzero `b`. -/
def S0358 : Prop :=
  ∀ m n : ℕ, m % 2 = 1 →
    ((∀ i : ℕ, (CLG m)^[2 * i] n % 2 = (CLG m)^[2 * i + 1] n % 2) ↔
      ∃ a b : ℕ, b ≠ 0 ∧ clMulG n (clMulG b b) = clMulG (m ^^^ 2) (clMulG a a))

end Collatz.S
