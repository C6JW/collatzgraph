import Collatz.Defs

namespace Collatz.S

/-- Near-returns are long (two-sided, all lengths, unconditional): for `y > 0` and a window
length `j ≥ 2`, if the ratio `T^[j] y / y` lies in the open band `(1 - 1/j^15, 1 + 1/j^14)`,
i.e. `(j^15 - 1) · y < j^15 · T^[j] y` and `j^14 · T^[j] y < (j^14 + 1) · y`, then
`y^2 < 2^(j+1) · j^32`. Equivalently `j > 2·log₂ y - 32·log₂ j - 1`: an orbit can come back
to within relative error about `j^-15` of an earlier value only after about `2 log₂ y` steps. -/
def S0244 : Prop :=
  ∀ y j : ℕ, 0 < y → 2 ≤ j → (j ^ 15 - 1) * y < j ^ 15 * T^[j] y →
    j ^ 14 * T^[j] y < (j ^ 14 + 1) * y →
    y ^ 2 < 2 ^ (j + 1) * j ^ 32

end Collatz.S
