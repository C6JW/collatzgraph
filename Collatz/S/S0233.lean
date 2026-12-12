import Collatz.Defs

namespace Collatz.S

/-- No multiplicative near-returns off the trivial cycle: for every `y ≥ 3` and every window
length `j ≥ 2`, the ratio `T^[j] y / y` avoids the open band `(1 - 1/j^15, 1 + 1/j^15)`:
either `(j^15 + 1) · y ≤ j^15 · T^[j] y` or `j^15 · T^[j] y ≤ (j^15 - 1) · y`.
(In particular no `y ≥ 3` is periodic.) -/
def S0233 : Prop :=
  ∀ y j : ℕ, 3 ≤ y → 2 ≤ j →
    (j ^ 15 + 1) * y ≤ j ^ 15 * T^[j] y ∨ j ^ 15 * T^[j] y ≤ (j ^ 15 - 1) * y

end Collatz.S
