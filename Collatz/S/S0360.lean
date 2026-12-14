import Collatz.Defs

namespace Collatz.S

/-- Unconditional "no near-flat first drop" for short glides: if `y ≥ 64`, `j ≤ 100000`,
the orbit of `y` stays `≥ y` at every step `i < j` and is below `y` at step `j` (so `j` is the
stopping time of `y`), then the drop is by at least the factor `1 - 1/3000000`:
`3000000 · T^[j] y < 2999999 · y`. -/
def S0360 : Prop :=
  ∀ y j : ℕ, 64 ≤ y → j ≤ 100000 → T^[j] y < y → (∀ i, i < j → y ≤ T^[i] y) →
    3000000 * T^[j] y < 2999999 * y

end Collatz.S
