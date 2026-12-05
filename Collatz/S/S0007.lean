import Collatz.Defs

namespace Collatz.S

/-- Every prefix of a non-dropping orbit is odd-heavy, with an explicit bound: if `m > 0` and
none of `m, T m, …, T^[k] m` is below `m`, then with `a` = number of odd values among
`m, …, T^[k-1] m` we have `2^k · m^a ≤ (3m+1)^a`, i.e. `2^k ≤ (3 + 1/m)^a`.
(Reason: `T^[k] m = m · ∏_{odd steps} (3 + 1/x_i) / 2^k` with every `x_i ≥ m`.)
This applies to the minimum of any cycle and to every "record-low" point of a divergent orbit. -/
def S0007 : Prop :=
  ∀ m k : ℕ, 0 < m → (∀ j, j ≤ k → m ≤ T^[j] m) →
    2 ^ k * m ^ (oddCount T m k) ≤ (3 * m + 1) ^ (oddCount T m k)

end Collatz.S
