import Collatz.Defs

namespace Collatz.S

/-- Paradoxical segments are long, with the sharp exponent: if `n > 0`, `3^q < 2^j`
(`q` = number of odd values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`, then
`n^1585 < 2^(585·j) · j^23775`, i.e. `j > (1585/585)·log₂ n - (23775/585)·log₂ j`
(`1585/585 ≈ 2.709 ≈ log₂ 3 / log₂ (3/2)`). No size condition on `n`. -/
def S0344 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    n ^ 1585 < 2 ^ (585 * j) * j ^ 23775

end Collatz.S
