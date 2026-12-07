import Collatz.Defs

namespace Collatz.S

/-- Short paradoxical segments pass through a small odd value: if `n > 0`, `j ≤ 100000`,
`3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`, then some
`T^[i] n` with `i < j` is odd and at most `1500000000`. -/
def S0052 : Prop :=
  ∀ n j : ℕ, 0 < n → j ≤ 100000 → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    ∃ i, i < j ∧ T^[i] n % 2 = 1 ∧ T^[i] n ≤ 1500000000

end Collatz.S
