import Collatz.Defs

namespace Collatz.S

/-- All-length dip bound for paradoxical segments (the S0008-analogue for Rozier–Terracol
segments): if `n > 0`, `3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`) and
`T^[j] n ≥ n`, then some `T^[i] n` with `i < j` is odd and strictly less than `j^15`.
(Expected route: `S0051` with `m` = least odd term, the closed form `S0062`, and Rhin's bound
`S0035` applied to `j log 2 - q log 3`.) -/
def S0070 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    ∃ i, i < j ∧ T^[i] n % 2 = 1 ∧ T^[i] n < j ^ 15

end Collatz.S
