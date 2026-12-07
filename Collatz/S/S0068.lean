import Collatz.Defs
import Collatz.Goal

namespace Collatz.S

/-- Dip form of Rozier–Terracol Corollary 3.3, for an arbitrary threshold `C`: if every
`n ≤ C` (with `n > 0`) reaches 1, and every paradoxical segment (`n > 0`, `3^q < 2^j`,
`T^[j] n ≥ n`, `q` = number of odd values among `n, …, T^[j-1] n`) passes through an odd
value `≤ C`, then every positive integer reaches 1. -/
def S0068 : Prop :=
  ∀ C : ℕ, VerifiedUpTo C →
    (∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
      ∃ i, i < j ∧ T^[i] n % 2 = 1 ∧ T^[i] n ≤ C) →
    Goal

end Collatz.S
