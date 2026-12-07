import Collatz.Defs

namespace Collatz.S

/-- Non-convergent orbits have only odd-heavy short rising windows: assume every
`1 ≤ x ≤ 1.5·10^9` reaches 1. If the orbit of `n > 0` never reaches 1, then for every
position `i` and every window length `j ≤ 100000` with `T^[j] y ≥ y` (`y = T^[i] n`), the
window is odd-heavy: `2^j ≤ 3^q`, where `q` = number of odd values among `y, …, T^[j-1] y`. -/
def S0053 : Prop :=
  VerifiedUpTo 1500000000 →
    ∀ n : ℕ, 0 < n → ¬ Reaches T n 1 →
      ∀ i j : ℕ, j ≤ 100000 → T^[i] n ≤ T^[j] (T^[i] n) →
        2 ^ j ≤ 3 ^ (oddCount T (T^[i] n) j)

end Collatz.S
