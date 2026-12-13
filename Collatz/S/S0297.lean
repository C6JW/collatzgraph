import Collatz.Defs

namespace Collatz.S

/-- The cycle minimum's coefficient stopping time is long and dominates the minimum:
if `m > 0` is periodic (`T^[p] m = m`, `p > 0`) and is the minimum of its orbit
(`m ≤ T^[j] m` for all `j`), and `k` is the coefficient stopping time of `m`
(`3^(a_k) < 2^k` and `2^j ≤ 3^(a_j)` for all `j < k`, where `a_j = oddCount T m j`),
then `m = 1` or (`100000 < k`, `k ≤ p` and `m < k^15`).
This refines `S0183` by replacing the period `p` with the (possibly much smaller)
coefficient stopping time `k` of the minimum. -/
def S0297 : Prop :=
  ∀ m p k : ℕ, 0 < m → 0 < p → T^[p] m = m → (∀ j, m ≤ T^[j] m) →
    3 ^ (oddCount T m k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T m j)) →
    m = 1 ∨ (100000 < k ∧ k ≤ p ∧ m < k ^ 15)

end Collatz.S
