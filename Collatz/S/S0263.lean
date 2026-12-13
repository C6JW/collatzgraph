import Collatz.Defs

namespace Collatz.S

/-- Tight prefixes need an infinite coefficient stopping time (threshold 1.5e9).
No odd `m > 1500000000` whose coefficient stopping time is finite
(some `K` with `3^(q_K) < 2^K`) has a tight odd-heavy prefix. A tight odd-heavy prefix means
`k`, `e` with `2^i ≤ 3^(q_i)` for all `i ≤ k`, `k + e ≤ (4m)^20`, and
`3^(q_k) < 2^(k+e) ≤ (1 + 1/(3m)) · 3^(q_k)`.
(`q_i = oddCount T m i` = number of odd values among `m, …, T^[i-1] m`.) -/
def S0263 : Prop :=
  ∀ m k e : ℕ, m % 2 = 1 → 1500000000 < m →
    (∃ K, 3 ^ (oddCount T m K) < 2 ^ K) →
    (∀ i, i ≤ k → 2 ^ i ≤ 3 ^ (oddCount T m i)) →
    k + e ≤ (4 * m) ^ 20 →
    3 ^ (oddCount T m k) < 2 ^ (k + e) →
    3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ (oddCount T m k) →
    False

end Collatz.S
