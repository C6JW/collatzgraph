import Collatz.Defs

namespace Collatz.S

/-- Every gap between two records of the coefficient walk from a cycle minimum bounds the
minimum: if `m ≥ 2` is periodic (`T^[p] m = m`, `p > 0`) and is the minimum of its orbit
(`m ≤ T^[j] m` for all `j`), and `i < j ≤ p` are both strict records of `2^t / 3^(a_t)`
(`a_t = oddCount T m t`; `t` is a strict record when `2^s · 3^(a_t) < 2^t · 3^(a_s)` for all
`s < t`), then `m < p · (j - i)^15`. -/
def S0425 : Prop :=
  ∀ m p i j : ℕ, 2 ≤ m → 0 < p → T^[p] m = m → (∀ t, m ≤ T^[t] m) →
    i < j → j ≤ p →
    (∀ s, s < i → 2 ^ s * 3 ^ (oddCount T m i) < 2 ^ i * 3 ^ (oddCount T m s)) →
    (∀ s, s < j → 2 ^ s * 3 ^ (oddCount T m j) < 2 ^ j * 3 ^ (oddCount T m s)) →
    m < p * (j - i) ^ 15

end Collatz.S
