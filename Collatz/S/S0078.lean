import Collatz.Defs

namespace Collatz.S

/-- Polynomial dip for paradoxical segments: if `n > 0`, `3^q < 2^j` (`q` = number of odd
values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`, then some `T^[i] n` with `i < j` is odd and
either at most `1500000000` or satisfies `(T^[i] n)^25 ≤ j`. (Weaker than `S0069`.) -/
def S0078 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    ∃ i, i < j ∧ T^[i] n % 2 = 1 ∧ (T^[i] n ≤ 1500000000 ∨ (T^[i] n) ^ 25 ≤ j)

end Collatz.S
