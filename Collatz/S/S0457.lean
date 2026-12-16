import Collatz.Defs

namespace Collatz.S

/-- Orbit-height certificate at a first passage. For `n > 0`, if at some step `t` the parity
walk has reached `-log n` (`n · 3^(a_t) ≤ 2^t`, `a_i = oddCount T n i`), then every iterate
`T^[j] n` (for every `j`, including `j > t`) is at most `2 · n · 3^(a_i) / 2^i` for some `i ≤ t`.
So once the walk crosses the exact threshold of `S0342`, the whole orbit is bounded, and its
supremum is within a factor `2` of `n · max_{i ≤ t} 3^(a_i)/2^i`, a quantity read off the first
`t` parity bits. -/
def S0457 : Prop :=
  ∀ n t : ℕ, 0 < n → n * 3 ^ (oddCount T n t) ≤ 2 ^ t →
    ∀ j : ℕ, ∃ i : ℕ, i ≤ t ∧ 2 ^ i * T^[j] n ≤ 2 * n * 3 ^ (oddCount T n i)

end Collatz.S
