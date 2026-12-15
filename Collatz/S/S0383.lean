import Collatz.Defs

namespace Collatz.S

/-- Parity-only coefficient-glide ceiling (walk form of `S0283`): for every `m > 1500000000`
and every `i ≤ (4m)^20`, if the parity coefficient of `m` has not dropped below 1 during the
first `i` steps (`2^j ≤ 3^(a_j)` for all `j ≤ i`, `a_j = oddCount T m j`), then
`2 · m · 3^(a_i) ≤ (4m)^6 · 2^i`, i.e. the linear model `m · 3^(a_i) / 2^i` stays below
`(4m)^6 / 2`. Only the parity sequence of `m` is involved, never the orbit values. -/
def S0383 : Prop :=
  ∀ m i : ℕ, 1500000000 < m → i ≤ (4 * m) ^ 20 →
    (∀ j, j ≤ i → 2 ^ j ≤ 3 ^ (oddCount T m j)) →
    2 * m * 3 ^ (oddCount T m i) ≤ (4 * m) ^ 6 * 2 ^ i

end Collatz.S
