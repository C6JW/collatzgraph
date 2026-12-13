import Collatz.Defs

namespace Collatz.S

/-- Coefficient-glide ceiling (finite horizon): for every `m > 1500000000` and every
`i ≤ (4m)^20`, if the parity coefficient of `m` has not dropped below 1 during the first `i`
steps (`2^j ≤ 3^(oddCount T m j)` for all `j ≤ i`), then `T^[i] m < (4m)^6`.
In words: while its coefficient `3^a/2^j` stays `≥ 1` (within the horizon `(4m)^20`), the orbit
of `m` never climbs to `(4m)^6`. -/
def S0283 : Prop :=
  ∀ m i : ℕ, 1500000000 < m → i ≤ (4 * m) ^ 20 →
    (∀ j, j ≤ i → 2 ^ j ≤ 3 ^ (oddCount T m j)) → T^[i] m < (4 * m) ^ 6

end Collatz.S
