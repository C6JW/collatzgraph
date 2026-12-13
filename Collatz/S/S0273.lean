import Collatz.Defs

namespace Collatz.S

/-- Polynomial glide ceiling (finite horizon): for every `n > 1500000000` and every
`i ≤ (4n)^20`, if the orbit of `n` has not gone below `n` during the first `i` steps
(`n ≤ T^[j] n` for all `j ≤ i`), then `T^[i] n < (4n)^20`. In words: before its first drop
(and within the RT horizon `(4n)^20`) the orbit of `n` never climbs to `(4n)^20`. -/
def S0273 : Prop :=
  ∀ n i : ℕ, 1500000000 < n → i ≤ (4 * n) ^ 20 →
    (∀ j, j ≤ i → n ≤ T^[j] n) → T^[i] n < (4 * n) ^ 20

end Collatz.S
