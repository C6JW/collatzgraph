import Collatz.Defs

namespace Collatz.S

/-- Linear form in log 2, log 3 for exponents up to 10^5 (pure arithmetic, no Collatz map):
whenever `k ≤ 100000` and `3^a < 2^k`, the ratio `2^k / 3^a` is at least `1 + a / 4400000000`,
stated in natural numbers as `3^a · (4400000000 + a) ≤ 2^k · 4400000000`.
(The extremal case is the semiconvergent `75235/47468` of `log₂ 3`, where
`k log 2 − a log 3 ≈ 1.093·10^-5`.) -/
def S0040 : Prop :=
  ∀ a k : ℕ, k ≤ 100000 → 3 ^ a < 2 ^ k →
    3 ^ a * (4400000000 + a) ≤ 2 ^ k * 4400000000

end Collatz.S
