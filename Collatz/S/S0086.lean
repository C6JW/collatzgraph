import Collatz.Defs

namespace Collatz.S

/-- No near-flat short windows in a non-convergent orbit: assume every `1 ≤ x ≤ 1.5·10^9`
reaches 1. If the orbit of `n > 0` never reaches 1, then for every position `i` and every window
length `1 ≤ j ≤ 100000` with `T^[j] y ≥ y` (`y = T^[i] n`), the window actually rises by at least
the factor `3^31867 / 2^50508 ≈ 1 + 7.26·10^-6`: `3^31867 · y ≤ 2^50508 · T^[j] y`. -/
def S0086 : Prop :=
  VerifiedUpTo 1500000000 →
    ∀ n : ℕ, 0 < n → ¬ Reaches T n 1 →
      ∀ i j : ℕ, 1 ≤ j → j ≤ 100000 → T^[i] n ≤ T^[j] (T^[i] n) →
        3 ^ 31867 * T^[i] n ≤ 2 ^ 50508 * T^[j] (T^[i] n)

end Collatz.S
