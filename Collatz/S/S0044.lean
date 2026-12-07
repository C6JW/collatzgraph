import Collatz.Defs

namespace Collatz.S

/-- Uniform Diophantine gap for short lengths: for `k ≤ 100000` and any `a` with `3^a < 2^k`,
the coefficient `3^a/2^k` is at most `1 - 1/92000`, i.e. `2^k ≤ 92000 · (2^k - 3^a)`.
(Tightest at `k = 75235`, `a = 47468`, where `2^k/(2^k - 3^a) ≈ 91494`.) -/
def S0044 : Prop :=
  ∀ k a : ℕ, k ≤ 100000 → 3 ^ a < 2 ^ k → 2 ^ k ≤ 92000 * (2 ^ k - 3 ^ a)

end Collatz.S
