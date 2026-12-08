import Collatz.Defs

namespace Collatz.S

/-- Parity-only clean scales exclude divergence: suppose that for some `r ≥ 1` there are
arbitrarily large `X` such that every integer `m` with `X ≤ m ≤ (3/2)(1 + 1/r) X` has a finite
coefficient stopping time (some `k` with `3^(oddCount T m k) < 2^k`). Then every orbit of a
positive integer is bounded. (Like `S0049`, but "drops below itself" is replaced by the purely
2-adic property "the parity coefficient `3^a/2^k` drops below 1", at the cost of a factor
`1 + 1/r` in the width of the scale.) -/
def S0098 : Prop :=
  (∃ r : ℕ, 0 < r ∧ ∀ N : ℕ, ∃ X, N ≤ X ∧
      ∀ m, X ≤ m → 2 * r * m ≤ 3 * (r + 1) * X → ∃ k, 3 ^ (oddCount T m k) < 2 ^ k) →
    ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ j, T^[j] n ≤ B

end Collatz.S
