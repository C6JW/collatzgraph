import Collatz.Defs

namespace Collatz.S

/-- Exact-ratio clean scales without weight: suppose that for every `N` there is `X ≥ N` such
that every integer `m` with `X ≤ m < 3X/2` has finite coefficient stopping time (some `k` with
`3^(oddCount T m k) < 2^k`). Then every orbit of a positive integer is bounded.
(Common strengthening of `S0049`, which needs actual drops, of `S0098`, which needs width
`(3/2)(1+1/r)`, and of `S0348`, which needs divergent `X^(-19/20)` weight.) -/
def S0480 : Prop :=
  (∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      ∀ m : ℕ, X ≤ m → 2 * m < 3 * X → ∃ k, 3 ^ (oddCount T m k) < 2 ^ k) →
    ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ j, T^[j] n ≤ B

end Collatz.S
