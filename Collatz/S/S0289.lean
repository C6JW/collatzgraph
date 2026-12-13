import Collatz.Defs

namespace Collatz.S

/-- One clean parity scale certifies boundedness of every orbit below it (local form of
`S0098`). There is a constant `C` such that for every `r ≥ 1` and every `X ≥ C · r^60`:
if every integer `m` with `X ≤ m ≤ (3/2)(1 + 1/r) X` has a finite coefficient stopping time
(some `k` with `3^(oddCount T m k) < 2^k`), then every `n` with `0 < n ≤ X` has a bounded
orbit. (Route: a divergent `n ≤ X` has a never-dropping orbit minimum `ρ ∈ [X, 3X/2)` after
its last visit below `X`, as in `S0049`; `S0194` puts an infinite-tau orbit point in
`[ρ, (1 + 1/r) ρ]`, which lies in the scale.) -/
def S0289 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∀ X : ℕ, C * r ^ 60 ≤ X →
    (∀ m : ℕ, X ≤ m → 2 * r * m ≤ 3 * (r + 1) * X → ∃ k, 3 ^ (oddCount T m k) < 2 ^ k) →
      ∀ n : ℕ, 0 < n → n ≤ X → ∃ B : ℕ, ∀ j, T^[j] n ≤ B

end Collatz.S
