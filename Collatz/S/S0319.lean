import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- Height-measured coefficient-stopping bound, uniform over all `3x+d` worlds: for every odd `d`
not divisible by 3 and every `x ≥ 2d` (the rational `x/d ≥ 2`, whose height is the numerator
`x`), if `k` is the coefficient stopping time of `x` under `T3d d` (`3^(a_k) < 2^k` and
`2^j ≤ 3^(a_j)` for all `j < k`, `a_j` = number of odd values among `x, …, (T3d d)^[j-1] x`)
and the values `x, (T3d d) x, …, (T3d d)^[k] x` are pairwise distinct (the orbit does not run
into a cycle within the window), then `2^k ≤ x^100`, i.e. `k ≤ 100 · log₂ x`. -/
def S0319 : Prop :=
  ∀ d x k : ℕ, d % 2 = 1 → d % 3 ≠ 0 → 2 * d ≤ x →
    3 ^ (oddCount (T3d d) x k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount (T3d d) x j)) →
    (∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] x ≠ (T3d d)^[j] x) →
    2 ^ k ≤ x ^ 100

end Collatz.S
