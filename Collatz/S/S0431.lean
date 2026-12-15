import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- Cycles break the height scale: for every `B` there are `d` (odd, not divisible by 3), `x` and
`k > B` such that, under `T3d d` (the Collatz map on `x/d`), `2 ≤ x/d < k^15`, `k` is the
coefficient stopping time of `x` (`3^(a_k) < 2^k` and `2^j ≤ 3^(a_j)` for all `j < k`), the orbit
does not go below `x` within `k` steps (an `S0212`-type CST failure), and moreover
`x^B < 2^k`, i.e. `k > B · log₂ x`. No distinctness is required, so the window may run into a
cycle. This says the distinctness clause of `S0319` cannot be dropped for any exponent. -/
def S0431 : Prop :=
  ∀ B : ℕ, ∃ d x k : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ B < k ∧ 2 * d ≤ x ∧ x < d * k ^ 15 ∧
    3 ^ (oddCount (T3d d) x k) < 2 ^ k ∧
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount (T3d d) x j)) ∧
    (∀ j, j ≤ k → x ≤ (T3d d)^[j] x) ∧
    x ^ B < 2 ^ k

end Collatz.S
