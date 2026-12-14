import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- The rational barrier `S0212` is not a cycle artefact: for every bound `B` there are `d` (odd,
not divisible by 3), `x` and `k > B` such that, under `T3d d` (the Collatz map on `x/d`),
`2 ≤ x/d < k^15`, `k` is the coefficient stopping time of `x` (`3^(a_k) < 2^k` and
`2^j ≤ 3^(a_j)` for all `j < k`), the orbit does not go below `x` within `k` steps, and the
values `x, (T3d d) x, …, (T3d d)^[k] x` are pairwise distinct (no cycle is met in the window). -/
def S0320 : Prop :=
  ∀ B : ℕ, ∃ d x k : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ B < k ∧ 2 * d ≤ x ∧ x < d * k ^ 15 ∧
    3 ^ (oddCount (T3d d) x k) < 2 ^ k ∧
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount (T3d d) x j)) ∧
    (∀ j, j ≤ k → x ≤ (T3d d)^[j] x) ∧
    (∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] x ≠ (T3d d)^[j] x)

end Collatz.S
