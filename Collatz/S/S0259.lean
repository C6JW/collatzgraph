import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- Constant-factor CST (`S0139`) fails uniformly over rationals with odd denominator: for every
constant `C` there are `d` (odd, not divisible by 3), `x` with `x ≥ 2d` (i.e. the rational
`x/d ≥ 2`) and a length `k` such that, under the `3x+d` map `T3d d` (the Collatz map on `x/d`),
`C · 3^a < 2^k` (`a` = number of odd values among `x, …, (T3d d)^[k-1] x`), the orbit does not go
below `x` within `k` steps (`x ≤ (T3d d)^[j] x` for all `j ≤ k`), and the values
`x, (T3d d) x, …, (T3d d)^[k] x` are pairwise distinct (no repetition escape). -/
def S0259 : Prop :=
  ∀ C : ℕ, ∃ d x k : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ 2 * d ≤ x ∧
    C * 3 ^ (oddCount (T3d d) x k) < 2 ^ k ∧
    (∀ j, j ≤ k → x ≤ (T3d d)^[j] x) ∧
    (∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] x ≠ (T3d d)^[j] x)

end Collatz.S
