import Collatz.Defs
import Collatz.D.ThreeXMinusOne

namespace Collatz.S

/-- Mirror of the CST wall `S0024` on the negative integers. For the `3x-1` map `Um3`
(the Collatz map `T` on the negative integers, `T(-m) = -(Um3 m)`), if `m ≥ 2` and `k` is the
coefficient stopping time of `m` under `Um3` (`3^(b_k) < 2^k` and `2^j ≤ 3^(b_j)` for all `j < k`,
where `b_j = oddCount Um3 m j` counts odd values among `m, …, Um3^[j-1] m`), then
`2^k ≤ m^50`, i.e. `k ≤ 50 · log₂ m`. Since `oddCount Um3 m j` is the odd count of `-m` under `T`,
this is exactly `S0024` evaluated at the negative integer `-m`. (Does not assert that such `k`
exists; it does not exist for `m = 5, 17`, which are minima of `3x-1` cycles.) -/
def S0361 : Prop :=
  ∀ m k : ℕ, 2 ≤ m → 3 ^ (oddCount Collatz.D.Um3 m k) < 2 ^ k →
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount Collatz.D.Um3 m j)) →
    2 ^ k ≤ m ^ 50

end Collatz.S
