import Collatz.Defs
import Collatz.D.ThreeXMinusOne

namespace Collatz.S

/-- Similar world 3x-1 (`Um3`, Collatz on the negative integers): first-hit upper backward
density. For every `m > 0` there is `C` such that every `n, k` for which the `Um3`-orbit of `n`
hits `m` for the FIRST time at step `k` (`Um3^[k] n = m`, `Um3^[j] n ≠ m` for `j < k`) satisfy
`8 · oddCount Um3 n k ≤ 5 · k + C`. This includes the points 1, 5, 7, 17, ... of the three
`Um3` cycles, where the non-first-hit version fails (cycle odd densities 1, 2/3, 7/11 > 5/8). -/
def S0412 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ n k : ℕ,
    Collatz.D.Um3^[k] n = m → (∀ j, j < k → Collatz.D.Um3^[j] n ≠ m) →
      8 * oddCount Collatz.D.Um3 n k ≤ 5 * k + C

end Collatz.S
