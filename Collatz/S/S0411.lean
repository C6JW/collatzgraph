import Collatz.Defs

namespace Collatz.S

/-- First-hit upper backward density (the tree half of S0406): for every `m > 0` there is `C`
such that every `n, k` for which the orbit of `n` hits `m` for the FIRST time at step `k`
(`T^[k] n = m`, `T^[j] n ≠ m` for `j < k`) satisfy `8 · oddCount T n k ≤ 5 · k + C`.
Unlike S0406, paths that wind around a cycle through `m` are excluded. -/
def S0411 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, ∀ n k : ℕ,
    T^[k] n = m → (∀ j, j < k → T^[j] n ≠ m) → 8 * oddCount T n k ≤ 5 * k + C

end Collatz.S
