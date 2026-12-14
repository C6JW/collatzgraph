import Collatz.Defs

namespace Collatz.S

/-- Sharp uniform linearization for every repetition-free segment that avoids `1`.
For all `n k : ℕ` with `0 < n`: if the inputs `T^[i] n` for `i < k` are pairwise distinct and all
`> 1`, then `2^k · T^[k] n < 2 · n · 3^a` with `a = oddCount T n k`. Equivalently the
correction product `∏ (1 + 1/(3y))` over the odd inputs `y` of the segment is below `2`.
(The endpoint `T^[k] n` may repeat an earlier value or equal `1`.) -/
def S0376 : Prop :=
  ∀ n k : ℕ, 0 < n →
    (∀ i j : ℕ, i < j → j < k → T^[i] n ≠ T^[j] n) →
    (∀ i : ℕ, i < k → 1 < T^[i] n) →
    2 ^ k * T^[k] n < 2 * n * 3 ^ (oddCount T n k)

end Collatz.S
