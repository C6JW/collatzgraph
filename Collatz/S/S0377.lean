import Collatz.Defs

namespace Collatz.S

/-- Extremal correction product: the path of `993` to `1` (61 steps, 32 odd) is the worst
repetition-free segment. For all `n k : ℕ` with `0 < n`: if the inputs `T^[i] n` for `i < k` are
pairwise distinct and all `> 1`, then
`2^k · T^[k] n · (993 · 3^32) ≤ 2^61 · n · 3^a` with `a = oddCount T n k`, i.e. the correction
product `∏ (1 + 1/(3y))` over the odd inputs `y` of the segment is at most
`P(993) = 2^61 / (993 · 3^32) ≈ 1.25314`. Equality holds for `n = 993`, `k = 61`. -/
def S0377 : Prop :=
  ∀ n k : ℕ, 0 < n →
    (∀ i j : ℕ, i < j → j < k → T^[i] n ≠ T^[j] n) →
    (∀ i : ℕ, i < k → 1 < T^[i] n) →
    2 ^ k * T^[k] n * (993 * 3 ^ 32) ≤ 2 ^ 61 * n * 3 ^ (oddCount T n k)

end Collatz.S
