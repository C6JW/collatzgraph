import Collatz.Defs

namespace Collatz.S

/-- Rooted Applegate–Lagarias in size form, with first hits: for every `m ≥ 3` with `3 ∤ m` and
every `N` there are `n ≥ N` and `k` such that the orbit of `n` hits `m` for the first time at
step `k` (`T^[k] n = m`, `T^[j] n ≠ m` for `j < k`) and `n^29 · 3^(14k) ≤ 3^86 · m^29 · 2^(29k)`,
i.e. `k ≥ (29 log(n/m) − 86 log 3) / (29 log 2 − 14 log 3) ≈ 6.14 log(n/m) − O(1)`. -/
def S0405 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m % 3 ≠ 0 → ∀ N : ℕ, ∃ n k : ℕ,
    N ≤ n ∧ T^[k] n = m ∧ (∀ j, j < k → T^[j] n ≠ m) ∧
      n ^ 29 * 3 ^ (14 * k) ≤ 3 ^ 86 * m ^ 29 * 2 ^ (29 * k)

end Collatz.S
