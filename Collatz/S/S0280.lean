import Collatz.Defs

namespace Collatz.S

/-- Strict slow ancestry from every node: for every `m ≥ 3` with `3 ∤ m` and every `K` there are
`n` and `k ≥ K` such that the orbit of `n` hits `m` for the FIRST time at step `k`
(`T^[k] n = m` and `T^[j] n ≠ m` for `j < k`) and `14 · k ≤ 29 · oddCount T n k + 86`.
(Unlike S0153, a path that just winds around a cycle through `m` does not count.) -/
def S0280 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m % 3 ≠ 0 → ∀ K : ℕ, ∃ n k : ℕ,
    K ≤ k ∧ T^[k] n = m ∧ (∀ j, j < k → T^[j] n ≠ m) ∧
      14 * k ≤ 29 * oddCount T n k + 86

end Collatz.S
