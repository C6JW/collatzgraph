import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Long coefficient excursions are polynomially rarer and rarer: for every `m ≥ 1` there are
`C` and `x₀` such that for all `x ≥ x₀`, the number of `n` with `2 ≤ n ≤ x` whose coefficient
stopping time `k` (first `k` with `3^a < 2^k`) is finite and satisfies `n^C ≤ 2^k`
(i.e. `k ≥ C · log₂ n`) is at most `x^(1/m)`; stated as `count^m ≤ x`. -/
def S0331 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    (Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ ∃ k : ℕ, 3 ^ (oddCount T n k) < 2 ^ k ∧
      (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) ∧ n ^ C ≤ 2 ^ k}) ^ m ≤ x

end Collatz.S
