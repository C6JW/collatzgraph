import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Collatz.S

open BigOperators

/-- Low-part dominance of the correction product. For all `n m N : ℕ`: if the values
`T^[t] n` for `t < N` are pairwise distinct, then
`2^N · T^[N] n ≤ exp(480 · (15/16)^m) · n · 3^a · ∏ (1 + 1/(3y))`,
where `a = oddCount T n N` and the product runs only over the steps `t < N` whose value
`y = T^[t] n` is odd and below `32^m`. So the +1-correction product of any repetition-free
segment is its low part (odd values `< 32^m`) times at most `exp(480 · (15/16)^m)`, even if the
segment goes up and down across the level `32^m` many times. -/
def S0369 : Prop :=
  ∀ n m N : ℕ, (∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n) →
    (2 : ℝ) ^ N * (T^[N] n : ℝ) ≤
      Real.exp (480 * (15 / 16 : ℝ) ^ m) * (n : ℝ) * (3 : ℝ) ^ (oddCount T n N) *
        ∏ t ∈ (Finset.range N).filter (fun t => T^[t] n % 2 = 1 ∧ T^[t] n < 32 ^ m),
          (1 + 1 / (3 * (T^[t] n : ℝ)))

end Collatz.S
