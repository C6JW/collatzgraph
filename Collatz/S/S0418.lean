import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Sharp prefix telescoping (prefix form of `S0219`, base `δ = log₂ 3` instead of the `2` of
`S0114`): for every `n` and every prefix length `k`, the number `a = oddCount T n k` of odd
values among `n, …, T^[k-1] n` satisfies `(δ − 1) · a ≤ (δ^(m+1) − 1) · log₂ (n + 1)`, where
`m` counts the indices `i < k` with `T^[i] n` even and `T^[i+1] n` odd. -/
def S0418 : Prop :=
  ∀ n k : ℕ,
    (Real.logb 2 3 - 1) * (oddCount T n k : ℝ) ≤
      (Real.logb 2 3 ^ (((Finset.range k).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) - 1) *
        Real.logb 2 ((n : ℝ) + 1)

end Collatz.S
