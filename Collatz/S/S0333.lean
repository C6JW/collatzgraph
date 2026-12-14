import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Hercher's telescoping base `log₂ 3` is not sharp, for every trajectory prefix: there are reals
`0 < β < log₂ 3` and `C` such that for every `x > 0` and every `k`,
`(log₂ 3 - 1) · K ≤ (C · β^(s+1) - 1) · log₂ (x + 1)`, where `K = oddCount T x k` and `s` counts
the indices `i < k` with `T^i x` even and `T^(i+1) x` odd. No cycle hypothesis. -/
def S0333 : Prop :=
  ∃ β C : ℝ, 0 < β ∧ β < Real.logb 2 3 ∧ ∀ x k : ℕ, 0 < x →
    (Real.logb 2 3 - 1) * (oddCount T x k : ℝ) ≤
      (C * β ^ (((Finset.range k).filter
          (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card + 1) - 1) *
        Real.logb 2 ((x : ℝ) + 1)

end Collatz.S
