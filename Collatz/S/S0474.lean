import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Every orbit switches superlogarithmically often, uniformly in the start: for every `c > 0`
there is `C` such that for all `n > 0` and all `k`,
`c · ln (k + 1) ≤ s + c · ln (log₂ (n + 1)) + C`, where `s` counts the indices `i < k` with
`T^[i] n` even and `T^[i+1] n` odd. In particular a divergent orbit has `s(k) / ln k → ∞`. -/
def S0474 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ n k : ℕ, 0 < n →
    c * Real.log ((k : ℝ) + 1) ≤
      ((((Finset.range k).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℕ) : ℝ) +
        c * Real.log (Real.logb 2 ((n : ℝ) + 1)) + C

end Collatz.S
