import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Run-sum inequality for orbit segments (segment form of `S0292`, no verification bound):
if `n > 0`, `X > 0`, the segment does not end lower than it starts (`n ≤ T^[j] n`), and every
odd value among `n, …, T^[j-1] n` is at least `X`, then
`j · log 2 − q · log 3 < (m + 1) / X`, where `q = oddCount T n j` and `m` counts the indices
`i < j` with `T^[i] n` even and `T^[i+1] n` odd (so `m + 1` bounds the number of odd runs). -/
def S0417 : Prop :=
  ∀ n j X : ℕ, 0 < n → 0 < X → n ≤ T^[j] n →
    (∀ i, i < j → T^[i] n % 2 = 1 → X ≤ T^[i] n) →
    (j : ℝ) * Real.log 2 - (oddCount T n j : ℝ) * Real.log 3 <
      ((((Finset.range j).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1 : ℕ) : ℝ) / (X : ℝ)

end Collatz.S
