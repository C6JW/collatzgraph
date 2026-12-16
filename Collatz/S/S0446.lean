import Collatz.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Run-count-free dip bound (hypothesis). Every paradoxical segment (`n > 0`, `3^q < 2^j` with
`q` = number of odd values among `n, …, T^[j-1] n`, and `T^[j] n ≥ n`; dips allowed) whose odd
values are all at least some floor `y ≥ 2` satisfies `(j log 2 - q log 3) · y ≤ 4`.
Compare `S0322`, which gives `(j log 2 - q log 3) · y ≤ m + 1` with `m` the number of
even-to-odd switches; this asks that the run count can be dropped. -/
def S0446 : Prop :=
  ∀ n j y : ℕ, 0 < n → 2 ≤ y → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    (∀ i, i < j → T^[i] n % 2 = 1 → y ≤ T^[i] n) →
    ((j : ℝ) * Real.log 2 - (oddCount T n j : ℝ) * Real.log 3) * (y : ℝ) ≤ 4

end Collatz.S
