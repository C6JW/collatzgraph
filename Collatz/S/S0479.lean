import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.S

/-- Uniform near-exact one-window certificate. There is one constant `C` such that for all
`0 < n < Y`: if every integer `m` with `Y ≤ m` and `2m < 3(Y + C·Y^(19/20))` has finite
coefficient stopping time (some `k` with `3^(oddCount T m k) < 2^k`), then the orbit of `n`
is bounded. The window has ratio `3/2 · (1 + C·Y^(-1/20))` and needs no threshold on `Y`. -/
def S0479 : Prop :=
  ∃ C : ℝ, ∀ Y n : ℕ, 0 < n → n < Y →
    (∀ m : ℕ, Y ≤ m →
        2 * (m : ℝ) < 3 * ((Y : ℝ) + C * (Y : ℝ) ^ ((19 : ℝ) / 20)) →
        ∃ k, 3 ^ (oddCount T m k) < 2 ^ k) →
      ∃ B : ℕ, ∀ j, T^[j] n ≤ B

end Collatz.S
