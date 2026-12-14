import Collatz.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Two-block free-window bound. Write `x + 1 = 2^r · c` with `c` odd (an odd run of length `r`
starting at `x > 0`), then `3^r · c = 2^e · y + 1` with `y` odd (`e` halvings down to `y`), then
`y + 1 = 2^r' · c'` with `c'` odd (the next odd run, of length `r'`). For every `η > 0` there is
`C` such that the total two-block length satisfies `r + e + r' ≤ (1 + η) · log₂ (x + 1) + C`. -/
def S0336 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ x r c e y r' c' : ℕ, 0 < x →
    c % 2 = 1 → x + 1 = 2 ^ r * c →
    y % 2 = 1 → 3 ^ r * c = 2 ^ e * y + 1 →
    c' % 2 = 1 → y + 1 = 2 ^ r' * c' →
    ((r + e + r' : ℕ) : ℝ) ≤ (1 + η) * Real.logb 2 ((x : ℝ) + 1) + C

end Collatz.S
