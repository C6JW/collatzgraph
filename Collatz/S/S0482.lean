import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Brox for tight prefixes (the objects of the tight head dip `S0143`): there is a bound `B`
such that for all `m ≥ 1`, `k`, `e`, if the prefix of length `k` of the orbit of `m` is tight,
i.e. `3^q < 2^(k+e)` and `3m · 2^(k+e) ≤ (3m+1) · 3^q` (`q = oddCount T m k`), and the prefix
has fewer than `2 · ln k` even-to-odd switches (indices `i < k` with `T^[i] m` even and
`T^[i+1] m` odd; natural logarithm), then `k ≤ B`. No non-dropping or odd-heavy hypothesis. -/
def S0482 : Prop :=
  ∃ B : ℕ, ∀ m k e : ℕ, 1 ≤ m →
    3 ^ (oddCount T m k) < 2 ^ (k + e) →
    3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ (oddCount T m k) →
    ((((Finset.range k).filter
        (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card : ℕ) : ℝ) <
      2 * Real.log (k : ℝ) →
    k ≤ B

end Collatz.S
