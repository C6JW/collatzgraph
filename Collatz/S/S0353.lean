import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Brox's theorem transported to CST failures: there is a bound `B` such that every
non-dropping prefix (`n ≥ 2`, `n ≤ T^[j] n` for all `j ≤ k`) with `3^a < 2^k`
(`a = oddCount T n k`) and fewer than `2 · ln k` even-to-odd switches (indices `i < k` with
`T^[i] n` even and `T^[i+1] n` odd; natural logarithm) has length `k ≤ B`. -/
def S0353 : Prop :=
  ∃ B : ℕ, ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) →
    ((((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℕ) : ℝ) <
      2 * Real.log (k : ℝ) →
    k ≤ B

end Collatz.S
