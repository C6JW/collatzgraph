import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Brox-type uniform finiteness for paradoxical segments (dips allowed): there is a bound `B`
such that whenever `n > 0`, `3^q < 2^j` (`q = oddCount T n j`), `T^[j] n ≥ n`, and the number
of indices `i < j` with `T^[i] n` even and `T^[i+1] n` odd is less than `ln j` (natural
logarithm), then `j ≤ B`. -/
def S0354 : Prop :=
  ∃ B : ℕ, ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    ((((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℕ) : ℝ) <
      Real.log (j : ℝ) →
    j ≤ B

end Collatz.S
