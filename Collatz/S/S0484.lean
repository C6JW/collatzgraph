import Collatz.Defs
import Mathlib.Data.Nat.Log

namespace Collatz.S

/-- Quantitative one-window certificate (finite form of `S0347`). There is a constant `C` such
that for every `Y` and every bound `K`: if every integer `m` with `Y < m < 3Y` has coefficient
stopping time at most `K` (some `k ≤ K` with `3^(oddCount T m k) < 2^k`), then every `n` with
`2 ≤ n ≤ Y` has coefficient stopping time at most `K + C · (⌊log₂ Y⌋ + 1)`. -/
def S0484 : Prop :=
  ∃ C : ℕ, ∀ Y K : ℕ,
    (∀ m : ℕ, Y < m → m < 3 * Y → ∃ k, k ≤ K ∧ 3 ^ (oddCount T m k) < 2 ^ k) →
      ∀ n : ℕ, 2 ≤ n → n ≤ Y →
        ∃ k, k ≤ K + C * (Nat.log 2 Y + 1) ∧ 3 ^ (oddCount T n k) < 2 ^ k

end Collatz.S
