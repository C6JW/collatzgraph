import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

namespace Collatz.S

/-- Free-window telescoping (additive form): there is a constant `C` such that for every
`x > 0` and every prefix length `k`, `k ≤ ⌊log₂ x⌋ + C · (s + 1) · (⌊log₂ k⌋ + 1)`, where `s`
counts the indices `i < k` with `T^[i] x` even and `T^[i+1] x` odd. A prefix may exceed the
2-adic free window of about `log₂ x` parity bits by only `O(log k)` steps per odd run. -/
def S0472 : Prop :=
  ∃ C : ℕ, ∀ x k : ℕ, 0 < x →
    k ≤ Nat.log 2 x + C * (((Finset.range k).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card + 1) * (Nat.log 2 k + 1)

end Collatz.S
