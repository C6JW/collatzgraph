import Collatz.Defs
import Mathlib.Data.Nat.Log

namespace Collatz.S

/-- Single-block free window: there is a constant `C` such that whenever
`3^r · c = 2^e · y + 1` with `y > 0`, the exponent satisfies
`e ≤ ⌊log₂ c⌋ + C · (⌊log₂ (r + e)⌋ + 1)`. Equivalently, the 2-adic valuation of `3^r c - 1`
exceeds `log₂ c` by at most `O(log (r + e))`. (This is the `s ≤ 1` case of `S0472` for the
orbit of `x = 2^r c - 1`: an odd run of length `r` followed by `e` halvings.) -/
def S0473 : Prop :=
  ∃ C : ℕ, ∀ r c e y : ℕ, 0 < y → 3 ^ r * c = 2 ^ e * y + 1 →
    e ≤ Nat.log 2 c + C * (Nat.log 2 (r + e) + 1)

end Collatz.S
