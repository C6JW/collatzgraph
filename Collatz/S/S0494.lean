import Collatz.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Piecewise-periodic free window. Fix a period bound `L`, a piece count `B` and `η > 0`.
Then there is `C` such that the following holds for every `x > 0` and `N`. Suppose the orbit
prefix `x, T x, …, T^(N-1) x` has no repeated value, and its parity word of length `N` splits
into `B` consecutive (possibly empty) pieces `[t j, t (j+1))`. Suppose also that each piece
is periodic with some period `p j` with `1 ≤ p j ≤ L`, meaning the parity at `i` equals the
parity at `i + p j` whenever both indices lie in the piece. Then `N ≤ (1 + η) log₂ (x + 1) + C`.
Blocks of equal parity (S0336, S0334's bW) are the case `L = 1`. A periodic piece is a stretch
during which the orbit 2-adically shadows a rational cycle of period `≤ L`. -/
def S0494 : Prop :=
  ∀ L B : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ x N : ℕ, 0 < x →
    (∀ i j, i < j → j < N → T^[i] x ≠ T^[j] x) →
    (∃ t p : ℕ → ℕ, t 0 = 0 ∧ t B = N ∧ (∀ j < B, t j ≤ t (j + 1)) ∧
      (∀ j < B, 1 ≤ p j ∧ p j ≤ L) ∧
      ∀ j < B, ∀ i, t j ≤ i → i + p j < t (j + 1) → T^[i] x % 2 = T^[i + p j] x % 2) →
    (N : ℝ) ≤ (1 + η) * Real.logb 2 ((x : ℝ) + 1) + C

end Collatz.S
