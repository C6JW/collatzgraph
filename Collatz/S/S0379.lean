import Collatz.Defs
import Mathlib.Data.Real.Basic

namespace Collatz.S

/-- Parity-blind world, slow divergence: there is a real sequence `y` with `y 0 = 1`, where
each step is a free choice between `y (i+1) = y i / 2` and `y (i+1) = (3 · y i + 1) / 2`
(ignoring parity), such that `y i → +∞` but `y t ≤ t + 2` for every `t` (at most linear
growth). Such a sequence stays positive, so its harmonic sum `∑ 1 / y t` diverges. That is the
opposite of the integer bound S0131 (`∑ 1 / T^[t] n ≤ 1440` on divergent orbits). -/
def S0379 : Prop :=
  ∃ y : ℕ → ℝ, y 0 = 1 ∧
    (∀ i, y (i + 1) = y i / 2 ∨ y (i + 1) = (3 * y i + 1) / 2) ∧
    (∀ B : ℝ, ∃ i0 : ℕ, ∀ i, i0 ≤ i → B < y i) ∧
    (∀ t : ℕ, y t ≤ (t : ℝ) + 2)

end Collatz.S
