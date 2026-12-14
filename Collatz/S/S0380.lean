import Collatz.Defs
import Mathlib.Data.Real.Basic

namespace Collatz.S

/-- Parity-blind world, cycles at every height: for every real `B` there is a real sequence `y`
and a period `j ≥ 1` such that each step is a free choice between `y (i+1) = y i / 2` and
`y (i+1) = (3 · y i + 1) / 2` (ignoring parity), the sequence is `j`-periodic
(`y (i+j) = y i` for all `i`), and every value is at least `B`. (These are rational
cycles `c_w / (2^j - 3^q)`; they show that the exact-return ratio 1 is reached at
arbitrarily large values when integrality is dropped.) -/
def S0380 : Prop :=
  ∀ B : ℝ, ∃ y : ℕ → ℝ, ∃ j : ℕ, 1 ≤ j ∧
    (∀ i, y (i + 1) = y i / 2 ∨ y (i + 1) = (3 * y i + 1) / 2) ∧
    (∀ i, y (i + j) = y i) ∧
    (∀ i, B ≤ y i)

end Collatz.S
