import Collatz.Defs
import Mathlib.Data.Real.Basic

namespace Collatz.S

/-- Parity-blind spacing: let `y : ℕ → ℝ` be any sequence where each step is a free choice
between `y (i+1) = y i / 2` and `y (i+1) = (3 · y i + 1) / 2`. The choice does not depend on
parity or integrality. If `y i → +∞`, then for every `J ≥ 2` there is a time `i0` such that for
all `i ≥ i0` and `1 ≤ j ≤ J`, the ratio `y (i+j) / y i` avoids the open band
`(1 - 1/J^15, 1 + 1/J^15)`. -/
def S0255 : Prop :=
  ∀ y : ℕ → ℝ,
    (∀ i, y (i + 1) = y i / 2 ∨ y (i + 1) = (3 * y i + 1) / 2) →
    (∀ B : ℝ, ∃ i0 : ℕ, ∀ i, i0 ≤ i → B < y i) →
    ∀ J : ℕ, 2 ≤ J → ∃ i0 : ℕ, ∀ i j : ℕ, i0 ≤ i → 1 ≤ j → j ≤ J →
      ((J : ℝ) ^ 15 + 1) * y i ≤ (J : ℝ) ^ 15 * y (i + j) ∨
        (J : ℝ) ^ 15 * y (i + j) ≤ ((J : ℝ) ^ 15 - 1) * y i

end Collatz.S
