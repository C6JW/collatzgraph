import Collatz.Defs

namespace Collatz.S

/-- First drops are never near-flat, at every glide length: if `y ≥ 64` first goes below
itself at step `j ≥ 2` (`T^[j] y < y` and `y ≤ T^[i] y` for all `i < j`), then it drops by at
least the factor `1 - 1/j^14`: `j^14 · T^[j] y ≤ (j^14 - 1) · y`. (The first-drop half of
`S0235`, with no cap on `j` and no small-value escape.) -/
def S0496 : Prop :=
  ∀ y j : ℕ, 64 ≤ y → 2 ≤ j → T^[j] y < y → (∀ i, i < j → y ≤ T^[i] y) →
    j ^ 14 * T^[j] y ≤ (j ^ 14 - 1) * y

end Collatz.S
