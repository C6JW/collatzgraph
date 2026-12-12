import Collatz.Defs

namespace Collatz.S

/-- No near-flat dropping window off the trivial cycle (S0134 without its small-value escape):
for every `y ≥ 3` and `j ≥ 2`, if the window drops (`T^[j] y < y`) then it drops by at least
the factor `1 - 1/j^15`: `j^15 · T^[j] y ≤ (j^15 - 1) · y`. -/
def S0235 : Prop :=
  ∀ y j : ℕ, 3 ≤ y → 2 ≤ j → T^[j] y < y → j ^ 15 * T^[j] y ≤ (j ^ 15 - 1) * y

end Collatz.S
