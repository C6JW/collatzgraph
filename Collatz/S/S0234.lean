import Collatz.Defs

namespace Collatz.S

/-- No near-flat rising window off the trivial cycle (S0133 without its small-value escape):
for every `y ≥ 3` and `j ≥ 2`, if the window does not drop (`y ≤ T^[j] y`) then it rises by at
least the factor `1 + 1/j^14`: `(j^14 + 1) · y ≤ j^14 · T^[j] y`. -/
def S0234 : Prop :=
  ∀ y j : ℕ, 3 ≤ y → 2 ≤ j → y ≤ T^[j] y → (j ^ 14 + 1) * y ≤ j ^ 14 * T^[j] y

end Collatz.S
