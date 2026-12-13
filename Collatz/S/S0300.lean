import Collatz.Defs

namespace Collatz.S

/-- Cycle half of S0066: every positive periodic point of `T` has an orbit that meets 1 or a
multiple of 4. Equivalently, no nontrivial positive Collatz cycle has only isolated halvings
(never two even values in a row). -/
def S0300 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → T^[p] n = n → ∃ k : ℕ, T^[k] n = 1 ∨ 4 ∣ T^[k] n

end Collatz.S
