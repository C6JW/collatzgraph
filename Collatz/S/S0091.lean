import Collatz.Defs
import Collatz.D.DropsWithin

namespace Collatz.S

/-- Bounded-drop imports imply convergence imports: for all `N L`, if every `2 ≤ n ≤ N`
goes below itself within `L` steps of `T` (`DropsWithin N L`), then every `1 ≤ n ≤ N`
reaches 1 (`VerifiedUpTo N`). (Strong induction on `n`: `T` keeps positive numbers positive.) -/
def S0091 : Prop :=
  ∀ N L : ℕ, DropsWithin N L → VerifiedUpTo N

end Collatz.S
