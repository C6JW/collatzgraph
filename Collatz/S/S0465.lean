import Collatz.Defs

namespace Collatz.S

/-- Paradoxical segments have polynomially bounded start: if `n > 0`, `3^q < 2^j`
(`q` = number of odd values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`, then `n ≤ j^3`.
(Compare `S0344`, which proves only the exponential bound `n ≲ 2^(0.369 j)`.) -/
def S0465 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n → n ≤ j ^ 3

end Collatz.S
