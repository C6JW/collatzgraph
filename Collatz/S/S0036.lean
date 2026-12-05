import Collatz.Defs

namespace Collatz.S

/-- Rozier–Terracol (Discrete Math. 349 (2026) 115167, arXiv:2502.00948), Conjecture 6.1:
there is no paradoxical sequence whose first term is greater than 4614. That is, whenever
`n > 2`, `3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`,
then `n ≤ 4614`. (The authors note it implies both the Collatz and the CST conjectures.) -/
def S0036 : Prop :=
  ∀ n j : ℕ, 2 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n → n ≤ 4614

end Collatz.S
