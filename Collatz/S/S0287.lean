import Collatz.Goal

namespace Collatz.S

/-- Collatz for one residue class modulo `6^k` gives Collatz: if for some `k` and `r` every
positive `n ≡ r (mod 6^k)` reaches `1`, then every positive integer reaches `1`.
(Equivalently: if a counterexample exists, every residue class mod `6^k` contains one.) -/
def S0287 : Prop :=
  ∀ k r : ℕ, (∀ n : ℕ, 0 < n → n % 6 ^ k = r % 6 ^ k → Reaches T n 1) → Goal

end Collatz.S
