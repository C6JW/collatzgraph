import Collatz.Defs

namespace Collatz.S

/-- Monks-type sufficiency for every modulus: for every modulus `m > 0`, every residue `r`,
and every positive `x` not divisible by `3`, there are arbitrarily large `n ≡ r (mod m)` whose
`T`-orbit hits `x`. (Hence Collatz on any one arithmetic progression gives Collatz, and a
counterexample set, if nonempty, meets every arithmetic progression.) -/
def S0395 : Prop :=
  ∀ m r x : ℕ, 0 < m → 0 < x → x % 3 ≠ 0 →
    ∀ L : ℕ, ∃ n, L ≤ n ∧ n % m = r % m ∧ Reaches T n x

end Collatz.S
