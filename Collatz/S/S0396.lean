import Collatz.Defs

namespace Collatz.S

/-- Effective S0287: polynomially small ancestors in every class mod `6^k`. There is a
constant `C` such that for all `k`, `r` and every positive `x` not divisible by `3`, some
positive `n ≡ r (mod 6^k)` with `n ≤ C · (x · 6^k)^C` has a `T`-orbit that hits `x`. -/
def S0396 : Prop :=
  ∃ C : ℕ, ∀ k r x : ℕ, 0 < x → x % 3 ≠ 0 →
    ∃ n, 0 < n ∧ n % 6 ^ k = r % 6 ^ k ∧ n ≤ C * (x * 6 ^ k) ^ C ∧ Reaches T n x

end Collatz.S
