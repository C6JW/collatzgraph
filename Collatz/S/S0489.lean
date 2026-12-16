import Collatz.Defs

namespace Collatz.S

/-- Over `ℤ` there is no carry-less-style mismatch bound: for every constant `C` there is a
positive integer `n` whose `T`-parity sequence has its first `t` letter pairs `(2j, 2j+1)` all
agreeing, with `C · n < 4^t` (so the doubled prefix is longer than `log₄ n + log₄ C` pairs). -/
def S0489 : Prop :=
  ∀ C : ℕ, ∃ n t : ℕ, 0 < n ∧ C * n < 4 ^ t ∧
    ∀ j : ℕ, j < t → T^[2 * j] n % 2 = T^[2 * j + 1] n % 2

end Collatz.S
