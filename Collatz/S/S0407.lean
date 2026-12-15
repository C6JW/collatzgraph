import Collatz.Defs

namespace Collatz.S

/-- Root-1 instance of the upper mirror, with constant 0: every path into `1` has odd density
at most 5/8, i.e. `T^[k] n = 1` implies `8 · oddCount T n k ≤ 5 · k`. By the sharp
linearization `n · 3^a ≤ 2^k < 2 · n · 3^a` (S0249) this says the total stopping time of `n` is
at most about `106 log₂ n`. -/
def S0407 : Prop :=
  ∀ n k : ℕ, T^[k] n = 1 → 8 * oddCount T n k ≤ 5 * k

end Collatz.S
