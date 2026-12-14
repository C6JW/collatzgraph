import Collatz.Defs

namespace Collatz.S

/-- Exact parity threshold for divergence: for `n > 0`, the orbit of `n` is unbounded if and
only if `2^t < n · 3^(a_t)` for every `t` (`a_t` = number of odd values among
`n, T n, …, T^[t-1] n`). Equivalently, `n` diverges exactly when its parity walk
`a_t log 3 - t log 2` never reaches `-log n`. This is `S0225` with the slack `2^693` removed
and the inequality made strict; the threshold cannot be lowered further, because a convergent
`n` reaches it exactly at its total stopping time (`S0249`). -/
def S0342 : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ B : ℕ, ∃ j, B < T^[j] n) ↔ ∀ t : ℕ, 2 ^ t < n * 3 ^ (oddCount T n t))

end Collatz.S
