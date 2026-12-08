import Collatz.Defs

namespace Collatz.S

/-- Infinite coefficient stopping time forces divergence: if `m ≥ 2` has `2^k ≤ 3^a` for every
`k` (`a` = number of odd values among `m, …, T^[k-1] m`), then the orbit of `m` is unbounded.
(Converse of `S0048`: a bounded orbit ends in a cycle, every cycle has `3^a < 2^p`, so the
coefficient of a bounded orbit eventually drops below 1.) -/
def S0093 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (∀ k, 2 ^ k ≤ 3 ^ (oddCount T m k)) → ∀ B : ℕ, ∃ j, B < T^[j] m

end Collatz.S
