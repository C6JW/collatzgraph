import Collatz.Defs

namespace Collatz.S

/-- Farey-pair gap lemma for `log₂ 3` (the method of `S0044`, in general form): let
`k1/a1` and `k2/a2` be fractions with `2^k1 ≤ 3^a1` (lower side) and `3^a2 < 2^k2` (upper side)
and determinant one, `k2·a1 = k1·a2 + 1`. Then every `(k, a)` with `3^a < 2^k` and
`k < k1 + k2` satisfies `2^k / 3^a ≥ 2^k2 / 3^a2`, i.e. `2^k2 · 3^a ≤ 2^k · 3^a2`. -/
def S0056 : Prop :=
  ∀ k1 a1 k2 a2 k a : ℕ, 2 ^ k1 ≤ 3 ^ a1 → 3 ^ a2 < 2 ^ k2 → k2 * a1 = k1 * a2 + 1 →
    3 ^ a < 2 ^ k → k < k1 + k2 → 2 ^ k2 * 3 ^ a ≤ 2 ^ k * 3 ^ a2

end Collatz.S
