import Collatz.Defs

namespace Collatz.S

/-- Farey-pair gap lemma for `log₂ 3`, lower (odd-heavy) side — the mirror of `S0056`:
let `k1/a1` and `k2/a2` satisfy `2^k1 ≤ 3^a1` (lower side), `3^a2 < 2^k2` (upper side) and
`k2·a1 = k1·a2 + 1`. Then every `(k, a)` with `2^k < 3^a` and `k < k1 + k2` satisfies
`3^a / 2^k ≥ 3^a1 / 2^k1`, i.e. `3^a1 · 2^k ≤ 3^a · 2^k1`. -/
def S0085 : Prop :=
  ∀ k1 a1 k2 a2 k a : ℕ, 2 ^ k1 ≤ 3 ^ a1 → 3 ^ a2 < 2 ^ k2 → k2 * a1 = k1 * a2 + 1 →
    2 ^ k < 3 ^ a → k < k1 + k2 → 3 ^ a1 * 2 ^ k ≤ 3 ^ a * 2 ^ k1

end Collatz.S
