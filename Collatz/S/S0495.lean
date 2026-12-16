import Collatz.Defs

namespace Collatz.S

/-- Orbit minima have no short record gaps early: if `m ≥ 64` is the minimum of its own orbit
(`m ≤ T^[t] m` for all `t`; e.g. the minimum of a nontrivial cycle or of a divergent orbit),
and `i < j ≤ i + 100000` are both strict records of the coefficient walk `2^t / 3^(a_t)`
(`a_t = oddCount T m t`; `t` is a strict record when `2^s · 3^(a_t) < 2^t · 3^(a_s)` for all
`s < t`), then `m < 750000 · i`. -/
def S0495 : Prop :=
  ∀ m i j : ℕ, 64 ≤ m → (∀ t, m ≤ T^[t] m) → i < j → j ≤ i + 100000 →
    (∀ s, s < i → 2 ^ s * 3 ^ (oddCount T m i) < 2 ^ i * 3 ^ (oddCount T m s)) →
    (∀ s, s < j → 2 ^ s * 3 ^ (oddCount T m j) < 2 ^ j * 3 ^ (oddCount T m s)) →
    m < 750000 * i

end Collatz.S
