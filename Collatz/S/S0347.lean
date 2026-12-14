import Collatz.Defs

namespace Collatz.S

/-- Explicit one-window certificate: for every `Y`, if every integer `m` with `Y < m < 3Y` has
finite coefficient stopping time (some `k` with `3^(oddCount T m k) < 2^k`), then every `n` with
`0 < n ≤ Y` has a bounded orbit, and every `n` with `2 ≤ n ≤ Y` also has finite coefficient
stopping time. (Explicit, constant-free form of `S0289` and `S0191`.) -/
def S0347 : Prop :=
  ∀ Y : ℕ, (∀ m : ℕ, Y < m → m < 3 * Y → ∃ k, 3 ^ (oddCount T m k) < 2 ^ k) →
    ∀ n : ℕ, 0 < n → n ≤ Y →
      (∃ B : ℕ, ∀ j, T^[j] n ≤ B) ∧ (2 ≤ n → ∃ k, 3 ^ (oddCount T n k) < 2 ^ k)

end Collatz.S
