import Collatz.Defs

namespace Collatz.S

/-- Threshold-free ratio-3 window for divergent orbits: if the orbit of `n > 0` is unbounded,
then for EVERY `Y ≥ n` some orbit point `T^[i] n` with `Y < T^[i] n < 3Y` has infinite
coefficient stopping time (`2^k ≤ 3^(oddCount T (T^[i] n) k)` for all `k`). Unlike `S0097`
there is no threshold `X0(n)` and no factor `1 + 1/r`; unlike `S0191` the start need not be a
large infinite-tau point. -/
def S0346 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∀ Y : ℕ, n ≤ Y → ∃ i : ℕ, Y < T^[i] n ∧ T^[i] n < 3 * Y ∧
      ∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T (T^[i] n) k)

end Collatz.S
