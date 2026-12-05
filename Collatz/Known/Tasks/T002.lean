import Collatz.Defs

namespace Collatz.Loop

/-- T002 (IMPORT, Terras 1976 / Everett 1977). The first `k` parity bits of the orbit of `n`
are determined by `n mod 2^k` and determine it; and every 0/1 pattern of length `k` occurs
for some `n < 2^k`. (So `n mod 2^k ↦ parity vector of length k` is a bijection.) -/
def T002_statement : Prop :=
  (∀ k n m : ℕ, (∀ i, i < k → T^[i] n % 2 = T^[i] m % 2) ↔ n % 2 ^ k = m % 2 ^ k) ∧
  (∀ (k : ℕ) (v : ℕ → ℕ), (∀ i, v i < 2) →
    ∃ n, n < 2 ^ k ∧ ∀ i, i < k → T^[i] n % 2 = v i)

end Collatz.Loop
