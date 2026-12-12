import Collatz.Defs

namespace Collatz.S

/-- First-passage form of sharp linearization: for every `n > 0` and `k`, if
`n, T n, …, T^[k] n` are pairwise distinct and the parity coefficient has fallen to `1/n`
(`n · 3^a ≤ 2^k`, `a = oddCount T n k`), then `T^[k] n = 1`.
So before any repetition the orbit sits at `1` exactly when `n · 3^a / 2^k ≤ 1`: the total
stopping time of a convergent `n` equals the first passage time `min {k : n · 3^(a_k) ≤ 2^k}`
of its parity walk, a quantity depending only on `n` and its 2-adic parity vector. -/
def S0250 : Prop :=
  ∀ n k : ℕ, 0 < n → (∀ i j : ℕ, i < j → j ≤ k → T^[i] n ≠ T^[j] n) →
    n * 3 ^ (oddCount T n k) ≤ 2 ^ k → T^[k] n = 1

end Collatz.S
