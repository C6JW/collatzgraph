import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- Uniform linearization (`S0138`) holds in each single `3x+d` world: for every odd `d` not
divisible by 3 there is a constant `C` (allowed to depend on `d`) such that for every `x > 0` and
every `k`, if the values `x, (T3d d) x, …, (T3d d)^[k] x` are pairwise distinct, then
`2^k · (T3d d)^[k] x ≤ C · x · 3^a`, where `a` = number of odd values among
`x, …, (T3d d)^[k-1] x`. At `d = 1` this is `S0138`. -/
def S0382 : Prop :=
  ∀ d : ℕ, d % 2 = 1 → d % 3 ≠ 0 → ∃ C : ℕ, ∀ x k : ℕ, 0 < x →
    (∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] x ≠ (T3d d)^[j] x) →
      2 ^ k * (T3d d)^[k] x ≤ C * x * 3 ^ (oddCount (T3d d) x k)

end Collatz.S
