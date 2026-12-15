import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Integer two-offset world: S0175 fails even with integrality and parity-determined steps.
For every `N` there is an integer sequence `y : ℕ → ℕ` with `y 0 ≥ N` such that at each step,
if `y i` is even then `y (i+1) = y i / 2`, and if `y i` is odd then `y (i+1)` is
`(3 · y i + 1) / 2` or `(3 · y i + 3) / 2` (free choice of the offset 1 or 3). The sequence never
goes below `y 0` and tends to infinity, yet `3^(a_k) < 2^k` for some `k`, where `a_k` is the
number of odd values among `y 0, …, y (k-1)`. -/
def S0410 : Prop :=
  ∀ N : ℕ, ∃ y : ℕ → ℕ,
    N ≤ y 0 ∧
    (∀ i, (y i % 2 = 0 ∧ y (i + 1) = y i / 2) ∨
      (y i % 2 = 1 ∧ (2 * y (i + 1) = 3 * y i + 1 ∨ 2 * y (i + 1) = 3 * y i + 3))) ∧
    (∀ i, y 0 ≤ y i) ∧
    (∀ B : ℕ, ∃ i0 : ℕ, ∀ i, i0 ≤ i → B < y i) ∧
    ∃ k : ℕ, 3 ^ ((Finset.range k).filter (fun i => y i % 2 = 1)).card < 2 ^ k

end Collatz.S
