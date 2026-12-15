import Collatz.Defs

namespace Collatz.S

/-- Finite, quantitative form of the one-scale certificate (`S0289`): long excursions above a
scale pass through a long-tau point of that scale. There is `C` such that for every `X ≥ C`,
every `x` with `X ≤ x ≤ 3X/2`, and all `N L` with `(L+1)^15 < N`: if the orbit values
`T^[i] x` for `i < N` are all `≥ X` and pairwise distinct, then some `i < N` has
`T^[i] x ≤ 2X` and `2^k ≤ 3^(oddCount T (T^[i] x) k)` for every `k ≤ L` (its coefficient does
not drop below 1 within `L` steps). Contrapositive: if every `m ∈ [X, 2X]` has coefficient
stopping time `≤ L`, every repetition-free run above `X` that starts in `[X, 3X/2]` has length
`≤ (L+1)^15`. -/
def S0403 : Prop :=
  ∃ C : ℕ, ∀ X : ℕ, C ≤ X → ∀ x : ℕ, X ≤ x → 2 * x ≤ 3 * X →
    ∀ N L : ℕ, (L + 1) ^ 15 < N →
      (∀ i, i < N → X ≤ T^[i] x) →
      (∀ i j, i < j → j < N → T^[i] x ≠ T^[j] x) →
      ∃ i, i < N ∧ T^[i] x ≤ 2 * X ∧
        ∀ k, k ≤ L → 2 ^ k ≤ 3 ^ (oddCount T (T^[i] x) k)

end Collatz.S
