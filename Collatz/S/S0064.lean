import Collatz.Defs

namespace Collatz.S

/-- Record-low chain of a divergent orbit (the skeleton behind `S0049`): if the orbit of `n > 0`
is unbounded, there are times `t 0 < t 1 < …` such that each `m_i = T^[t i] n` is odd, every
later orbit value is strictly larger than `m_i` (so `m_i` never drops), every value strictly
between times `t i` and `t (i+1)` is strictly larger than `m_(i+1)`, and consecutive chain values
grow by at most one odd step: `2 · m_(i+1) ≤ 3 · m_i + 1`. -/
def S0064 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ,
      T^[t i] n % 2 = 1 ∧
      (∀ k, 0 < k → T^[t i] n < T^[t i + k] n) ∧
      (∀ u, t i < u → u < t (i + 1) → T^[t (i + 1)] n < T^[u] n) ∧
      2 * T^[t (i + 1)] n ≤ 3 * T^[t i] n + 1

end Collatz.S
