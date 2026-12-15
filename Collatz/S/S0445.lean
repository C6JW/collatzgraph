import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Multiplicity-sharpened Legendre regime for paradoxical segments that may dip. Let `n > 0`,
`3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`), `T^[j] n ≥ n`, let `y` be a
lower bound for every odd value among `n, …, T^[j-1] n`, let `m` count the indices `i < j` with
`T^[i] n` even and `T^[i+1] n` odd, and suppose `3 q (m+1) ≤ y`. Then `j/q` equals some
convergent `p_i/q_i` of `log₂ 3` and `q · y ≤ 3 (m+1) q_i q_{i+1}`; i.e. with
`c = q / q_i = gcd(j, q)` one has `c · y ≤ 3 (m+1) q_{i+1}` (and hence `c² q_i ≤ q_{i+1}`). -/
def S0445 : Prop :=
  ∀ n j y : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    (∀ i, i < j → T^[i] n % 2 = 1 → y ≤ T^[i] n) →
    3 * oddCount T n j * (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) ≤ y →
    ∃ i : ℕ, ((j : ℚ) / (oddCount T n j : ℚ)) = (Real.log 3 / Real.log 2).convergent i ∧
      oddCount T n j * y ≤ 3 * (((Finset.range j).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) *
        ((Real.log 3 / Real.log 2).convergent i).den *
        ((Real.log 3 / Real.log 2).convergent (i + 1)).den

end Collatz.S
