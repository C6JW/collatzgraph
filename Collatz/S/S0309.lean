import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Switch-cost Diophantine window. If `n ≥ 1` and the orbit stays `≥ n` for the first `k`
steps (`n ≤ T^[j] n` for all `j ≤ k`), then `2^k · n^(m+1) ≤ 3^a · (n+1)^(m+1)`, where
`a` = number of odd values among `n, …, T^[k-1] n` and `m` counts the indices `i < k` with
`T^[i] n` even and `T^[i+1] n` odd (entries into odd runs). So the gap
`k log 2 − a log 3` is at most `(m+1)/n`: the error is paid once per odd run, not once per
odd step as in `S0007`. -/
def S0309 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → (∀ j, j ≤ k → n ≤ T^[j] n) →
    2 ^ k * n ^ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) ≤
      3 ^ (oddCount T n k) * (n + 1) ^ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)

end Collatz.S
