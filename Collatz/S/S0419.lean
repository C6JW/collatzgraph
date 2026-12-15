import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Few-run CST failures are small: if `n ≥ 2`, `3^a < 2^k` (`a = oddCount T n k`), the orbit
does not go below `n` within `k` steps (`n ≤ T^[j] n` for all `j ≤ k`), and the prefix has at
most 19 even-to-odd switches (indices `i < k` with `T^[i] n` even and `T^[i+1] n` odd), then
`n < 1500000000` and `a < 10781274`. -/
def S0419 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) →
    ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card ≤ 19 →
    n < 1500000000 ∧ oddCount T n k < 10781274

end Collatz.S
