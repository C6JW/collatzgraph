import Collatz.Defs
import Collatz.D.DropsWithin

namespace Collatz.S

/-- CST analogue of Eliahou's K018 in import form: if every `2 ≤ n ≤ 2^40` goes below itself
within `100000` steps of `T` (`DropsWithin (2^40) 100000`, a very weak glide-record import;
the largest glide below `2^40` is under 1000 standard steps), then every CST failure —
`n ≥ 2`, `3^a < 2^k` (`a` = number of odd values among `n, …, T^[k-1] n`) and
`n ≤ T^[j] n` for all `j ≤ k` — has `2^40 < n` and `17087915 ≤ k`. -/
def S0307 : Prop :=
  DropsWithin (2 ^ 40) 100000 →
    ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
      (∀ j, j ≤ k → n ≤ T^[j] n) → 2 ^ 40 < n ∧ 17087915 ≤ k

end Collatz.S
