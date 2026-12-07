import Collatz.Defs

namespace Collatz

/-- Every `n` with `2 ≤ n ≤ N` goes below itself within `L` steps of `T`
(a bounded-stopping-time record, e.g. from published glide-record computations).
External computations of stopping times enter only through this hypothesis. -/
def DropsWithin (N L : ℕ) : Prop := ∀ n, 2 ≤ n → n ≤ N → ∃ j, j ≤ L ∧ T^[j] n < n

end Collatz
