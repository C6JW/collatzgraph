import Collatz.Known.Defs.Stopping
import Mathlib.Data.Set.Card

namespace Collatz.Loop

/-- T013 (PROVE, quantitative strengthening of T007; direction D3). Power saving for the
non-stoppers: `#{2 ≤ n ≤ x : NoStop n} ≤ C · x^(99/100)`, stated without roots as
`#^100 ≤ C · x^99`. (T007 gives only `o(x)`.)
Route: for `6^k < n ≤ x`, `NoStop n` forces `n mod 2^k ∈ coeffBad k` (`mem_coeffBad_of_noStop`),
so the count is `≤ 6^k + (x/2^k + 1)·#coeffBad k`; with T006 (`#coeffBad k ≤ 2^k·0.968^k`)
and `6^k ≈ x^0.982` the bound is `≈ x^0.982`, below `x^0.99`. -/
def T013_statement : Prop :=
  ∃ C : ℕ, ∀ x : ℕ,
    (Set.ncard {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ NoStop n}) ^ 100 ≤ C * x ^ 99

end Collatz.Loop
