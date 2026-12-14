import Collatz.Defs

namespace Collatz.S

/-- Cubic glide ceiling (no horizon). For every `n ≥ 2` and every `j`: if the orbit of `n`
has not gone below `n` during the first `j` steps (`n ≤ T^[i] n` for all `i ≤ j`), then
`T^[j] n ≤ (n + j)^3`. In words: before its first drop, an orbit never climbs above the cube
of (start + elapsed time). -/
def S0310 : Prop :=
  ∀ n j : ℕ, 2 ≤ n → (∀ i, i ≤ j → n ≤ T^[i] n) → T^[j] n ≤ (n + j) ^ 3

end Collatz.S
