import Collatz.Defs

namespace Collatz.S

/-- Sharp linearization at the total stopping time: if `n > 0` first reaches `1` at step `s`
(`T^[s] n = 1` and `T^[j] n ≠ 1` for `j < s`) and `a = oddCount T n s`, then
`2^s < 2 · n · 3^a`. Together with the trivial `n · 3^a ≤ 2^s` this pins
`s = ⌈log₂ (n · 3^a)⌉` and `a = ⌊log₃ (2^s / n)⌋`: on a convergent orbit the total stopping time
and the odd-step count determine each other given `n`. (Equivalently: the +1-correction product
`∏ (1 + 1/(3x))` over the odd values `x` of the path from `n` to `1` is below `2`.) -/
def S0249 : Prop :=
  ∀ n s : ℕ, 0 < n → T^[s] n = 1 → (∀ j, j < s → T^[j] n ≠ 1) →
    2 ^ s < 2 * n * 3 ^ (oddCount T n s)

end Collatz.S
