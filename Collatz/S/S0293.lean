import Collatz.Defs

namespace Collatz.S

/-- Linear form in log 2, log 3 for odd counts below the Eliahou denominator 10781274 (pure
arithmetic, no Collatz map): whenever `a < 10781274` and `3^a < 2^k`, the ratio `2^k / 3^a`
is at least `1 + 1/70000000`, stated in natural numbers as
`3^a · 70000001 ≤ 2^k · 70000000`. (The extremal case is the convergent `301994/190537`
of `log₂ 3`, where `k log 2 − a log 3 ≈ 6.45·10^-8`; the next upper approximation
`17087915/10781274` has `≈ 1.22·10^-8 < 1/70000000`.) -/
def S0293 : Prop :=
  ∀ a k : ℕ, a < 10781274 → 3 ^ a < 2 ^ k →
    3 ^ a * 70000001 ≤ 2 ^ k * 70000000

end Collatz.S
