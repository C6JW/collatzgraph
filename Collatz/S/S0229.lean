import Collatz.Defs

namespace Collatz.S

/-- No positive integer has a "doubled" `T`-parity sequence: for every `n > 0` there is some
`i` with `T^(2i) n` and `T^(2i+1) n` of different parity. (A doubled sequence `aabbcc…` is exactly
what the carry-less doubling map `D` of `S0125` produces; equivalently, the `T^2`-orbit of `n`
does not stay forever in the residue classes 0, 3 mod 4.) -/
def S0229 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ i : ℕ, T^[2 * i] n % 2 ≠ T^[2 * i + 1] n % 2

end Collatz.S
