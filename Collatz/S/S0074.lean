import Collatz.Defs
import Collatz.Goal
import Collatz.S.S0002

namespace Collatz.S

/-- Finite coefficient stopping time suffices for Collatz, given a finite verification: if every
`1 ≤ x ≤ 1.5·10^9` reaches 1 and every `n ≥ 2` has some `k` with `3^q < 2^k` (`S0002`, where `q`
counts the odd values among `n, …, T^[k-1] n`), then every positive integer reaches 1. -/
def S0074 : Prop :=
  VerifiedUpTo 1500000000 → S0002 → Goal

end Collatz.S
