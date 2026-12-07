import Collatz.Defs
import Collatz.Goal
import Collatz.S.S0078

namespace Collatz.S

/-- Polynomial-dip form of Rozier–Terracol Cor. 3.3: if every `1 ≤ n ≤ 1500000000` reaches 1
and the polynomial dip property `S0078` holds, then every positive integer reaches 1. -/
def S0079 : Prop :=
  VerifiedUpTo 1500000000 → S0078 → Goal

end Collatz.S
