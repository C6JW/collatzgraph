import Collatz.Defs
import Collatz.D.ThreeXMinusOne

namespace Collatz.S

/-- 3x-1 mirror of S0196, modulo the twin cycle 5 → 7 → 10: for every `m > 0`, if every even
value in the orbit of `m` under the `3x-1` map `Um3` is `≡ 2 (mod 8)`, then the orbit reaches
1 or 5. (Equivalently, via `T(-m) = -Um3 m`: no negative Collatz orbit whose even values are all
`≡ 6 (mod 8)` avoids the cycles `-1` and `-5 → -7 → -10`.) -/
def S0303 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, Collatz.D.Um3^[k] m % 2 = 0 → Collatz.D.Um3^[k] m % 8 = 2) →
    ∃ k : ℕ, Collatz.D.Um3^[k] m = 1 ∨ Collatz.D.Um3^[k] m = 5

end Collatz.S
