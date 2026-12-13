import Collatz.Defs
import Collatz.D.ThreeXMinusOne

namespace Collatz.S

/-- 3x-1 mirror of S0066, modulo the twin cycle 5 → 7 → 10: for every `m > 0`, the orbit of `m`
under the `3x-1` map `Um3` reaches 1, reaches 5, or reaches a multiple of 4. So the only way a
positive `3x-1` orbit can have only isolated halvings forever is to fall into {1} or {5, 7, 10}. -/
def S0304 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ k : ℕ, Collatz.D.Um3^[k] m = 1 ∨ Collatz.D.Um3^[k] m = 5 ∨ 4 ∣ Collatz.D.Um3^[k] m

end Collatz.S
