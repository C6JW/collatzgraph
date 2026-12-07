import Collatz.Defs

namespace Collatz.S

/-- Isolated-halving termination: every orbit of `T` starting at `n > 0` reaches 1 or a
multiple of 4. Equivalently, no orbit avoiding 1 has only isolated halving steps
(no two consecutive even values) forever. In SRS form: the system
`𝒜 ∪ ℬ ∪ {t⊳ → 2⊳, tf⊳ → t⊳}` (halve only values ≡ 2 mod 4) terminates on canonical strings. -/
def S0066 : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n = 1 ∨ 4 ∣ T^[k] n

end Collatz.S
