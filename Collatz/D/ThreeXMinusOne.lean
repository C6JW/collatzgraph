import Collatz.Defs

namespace Collatz.D

/-- The `3x-1` shortcut map: `n/2` for even `n`, `(3n-1)/2` for odd `n`. It is the Collatz map
`T` on the negative integers: `T(-m) = -(Um3 m)` for every `m`. -/
def Um3 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

end Collatz.D
