import Collatz.Defs

/-!
Carry-less Collatz maps with other multipliers (similar world to `Collatz.Loop.CL`).
Read the binary digits of `n` as a polynomial over GF(2) (bit i = coefficient of x^i);
`2 * n` is `x·f` and `^^^` is polynomial addition.
* `CL5`: odd step `f ↦ ((x^2+1)·f + 1)/x`, i.e. "5n+1" without carries; note `x^2+1 = (x+1)^2`.
* `CL7`: odd step `f ↦ ((x^2+x+1)·f + 1)/x`, i.e. "7n+1" without carries (irreducible multiplier).
Even step: `f ↦ f/x` (`n / 2`). For odd `n` the odd step raises the bit length by exactly 1
(degree drift +1 per odd step, −1 per even step: the "critical" case), whereas the carry-less
3n+1 map `Collatz.Loop.CL` (multiplier `x+1`) keeps the bit length.
-/

namespace Collatz.D.CarryLessFamily

/-- Carry-less shortcut "5n+1" map: `n/2` for even `n`, `(n xor 4n xor 1)/2` for odd `n`. -/
def CL5 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (n ^^^ (4 * n) ^^^ 1) / 2

/-- Carry-less shortcut "7n+1" map: `n/2` for even `n`, `(n xor 2n xor 4n xor 1)/2` for odd `n`. -/
def CL7 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1) / 2

end Collatz.D.CarryLessFamily
