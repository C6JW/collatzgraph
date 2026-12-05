import Collatz.Defs

/-! Loop round 1 (DEFINE, similar world). "Collatz without carries".
Read the binary digits of `n` as a polynomial over GF(2) (bit i = coefficient of x^i).
Then `2 * n` is `x·f` and `^^^` is polynomial addition, so for odd `n`
`(n ^^^ 2n ^^^ 1) / 2` is `((x+1)·f + 1) / x`: the map `CL` is the shortcut form of the
polynomial 3n+1 map of Hicks–Mullen–Yucas–Zavislak (Amer. Math. Monthly 115 (2008)),
i.e. `T` with `3n + 1 = n + 2n + 1` computed without carries. -/

namespace Collatz.Loop

/-- Carry-less shortcut Collatz map. -/
def CL (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (n ^^^ (2 * n) ^^^ 1) / 2

end Collatz.Loop
