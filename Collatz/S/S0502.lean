import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Parity law for the dyadic bound (sharp form of `S0365`). Let `m ≥ 5` be odd, of degree
`d = log₂ m`, with low part `l = m - 2^d`. Let `n > 0` be a point of minimal bit length on a
positive `CLG m` cycle: `(CLG m)^[p] n = n` with `p > 0` and `log₂ n ≤ log₂ ((CLG m)^[i] n)`
for all `i < p`. Let the number of odd iterates among `n, …, (CLG m)^[p-1] n` be `2^j · u`
with `u` odd. Then the bound of `S0365` is attained, `log₂ n + d = 2^j · (d - log₂ l)`, if and
only if the number of indices `i < p` with `log₂ ((CLG m)^[i] n) = log₂ n` (cycle elements of
minimal degree) is odd. -/
def S0502 : Prop :=
  ∀ m n p j u : ℕ, m % 2 = 1 → 5 ≤ m → 0 < n → 0 < p → (CLG m)^[p] n = n →
    (∀ i : ℕ, i < p → Nat.log 2 n ≤ Nat.log 2 ((CLG m)^[i] n)) →
    ((Finset.range p).filter (fun i => (CLG m)^[i] n % 2 = 1)).card = 2 ^ j * u →
    u % 2 = 1 →
    (Nat.log 2 n + Nat.log 2 m = 2 ^ j * (Nat.log 2 m - Nat.log 2 (m - 2 ^ Nat.log 2 m)) ↔
      ((Finset.range p).filter
        (fun i => Nat.log 2 ((CLG m)^[i] n) = Nat.log 2 n)).card % 2 = 1)

end Collatz.S
