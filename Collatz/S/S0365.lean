import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Dyadic size bound for all carry-less cycles. Let `m ≥ 5` be odd, of degree `d = log₂ m`,
with low part `l = m - 2^d`. If `n > 0` satisfies `(CLG m)^[p] n = n` with `p > 0`, and the
number `a` of odd iterates among `n, …, (CLG m)^[p-1] n` is `2^j · u` with `u` odd, then some
element `y` of the cycle has `log₂ y + d ≤ 2^j · (d - log₂ l)`. In particular the cycle's
smallest element has at most `2^j (d - deg l) - d + 1` bits, independently of `u`. -/
def S0365 : Prop :=
  ∀ m n p j u : ℕ, m % 2 = 1 → 5 ≤ m → 0 < n → 0 < p → (CLG m)^[p] n = n →
    ((Finset.range p).filter (fun i => (CLG m)^[i] n % 2 = 1)).card = 2 ^ j * u →
    u % 2 = 1 →
    ∃ i : ℕ, i < p ∧
      Nat.log 2 ((CLG m)^[i] n) + Nat.log 2 m ≤
        2 ^ j * (Nat.log 2 m - Nat.log 2 (m - 2 ^ Nat.log 2 m))

end Collatz.S
