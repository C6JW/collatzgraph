import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Exact balance of carry-less cycles: for every odd multiplier `m` of degree
`d = Nat.log 2 m`, if `n > 0` satisfies `(CLG m)^[p] n = n`, then the number `a` of odd
iterates among `n, CLG m n, …, (CLG m)^[p-1] n` satisfies `a · d = p`. (Odd steps raise the
degree by exactly `d - 1`, even steps lower it by exactly 1.) -/
def S0262 : Prop :=
  ∀ m n p : ℕ, m % 2 = 1 → 0 < n → (CLG m)^[p] n = n →
    ((Finset.range p).filter (fun i => (CLG m)^[i] n % 2 = 1)).card * Nat.log 2 m = p

end Collatz.S
