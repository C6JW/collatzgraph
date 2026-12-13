import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Positive entropy margin forces cycles, in every carry-less world. Let `m` be odd,
`d = Nat.log 2 m` (the degree of the multiplier polynomial) and `l = m - 2^d` (its low part,
of degree `Nat.log 2 l`). If `2^(deg l) · (d-1)^(d-1) < d^d`, i.e. the word entropy
`d·H(1/d) = log2(d^d/(d-1)^(d-1))` per odd step exceeds `deg l`, then `CLG m` has a positive
periodic point: some `n > 0`, `p > 0` with `(CLG m)^[p] n = n`. -/
def S0261 : Prop :=
  ∀ m : ℕ, m % 2 = 1 →
    2 ^ Nat.log 2 (m - 2 ^ Nat.log 2 m) * (Nat.log 2 m - 1) ^ (Nat.log 2 m - 1) <
      (Nat.log 2 m) ^ (Nat.log 2 m) →
    ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ (CLG m)^[p] n = n

end Collatz.S
