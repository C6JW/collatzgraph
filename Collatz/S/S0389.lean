import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Low-part (l-adic) height obstruction for carry-less cycles. Let `m ≥ 3` be odd, of degree
`d = log₂ m`, with low part `l = m - 2^d`. If `n > 0` satisfies `(CLG m)^[p] n = n` with
`p > 0`, put `M = log₂ n + d·p` (at least the degree of every iterate). Then the GF(2)[x]
polynomial `S = Σ x^(M - deg y)`, summed (with xor) over the odd iterates
`y = (CLG m)^[i] n`, `i < p`, is a carry-less multiple of `l`: `S = l ⊗ q` for some `q`.
(Reason: mod `l` one has `m ≡ x^d`, and by exact balance `p = d·a` the linear part of the
cycle map is the identity mod `l`, so the translation part, which by the exact degree drift is
`x^c · S` up to a unit, must vanish.) -/
def S0389 : Prop :=
  ∀ m n p : ℕ, m % 2 = 1 → 3 ≤ m → 0 < n → 0 < p → (CLG m)^[p] n = n →
    ∃ q : ℕ, clMulG (m - 2 ^ Nat.log 2 m) q =
      ((List.range p).map (fun i =>
        if (CLG m)^[i] n % 2 = 1 then
          2 ^ (Nat.log 2 n + Nat.log 2 m * p - Nat.log 2 ((CLG m)^[i] n))
        else 0)).foldl (· ^^^ ·) 0

end Collatz.S
