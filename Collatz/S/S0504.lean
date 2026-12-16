import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Which carry-less worlds have 1-cycles. Let `m ≥ 5` be odd, `d = log₂ m`, `l = m - 2^d`
(all read as GF(2)[x] polynomials; `m ^^^ 2` is `m + x`, `2 * T` is `x·T`). Then `CLG m` has a
positive periodic point with exactly one local minimum per period (exactly one `i < p` with
`(CLG m)^[i] n` even and `(CLG m)^[i+1] n` odd) if and only if `l` divides `x^(d-1) + 1`,
say `l ⊗ T = x^(d-1) + 1`, and `m + x` divides `(x·T + 1)^(2^d)` (the `d`-fold carry-less
square of `x·T + 1`), i.e. every irreducible factor of `m + x` divides `x·T + 1`. -/
def S0504 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 5 ≤ m →
    ((∃ n p : ℕ, 0 < n ∧ 0 < p ∧ (CLG m)^[p] n = n ∧
        ((Finset.range p).filter
          (fun i => (CLG m)^[i] n % 2 = 0 ∧ (CLG m)^[i + 1] n % 2 = 1)).card = 1) ↔
      ∃ T : ℕ, clMulG (m - 2 ^ Nat.log 2 m) T = 2 ^ (Nat.log 2 m - 1) ^^^ 1 ∧
        ∃ q : ℕ, clMulG (m ^^^ 2) q =
          (fun z => clMulG z z)^[Nat.log 2 m] (2 * T ^^^ 1))

end Collatz.S
