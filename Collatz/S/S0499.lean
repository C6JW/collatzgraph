import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Quartic-sparse characterisation of CL7 periodicity. Let `A > 0` have all its set bits at
positions `i` with `4 ∣ i` and `i ≥ 4` (so `A = Q(x^4)·x^4` as a GF(2)-polynomial), and let
`n = (5 ⊗ A) xor 7`, i.e. `poly n = (x^2+1)·A + (x^2+x+1)`. Then `n` is a periodic point of
carry-less 7n+1 (`CLG 7`) if and only if `A` is not a carry-less multiple of `273`
(`= x^8+x^4+1 = (x^2+x+1)^4`). The case `A = 2^K` (`4 ∣ K`, `K ≥ 4`) is S0362. -/
def S0499 : Prop :=
  ∀ A : ℕ, 0 < A → (∀ i : ℕ, A.testBit i = true → i % 4 = 0 ∧ 4 ≤ i) →
    ((∃ p : ℕ, 0 < p ∧ (CLG 7)^[p] (clMulG 5 A ^^^ 7) = clMulG 5 A ^^^ 7) ↔
      ∀ B : ℕ, clMulG 273 B ≠ A)

end Collatz.S
