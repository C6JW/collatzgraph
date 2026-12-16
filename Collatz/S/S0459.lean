import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less analogue of `S0334` (subexponential run telescoping) in the `CL5` world:
for every base `β > 1` there is a constant `C` such that for every `x > 0` and every `k`,
`oddCount CL5 x k ≤ C · β^s · log₂ (x + 1)`, where `s` counts the indices `i < k` with
`CL5^[i] x` even and `CL5^[i+1] x` odd (even-to-odd switches in the prefix). -/
def S0459 : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, ∀ x k : ℕ, 0 < x →
    (oddCount CL5 x k : ℝ) ≤
      C * β ^ ((Finset.range k).filter
          (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card *
        Real.logb 2 ((x : ℝ) + 1)

end Collatz.S
