import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Subexponential run telescoping: for every base `β > 1` there is a constant `C` such that for
every `x > 0` and every `k`, `oddCount T x k ≤ C · β^s · log₂ (x + 1)`, where `s` counts the
indices `i < k` with `T^i x` even and `T^(i+1) x` odd (even-to-odd switches in the prefix). -/
def S0334 : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, ∀ x k : ℕ, 0 < x →
    (oddCount T x k : ℝ) ≤
      C * β ^ ((Finset.range k).filter
          (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card *
        Real.logb 2 ((x : ℝ) + 1)

end Collatz.S
