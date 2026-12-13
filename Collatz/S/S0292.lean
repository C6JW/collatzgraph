import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Run-sum cycle inequality with the kernel verification bound: for every nontrivial cycle
(`x ≥ 3`, `T^[p] x = x`, `p > 0`) with `K = oddCount T x p` odd steps and `m` local minima per
period (indices `i < p` with `T^i x` even and `T^(i+1) x` odd, as in `S0020`/`S0122`),
the linear form `Λ = p·log 2 − K·log 3` satisfies `0 < Λ < m / 1500000000`.
(All cycle elements exceed 1.5·10^9 by `S0166`; each maximal odd run starting at `y`
contributes less than `1/y` to `Λ = Σ log(1 + 1/(3n))`.) -/
def S0292 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    0 < (p : ℝ) * Real.log 2 - (oddCount T x p : ℝ) * Real.log 3 ∧
    (p : ℝ) * Real.log 2 - (oddCount T x p : ℝ) * Real.log 3 <
      (((Finset.range p).filter
          (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card : ℝ) / 1500000000

end Collatz.S
