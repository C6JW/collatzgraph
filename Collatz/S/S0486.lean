import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Head-size Brox for non-dipping paradoxical heads (the "bad heads" of `S0199`): for every real
`c` there is `B` such that whenever `m > B` is odd, the segment of length `j` from `2^e · m` is
paradoxical (`3^q < 2^j` with `q = oddCount T (2^e m) j`, and `T^[j] (2^e m) ≥ 2^e m`) and all of
its odd terms `T^[i] (2^e m)`, `i < j`, are `≥ m`, then the number of indices `i < j` with
`T^[i] (2^e m)` even and `T^[i+1] (2^e m)` odd is at least `c · ln m`. -/
def S0486 : Prop :=
  ∀ c : ℝ, ∃ B : ℕ, ∀ m e j : ℕ, m % 2 = 1 → B < m →
    3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j → 2 ^ e * m ≤ T^[j] (2 ^ e * m) →
    (∀ i, i < j → T^[i] (2 ^ e * m) % 2 = 1 → m ≤ T^[i] (2 ^ e * m)) →
    c * Real.log (m : ℝ) ≤
      ((((Finset.range j).filter
        (fun i => T^[i] (2 ^ e * m) % 2 = 0 ∧ T^[i + 1] (2 ^ e * m) % 2 = 1)).card : ℕ) : ℝ)

end Collatz.S
