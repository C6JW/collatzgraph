import Collatz.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Entry-indexed run charge (general form of S0309 / S0322, no hypotheses at all).
For every `n` and `k`, let `E` be the set of indices `i < k` with `T^[i] n` even and
`T^[i+1] n` odd (entries into odd runs), and `a = oddCount T n k`. Then
`2^k · T^[k] n · ∏_{i ∈ E} T^[i+1] n ≤ 3^a · (n + n % 2) · ∏_{i ∈ E} (T^[i+1] n + 1)`.
So each odd run entered at the actual value `y` costs exactly a factor `≤ 1 + 1/y`, and an
odd starting value `n` costs `1 + 1/n`. -/
def S0429 : Prop :=
  ∀ n k : ℕ,
    2 ^ k * T^[k] n * (∏ i ∈ (Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1), T^[i + 1] n) ≤
      3 ^ (oddCount T n k) * (n + n % 2) * (∏ i ∈ (Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1), (T^[i + 1] n + 1))

end Collatz.S
