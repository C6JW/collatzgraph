import Collatz.Defs
import Collatz.D.ThreeXMinusOne

namespace Collatz.S

/-- Similar world (3x-1 map `Um3`, i.e. Collatz on the negative integers, which has the nontrivial
cycle 17 → 25 → 37 → 55 → 82 → 41 → 61 → 91 → 136 → 68 → 34 → 17): there is a constant `C`
such that for every `K` some `n` first reaches the cycle point 17 at a step `k ≥ K`
(`Um3^[k] n = 17`, `Um3^[j] n ≠ 17` for `j < k`) with `14 · k ≤ 29 · oddCount Um3 n k + C`.
So strict Applegate–Lagarias slow ancestry holds at a genuine nontrivial cycle. -/
def S0281 : Prop :=
  ∃ C : ℕ, ∀ K : ℕ, ∃ n k : ℕ,
    K ≤ k ∧ Collatz.D.Um3^[k] n = 17 ∧ (∀ j, j < k → Collatz.D.Um3^[j] n ≠ 17) ∧
      14 * k ≤ 29 * oddCount Collatz.D.Um3 n k + C

end Collatz.S
