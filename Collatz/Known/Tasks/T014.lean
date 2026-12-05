import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.Loop

/-- T014 (IMPORT, stated whole: Korec 1994, Math. Slovaca 44, 85–89; direction D3).
For every exponent `θ = c/d > log 3 / log 4 ≈ 0.7925` (i.e. `3^d < 4^c`), almost all `n`
(natural density) have an iterate below `n^θ`: for every `m ≥ 1`, eventually fewer than
`x/m` of the `n ≤ x` satisfy `n^c ≤ (T^k n)^d` for all `k`.
(Allouche 1979 had `θ > 0.869`; Terras/T007 is the case `θ = 1`. Route: large deviations for
the number of odd steps among the first `k ≈ log₂ n` steps, with T002 to count residues, and
the affine form T003 with the correction term kept, not bounded by `6^k`.) -/
def T014_statement : Prop :=
  ∀ c d : ℕ, 0 < d → 3 ^ d < 4 ^ c →
    ∀ m : ℕ, 0 < m → ∃ X, ∀ x, X ≤ x →
      m * Set.ncard {n : ℕ | n ≤ x ∧ ∀ k, n ^ c ≤ (T^[k] n) ^ d} ≤ x

end Collatz.Loop
