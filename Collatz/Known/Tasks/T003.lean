import Collatz.Defs
import Collatz.Known.Defs.Corr

namespace Collatz.Loop

/-- T003 (TRANSLATE, Böhm–Sontacchi 1978). Exact affine form of the iterates:
`2^k · T^k(n) = 3^a · n + corr n k` with `a` the number of odd steps; hence `x > 0` is
periodic with period `p > 0` iff `3^a < 2^p` and `x · (2^p − 3^a) = corr x p`
(cycles = solutions of an exponential Diophantine equation in 2 and 3). -/
def T003_statement : Prop :=
  (∀ n k : ℕ, 2 ^ k * T^[k] n = 3 ^ oddCount T n k * n + corr n k) ∧
  (∀ x p : ℕ, 0 < x → 0 < p →
    (T^[p] x = x ↔
      (3 ^ oddCount T x p < 2 ^ p ∧ x * (2 ^ p - 3 ^ oddCount T x p) = corr x p)))

end Collatz.Loop
