import Collatz.Defs

/-! Fixed statements of the three test units. Do not edit. -/

namespace Collatz

/-- Unit 1 (easy): under a verified range, every point of a nontrivial cycle lies above it. -/
def LIB_08_statement : Prop :=
  ∀ N x p : ℕ, VerifiedUpTo N → 0 < x → 0 < p → T^[p] x = x → x ≠ 1 → x ≠ 2 → ∀ i, N < T^[i] x

/-- Unit 2 (medium): the stopping-time-at-most-k property depends only on the residue mod 2^k. -/
def STOP_05_statement : Prop :=
  ∀ n m k : ℕ, n % 2 ^ k = m % 2 ^ k → n ≤ m → T^[k] n < n → T^[k] m < m

/-- Unit 3 (ladder rung K = 40): no nontrivial cycle has at most 40 odd steps. No outside hypothesis. -/
def L1_statement (K : ℕ) : Prop :=
  ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → oddCount T x p ≤ K → x = 1 ∨ x = 2

end Collatz
