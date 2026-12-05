import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! Fixed definitions. Do not edit. -/

namespace Collatz

/-- Shortcut Collatz map: n/2 for even n, (3n+1)/2 for odd n. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The f-orbit of n hits m. -/
def Reaches (f : ℕ → ℕ) (n m : ℕ) : Prop := ∃ k, f^[k] n = m

/-- Number of odd values among the first k points of the f-orbit of n. -/
def oddCount (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount f n k + f^[k] n % 2

/-- Every positive n ≤ N reaches 1. External computations enter only as this hypothesis. -/
def VerifiedUpTo (N : ℕ) : Prop := ∀ n, 0 < n → n ≤ N → Reaches T n 1

end Collatz
