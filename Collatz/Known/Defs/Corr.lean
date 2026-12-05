import Collatz.Defs

/-! Loop round 1 (DEFINE). The additive correction term of the iterates of `T`. -/

namespace Collatz.Loop

/-- Correction term: `corr n k = Σ 3^(a_k - 1 - j) · 2^(i_j)` over the odd steps
`i_0 < i_1 < …` taken before step `k` (Böhm–Sontacchi form). Recursively: an odd step at
time `k` multiplies the old correction by 3 and adds `2^k`; an even step leaves it alone. -/
def corr (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if T^[k] n % 2 = 1 then 3 * corr n k + 2 ^ k else corr n k

end Collatz.Loop
