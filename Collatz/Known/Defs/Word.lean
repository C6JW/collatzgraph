import Collatz.Defs

/-! Loop round 2 (DEFINE). Parity words as data, independent of any orbit.
A word is `v : ℕ → ℕ` with `v i ∈ {0,1}`; only its first `p` letters are used. -/

namespace Collatz.Loop

/-- Number of 1s among the first `p` letters of `v`. -/
def wordOnes (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => wordOnes v k + v k

/-- Böhm–Sontacchi correction of a word: `Σ 3^(a-1-j) · 2^(i_j)` over the positions
`i_0 < i_1 < …` of the 1s among the first `p` letters (same recursion as `corr`,
but driven by the word instead of by an orbit). -/
def wordCorr (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if v k = 1 then 3 * wordCorr v k + 2 ^ k else wordCorr v k

end Collatz.Loop
