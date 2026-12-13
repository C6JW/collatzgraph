import Collatz.S.S0240

namespace Collatz.P

open BigOperators

theorem S0240 : Collatz.S.S0240 := by
  intro n N
  induction N with
  | zero => simp [oddCount]
  | succ N ih =>
    set x := T^[N] n with hx_def
    have hodd : oddCount T n (N + 1) = oddCount T n N + x % 2 := by
      simp only [oddCount, hx_def]
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', hodd]
    have hstep :
        (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount T n t) +
          (2 : ℝ) ^ N / (3 : ℝ) ^ oddCount T n N + 4 * (n : ℝ) + 1 =
        (2 : ℝ) ^ N * (4 * (x : ℝ) + 1) / (3 : ℝ) ^ oddCount T n N +
          (2 : ℝ) ^ N / (3 : ℝ) ^ oddCount T n N := by
      linarith
    rw [hstep]
    have h3ne : (3 : ℝ) ^ oddCount T n N ≠ 0 := by positivity
    by_cases hpar : x % 2 = 0
    · rw [hpar, add_zero]
      have hT : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by
        have : 2 * T x = x := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      rw [pow_succ]
      field_simp [h3ne]
      linarith
    · have h1 : x % 2 = 1 := by omega
      rw [h1]
      have hT : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
        have : 2 * T x = 3 * x + 1 := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      rw [pow_succ, pow_succ]
      field_simp [h3ne]
      linarith

end Collatz.P
