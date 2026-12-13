import Collatz.S.S0241

namespace Collatz.P

open BigOperators

private lemma um3_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < Collatz.D.Um3^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : Collatz.D.Um3^[k] m % 2 = 0
    · simp only [Collatz.D.Um3, h, ↓reduceIte]; omega
    · simp only [Collatz.D.Um3, h, ↓reduceIte]; omega

private lemma um3_identity (m N : ℕ) (hm : 0 < m) :
    (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount Collatz.D.Um3 m t) +
      (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N =
      4 * (m : ℝ) - 1 := by
  induction N with
  | zero => simp [oddCount]
  | succ N ih =>
    set x := Collatz.D.Um3^[N] m with hx_def
    have hxpos : 0 < x := um3_pos hm N
    have hodd : oddCount Collatz.D.Um3 m (N + 1) = oddCount Collatz.D.Um3 m N + x % 2 := by
      simp only [oddCount, hx_def]
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', hodd]
    have h3ne : (3 : ℝ) ^ oddCount Collatz.D.Um3 m N ≠ 0 := by positivity
    have hstep :
        (2 : ℝ) ^ N / (3 : ℝ) ^ oddCount Collatz.D.Um3 m N +
          (2 : ℝ) ^ (N + 1) * (4 * (Collatz.D.Um3 x : ℝ) - 1) /
            (3 : ℝ) ^ (oddCount Collatz.D.Um3 m N + x % 2) =
        (2 : ℝ) ^ N * (4 * (x : ℝ) - 1) / (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
      by_cases hpar : x % 2 = 0
      · rw [hpar, add_zero]
        have hU : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) = (x : ℝ) := by
          have : 2 * Collatz.D.Um3 x = x := by simp only [Collatz.D.Um3, hpar, ↓reduceIte]; omega
          exact_mod_cast this
        rw [pow_succ]
        field_simp [h3ne]
        linarith
      · have h1 : x % 2 = 1 := by omega
        rw [h1]
        have hU : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) = 3 * (x : ℝ) - 1 := by
          have hnat : 2 * Collatz.D.Um3 x + 1 = 3 * x := by
            simp only [Collatz.D.Um3, hpar, ↓reduceIte]; omega
          have hreal : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) + 1 = 3 * (x : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [pow_succ, pow_succ]
        field_simp [h3ne]
        linarith
    linarith

theorem S0241 : Collatz.S.S0241 := by
  intro m N hm
  have hid := um3_identity m N hm
  have hpos_val : (1 : ℝ) ≤ (Collatz.D.Um3^[N] m : ℝ) := by exact_mod_cast um3_pos hm N
  have hterm_pos :
      (0 : ℝ) < (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
    have h4 : (0 : ℝ) < 4 * (Collatz.D.Um3^[N] m : ℝ) - 1 := by linarith
    positivity
  linarith

end Collatz.P
