import Collatz.S.S0247

namespace Collatz.P

private lemma oddCount_le_steps_247 (n k : ℕ) : oddCount T n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount]
    have : T^[k] n % 2 ≤ 1 := by omega
    omega

theorem S0247 : Collatz.S.S0247 := by
  intro h246 h023 h035 n k hn hlt hprev
  by_cases hk : k ≤ 100000
  · exact h246 n k hn hk hlt hprev
  · have hk_big : 100000 < k := by omega
    have hk15 : k ^ 15 ≤ n := by
      rcases h023 n k (by omega) hlt hprev with hsmall | hbig
      · omega
      · exact hbig
    set a := oddCount T n k with ha_def
    have ha_le : a ≤ k := oddCount_le_steps_247 n k
    have hmax : max |(k : ℤ)| |-(a : ℤ)| = (k : ℤ) := by
      rw [abs_neg, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      exact max_eq_left (by exact_mod_cast ha_le)
    have hrhin := h035 0 (k : ℤ) (-(a : ℤ)) (by rw [hmax]; exact_mod_cast (by omega : 2 ≤ k))
    rw [hmax] at hrhin
    have hlog_pos : (0 : ℝ) < (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
      have hlt_r : (3 : ℝ) ^ a < (2 : ℝ) ^ k := by exact_mod_cast hlt
      have hl := Real.log_lt_log (by positivity) hlt_r
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    push_cast at hrhin
    have habs : |(0 : ℝ) + (k : ℝ) * Real.log 2 + -(a : ℝ) * Real.log 3| =
        (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
      rw [show (0 : ℝ) + (k : ℝ) * Real.log 2 + -(a : ℝ) * Real.log 3 =
          (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 by ring]
      exact abs_of_pos hlog_pos
    rw [habs] at hrhin
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hk15_r : (k : ℝ) ^ 15 ≤ (n : ℝ) := by exact_mod_cast hk15
    have ha_r : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha_le
    -- Upper bound: a * log(1 + 1/(3n)) <= a / (3n) <= k / (3 k^15) = 1 / (3 k^14) < k^(-13.3)
    have hlog_lhs : (a : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ))) < (k : ℝ) ^ (-(133 / 10 : ℝ)) := by
      have h1 : Real.log (1 + 1 / (3 * (n : ℝ))) ≤ 1 / (3 * (n : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (n : ℝ)) by positivity)
        linarith
      have h2 : (a : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ))) ≤ (k : ℝ) / (3 * (k : ℝ) ^ 15) := by
        calc
          (a : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ)))
              ≤ (a : ℝ) * (1 / (3 * (n : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (k : ℝ) * (1 / (3 * (n : ℝ))) := mul_le_mul_of_nonneg_right ha_r (by positivity)
          _ = (k : ℝ) / (3 * (n : ℝ)) := by ring
          _ ≤ (k : ℝ) / (3 * (k : ℝ) ^ 15) :=
              div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)
      have h3 : (k : ℝ) / (3 * (k : ℝ) ^ 15) < ((k : ℝ) ^ (14 : ℕ))⁻¹ := by
        have hsimp : (k : ℝ) / (3 * (k : ℝ) ^ 15) = (1 / 3 : ℝ) * ((k : ℝ) ^ (14 : ℕ))⁻¹ := by
          rw [show (15 : ℕ) = 14 + 1 by rfl, pow_succ]
          field_simp [hk_pos.ne']
        rw [hsimp]
        have hinv_pos : (0 : ℝ) < ((k : ℝ) ^ (14 : ℕ))⁻¹ := by positivity
        linarith
      have h4 : ((k : ℝ) ^ (14 : ℕ))⁻¹ ≤ (k : ℝ) ^ (-(133 / 10 : ℝ)) := by
        rw [← Real.rpow_natCast (k : ℝ) 14, ← Real.rpow_neg hk_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      linarith
    have hlog_ineq :
        Real.log (((3 * (n : ℝ) + 1) ^ a)) < Real.log ((2 : ℝ) ^ k * (n : ℝ) ^ a) := by
      have hlog_eq1 : Real.log ((3 * (n : ℝ) + 1) ^ a) =
          (a : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ))) + (a : ℝ) * Real.log 3 + (a : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_pow]
        have hfac : 3 * (n : ℝ) + 1 = (1 + 1 / (3 * (n : ℝ))) * (3 * (n : ℝ)) := by
          field_simp [hn_pos.ne']
        rw [hfac, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) hn_pos.ne']
        ring
      have hlog_eq2 : Real.log ((2 : ℝ) ^ k * (n : ℝ) ^ a) =
          (k : ℝ) * Real.log 2 + (a : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      linarith
    have hreal_lt : (3 * (n : ℝ) + 1) ^ a < (2 : ℝ) ^ k * (n : ℝ) ^ a := by
      have hexp := Real.exp_lt_exp.mpr hlog_ineq
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    exact_mod_cast hreal_lt

end Collatz.P
