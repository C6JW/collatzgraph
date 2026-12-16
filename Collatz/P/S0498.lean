import Collatz.S.S0498

namespace Collatz.P.S0498Aux

open Collatz

lemma oddCount_le (y j : ℕ) : oddCount T y j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [oddCount]
    have : T^[j] y % 2 ≤ 1 := by omega
    omega

lemma T_iter_lower (y j : ℕ) : 3 ^ oddCount T y j * y ≤ 2 ^ j * T^[j] y := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [oddCount, Function.iterate_succ_apply', pow_succ']
    by_cases heven : T^[j] y % 2 = 0
    · rw [heven, Nat.add_zero, T, ite_eq_left heven]
      have h2 : 2 * (T^[j] y / 2) = T^[j] y := by omega
      calc
        3 ^ oddCount T y j * y ≤ 2 ^ j * T^[j] y := ih
        _ = 2 ^ j * (2 * (T^[j] y / 2)) := by rw [h2]
        _ = 2 * 2 ^ j * (T^[j] y / 2) := by ring
    · have hodd : T^[j] y % 2 = 1 := by omega
      rw [hodd, T, ite_eq_right heven, pow_succ']
      have h2 : 3 * T^[j] y ≤ 2 * ((3 * T^[j] y + 1) / 2) := by omega
      calc
        3 * 3 ^ oddCount T y j * y = 3 * (3 ^ oddCount T y j * y) := by ring
        _ ≤ 3 * (2 ^ j * T^[j] y) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ j * (3 * T^[j] y) := by ring
        _ ≤ 2 ^ j * (2 * ((3 * T^[j] y + 1) / 2)) := Nat.mul_le_mul_left (2 ^ j) h2
        _ = 2 * 2 ^ j * ((3 * T^[j] y + 1) / 2) := by ring

lemma T_iter_log_upper (y j : ℕ) (hy : 1 ≤ y)
    (hstay : ∀ i, i < j → y ≤ T^[i] y) (hpos : 0 < T^[j] y) :
    Real.log (T^[j] y : ℝ) - Real.log (y : ℝ) ≤
      (oddCount T y j : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 +
      (oddCount T y j : ℝ) / (3 * (y : ℝ)) := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    have hTj_ge : y ≤ T^[j] y := hstay j (Nat.lt_succ_self j)
    have hTj_pos : 0 < T^[j] y := by omega
    have hih := ih (fun i hi => hstay i (Nat.lt_succ_of_lt hi)) hTj_pos
    have hTj_rpos : (0 : ℝ) < (T^[j] y : ℝ) := by positivity
    have hy_rpos : (0 : ℝ) < (y : ℝ) := by positivity
    rw [oddCount, Function.iterate_succ_apply']
    by_cases heven : T^[j] y % 2 = 0
    · rw [heven, Nat.add_zero, T, ite_eq_left heven]
      have h2 : (2 : ℝ) * ((T^[j] y / 2 : ℕ) : ℝ) = (T^[j] y : ℝ) := by
        exact_mod_cast (show 2 * (T^[j] y / 2) = T^[j] y by omega)
      have hstep : Real.log ((T^[j] y / 2 : ℕ) : ℝ) - Real.log (T^[j] y : ℝ) = -Real.log 2 := by
        have hdiv : ((T^[j] y / 2 : ℕ) : ℝ) = (T^[j] y : ℝ) / 2 := by linarith
        rw [hdiv, Real.log_div (ne_of_gt hTj_rpos) (by norm_num)]
        ring
      push_cast
      linarith
    · have hodd : T^[j] y % 2 = 1 := by omega
      rw [hodd, T, ite_eq_right heven]
      have h2 : (2 : ℝ) * (((3 * T^[j] y + 1) / 2 : ℕ) : ℝ) = 3 * (T^[j] y : ℝ) + 1 := by
        exact_mod_cast (show 2 * ((3 * T^[j] y + 1) / 2) = 3 * T^[j] y + 1 by omega)
      have hdiv : (((3 * T^[j] y + 1) / 2 : ℕ) : ℝ) =
          (T^[j] y : ℝ) * (3 / 2) * (1 + 1 / (3 * (T^[j] y : ℝ))) := by
        have h3ne : (3 * (T^[j] y : ℝ)) ≠ 0 := by positivity
        field_simp
        linarith
      have hstep : Real.log (((3 * T^[j] y + 1) / 2 : ℕ) : ℝ) - Real.log (T^[j] y : ℝ) ≤
          Real.log 3 - Real.log 2 + 1 / (3 * (y : ℝ)) := by
        rw [hdiv, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (ne_of_gt hTj_rpos) (by norm_num),
          Real.log_div (by norm_num) (by norm_num)]
        have hlog1 : Real.log (1 + 1 / (3 * (T^[j] y : ℝ))) ≤ 1 / (3 * (T^[j] y : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (T^[j] y : ℝ)) by positivity)
          linarith
        have hinv : 1 / (3 * (T^[j] y : ℝ)) ≤ 1 / (3 * (y : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (y : ℝ) ≤ (T^[j] y : ℝ) := by exact_mod_cast hTj_ge
          linarith
        linarith
      have hcast_div : (((oddCount T y j + 1 : ℕ) : ℝ)) / (3 * (y : ℝ)) =
          (oddCount T y j : ℝ) / (3 * (y : ℝ)) + 1 / (3 * (y : ℝ)) := by
        push_cast
        ring
      rw [hcast_div]
      push_cast
      linarith

lemma short_case (h360 : Collatz.S.S0360) {y j : ℕ}
    (hy : 64 ≤ y) (hj2 : 2 ≤ j) (hj_le : j ≤ 100000)
    (hdrop : T^[j] y < y) (hstay : ∀ i, i < j → y ≤ T^[i] y) :
    j ^ 14 * T^[j] y ≤ (j ^ 14 - 1) * y := by
  by_cases hjeq2 : j = 2
  · subst hjeq2
    have h1_ge : y ≤ T^[1] y := hstay 1 (by decide)
    have hy_odd : y % 2 = 1 := by
      by_contra hev
      have h0 : y % 2 = 0 := by omega
      have hT1 : T^[1] y = y / 2 := by
        simp only [Function.iterate_one]
        rw [T, ite_eq_left h0]
      omega
    have hT1 : T^[1] y = (3 * y + 1) / 2 := by
      simp only [Function.iterate_one]
      rw [T, ite_eq_right (by omega : ¬ y % 2 = 0)]
    have hT1_even : T^[1] y % 2 = 0 := by
      by_contra hne
      have hT2 : T^[2] y = (3 * T^[1] y + 1) / 2 := by
        rw [Function.iterate_succ_apply', T, ite_eq_right hne]
      omega
    have hT2 : T^[2] y = T^[1] y / 2 := by
      rw [Function.iterate_succ_apply', T, ite_eq_left hT1_even]
    have h4T2 : 4 * T^[2] y = 3 * y + 1 := by omega
    omega
  · have hj3 : 3 ≤ j := by omega
    have h300 : 3000000 * T^[j] y < 2999999 * y := h360 y j hy hj_le hdrop hstay
    have hj14_ge : 3000000 ≤ j ^ 14 := by
      have h314 : 3000000 ≤ 3 ^ 14 := by decide
      exact h314.trans (Nat.pow_le_pow_left hj3 14)
    have hdiff : y ≤ 3000000 * (y - T^[j] y) := by omega
    have hdiff2 : y ≤ j ^ 14 * (y - T^[j] y) :=
      hdiff.trans (Nat.mul_le_mul_right _ hj14_ge)
    have hmul : j ^ 14 * T^[j] y + y ≤ j ^ 14 * y := by
      have hsub : j ^ 14 * T^[j] y + j ^ 14 * (y - T^[j] y) = j ^ 14 * y := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hdrop)]
      omega
    have hj14_pos : 1 ≤ j ^ 14 := by omega
    have hrhs : (j ^ 14 - 1) * y + y = j ^ 14 * y := by
      calc
        (j ^ 14 - 1) * y + y = (j ^ 14 - 1) * y + 1 * y := by ring
        _ = (j ^ 14 - 1 + 1) * y := by rw [← Nat.add_mul]
        _ = j ^ 14 * y := by rw [Nat.sub_add_cancel hj14_pos]
    omega

end Collatz.P.S0498Aux

open Collatz Collatz.P.S0498Aux in
theorem Collatz.P.S0498 : Collatz.S.S0498 := by
  intro h360 h162 h035 y j hy hj2 hdrop hstay
  rcases h162 y j (by omega) hdrop hstay with hj_le | hj15_le
  · exact short_case h360 hy hj2 hj_le hdrop hstay
  · by_cases hj_le : j ≤ 100000
    · exact short_case h360 hy hj2 hj_le hdrop hstay
    · have hj_gt : 100000 < j := by omega
      by_cases hT0 : T^[j] y = 0
      · rw [hT0, mul_zero]; exact Nat.zero_le _
      have hT_pos : 0 < T^[j] y := by omega
      set a : ℕ := oddCount T y j
      have ha_le : a ≤ j := oddCount_le y j
      have h3a_lt : 3 ^ a < 2 ^ j := by
        have hlow := T_iter_lower y j
        have hlt2 : 2 ^ j * T^[j] y < 2 ^ j * y := Nat.mul_lt_mul_of_pos_left hdrop (by positivity)
        have hmul : 3 ^ a * y < 2 ^ j * y := lt_of_le_of_lt hlow hlt2
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hmax : max |(j : ℤ)| |(-(a : ℤ))| = (j : ℤ) := by
        rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
        exact max_eq_left (by exact_mod_cast ha_le)
      have hmax_ge2 : 2 ≤ max |(j : ℤ)| |(-(a : ℤ))| := by
        rw [hmax]; exact_mod_cast hj2
      have hrhin := h035 0 (j : ℤ) (-(a : ℤ)) hmax_ge2
      rw [hmax] at hrhin
      have hdiff_pos : 0 < (j : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
        have hreal_lt : (3 : ℝ) ^ a < (2 : ℝ) ^ j := by exact_mod_cast h3a_lt
        have hlog_lt := Real.log_lt_log (by positivity) hreal_lt
        rw [Real.log_pow, Real.log_pow] at hlog_lt
        linarith
      have habs_eq : |((0 : ℤ) : ℝ) + ((j : ℤ) : ℝ) * Real.log 2 + ((-(a : ℤ) : ℤ) : ℝ) * Real.log 3| =
          (j : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
        have hinner : ((0 : ℤ) : ℝ) + ((j : ℤ) : ℝ) * Real.log 2 + ((-(a : ℤ) : ℤ) : ℝ) * Real.log 3 =
            (j : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
          push_cast; ring
        rw [hinner]; exact abs_of_pos hdiff_pos
      rw [habs_eq] at hrhin
      have hj_rpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hy_rpos : (0 : ℝ) < (y : ℝ) := by positivity
      have hT_rpos : (0 : ℝ) < (T^[j] y : ℝ) := by positivity
      have hlog_up : Real.log (T^[j] y : ℝ) - Real.log (y : ℝ) ≤
          (a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 + (a : ℝ) / (3 * (y : ℝ)) :=
        T_iter_log_upper y j (by omega) hstay hT_pos
      have hj710_ge : (4 : ℝ) ≤ (j : ℝ) ^ ((7 / 10 : ℝ)) := by
        have h10 : (4 : ℝ) ^ (10 : ℕ) ≤ ((j : ℝ) ^ ((7 / 10 : ℝ))) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast ((j : ℝ) ^ ((7 / 10 : ℝ))) 10,
            ← Real.rpow_mul (le_of_lt hj_rpos)]
          have hexp : (7 / 10 : ℝ) * (10 : ℕ) = (7 : ℕ) := by norm_num
          rw [hexp, Real.rpow_natCast]
          have h100 : (100000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_lt hj_gt)
          have hpow : (100000 : ℝ) ^ (7 : ℕ) ≤ (j : ℝ) ^ (7 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) h100 7
          linarith [show (4 : ℝ) ^ (10 : ℕ) ≤ (100000 : ℝ) ^ (7 : ℕ) by norm_num]
        by_contra hlt
        push Not at hlt
        have : ((j : ℝ) ^ ((7 / 10 : ℝ))) ^ (10 : ℕ) < (4 : ℝ) ^ (10 : ℕ) :=
          pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hj_rpos) _) (by decide)
        linarith
      have hrhin_ge : 4 / (j : ℝ) ^ (14 : ℕ) ≤ (j : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
        have hcast : ((j : ℤ) : ℝ) = (j : ℝ) := by push_cast; rfl
        rw [hcast] at hrhin
        have hsplit : (j : ℝ) ^ (-(133 / 10 : ℝ)) = (j : ℝ) ^ ((7 / 10 : ℝ)) / (j : ℝ) ^ (14 : ℕ) := by
          rw [← Real.rpow_natCast (j : ℝ) 14, ← Real.rpow_sub hj_rpos]
          congr 1; norm_num
        rw [hsplit] at hrhin
        have hdiv : 4 / (j : ℝ) ^ (14 : ℕ) ≤ (j : ℝ) ^ ((7 / 10 : ℝ)) / (j : ℝ) ^ (14 : ℕ) :=
          div_le_div_of_nonneg_right hj710_ge (by positivity)
        exact hdiv.trans hrhin
      have herr_le : (a : ℝ) / (3 * (y : ℝ)) ≤ 1 / (j : ℝ) ^ (14 : ℕ) := by
        have ha_r : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast ha_le
        have hy_r : (j : ℝ) ^ (15 : ℕ) ≤ (y : ℝ) := by exact_mod_cast hj15_le
        have h1 : (a : ℝ) / (3 * (y : ℝ)) ≤ (j : ℝ) / (3 * (j : ℝ) ^ (15 : ℕ)) := by
          apply div_le_div₀ (by positivity) ha_r (by positivity)
          linarith
        have h2 : (j : ℝ) / (3 * (j : ℝ) ^ (15 : ℕ)) = 1 / (3 * (j : ℝ) ^ (14 : ℕ)) := by
          have : (j : ℝ) ^ (15 : ℕ) = (j : ℝ) * (j : ℝ) ^ (14 : ℕ) := by rw [pow_succ']
          rw [this]
          field_simp
        have h3 : 1 / (3 * (j : ℝ) ^ (14 : ℕ)) ≤ 1 / (j : ℝ) ^ (14 : ℕ) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (0 : ℝ) < (j : ℝ) ^ (14 : ℕ) := by positivity
          linarith
        linarith
      have hlog_gap : 2 / (j : ℝ) ^ (14 : ℕ) ≤ Real.log ((y : ℝ) / (T^[j] y : ℝ)) := by
        rw [Real.log_div (ne_of_gt hy_rpos) (ne_of_gt hT_rpos)]
        have h24 : 2 / (j : ℝ) ^ (14 : ℕ) ≤ 4 / (j : ℝ) ^ (14 : ℕ) - 1 / (j : ℝ) ^ (14 : ℕ) := by
          have : 4 / (j : ℝ) ^ (14 : ℕ) - 1 / (j : ℝ) ^ (14 : ℕ) = 3 / (j : ℝ) ^ (14 : ℕ) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith only [hlog_up, hrhin_ge, herr_le, h24]
      have hexp_le : 1 + 2 / (j : ℝ) ^ (14 : ℕ) ≤ (y : ℝ) / (T^[j] y : ℝ) := by
        have h1 : 1 + 2 / (j : ℝ) ^ (14 : ℕ) ≤ Real.exp (2 / (j : ℝ) ^ (14 : ℕ)) := by
          have := Real.add_one_le_exp (2 / (j : ℝ) ^ (14 : ℕ))
          linarith
        have h2 : Real.exp (2 / (j : ℝ) ^ (14 : ℕ)) ≤ (y : ℝ) / (T^[j] y : ℝ) :=
          (Real.le_log_iff_exp_le (div_pos hy_rpos hT_rpos)).mp hlog_gap
        exact h1.trans h2
      have hmul_r : ((j : ℝ) ^ (14 : ℕ) + 2) * (T^[j] y : ℝ) ≤ (j : ℝ) ^ (14 : ℕ) * (y : ℝ) := by
        rw [le_div_iff₀ hT_rpos] at hexp_le
        have hj14_pos : (0 : ℝ) < (j : ℝ) ^ (14 : ℕ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hj14_pos)
        have h2 : (j : ℝ) ^ (14 : ℕ) * ((1 + 2 / (j : ℝ) ^ (14 : ℕ)) * (T^[j] y : ℝ)) =
            ((j : ℝ) ^ (14 : ℕ) + 2) * (T^[j] y : ℝ) := by
          field_simp
        linarith only [h1, h2]
      have hmul_nat : (j ^ 14 + 2) * T^[j] y ≤ j ^ 14 * y := by exact_mod_cast hmul_r
      have hj14_ge2 : 2 ≤ j ^ 14 := by
        have : 2 ≤ 2 ^ 14 := by decide
        exact this.trans (Nat.pow_le_pow_left hj2 14)
      have hquad : j ^ 14 * j ^ 14 ≤ (j ^ 14 - 1) * (j ^ 14 + 2) := by
        zify [show 1 ≤ j ^ 14 by omega]
        nlinarith [show (2 : ℤ) ≤ (j ^ 14 : ℤ) by exact_mod_cast hj14_ge2]
      have hchain : (j ^ 14 + 2) * (j ^ 14 * T^[j] y) ≤ (j ^ 14 + 2) * ((j ^ 14 - 1) * y) := by
        calc
          (j ^ 14 + 2) * (j ^ 14 * T^[j] y) = j ^ 14 * ((j ^ 14 + 2) * T^[j] y) := by ring
          _ ≤ j ^ 14 * (j ^ 14 * y) := Nat.mul_le_mul_left (j ^ 14) hmul_nat
          _ = (j ^ 14 * j ^ 14) * y := by ring
          _ ≤ ((j ^ 14 - 1) * (j ^ 14 + 2)) * y := Nat.mul_le_mul_right y hquad
          _ = (j ^ 14 + 2) * ((j ^ 14 - 1) * y) := by ring
      exact Nat.le_of_mul_le_mul_left hchain (by omega)
