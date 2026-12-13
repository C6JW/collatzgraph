import Collatz.S.S0255
import Collatz.P.S0035

namespace Collatz.P.S0255Aux

private lemma step_bounds {y : ℕ → ℝ}
    (hstep : ∀ i, y (i + 1) = y i / 2 ∨ y (i + 1) = (3 * y i + 1) / 2)
    (i : ℕ) : ∀ j : ℕ, ∃ a : ℕ, a ≤ j ∧
      (3 : ℝ) ^ a / (2 : ℝ) ^ j * y i ≤ y (i + j) ∧
      y (i + j) ≤ (3 : ℝ) ^ a / (2 : ℝ) ^ j * y i + ((3 / 2 : ℝ) ^ j - 1)
  | 0 => ⟨0, le_rfl, by simp, by simp⟩
  | j + 1 => by
    obtain ⟨a, ha, hlo, hhi⟩ := step_bounds hstep i j
    have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    rcases hstep (i + j) with hhalf | htri
    · refine ⟨a, by omega, ?_, ?_⟩
      · rw [show i + (j + 1) = i + j + 1 by omega, hhalf, pow_succ]
        have h1 : (3 : ℝ) ^ a / ((2 : ℝ) ^ j * 2) * y i = ((3 : ℝ) ^ a / (2 : ℝ) ^ j * y i) / 2 := by
          ring
        rw [h1]
        linarith
      · rw [show i + (j + 1) = i + j + 1 by omega, hhalf, pow_succ (2 : ℝ), pow_succ (3 / 2 : ℝ)]
        have h1 : (3 : ℝ) ^ a / ((2 : ℝ) ^ j * 2) * y i = ((3 : ℝ) ^ a / (2 : ℝ) ^ j * y i) / 2 := by
          ring
        rw [h1]
        linarith
    · refine ⟨a + 1, by omega, ?_, ?_⟩
      · rw [show i + (j + 1) = i + j + 1 by omega, htri, pow_succ (3 : ℝ), pow_succ (2 : ℝ)]
        have h1 : (3 : ℝ) ^ a * 3 / ((2 : ℝ) ^ j * 2) * y i =
            (3 * ((3 : ℝ) ^ a / (2 : ℝ) ^ j * y i)) / 2 := by ring
        rw [h1]
        linarith
      · rw [show i + (j + 1) = i + j + 1 by omega, htri, pow_succ (3 : ℝ), pow_succ (2 : ℝ),
          pow_succ (3 / 2 : ℝ)]
        have h1 : (3 : ℝ) ^ a * 3 / ((2 : ℝ) ^ j * 2) * y i =
            (3 * ((3 : ℝ) ^ a / (2 : ℝ) ^ j * y i)) / 2 := by ring
        rw [h1]
        linarith

private lemma two_pow_ne_three_pow {j a : ℕ} (hj : 1 ≤ j) : 2 ^ j ≠ 3 ^ a := by
  intro h
  have hev : (2 ^ j) % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ]
    omega
  have hodd : (3 ^ a) % 2 = 1 := by
    clear h
    induction a with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  omega

private lemma ratio_upper_gap {J j a : ℕ} (hJ : 2 ≤ J) (hj1 : 1 ≤ j) (hjJ : j ≤ J)
    (ha : a ≤ j) (hgt : 2 ^ j < 3 ^ a) :
    1 + 1 / (J : ℝ) ^ 15 ≤ (3 : ℝ) ^ a / (2 : ℝ) ^ j := by
  by_cases hj2 : j = 1
  · subst hj2
    have ha1 : a = 1 := by
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · norm_num at hgt
      · rfl
    subst ha1
    have hJ15 : (2 : ℝ) ≤ (J : ℝ) ^ 15 := by
      have h1 : (2 : ℝ) ^ 15 ≤ (J : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hJ) 15
      norm_num at h1
      linarith
    have hinv : 1 / (J : ℝ) ^ 15 ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    norm_num
    rw [one_div] at hinv
    linarith
  · have hj_ge2 : 2 ≤ j := by omega
    have hmax : max |(j : ℤ)| |(a : ℤ)| = (j : ℤ) := by
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      exact max_eq_left (by exact_mod_cast ha)
    have hrhin := Collatz.P.S0035 0 (-(j : ℤ)) (a : ℤ)
      (by rw [abs_neg, hmax]; exact_mod_cast hj_ge2)
    rw [abs_neg, hmax] at hrhin
    push_cast at hrhin
    have hlog_pos : (0 : ℝ) < (a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
      have hgt_r : (2 : ℝ) ^ j < (3 : ℝ) ^ a := by exact_mod_cast hgt
      have hl := Real.log_lt_log (by positivity) hgt_r
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    have habs : |(0 : ℝ) + -(j : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3| =
        (a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
      rw [show (0 : ℝ) + -(j : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3 =
          (a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 by ring]
      exact abs_of_pos hlog_pos
    rw [habs] at hrhin
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
    have hjJ_r : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    have hrpow1 : (J : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (j : ℝ) ^ (-(133 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hj_pos hjJ_r (by norm_num)
    have hrpow2 : ((J : ℝ) ^ (15 : ℕ))⁻¹ ≤ (J : ℝ) ^ (-(133 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast (J : ℝ) 15, ← Real.rpow_neg hJ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hJ_ge1 (by norm_num)
    have hlog_le : Real.log ((3 : ℝ) ^ a / (2 : ℝ) ^ j) ≤ (3 : ℝ) ^ a / (2 : ℝ) ^ j - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : Real.log ((3 : ℝ) ^ a / (2 : ℝ) ^ j) =
        (a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [one_div]
    linarith

private lemma ratio_lower_gap {J j a : ℕ} (hJ : 2 ≤ J) (hj1 : 1 ≤ j) (hjJ : j ≤ J)
    (ha : a ≤ j) (hlt : 3 ^ a < 2 ^ j) :
    2 / (J : ℝ) ^ 15 ≤ 1 - (3 : ℝ) ^ a / (2 : ℝ) ^ j := by
  by_cases hJ2 : J = 2
  · subst hJ2
    have hcases : (j = 1 ∧ a = 0) ∨ (j = 2 ∧ a = 0) ∨ (j = 2 ∧ a = 1) := by
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl
      · have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · norm_num at hlt
      · have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · norm_num at hlt
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · have hJ3 : 3 ≤ J := by omega
    by_cases hj2 : j = 1
    · subst hj2
      have ha0 : a = 0 := by
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl
        · rfl
        · norm_num at hlt
      subst ha0
      have hJ15 : (4 : ℝ) ≤ (J : ℝ) ^ 15 := by
        have h1 : (3 : ℝ) ^ 15 ≤ (J : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hJ3) 15
        norm_num at h1
        linarith
      have hdiv : 2 / (J : ℝ) ^ 15 ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      norm_num
      linarith
    · have hj_ge2 : 2 ≤ j := by omega
      have hmax : max |(j : ℤ)| |-(a : ℤ)| = (j : ℤ) := by
        rw [abs_neg, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        exact max_eq_left (by exact_mod_cast ha)
      have hrhin := Collatz.P.S0035 0 (j : ℤ) (-(a : ℤ))
        (by rw [hmax]; exact_mod_cast hj_ge2)
      rw [hmax] at hrhin
      push_cast at hrhin
      set d : ℝ := (j : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 with hd_def
      have hd_pos : (0 : ℝ) < d := by
        have hlt_r : (3 : ℝ) ^ a < (2 : ℝ) ^ j := by exact_mod_cast hlt
        have hl := Real.log_lt_log (by positivity) hlt_r
        rw [Real.log_pow, Real.log_pow] at hl
        linarith
      have habs : |(0 : ℝ) + (j : ℝ) * Real.log 2 + -(a : ℝ) * Real.log 3| = d := by
        rw [show (0 : ℝ) + (j : ℝ) * Real.log 2 + -(a : ℝ) * Real.log 3 = d by rw [hd_def]; ring]
        exact abs_of_pos hd_pos
      rw [habs] at hrhin
      have hexp_eq : (3 : ℝ) ^ a / (2 : ℝ) ^ j = Real.exp (-d) := by
        rw [hd_def, neg_sub]
        have hlog : Real.log ((3 : ℝ) ^ a / (2 : ℝ) ^ j) =
            (a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        rw [← hlog, Real.exp_log (by positivity)]
      rw [hexp_eq]
      have h1_sub : d / (1 + d) ≤ 1 - Real.exp (-d) := by
        have hadd : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
        have hinv : Real.exp (-d) ≤ (1 + d)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) hadd
        have hsub : 1 - (1 + d)⁻¹ = d / (1 + d) := by
          field_simp [show (1 : ℝ) + d ≠ 0 by linarith]
          ring
        linarith
      have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
      have hJ_ge3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ3
      have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by linarith
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hjJ_r : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
      have hd_ge : (J : ℝ) ^ (-(27 / 2 : ℝ)) ≤ d := by
        have h1 : (J : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (j : ℝ) ^ (-(133 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hj_pos hjJ_r (by norm_num)
        have h2 : (J : ℝ) ^ (-(27 / 2 : ℝ)) ≤ (J : ℝ) ^ (-(133 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hJ_ge1 (by norm_num)
        linarith
      by_cases hd1 : d ≤ 1
      · have hhalf : d / 2 ≤ d / (1 + d) :=
          div_le_div_of_nonneg_left hd_pos.le (by linarith) (by linarith)
        have hJ32 : (4 : ℝ) ≤ (J : ℝ) ^ (3 / 2 : ℝ) := by
          have hsq : (16 : ℝ) ≤ ((J : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hJ_pos.le]
            norm_num
            have h3 : (3 : ℝ) ^ 3 ≤ (J : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hJ_ge3 3
            norm_num at h3
            linarith
          have hnn : (0 : ℝ) ≤ (J : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hJ_pos.le _
          nlinarith
        have h2J15 : 2 / (J : ℝ) ^ 15 ≤ (J : ℝ) ^ (-(27 / 2 : ℝ)) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hmul : (J : ℝ) ^ (-(27 / 2 : ℝ)) * (J : ℝ) ^ 15 = (J : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (J : ℝ) 15, ← Real.rpow_add hJ_pos]
            norm_num
          linarith
        linarith
      · have hge_half : (1 / 2 : ℝ) ≤ d / (1 + d) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        have hJ15 : (4 : ℝ) ≤ (J : ℝ) ^ 15 := by
          have h1 : (3 : ℝ) ^ 15 ≤ (J : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) hJ_ge3 15
          norm_num at h1
          linarith
        have hdiv : 2 / (J : ℝ) ^ 15 ≤ (1 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith

end Collatz.P.S0255Aux

open Collatz.P.S0255Aux in
theorem Collatz.P.S0255 : Collatz.S.S0255 := by
  intro y hstep hdiv J hJ
  obtain ⟨i0, hi0⟩ := hdiv (max 1 ((J : ℝ) ^ 15 * (3 / 2 : ℝ) ^ J))
  refine ⟨i0, ?_⟩
  intro i j hi hj1 hjJ
  have hy_gt : max 1 ((J : ℝ) ^ 15 * (3 / 2 : ℝ) ^ J) < y i := hi0 i hi
  have hy_pos : (0 : ℝ) < y i := lt_of_lt_of_le (by norm_num) (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy_gt))
  have hy_big : (J : ℝ) ^ 15 * (3 / 2 : ℝ) ^ J < y i := lt_of_le_of_lt (le_max_right _ _) hy_gt
  obtain ⟨a, ha, hlo, hhi⟩ := step_bounds hstep i j
  have hne : 2 ^ j ≠ 3 ^ a := two_pow_ne_three_pow hj1
  have hJ15_pos : (0 : ℝ) < (J : ℝ) ^ 15 := by
    have : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    positivity
  rcases Nat.lt_or_gt_of_ne hne with hgt | hlt
  · left
    have hgap := ratio_upper_gap hJ hj1 hjJ ha hgt
    have hmul := mul_le_mul_of_nonneg_right hgap hy_pos.le
    have hyj : (1 + 1 / (J : ℝ) ^ 15) * y i ≤ y (i + j) := hmul.trans hlo
    have hmulJ := mul_le_mul_of_nonneg_left hyj hJ15_pos.le
    have hL : (J : ℝ) ^ 15 * ((1 + 1 / (J : ℝ) ^ 15) * y i) = ((J : ℝ) ^ 15 + 1) * y i := by
      field_simp [hJ15_pos.ne']
    linarith
  · right
    have hgap := ratio_lower_gap hJ hj1 hjJ ha hlt
    have herr_pow : (3 / 2 : ℝ) ^ j - 1 ≤ (3 / 2 : ℝ) ^ J := by
      have h1 : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
      linarith
    have herr_lt : (3 / 2 : ℝ) ^ J < y i / (J : ℝ) ^ 15 := by
      rw [lt_div_iff₀ hJ15_pos]
      linarith
    have hratio : (3 : ℝ) ^ a / (2 : ℝ) ^ j * y i ≤ (1 - 2 / (J : ℝ) ^ 15) * y i :=
      mul_le_mul_of_nonneg_right (by linarith) hy_pos.le
    have hyj : y (i + j) ≤ (1 - 1 / (J : ℝ) ^ 15) * y i := by
      have hsum : (1 - 2 / (J : ℝ) ^ 15) * y i + y i / (J : ℝ) ^ 15 =
          (1 - 1 / (J : ℝ) ^ 15) * y i := by
        field_simp [hJ15_pos.ne']
        ring
      linarith
    have hmulJ := mul_le_mul_of_nonneg_left hyj hJ15_pos.le
    have hR : (J : ℝ) ^ 15 * ((1 - 1 / (J : ℝ) ^ 15) * y i) = ((J : ℝ) ^ 15 - 1) * y i := by
      field_simp [hJ15_pos.ne']
    linarith
