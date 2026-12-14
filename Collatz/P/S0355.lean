import Collatz.S.S0355
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Collatz.P.S0355Aux

private lemma logb_two_three_bounds : (3 : ℝ) / 2 ≤ Real.logb 2 3 ∧ Real.logb 2 3 < 8 / 5 := by
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 2 ^ 3) (by norm_num : (2 : ℝ) ^ 3 ≤ 3 ^ 2)
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

private lemma two_log_eight_fifths_lt_one : 2 * Real.log ((8 : ℝ) / 5) < 1 := by
  have h : 2 * Real.log ((8 : ℝ) / 5) = Real.log (((8 : ℝ) / 5) ^ 2) := by
    rw [Real.log_pow]; ring
  rw [h, Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  have h2 : δ * Real.log x ≤ x ^ δ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / δ by positivity)
  rw [← mul_assoc, one_div_mul_cancel hδ.ne', one_mul] at h3
  exact h3

theorem main : Collatz.S.S0355 := by
  intro h333 h0008 h0007
  obtain ⟨β, C, hβ0, hβlt, h333⟩ := h333
  set γ : ℝ := 2 * Real.log ((8 : ℝ) / 5)
  have hγ : γ < 1 := two_log_eight_fifths_lt_one
  set δ : ℝ := (1 - γ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set Cpos : ℝ := max C 0
  have hCpos : 0 ≤ Cpos := le_max_right C 0
  set M : ℝ := Cpos * (8 / 5) * (30 / δ)
  have hM : 0 ≤ M := by positivity
  refine ⟨Nat.ceil ((4 * M) ^ (1 / δ)) + 1, ?_⟩
  intro n k hn h32 hmin hsw
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnk : n < k ^ 15 := by
    by_contra h
    obtain ⟨j, hj, hlt⟩ := h0008 n k hn hk1 (Nat.le_of_not_lt h) h32
    exact absurd (hmin j hj) (not_le_of_gt hlt)
  have h07 := h0007 n k (by omega) hmin
  have h4n : (3 * n + 1) ^ oddCount T n k ≤ 2 ^ (2 * oddCount T n k) * n ^ oddCount T n k := by
    calc (3 * n + 1) ^ oddCount T n k
        ≤ (2 ^ 2 * n) ^ oddCount T n k := Nat.pow_le_pow_left (by omega) _
      _ = (2 ^ 2) ^ oddCount T n k * n ^ oddCount T n k := Nat.mul_pow _ _ _
      _ = 2 ^ (2 * oddCount T n k) * n ^ oddCount T n k := by rw [← Nat.pow_mul]
  have h2k : 2 ^ k ≤ 2 ^ (2 * oddCount T n k) :=
    Nat.le_of_mul_le_mul_right (h07.trans h4n) (Nat.pow_pos (by omega))
  have hk2a : k ≤ 2 * oddCount T n k :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2k
  have hpre := h333 n k (by omega)
  set m := ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  have hlogb_ge := logb_two_three_bounds.1
  have hlogb_lt := logb_two_three_bounds.2
  have hβ85 : β ≤ 8 / 5 := le_of_lt (hβlt.trans hlogb_lt)
  have hlhs : (k : ℝ) / 4 ≤ (Real.logb 2 3 - 1) * (oddCount T n k : ℝ) := by
    have ha : (k : ℝ) / 2 ≤ (oddCount T n k : ℝ) := by
      have : (k : ℝ) ≤ 2 * (oddCount T n k : ℝ) := by exact_mod_cast hk2a
      linarith
    nlinarith
  have hpow : β ^ (m + 1) ≤ (8 / 5 : ℝ) * (k : ℝ) ^ γ := by
    have h2 : ((8 : ℝ) / 5) ^ m ≤ ((8 : ℝ) / 5) ^ (2 * Real.log (k : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsw.le
    have h3 : ((8 : ℝ) / 5) ^ (2 * Real.log (k : ℝ)) = (k : ℝ) ^ γ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8 / 5), Real.rpow_def_of_pos hkpos]
      congr 1; simp only [γ]; ring
    calc β ^ (m + 1) ≤ ((8 : ℝ) / 5) ^ (m + 1) := pow_le_pow_left₀ hβ0.le hβ85 (m + 1)
      _ = (8 / 5 : ℝ) * ((8 : ℝ) / 5) ^ m := pow_succ' _ _
      _ ≤ (8 / 5 : ℝ) * (k : ℝ) ^ γ := mul_le_mul_of_nonneg_left (h3 ▸ h2) (by norm_num)
  have hlogn : Real.logb 2 ((n : ℝ) + 1) ≤ (30 / δ) * (k : ℝ) ^ δ := by
    have hn1 : ((n : ℝ) + 1) ≤ (k : ℝ) ^ 15 := by exact_mod_cast hnk
    have h1 : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 ((k : ℝ) ^ 15) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hn1
    rw [Real.logb_pow] at h1
    have hlog2 := half_le_log_two
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have h2 : Real.logb 2 (k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    have h3 := log_le_inv_mul_rpow hkpos hδ
    have h4 : (15 : ℝ) * Real.logb 2 (k : ℝ) ≤ 30 * ((1 / δ) * (k : ℝ) ^ δ) := by nlinarith
    calc Real.logb 2 ((n : ℝ) + 1) ≤ 15 * Real.logb 2 (k : ℝ) := by exact_mod_cast h1
      _ ≤ 30 * ((1 / δ) * (k : ℝ) ^ δ) := h4
      _ = (30 / δ) * (k : ℝ) ^ δ := by ring
  have hlogn_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hcoeff : C * β ^ (m + 1) - 1 ≤ Cpos * ((8 / 5 : ℝ) * (k : ℝ) ^ γ) := by
    have h1 : C * β ^ (m + 1) ≤ Cpos * β ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hβ0.le _)
    have h2 : Cpos * β ^ (m + 1) ≤ Cpos * ((8 / 5 : ℝ) * (k : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left hpow hCpos
    linarith
  have hrhs : (C * β ^ (m + 1) - 1) * Real.logb 2 ((n : ℝ) + 1) ≤
      M * (k : ℝ) ^ (γ + δ) := by
    calc (C * β ^ (m + 1) - 1) * Real.logb 2 ((n : ℝ) + 1)
        ≤ (Cpos * ((8 / 5 : ℝ) * (k : ℝ) ^ γ)) * ((30 / δ) * (k : ℝ) ^ δ) :=
          mul_le_mul hcoeff hlogn hlogn_nn (by positivity)
      _ = M * ((k : ℝ) ^ γ * (k : ℝ) ^ δ) := by simp only [M]; ring
      _ = M * (k : ℝ) ^ (γ + δ) := by rw [← Real.rpow_add hkpos]
  have hcomb : (k : ℝ) ≤ 4 * M * (k : ℝ) ^ (γ + δ) := by linarith
  have hk_split : (k : ℝ) = (k : ℝ) ^ δ * (k : ℝ) ^ (γ + δ) := by
    rw [← Real.rpow_add hkpos, show δ + (γ + δ) = 1 by simp only [δ]; ring, Real.rpow_one]
  have hkd : (k : ℝ) ^ δ ≤ 4 * M := by
    have hcomb' : (k : ℝ) ^ δ * (k : ℝ) ^ (γ + δ) ≤ 4 * M * (k : ℝ) ^ (γ + δ) := by linarith
    exact le_of_mul_le_mul_right hcomb' (Real.rpow_pos_of_pos hkpos _)
  have hk_bound : (k : ℝ) ≤ (4 * M) ^ (1 / δ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hkpos.le δ) hkd (show 0 ≤ 1 / δ by positivity)
    rw [← Real.rpow_mul hkpos.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1
    exact h1
  have hceil : (k : ℝ) ≤ ((Nat.ceil ((4 * M) ^ (1 / δ)) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((4 * M) ^ (1 / δ))]
  exact_mod_cast hceil

end Collatz.P.S0355Aux

theorem Collatz.P.S0355 : Collatz.S.S0355 := Collatz.P.S0355Aux.main
