import Collatz.S.S0420
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.P.S0420Aux

open Collatz Real

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
  linarith

private lemma logb_three_bounds : (19 / 12 : ℝ) ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 65 / 41 := by
  have hlo := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : (0 : ℝ) < 2 ^ 19) (by norm_num : (2 : ℝ) ^ 19 ≤ 3 ^ 12)
  have hhi := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : (0 : ℝ) < 3 ^ 41) (by norm_num : (3 : ℝ) ^ 41 ≤ 2 ^ 65)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlo
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hhi
  norm_num at hlo hhi
  constructor <;> linarith

private lemma logb_two_mul_le {a : ℕ} (ha : 10781274 ≤ a) :
    Real.logb 2 (2 * (a : ℝ)) ≤ 22 + (a : ℝ) / 4194304 := by
  have ha_real : (10781274 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ht_ge : (1 : ℝ) ≤ 2 * (a : ℝ) / (2 : ℝ) ^ 24 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsplit : 2 * (a : ℝ) = (2 : ℝ) ^ 24 * (2 * (a : ℝ) / (2 : ℝ) ^ 24) := by ring
  rw [hsplit, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog_nn : 0 ≤ Real.log (2 * (a : ℝ) / (2 : ℝ) ^ 24) := Real.log_nonneg ht_ge
  have hlog_ub : Real.log (2 * (a : ℝ) / (2 : ℝ) ^ 24) ≤ 2 * (a : ℝ) / (2 : ℝ) ^ 24 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hdiv : Real.logb 2 (2 * (a : ℝ) / (2 : ℝ) ^ 24) ≤ 2 * (2 * (a : ℝ) / (2 : ℝ) ^ 24 - 1) := by
    unfold Real.logb
    have h1 : Real.log (2 * (a : ℝ) / (2 : ℝ) ^ 24) / Real.log 2 ≤
        Real.log (2 * (a : ℝ) / (2 : ℝ) ^ 24) / (1 / 2) :=
      div_le_div_of_nonneg_left hlog_nn (by norm_num) log_two_ge_half
    linarith
  norm_num at hdiv ⊢
  linarith

end Collatz.P.S0420Aux

open Collatz Real Collatz.P.S0420Aux in
theorem Collatz.P.S0420 : Collatz.S.S0420 := by
  intro h417 h293 h008 h007 h418 n k hn hlt hnd hsw
  set a := oddCount T n k
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [a, oddCount] at hlt
  have hn_pos : 0 < n := by omega
  have h007_k := h007 n k hn_pos hnd
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    change 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a at h007_k
    rw [ha0, pow_zero, pow_zero, mul_one] at h007_k
    have : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
    omega
  have hk_le_2a : k ≤ 2 * a := by
    have h4 : (3 * n + 1) ^ a ≤ (4 * n) ^ a := Nat.pow_le_pow_left (by omega) a
    have hmul : 2 ^ k * n ^ a ≤ 2 ^ (2 * a) * n ^ a := by
      calc
        2 ^ k * n ^ a ≤ (3 * n + 1) ^ a := h007_k
        _ ≤ (4 * n) ^ a := h4
        _ = 2 ^ (2 * a) * n ^ a := by rw [mul_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    have hpow : 2 ^ k ≤ 2 ^ (2 * a) := Nat.le_of_mul_le_mul_right hmul (by positivity)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hn_lt_k15 : n < k ^ 15 := by
    by_contra hge
    have h1 : k ^ 15 ≤ n := by omega
    obtain ⟨j, hj, hdrop⟩ := h008 n k hn hk_pos h1 hlt
    have := hnd j hj
    omega
  have ha_lt : a < 10781274 := by
    by_contra hge
    have ha_ge : 10781274 ≤ a := by omega
    have h418_nk := h418 n k
    set δ := Real.logb 2 3
    have hδ_lo : (19 / 12 : ℝ) ≤ δ := logb_three_bounds.1
    have hδ_hi : δ ≤ 65 / 41 := logb_three_bounds.2
    have hδ_ge1 : (1 : ℝ) ≤ δ := by linarith
    have hsw_pow : δ ^ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) ≤ δ ^ 20 :=
      pow_le_pow_right₀ hδ_ge1 (by omega)
    have hδ20_le : δ ^ 20 ≤ (65 / 41 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by linarith) hδ_hi 20
    have h65_le : (65 / 41 : ℝ) ^ 20 ≤ 10100 := by norm_num
    have hn1_le : n + 1 ≤ (2 * a) ^ 15 := by
      have hk15 : k ^ 15 ≤ (2 * a) ^ 15 := Nat.pow_le_pow_left hk_le_2a 15
      omega
    have hlog_n : Real.logb 2 ((n : ℝ) + 1) ≤ 15 * Real.logb 2 (2 * (a : ℝ)) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (by exact_mod_cast hn1_le : (n : ℝ) + 1 ≤ (2 * (a : ℝ)) ^ 15)
      rw [Real.logb_pow] at h1
      simpa using h1
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog_2a := logb_two_mul_le ha_ge
    have ha_real : (10781274 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
    have hLHS : (7 / 12 : ℝ) * (a : ℝ) ≤ (δ - 1) * (a : ℝ) := by
      have : (7 / 12 : ℝ) ≤ δ - 1 := by linarith
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg a)
    have hRHS : (δ ^ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) - 1) *
        Real.logb 2 ((n : ℝ) + 1) ≤ 10099 * (15 * (22 + (a : ℝ) / 4194304)) := by
      have hcoef : δ ^ (((Finset.range k).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) - 1 ≤ 10099 := by linarith
      calc
        _ ≤ 10099 * Real.logb 2 ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hcoef hlog_nn
        _ ≤ 10099 * (15 * Real.logb 2 (2 * (a : ℝ))) := mul_le_mul_of_nonneg_left hlog_n (by norm_num)
        _ ≤ 10099 * (15 * (22 + (a : ℝ) / 4194304)) := by linarith
    change (δ - 1) * (a : ℝ) ≤ _ at h418_nk
    linarith
  have hn_lt : n < 1500000000 := by
    have hcf := h293 a k ha_lt hlt
    have hcf_real : (3 : ℝ) ^ a * 70000001 ≤ (2 : ℝ) ^ k * 70000000 := by exact_mod_cast hcf
    have hlog_cf : Real.log ((70000001 : ℝ) / 70000000) ≤ (k : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 := by
      have hdiv : (70000001 : ℝ) / 70000000 ≤ (2 : ℝ) ^ k / (3 : ℝ) ^ a := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have h1 := Real.log_le_log (by norm_num) hdiv
      rw [Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at h1
      rw [Real.log_div (by norm_num) (by norm_num)]
      exact h1
    have hlog_lb : (1 / 70000001 : ℝ) ≤ Real.log ((70000001 : ℝ) / 70000000) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 70000000 / 70000001)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    have h417_nk := h417 n k n hn_pos hn_pos (hnd k le_rfl) (fun i hi _ => hnd i (by omega))
    have hcard_le : ((((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1 : ℕ) : ℝ) ≤ 20 := by
      exact_mod_cast Nat.add_le_add_right hsw 1
    have hdiv_ub : ((((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 20 / (n : ℝ) :=
      div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg n)
    have hlt_n : (1 / 70000001 : ℝ) < 20 / (n : ℝ) := by linarith
    have hn_real : (n : ℝ) < 20 * 70000001 := by
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      rw [div_lt_div_iff₀ (by norm_num) hn_rpos] at hlt_n
      linarith
    have hn_nat : n < 20 * 70000001 := by exact_mod_cast hn_real
    omega
  exact ⟨hn_lt, ha_lt⟩
