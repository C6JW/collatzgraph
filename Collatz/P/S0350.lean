import Collatz.S.S0350
import Collatz.P.S0240
import Collatz.P.S0131
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P

open BigOperators

private theorem r_bound (ρ : ℕ) (hmin : ∀ j, ρ ≤ T^[j] ρ) (hρ : 2 ≤ ρ) (k : ℕ) :
    (2 : ℝ) ^ k * (T^[k] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ k) ≤
      (ρ : ℝ) * Real.exp (∑ t ∈ Finset.range k, 1 / (3 * (T^[t] ρ : ℝ))) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
    set x := T^[k] ρ with hx_def
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have : ρ ≤ x := hmin k
      exact_mod_cast (by omega : 0 < x)
    have h3ne : (3 : ℝ) ^ oddCount T ρ k ≠ 0 := by positivity
    have hstep : (2 : ℝ) ^ (k + 1) * (T^[k + 1] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ (k + 1)) ≤
        ((2 : ℝ) ^ k * (T^[k] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ k)) * (1 + 1 / (3 * (x : ℝ))) := by
      have hodd : oddCount T ρ (k + 1) = oddCount T ρ k + x % 2 := by
        simp only [oddCount, hx_def]
      rw [Function.iterate_succ_apply', hodd]
      by_cases hpar : x % 2 = 0
      · have hT : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by
          have : 2 * T x = x := by simp only [T, hpar, ↓reduceIte]; omega
          exact_mod_cast this
        rw [hpar, add_zero, pow_succ]
        have heq : (2 : ℝ) ^ k * 2 * (T x : ℝ) / (3 : ℝ) ^ oddCount T ρ k =
            (2 : ℝ) ^ k * (x : ℝ) / (3 : ℝ) ^ oddCount T ρ k := by
          linear_combination (2 : ℝ) ^ k / (3 : ℝ) ^ oddCount T ρ k * hT
        rw [heq]
        exact le_mul_of_one_le_right (by positivity) (by linarith [show (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) by positivity])
      · have h1 : x % 2 = 1 := by omega
        have hT : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
          have : 2 * T x = 3 * x + 1 := by simp only [T, hpar, ↓reduceIte]; omega
          exact_mod_cast this
        rw [h1, pow_succ, pow_succ]
        have heq : (2 : ℝ) ^ k * 2 * (T x : ℝ) / ((3 : ℝ) ^ oddCount T ρ k * 3) =
            ((2 : ℝ) ^ k * (x : ℝ) / (3 : ℝ) ^ oddCount T ρ k) * (1 + 1 / (3 * (x : ℝ))) := by
          field_simp [h3ne, hx_pos.ne']
          linarith
        rw [heq]
    calc (2 : ℝ) ^ (k + 1) * (T^[k + 1] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ (k + 1))
        ≤ ((2 : ℝ) ^ k * (T^[k] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ k)) * (1 + 1 / (3 * (x : ℝ))) := hstep
      _ ≤ ((2 : ℝ) ^ k * (T^[k] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ k)) * Real.exp (1 / (3 * (x : ℝ))) := by
        gcongr
        linarith [Real.add_one_le_exp (1 / (3 * (x : ℝ)))]
      _ ≤ _ := by gcongr

private theorem exp_one_div_two_le (r : ℕ) (hr : 0 < r) :
    Real.exp (1 / (2 * (r : ℝ))) ≤ 1 + 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : 1 - 1 / (2 * (r : ℝ)) ≤ Real.exp (-(1 / (2 * (r : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (2 * (r : ℝ))))]
  have hden : 0 < 1 - 1 / (2 * (r : ℝ)) := by
    have : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have h3 : Real.exp (1 / (2 * (r : ℝ))) ≤ (1 - 1 / (2 * (r : ℝ)))⁻¹ := by
    rw [← inv_inv (Real.exp (1 / (2 * (r : ℝ)))), ← Real.exp_neg]
    exact inv_anti₀ hden h2
  have h4 : (1 - 1 / (2 * (r : ℝ)))⁻¹ ≤ 1 + 1 / (r : ℝ) := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    have hcalc : (1 + 1 / (r : ℝ)) * (1 - 1 / (2 * (r : ℝ))) - 1 =
        ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2) := by
      field_simp [hr_pos.ne']
      ring
    have hnn : 0 ≤ ((r : ℝ) - 1) / (2 * (r : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  exact h3.trans h4

private theorem thirty_two_le_pow60 : (32 : ℝ) ≤ (16 / 15 : ℝ) ^ 60 := by
  have h12 : (2 : ℝ) ≤ (16 / 15 : ℝ) ^ 12 := by norm_num
  calc (32 : ℝ) = 2 ^ 5 := by norm_num
    _ ≤ ((16 / 15 : ℝ) ^ 12) ^ 5 := pow_le_pow_left₀ (by norm_num) h12 5
    _ = (16 / 15 : ℝ) ^ 60 := by ring

set_option linter.constructorNameAsVariable false in
private theorem decay_bound (r ρ m : ℕ) (hr : 0 < r) (hC : (1024 * r) ^ 60 ≤ ρ)
    (hm_lt : ρ < 32 ^ (m + 1)) :
    (15 / 16 : ℝ) ^ m < (16 / 15 : ℝ) / (1024 * (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h32_le := thirty_two_le_pow60
  have hpow60 : ((1024 : ℝ) * (r : ℝ)) ^ 60 < ((16 / 15 : ℝ) ^ (m + 1)) ^ 60 := by
    have h1 : ((1024 : ℝ) * (r : ℝ)) ^ 60 ≤ (ρ : ℝ) := by
      have h1c : (((1024 * r) ^ 60 : ℕ) : ℝ) ≤ (ρ : ℝ) := Nat.cast_le.mpr hC
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h1c
    have h2 : (ρ : ℝ) < (32 : ℝ) ^ (m + 1) := by
      have h2c : (ρ : ℝ) < ((32 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hm_lt
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2c
    have h3 : (32 : ℝ) ^ (m + 1) ≤ ((16 / 15 : ℝ) ^ 60) ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) h32_le (m + 1)
    rw [← pow_mul, mul_comm 60 (m + 1), pow_mul] at h3
    calc ((1024 : ℝ) * (r : ℝ)) ^ 60 ≤ (ρ : ℝ) := h1
      _ < (32 : ℝ) ^ (m + 1) := h2
      _ ≤ ((16 / 15 : ℝ) ^ (m + 1)) ^ 60 := h3
  have h1615 : (1024 : ℝ) * (r : ℝ) < (16 / 15 : ℝ) ^ (m + 1) :=
    lt_of_not_ge fun hle => hpow60.not_ge (pow_le_pow_left₀ (by positivity) hle 60)
  have heq : (15 / 16 : ℝ) ^ m = (16 / 15 : ℝ) / (16 / 15 : ℝ) ^ (m + 1) := by
    rw [pow_succ, show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, inv_pow]
    field_simp
  rw [heq]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) h1615

private theorem s0350_aux (r ρ : ℕ) (hr : 0 < r) (hρ : 2 ≤ ρ)
    (hC : (1024 * r) ^ 60 ≤ ρ)
    (hu : ∀ B : ℕ, ∃ j, B < T^[j] ρ) (hmin : ∀ j, ρ ≤ T^[j] ρ) (N : ℕ) :
    (r : ℝ) * ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t) ≤
      4 * (ρ : ℝ) + r := by
  obtain ⟨m, hm_le, hm_lt⟩ : ∃ m, 32 ^ m ≤ ρ ∧ ρ < 32 ^ (m + 1) :=
    ⟨Nat.log 32 ρ, Nat.pow_log_le_self 32 (by omega), Nat.lt_pow_succ_log_self (by decide) ρ⟩
  have hS0131 := Collatz.P.S0131 ρ (by omega) hu m N (fun t => hm_le.trans (hmin t))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1516 := decay_bound r ρ m hr hC hm_lt
  have hsum_bound : ∑ t ∈ Finset.range N, 1 / (3 * (T^[t] ρ : ℝ)) ≤ 1 / (2 * (r : ℝ)) := by
    have hmul : ∑ t ∈ Finset.range N, 1 / (3 * (T^[t] ρ : ℝ)) =
        (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] ρ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hmul]
    have h1 : (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] ρ : ℝ) ≤
        (1 / 3 : ℝ) * (1440 * (15 / 16 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hS0131 (by norm_num)
    have h2 : (1 / 3 : ℝ) * (1440 * (15 / 16 : ℝ) ^ m) ≤
        (1 / 3 : ℝ) * (1440 * ((16 / 15 : ℝ) / (1024 * (r : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1516.le (by norm_num)) (by norm_num)
    have h3 : (1 / 3 : ℝ) * (1440 * ((16 / 15 : ℝ) / (1024 * (r : ℝ)))) = 1 / (2 * (r : ℝ)) := by ring
    exact h1.trans (h2.trans_eq h3)
  have hexp_bound : Real.exp (∑ t ∈ Finset.range N, 1 / (3 * (T^[t] ρ : ℝ))) ≤ 1 + 1 / (r : ℝ) :=
    (Real.exp_le_exp.mpr hsum_bound).trans (exp_one_div_two_le r hr)
  have hRN : (2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N) ≤ (ρ : ℝ) * (1 + 1 / (r : ℝ)) :=
    (r_bound ρ hmin hρ N).trans (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
  have h240 := Collatz.P.S0240 ρ N
  have htail : (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) ≤ 2 := by
    have hTρ : (ρ : ℝ) ≤ (T^[N] ρ : ℝ) := by exact_mod_cast hmin N
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
    have hT_pos : (0 : ℝ) < (T^[N] ρ : ℝ) := by linarith
    have heq : (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) =
        ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) / (T^[N] ρ : ℝ) := by
      field_simp [hT_pos.ne']
    rw [heq]
    calc ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) / (T^[N] ρ : ℝ)
        ≤ ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) / (ρ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hρ_pos hTρ
      _ ≤ (ρ : ℝ) * (1 + 1 / (r : ℝ)) / (ρ : ℝ) := div_le_div_of_nonneg_right hRN (by positivity)
      _ = 1 + 1 / (r : ℝ) := by field_simp [hρ_pos.ne']
      _ ≤ 2 := by
        have : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)
        linarith
  have hsum_le : ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t) ≤
      4 * (ρ : ℝ) / (r : ℝ) + 1 := by
    have h4R : (2 : ℝ) ^ N * (4 * (T^[N] ρ : ℝ) + 1) / (3 : ℝ) ^ (oddCount T ρ N) =
        4 * ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) +
          (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) := by ring
    rw [h4R] at h240
    have h4RN : 4 * ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) ≤
        4 * (ρ : ℝ) + 4 * (ρ : ℝ) / (r : ℝ) := by
      have : 4 * ((ρ : ℝ) * (1 + 1 / (r : ℝ))) = 4 * (ρ : ℝ) + 4 * (ρ : ℝ) / (r : ℝ) := by ring
      linarith
    linarith
  calc (r : ℝ) * ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t)
      ≤ (r : ℝ) * (4 * (ρ : ℝ) / (r : ℝ) + 1) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * (ρ : ℝ) + (r : ℝ) := by field_simp [hr_pos.ne']

theorem S0350 : Collatz.S.S0350 := by
  refine ⟨1024 ^ 60, fun r hr ρ hρ hC hu hmin N => ?_⟩
  exact s0350_aux r ρ hr hρ (by rw [mul_pow]; exact hC) hu hmin N

end Collatz.P
