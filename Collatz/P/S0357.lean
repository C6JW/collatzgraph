import Collatz.S.S0357
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Collatz.P.S0357Aux

private lemma log_le_four_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private lemma nat_log_two_le_two_log (k : ℕ) (hk : 1 ≤ k) :
    (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 k)]

theorem main : Collatz.S.S0357 := by
  intro h205
  obtain ⟨C, hC⟩ := h205
  refine ⟨(81 * C) ^ 2, ?_⟩
  intro n k hn h32 hmin hsw
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hq : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hk1r (by norm_num)
  have hlog := log_le_four_rpow hkpos
  have hnatlog := nat_log_two_le_two_log k hk1
  have hle : (k : ℝ) ≤ (C : ℝ) *
      ((((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℝ) + 1) *
      ((Nat.log 2 k : ℝ) + 1) := by
    exact_mod_cast hC n k hn h32 hmin
  have hm1 : (((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℝ) + 1 ≤
      9 * (k : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hnl1 : (Nat.log 2 k : ℝ) + 1 ≤ 9 * (k : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hprod : (k : ℝ) ≤ (C : ℝ) * (9 * (k : ℝ) ^ ((1 : ℝ) / 4)) * (9 * (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    have h1 : 0 ≤ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℝ) + 1 := by positivity
    have h2 : 0 ≤ (Nat.log 2 k : ℝ) + 1 := by positivity
    have h3 : ((((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card : ℝ) + 1) *
        ((Nat.log 2 k : ℝ) + 1) ≤
        (9 * (k : ℝ) ^ ((1 : ℝ) / 4)) * (9 * (k : ℝ) ^ ((1 : ℝ) / 4)) :=
      mul_le_mul hm1 hnl1 h2 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) C)
    linarith
  have hhalf : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hkpos]; norm_num
  have hk_eq : (k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hkpos]; norm_num
  have hhalf_pos : 0 < (k : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hkpos _
  have hsqrt : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ 81 * (C : ℝ) := by
    have h5 : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤
        81 * (C : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have : (C : ℝ) * (9 * (k : ℝ) ^ ((1 : ℝ) / 4)) * (9 * (k : ℝ) ^ ((1 : ℝ) / 4)) =
          81 * (C : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      rw [this, hhalf] at hprod
      linarith
    exact le_of_mul_le_mul_right h5 hhalf_pos
  have hkr : (k : ℝ) ≤ ((81 * C) ^ 2 : ℕ) := by
    have h6 : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) ≤
        (81 * (C : ℝ)) * (81 * (C : ℝ)) :=
      mul_le_mul hsqrt hsqrt hhalf_pos.le (by positivity)
    rw [← hk_eq] at h6
    push_cast
    linarith
  exact_mod_cast hkr

end Collatz.P.S0357Aux

theorem Collatz.P.S0357 : Collatz.S.S0357 := Collatz.P.S0357Aux.main
