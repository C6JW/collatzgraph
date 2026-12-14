import Collatz.S.S0348
import Collatz.P.S0225

namespace Collatz.P

open Real Finset

private lemma s0348_p_ge : (147 : ℝ) / 233 ≤ Collatz.P.S0223Aux.Critical.p := by
  have hpow : (3 : ℝ) ^ (147 : ℕ) ≤ (2 : ℝ) ^ (233 : ℕ) := by norm_num
  have hlog : logb 2 ((3 : ℝ) ^ (147 : ℕ)) ≤ logb 2 ((2 : ℝ) ^ (233 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hdelta : Collatz.P.S0223Aux.Critical.delta ≤ (233 : ℝ) / 147 := by
    unfold Collatz.P.S0223Aux.Critical.delta
    linarith
  have hdpos : 0 < Collatz.P.S0223Aux.Critical.delta := by
    linarith [Collatz.P.S0223Aux.Critical.dd.1]
  unfold Collatz.P.S0223Aux.Critical.p
  rw [show (147 : ℝ) / 233 = ((233 : ℝ) / 147)⁻¹ by norm_num]
  exact inv_anti₀ hdpos hdelta

private lemma s0348_logb_68_25_le : logb 2 ((68 : ℝ) / 25) ≤ (192 : ℝ) / 133 := by
  have hpow : ((68 : ℝ) / 25) ^ (133 : ℕ) ≤ (2 : ℝ) ^ (192 : ℕ) := by norm_num
  have hlog : logb 2 (((68 : ℝ) / 25) ^ (133 : ℕ)) ≤ logb 2 ((2 : ℝ) ^ (192 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

private lemma s0348_logb_43_25_ge : (169 : ℝ) / 216 ≤ logb 2 ((43 : ℝ) / 25) := by
  have hpow : (2 : ℝ) ^ (169 : ℕ) ≤ ((43 : ℝ) / 25) ^ (216 : ℕ) := by norm_num
  have hlog : logb 2 ((2 : ℝ) ^ (169 : ℕ)) ≤ logb 2 (((43 : ℝ) / 25) ^ (216 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

private lemma s0348_entropy_le : Collatz.P.S0223Aux.Critical.entropy ≤ (19 : ℝ) / 20 := by
  set p := Collatz.P.S0223Aux.Critical.p
  set q := Collatz.P.S0223Aux.Critical.q
  have hp : 0 < p := Collatz.P.S0223Aux.Critical.pp
  have hq : 0 < q := Collatz.P.S0223Aux.Critical.qp
  have hpq : p + q = 1 := Collatz.P.S0223Aux.Critical.pq
  set a : ℝ := 43 / 68
  set b : ℝ := 25 / 68
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a + b = 1 := by norm_num [a, b]
  have h1 : p * Real.log (a / p) ≤ a - p := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hp)) hp.le
    rwa [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at t
  have h2 : q * Real.log (b / q) ≤ b - q := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hq)) hq.le
    rwa [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at t
  rw [Real.log_div ha.ne' hp.ne'] at h1
  rw [Real.log_div hb.ne' hq.ne'] at h2
  have hgibbs_log : -(p * Real.log p + q * Real.log q) ≤ -(p * Real.log a + q * Real.log b) := by
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgibbs : Collatz.P.S0223Aux.Critical.entropy ≤ -(p * logb 2 a + q * logb 2 b) := by
    unfold Collatz.P.S0223Aux.Critical.entropy logb
    change -(p * (Real.log p / Real.log 2) + q * (Real.log q / Real.log 2)) ≤
      -(p * (Real.log a / Real.log 2) + q * (Real.log b / Real.log 2))
    have hlhs : -(p * (Real.log p / Real.log 2) + q * (Real.log q / Real.log 2)) =
        -(p * Real.log p + q * Real.log q) / Real.log 2 := by ring
    have hrhs : -(p * (Real.log a / Real.log 2) + q * (Real.log b / Real.log 2)) =
        -(p * Real.log a + q * Real.log b) / Real.log 2 := by ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hgibbs_log hlog2.le
  have hrewrite : -(p * logb 2 a + q * logb 2 b) =
      logb 2 ((68 : ℝ) / 25) - p * logb 2 ((43 : ℝ) / 25) := by
    have hq_eq : q = 1 - p := by linarith
    have ha_div : a / b = (43 : ℝ) / 25 := by norm_num [a, b]
    have hb_inv : b⁻¹ = (68 : ℝ) / 25 := by norm_num [b]
    have hlog_div : logb 2 ((43 : ℝ) / 25) = logb 2 a - logb 2 b := by
      rw [← ha_div, logb_div ha.ne' hb.ne']
    have hlog_inv : logb 2 ((68 : ℝ) / 25) = -logb 2 b := by
      rw [← hb_inv, logb_inv]
    rw [hq_eq, hlog_div, hlog_inv]
    ring
  have hp_ge : (147 : ℝ) / 233 ≤ p := s0348_p_ge
  have h68 : logb 2 ((68 : ℝ) / 25) ≤ (192 : ℝ) / 133 := s0348_logb_68_25_le
  have h43 : (169 : ℝ) / 216 ≤ logb 2 ((43 : ℝ) / 25) := s0348_logb_43_25_ge
  have hmul : (147 : ℝ) / 233 * ((169 : ℝ) / 216) ≤ p * logb 2 ((43 : ℝ) / 25) :=
    mul_le_mul hp_ge h43 (by norm_num) hp.le
  linarith

theorem S0348 : Collatz.S.S0348 := by
  intro h
  refine (Collatz.P.S0225Aux.Scales.criterion 0 le_rfl (by norm_num)).mpr ?_
  intro A B
  obtain ⟨s, hs, hB⟩ := h A B
  refine ⟨s, hs, ?_⟩
  refine lt_of_lt_of_le hB (Finset.sum_le_sum ?_)
  intro X hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ X := by
      have := (hs X hX).1
      omega
    exact_mod_cast this
  have hexp : -(19 : ℝ) / 20 ≤ -Collatz.P.S0223Aux.Critical.entropy := by
    linarith [s0348_entropy_le]
  have hrpow : (X : ℝ) ^ (-(19 : ℝ) / 20) ≤ (X : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy) :=
    rpow_le_rpow_of_exponent_le hX1 hexp
  simpa [Collatz.P.S0225Aux.Scales.term] using hrpow

end Collatz.P
