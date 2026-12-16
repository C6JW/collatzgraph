import Collatz.S.S0483

namespace Collatz.P.S0483Aux

open Collatz

lemma oddCount_le (m k : ℕ) : oddCount T m k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [oddCount]
    have : T^[k] m % 2 ≤ 1 := by omega
    omega

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [inv_eq_one_div, lt_div_iff₀ hpos] at h1
    linarith
  rwa [Real.lt_log_iff_exp_lt two_pos]

lemma logb2_3_gt : (3 / 2 : ℝ) < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num : (0 : ℝ) < 3)]
  have hsq : ((2 : ℝ) ^ ((3 / 2 : ℝ))) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [Real.rpow_pos_of_pos two_pos (3 / 2 : ℝ)]

lemma logb2_3_lt : Real.logb 2 3 < 8 / 5 := by
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num : (0 : ℝ) < 3)]
  have h5 : (3 : ℝ) ^ (5 : ℕ) < ((2 : ℝ) ^ ((8 / 5 : ℝ))) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((8 / 5 : ℝ))) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hge
  push Not at hge
  have : ((2 : ℝ) ^ ((8 / 5 : ℝ))) ^ (5 : ℕ) ≤ (3 : ℝ) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hge 5
  linarith

lemma log_logb2_3_lt : Real.log (Real.logb 2 3) < 49 / 100 := by
  have hpos : 0 < Real.logb 2 3 := by linarith [logb2_3_gt]
  rw [Real.log_lt_iff_lt_exp hpos]
  have hexp : (1 : ℝ) + 49 / 100 + (49 / 100 : ℝ) ^ 2 / 2 ≤ Real.exp (49 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 49 / 100 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  linarith [logb2_3_lt]

lemma log_le_rpow_div (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ 100 * x ^ ((1 / 100 : ℝ)) := by
  have hxpos : 0 < x := by linarith
  have hp : 0 < x ^ ((1 / 100 : ℝ)) := Real.rpow_pos_of_pos hxpos _
  have h1 : Real.log (x ^ ((1 / 100 : ℝ))) ≤ x ^ ((1 / 100 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hxpos] at h1
  linarith

end Collatz.P.S0483Aux

open Collatz Collatz.P.S0483Aux in
theorem Collatz.P.S0483 : Collatz.S.S0483 := by
  intro h418 h0035
  refine ⟨Nat.ceil ((18492 : ℝ) ^ (100 : ℕ)), ?_⟩
  intro m k e hm hlt htight hsw
  by_cases hk2 : k < 2
  · have h2r : (2 : ℝ) ≤ (18492 : ℝ) ^ (100 : ℕ) := by
      have h1 : (2 : ℝ) ≤ (18492 : ℝ) ^ (1 : ℕ) := by norm_num
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 100))
    have h2 : 2 ≤ Nat.ceil ((18492 : ℝ) ^ (100 : ℕ)) :=
      Nat.cast_le.mp (h2r.trans (Nat.le_ceil _))
    omega
  have hk_ge2 : 2 ≤ k := by omega
  set q : ℕ := oddCount T m k
  have hq_le_k : q ≤ k := oddCount_le m k
  -- First show k + e ≤ 2 * q
  have h2ke_lt : 2 ^ (k + e) < 2 ^ (2 * q + 1) := by
    have h1 : 3 * m * 2 ^ (k + e) < 2 * (3 * m) * 3 ^ q := by
      have h3m : 3 * m + 1 < 6 * m := by omega
      have h3q_pos : 0 < 3 ^ q := by positivity
      calc
        3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ q := htight
        _ < (6 * m) * 3 ^ q := Nat.mul_lt_mul_of_pos_right h3m h3q_pos
        _ = 2 * (3 * m) * 3 ^ q := by ring
    have h2 : 2 ^ (k + e) < 2 * 3 ^ q := by
      have h3m_pos : 0 < 3 * m := by omega
      have : 3 * m * 2 ^ (k + e) < 3 * m * (2 * 3 ^ q) := by linarith only [h1]
      exact Nat.lt_of_mul_lt_mul_left this
    have h3 : 3 ^ q ≤ 2 ^ (2 * q) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) q
    rw [pow_succ']
    omega
  have hke_le_2q : k + e ≤ 2 * q := by
    have hlt_exp : k + e < 2 * q + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2ke_lt
    omega
  have hke_le_2k : k + e ≤ 2 * k := by omega
  have hq_ge : k ≤ 2 * q := by omega
  -- Apply Rhin to u0 = 0, u1 = k + e, u2 = -q
  have hmax : max |(k + e : ℤ)| |(-(q : ℤ))| = (k + e : ℤ) := by
    rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast (show q ≤ k + e by omega))
  have hmax_ge2 : 2 ≤ max |(k + e : ℤ)| |(-(q : ℤ))| := by
    rw [hmax]
    exact_mod_cast (show 2 ≤ k + e by omega)
  have hrhin := h0035 0 (k + e : ℤ) (-(q : ℤ)) hmax_ge2
  rw [hmax] at hrhin
  -- Upper bound |(k+e) log 2 - q log 3| ≤ 1 / (3 * m)
  have h3q_pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
  have h2ke_pos : (0 : ℝ) < (2 : ℝ) ^ (k + e) := by positivity
  have h3m_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hdiff_pos : 0 < ((k + e : ℕ) : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    have hreal_lt : (3 : ℝ) ^ q < (2 : ℝ) ^ (k + e) := by exact_mod_cast hlt
    have hlog_lt := Real.log_lt_log h3q_pos hreal_lt
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    linarith only [hlog_lt]
  have hdiff_le : ((k + e : ℕ) : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 ≤ 1 / (3 * (m : ℝ)) := by
    have hreal_le : (3 * (m : ℝ)) * (2 : ℝ) ^ (k + e) ≤ (3 * (m : ℝ) + 1) * (3 : ℝ) ^ q := by
      exact_mod_cast htight
    have hdiv : (2 : ℝ) ^ (k + e) / (3 : ℝ) ^ q ≤ 1 + 1 / (3 * (m : ℝ)) := by
      rw [div_le_iff₀ h3q_pos]
      have hmul : (1 + 1 / (3 * (m : ℝ))) * (3 * (m : ℝ)) = 3 * (m : ℝ) + 1 := by
        field_simp
      nlinarith only [hreal_le, hmul, h3m_pos, h3q_pos]
    have hlog := Real.log_le_sub_one_of_pos (div_pos h2ke_pos h3q_pos)
    rw [Real.log_div (ne_of_gt h2ke_pos) (ne_of_gt h3q_pos), Real.log_pow, Real.log_pow] at hlog
    linarith only [hlog, hdiv]
  have habs_eq : |((0 : ℤ) : ℝ) + ((k + e : ℤ) : ℝ) * Real.log 2 + ((-(q : ℤ) : ℤ) : ℝ) * Real.log 3| =
      ((k + e : ℕ) : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    have hinner : ((0 : ℤ) : ℝ) + ((k + e : ℤ) : ℝ) * Real.log 2 + ((-(q : ℤ) : ℤ) : ℝ) * Real.log 3 =
        ((k + e : ℕ) : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
      push_cast
      ring
    rw [hinner]
    exact abs_of_pos hdiff_pos
  rw [habs_eq] at hrhin
  have hke_pos : (0 : ℝ) < ((k + e : ℕ) : ℝ) := by positivity
  have hke_ge1 : (1 : ℝ) ≤ ((k + e : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + e by omega)
  have hm_bound : (m : ℝ) + 1 ≤ (2 * (k : ℝ)) ^ (14 : ℕ) := by
    have h1 : (((k + e : ℤ) : ℝ)) ^ (-(133 / 10 : ℝ)) ≤ 1 / (3 * (m : ℝ)) :=
      hrhin.trans hdiff_le
    have hcast : ((k + e : ℤ) : ℝ) = ((k + e : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, Real.rpow_neg (le_of_lt hke_pos)] at h1
    have hpow_pos : 0 < ((k + e : ℕ) : ℝ) ^ ((133 / 10 : ℝ)) := Real.rpow_pos_of_pos hke_pos _
    have h3m_le : 3 * (m : ℝ) ≤ ((k + e : ℕ) : ℝ) ^ ((133 / 10 : ℝ)) := by
      rw [one_div, inv_le_inv₀ hpow_pos h3m_pos] at h1
      exact h1
    have h133_le_14 : ((k + e : ℕ) : ℝ) ^ ((133 / 10 : ℝ)) ≤ ((k + e : ℕ) : ℝ) ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hke_ge1 (by norm_num)
    have h2k_ge : ((k + e : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hke_le_2k
    have h14_le : ((k + e : ℕ) : ℝ) ^ (14 : ℕ) ≤ (2 * (k : ℝ)) ^ (14 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hke_pos) h2k_ge 14
    have hm1 : (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith only [this]
    linarith only [hm1, h3m_le, h133_le_14, h14_le]
  -- Apply S0418
  set δ : ℝ := Real.logb 2 3
  have hδ_gt : 3 / 2 < δ := logb2_3_gt
  have hδ_lt : δ < 8 / 5 := logb2_3_lt
  have hδ_pos : 0 < δ := by linarith only [hδ_gt]
  set s : ℕ :=
    ((Finset.range k).filter
      (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card
  have h418_mk := h418 m k
  -- Bound δ^s ≤ k^(49/50)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogδ_pos : 0 < Real.log δ := Real.log_pos (by linarith only [hδ_gt])
  have hδs_le : δ ^ s ≤ (k : ℝ) ^ ((49 / 50 : ℝ)) := by
    have h1 : δ ^ s = Real.exp ((s : ℝ) * Real.log δ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hδ_pos, mul_comm]
    have h2 : (k : ℝ) ^ ((49 / 50 : ℝ)) = Real.exp ((49 / 50 : ℝ) * Real.log (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hmul1 : (s : ℝ) * Real.log δ ≤ (2 * Real.log (k : ℝ)) * Real.log δ :=
      mul_le_mul_of_nonneg_right (le_of_lt hsw) (le_of_lt hlogδ_pos)
    have hmul2 : (2 * Real.log (k : ℝ)) * Real.log δ ≤ (2 * Real.log (k : ℝ)) * (49 / 100) :=
      mul_le_mul_of_nonneg_left (le_of_lt log_logb2_3_lt) (by linarith only [hlogk_pos])
    linarith only [hmul1, hmul2]
  -- Bound logb 2 (m + 1) ≤ 14 * (1 + 200 * k^(1/100))
  have hlogm_le : Real.logb 2 ((m : ℝ) + 1) ≤ 14 * (1 + 200 * (k : ℝ) ^ ((1 / 100 : ℝ))) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((2 * (k : ℝ)) ^ (14 : ℕ)) :=
      Real.logb_le_logb_of_le one_lt_two hm1_pos hm_bound
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (ne_of_gt hk_pos),
      Real.logb_self_eq_one one_lt_two] at h1
    have hlogb_k : Real.logb 2 (k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith only [log_two_gt_half, hlogk_pos]
    have hlogk_rpow := log_le_rpow_div (k : ℝ) hk_ge1
    push_cast at h1
    linarith only [h1, hlogb_k, hlogk_rpow]
  have hk_rpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 / 100 : ℝ)) :=
    Real.one_le_rpow hk_ge1 (by norm_num)
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [this]
  have hlogm_nn : 0 ≤ Real.logb 2 ((m : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two hm1_ge1
  have hδs1_le : δ ^ (s + 1) - 1 ≤ (8 / 5 : ℝ) * (k : ℝ) ^ ((49 / 50 : ℝ)) := by
    rw [pow_succ]
    have hmul : δ ^ s * δ ≤ (k : ℝ) ^ ((49 / 50 : ℝ)) * (8 / 5) :=
      mul_le_mul hδs_le (le_of_lt hδ_lt) (le_of_lt hδ_pos) (Real.rpow_nonneg (le_of_lt hk_pos) _)
    linarith only [hmul]
  have hlhs_ge : (k : ℝ) / 4 ≤ (δ - 1) * (q : ℝ) := by
    have hq_real : (k : ℝ) / 2 ≤ (q : ℝ) := by
      have : (k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hq_ge
      linarith only [this]
    nlinarith only [hδ_gt, hq_real, hk_pos]
  have hrhs_le : (δ ^ (s + 1) - 1) * Real.logb 2 ((m : ℝ) + 1) ≤
      4623 * (k : ℝ) ^ ((99 / 100 : ℝ)) := by
    have h1 : (δ ^ (s + 1) - 1) * Real.logb 2 ((m : ℝ) + 1) ≤
        ((8 / 5 : ℝ) * (k : ℝ) ^ ((49 / 50 : ℝ))) *
          (14 * (1 + 200 * (k : ℝ) ^ ((1 / 100 : ℝ)))) := by
      apply mul_le_mul hδs1_le hlogm_le hlogm_nn
      positivity
    have h2 : 14 * (1 + 200 * (k : ℝ) ^ ((1 / 100 : ℝ))) ≤
        14 * (201 * (k : ℝ) ^ ((1 / 100 : ℝ))) := by
      linarith only [hk_rpow_ge1]
    have h3 : (k : ℝ) ^ ((49 / 50 : ℝ)) * (k : ℝ) ^ ((1 / 100 : ℝ)) =
        (k : ℝ) ^ ((99 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    have hkp : 0 ≤ (8 / 5 : ℝ) * (k : ℝ) ^ ((49 / 50 : ℝ)) := by positivity
    have h4 : ((8 / 5 : ℝ) * (k : ℝ) ^ ((49 / 50 : ℝ))) *
        (14 * (1 + 200 * (k : ℝ) ^ ((1 / 100 : ℝ)))) ≤
        ((8 / 5 : ℝ) * (k : ℝ) ^ ((49 / 50 : ℝ))) *
          (14 * (201 * (k : ℝ) ^ ((1 / 100 : ℝ)))) :=
      mul_le_mul_of_nonneg_left h2 hkp
    have h5 : ((8 / 5 : ℝ) * (k : ℝ) ^ ((49 / 50 : ℝ))) *
        (14 * (201 * (k : ℝ) ^ ((1 / 100 : ℝ)))) =
        (8 / 5 * 14 * 201 : ℝ) * (k : ℝ) ^ ((99 / 100 : ℝ)) := by
      rw [← h3]; ring
    have hkp99 : 0 ≤ (k : ℝ) ^ ((99 / 100 : ℝ)) := Real.rpow_nonneg (le_of_lt hk_pos) _
    linarith only [h1, h4, h5, hkp99]
  have hk_rpow_le : (k : ℝ) ^ ((1 / 100 : ℝ)) ≤ 18492 := by
    have hcomb : (k : ℝ) / 4 ≤ 4623 * (k : ℝ) ^ ((99 / 100 : ℝ)) :=
      hlhs_ge.trans (h418_mk.trans hrhs_le)
    have hsplit : (k : ℝ) = (k : ℝ) ^ ((1 / 100 : ℝ)) * (k : ℝ) ^ ((99 / 100 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]
      norm_num
    have hkp99 : 0 < (k : ℝ) ^ ((99 / 100 : ℝ)) := Real.rpow_pos_of_pos hk_pos _
    have hmul : (k : ℝ) ^ ((1 / 100 : ℝ)) * (k : ℝ) ^ ((99 / 100 : ℝ)) ≤
        18492 * (k : ℝ) ^ ((99 / 100 : ℝ)) := by
      linarith only [hcomb, hsplit]
    exact le_of_mul_le_mul_right hmul hkp99
  have hk_real_le : (k : ℝ) ≤ (18492 : ℝ) ^ (100 : ℕ) := by
    have h100 : ((k : ℝ) ^ ((1 / 100 : ℝ))) ^ (100 : ℕ) ≤ (18492 : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hk_pos) _) hk_rpow_le 100
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 / 100 : ℝ))) 100,
      ← Real.rpow_mul (le_of_lt hk_pos)] at h100
    have hexp : (1 / 100 : ℝ) * (100 : ℕ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h100
    exact h100
  exact Nat.cast_le.mp (hk_real_le.trans (Nat.le_ceil _))
