import Collatz.S.S0482
import Collatz.P.S0418
import Collatz.P.S0035

namespace Collatz.P

open Real Finset

private lemma s0482_oddCount_le (m k : ℕ) : oddCount T m k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    have : T^[k] m % 2 ≤ 1 := by omega
    omega

theorem S0482 : Collatz.S.S0482 := by
  refine ⟨26880 ^ 40, ?_⟩
  intro m k e hm1 h3q htight hsw
  by_contra hlt_B
  have hBk : 26880 ^ 40 < k := lt_of_not_ge hlt_B
  have hk_ge3 : 3 ≤ k := by
    have h1 : 3 ≤ 26880 ^ 1 := by omega
    have h2 : 26880 ^ 1 ≤ 26880 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm_pos : 0 < m := by omega
  set q : ℕ := oddCount T m k
  set s : ℕ :=
    ((range k).filter (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card
  have hq_le_k : q ≤ k := s0482_oddCount_le m k
  have h2ke_le : 2 ^ (k + e) ≤ 2 * 3 ^ q := by
    have h3m : 3 * m * 2 ^ (k + e) ≤ 3 * m * (2 * 3 ^ q) := by
      calc 3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ q := htight
        _ ≤ (6 * m) * 3 ^ q := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * m * (2 * 3 ^ q) := by ring
    exact Nat.le_of_mul_le_mul_left h3m (by omega)
  have hke_le_2k : k + e ≤ 2 * k := by
    have h2 : 2 ^ (k + e) < 2 ^ (2 * k + 1) := by
      calc 2 ^ (k + e) ≤ 2 * 3 ^ q := h2ke_le
        _ ≤ 2 * 3 ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hq_le_k)
        _ < 2 * 4 ^ k := by
          have : 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
          omega
        _ = 2 ^ (2 * k + 1) := by
          rw [pow_succ', show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
    have hlt_exp : k + e < 2 * k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega
  have hq_lt_ke : q < k + e := by
    by_contra hqge
    have hle : k + e ≤ q := le_of_not_gt hqge
    have h1 : 2 ^ (k + e) ≤ 3 ^ (k + e) := Nat.pow_le_pow_left (by decide) _
    have h2 : 3 ^ (k + e) ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hle
    omega
  have hke_ge2 : 2 ≤ k + e := by omega
  have hrhin : ((k + e : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      ((k + e : ℕ) : ℝ) * log 2 - (q : ℝ) * log 3 := by
    have hmax : max |((k + e : ℕ) : ℤ)| |(-(q : ℤ))| = ((k + e : ℕ) : ℤ) := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      exact max_eq_left (by exact_mod_cast hq_lt_ke.le)
    have hr := Collatz.P.S0035 0 ((k + e : ℕ) : ℤ) (-(q : ℤ))
      (by rw [hmax]; exact_mod_cast hke_ge2)
    rw [hmax] at hr
    have hpos_diff : 0 < ((k + e : ℕ) : ℝ) * log 2 - (q : ℝ) * log 3 := by
      have h3qR : (3 : ℝ) ^ q < (2 : ℝ) ^ (k + e) := by exact_mod_cast h3q
      have hl := log_lt_log (by positivity) h3qR
      rw [log_pow, log_pow] at hl
      linarith
    have habs : |((0 : ℤ) : ℝ) + (((k + e : ℕ) : ℤ) : ℝ) * log 2 +
        ((-(q : ℤ) : ℤ) : ℝ) * log 3| =
        ((k + e : ℕ) : ℝ) * log 2 - (q : ℝ) * log 3 := by
      push_cast at hpos_diff ⊢
      rw [zero_add, neg_mul, ← sub_eq_add_neg, abs_of_pos hpos_diff]
    rw [habs] at hr
    simpa using hr
  have hupper_diff : ((k + e : ℕ) : ℝ) * log 2 - (q : ℝ) * log 3 ≤ 1 / (3 * (m : ℝ)) := by
    have htightR : 3 * (m : ℝ) * (2 : ℝ) ^ (k + e) ≤ (3 * (m : ℝ) + 1) * (3 : ℝ) ^ q := by
      exact_mod_cast htight
    have hdiv : (2 : ℝ) ^ (k + e) / (3 : ℝ) ^ q ≤ 1 + 1 / (3 * (m : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have heq : (1 + 1 / (3 * (m : ℝ))) * (3 : ℝ) ^ q =
          ((3 * (m : ℝ) + 1) * (3 : ℝ) ^ q) / (3 * (m : ℝ)) := by
        field_simp [show (3 : ℝ) * (m : ℝ) ≠ 0 by positivity]
      rw [heq, le_div_iff₀ (by positivity)]
      linarith
    have hl := log_le_log (by positivity) hdiv
    rw [log_div (by positivity) (by positivity), log_pow, log_pow] at hl
    have hstep := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (m : ℝ)) by positivity)
    linarith
  have hm1_bound : (m : ℝ) + 1 ≤ (2 * (k : ℝ)) ^ (14 : ℕ) := by
    have h1 : ((k + e : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ 1 / (3 * (m : ℝ)) := le_trans hrhin hupper_diff
    have h2 : 3 * (m : ℝ) * ((k + e : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hke_pos : (0 : ℝ) < ((k + e : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h2 (rpow_nonneg hke_pos.le (133 / 10 : ℝ))
    have hcancel : ((k + e : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) *
        ((k + e : ℕ) : ℝ) ^ ((133 / 10 : ℝ)) = 1 := by
      rw [← rpow_add hke_pos]; norm_num
    rw [mul_assoc, hcancel, mul_one, one_mul] at h3
    have h4 : ((k + e : ℕ) : ℝ) ^ ((133 / 10 : ℝ)) ≤ (2 * (k : ℝ)) ^ ((133 / 10 : ℝ)) :=
      rpow_le_rpow (by positivity) (by exact_mod_cast hke_le_2k) (by norm_num)
    have h2k1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
      linarith
    have h5 : (2 * (k : ℝ)) ^ ((133 / 10 : ℝ)) ≤ (2 * (k : ℝ)) ^ ((14 : ℕ) : ℝ) :=
      rpow_le_rpow_of_exponent_le h2k1 (by norm_num)
    rw [rpow_natCast] at h5
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ log 2 := by
    have h1 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [log_inv] at h1
    linarith
  have hlog2_pos : 0 < log 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogb_le : logb 2 ((m : ℝ) + 1) ≤ 56 * log (k : ℝ) := by
    have hl := log_le_log (by positivity) hm1_bound
    rw [log_pow, log_mul (by norm_num) hk_pos.ne'] at hl
    have h2k : log 2 ≤ log (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      exact log_le_log (by norm_num) this
    have hlm : log ((m : ℝ) + 1) ≤ 28 * log (k : ℝ) := by
      push_cast at hl
      linarith
    rw [logb, div_le_iff₀ hlog2_pos]
    nlinarith
  set δ : ℝ := logb 2 3
  have hδ_gt : (3 / 2 : ℝ) < δ := by
    rw [show δ = log 3 / log 2 from rfl, div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h89 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hl := log_lt_log (by positivity) h89
    rw [log_pow, log_pow] at hl
    push_cast at hl
    linarith
  have hδ_lt : δ < 8 / 5 := by
    rw [show δ = log 3 / log 2 from rfl, div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h310 : (3 : ℝ) ^ (10 : ℕ) < (2 : ℝ) ^ (16 : ℕ) := by norm_num
    have hl := log_lt_log (by positivity) h310
    rw [log_pow, log_pow] at hl
    push_cast at hl
    linarith
  have hδ_pos : 0 < δ := by linarith
  have hlogδ_pos : 0 < log δ := log_pos (by linarith)
  have hlogδ_lt : log δ < 19 / 40 := by
    have hexp : (8 / 5 : ℝ) < Real.exp (19 / 40) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 40) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hlt := log_lt_log hδ_pos (lt_trans hδ_lt hexp)
    rwa [log_exp] at hlt
  have hq_lower : (k : ℝ) / 3 ≤ (q : ℝ) := by
    have h2k : 2 ^ k ≤ 2 * 3 ^ q :=
      le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k e)) h2ke_le
    have h2kR : (2 : ℝ) ^ k ≤ 2 * (3 : ℝ) ^ q := by exact_mod_cast h2k
    have hl := log_le_log (by positivity) h2kR
    rw [log_pow, log_mul (by norm_num) (by positivity), log_pow] at hl
    have hk_le : (k : ℝ) ≤ 1 + (q : ℝ) * δ := by
      have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hl
      have h1 : (k : ℝ) * log 2 / log 2 = (k : ℝ) := mul_div_cancel_right₀ _ hlog2_pos.ne'
      have h2 : (log 2 + (q : ℝ) * log 3) / log 2 = 1 + (q : ℝ) * δ := by
        rw [add_div, div_self hlog2_pos.ne', mul_div_assoc]
        rfl
      linarith
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
    nlinarith
  have hδs_bound : δ ^ (s + 1) ≤ 2 * (k : ℝ) ^ ((19 / 20 : ℝ)) := by
    have hs_rpow : δ ^ s ≤ (k : ℝ) ^ ((19 / 20 : ℝ)) := by
      rw [← rpow_natCast, rpow_def_of_pos hδ_pos, rpow_def_of_pos hk_pos]
      apply Real.exp_le_exp.mpr
      have h1 : (s : ℝ) * log δ < (2 * log (k : ℝ)) * log δ :=
        mul_lt_mul_of_pos_right hsw hlogδ_pos
      have hlogk_pos : 0 < log (k : ℝ) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
        exact log_pos (by linarith)
      have h2 : (2 * log (k : ℝ)) * log δ < (2 * log (k : ℝ)) * (19 / 40) :=
        mul_lt_mul_of_pos_left hlogδ_lt (by positivity)
      linarith
    rw [pow_succ']
    have hpow_nonneg : 0 ≤ (k : ℝ) ^ ((19 / 20 : ℝ)) := rpow_nonneg hk_pos.le _
    nlinarith
  have hs0418 := Collatz.P.S0418 m k
  have hlogb_nonneg : 0 ≤ logb 2 ((m : ℝ) + 1) := by
    rw [logb]
    have : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ m + 1)
    exact div_nonneg (log_nonneg this) hlog2_pos.le
  have hcomb : (k : ℝ) / 6 ≤ 112 * (k : ℝ) ^ ((19 / 20 : ℝ)) * log (k : ℝ) := by
    have hleft : (k : ℝ) / 6 ≤ (δ - 1) * (q : ℝ) := by nlinarith
    have hmid : (δ ^ (s + 1) - 1) * logb 2 ((m : ℝ) + 1) ≤
        δ ^ (s + 1) * logb 2 ((m : ℝ) + 1) := by nlinarith
    have hright : δ ^ (s + 1) * logb 2 ((m : ℝ) + 1) ≤
        (2 * (k : ℝ) ^ ((19 / 20 : ℝ))) * (56 * log (k : ℝ)) :=
      mul_le_mul hδs_bound hlogb_le hlogb_nonneg (by positivity)
    linarith
  set u : ℝ := (k : ℝ) ^ ((1 / 40 : ℝ))
  have hu_pos : 0 < u := rpow_pos_of_pos hk_pos _
  have hu2 : u ^ (2 : ℕ) = (k : ℝ) ^ ((1 / 20 : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hk_pos.le]
    norm_num
  have hu40 : u ^ (40 : ℕ) = (k : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hk_pos.le]
    norm_num
  have hk_split : (k : ℝ) = u ^ (2 : ℕ) * (k : ℝ) ^ ((19 / 20 : ℝ)) := by
    rw [hu2, ← rpow_add hk_pos]
    norm_num
  have hu2_le : u ^ (2 : ℕ) ≤ 672 * log (k : ℝ) := by
    have hpos19 : 0 < (k : ℝ) ^ ((19 / 20 : ℝ)) := rpow_pos_of_pos hk_pos _
    have h1 : u ^ (2 : ℕ) * (k : ℝ) ^ ((19 / 20 : ℝ)) ≤
        (672 * log (k : ℝ)) * (k : ℝ) ^ ((19 / 20 : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_right h1 hpos19
  have hlogk_le : log (k : ℝ) ≤ 40 * u := by
    have h1 : log u = (1 / 40 : ℝ) * log (k : ℝ) := by
      rw [show u = (k : ℝ) ^ ((1 / 40 : ℝ)) from rfl, log_rpow hk_pos]
    have h2 := log_le_sub_one_of_pos hu_pos
    linarith
  have hu_le : u ≤ 26880 := by
    have h1 : u * u ≤ 26880 * u := by nlinarith
    exact le_of_mul_le_mul_right h1 hu_pos
  have hk_le_B : (k : ℝ) ≤ ((26880 ^ 40 : ℕ) : ℝ) := by
    calc (k : ℝ) = u ^ (40 : ℕ) := hu40.symm
      _ ≤ (26880 : ℝ) ^ (40 : ℕ) := pow_le_pow_left₀ hu_pos.le hu_le 40
      _ = ((26880 ^ 40 : ℕ) : ℝ) := (Nat.cast_pow 26880 40).symm
  have hk_le_BN : k ≤ 26880 ^ 40 := by exact_mod_cast hk_le_B
  omega

end Collatz.P
