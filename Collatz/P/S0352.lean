import Collatz.S.S0352

namespace Collatz.P

open BigOperators

private lemma R_step (ρ t : ℕ) (hpos : 0 < T^[t] ρ) :
    (2 : ℝ) ^ (t + 1) * (T^[t + 1] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ (t + 1)) ≤
      ((2 : ℝ) ^ t * (T^[t] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ t)) *
        (1 + 1 / (3 * (T^[t] ρ : ℝ))) := by
  set x := T^[t] ρ with hx_def
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hpos
  have hodd : oddCount T ρ (t + 1) = oddCount T ρ t + x % 2 := by
    simp only [oddCount, hx_def]
  rw [Function.iterate_succ_apply', ← hx_def, hodd]
  have h3ne : (3 : ℝ) ^ oddCount T ρ t ≠ 0 := by positivity
  by_cases hpar : x % 2 = 0
  · rw [hpar, add_zero]
    have hT : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by
      have hnat : 2 * T x = x := by simp only [T, hpar, ↓reduceIte]; omega
      exact_mod_cast hnat
    calc (2 : ℝ) ^ (t + 1) * (T x : ℝ) / (3 : ℝ) ^ oddCount T ρ t
        = (2 : ℝ) ^ t * (2 * (T x : ℝ)) / (3 : ℝ) ^ oddCount T ρ t := by rw [pow_succ]; ring
      _ = (2 : ℝ) ^ t * (x : ℝ) / (3 : ℝ) ^ oddCount T ρ t := by rw [hT]
      _ ≤ ((2 : ℝ) ^ t * (x : ℝ) / (3 : ℝ) ^ oddCount T ρ t) * (1 + 1 / (3 * (x : ℝ))) := by
          have h1 : (1 : ℝ) ≤ 1 + 1 / (3 * (x : ℝ)) := by
            have : (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) := by positivity
            linarith
          exact le_mul_of_one_le_right (by positivity) h1
  · have h1 : x % 2 = 1 := by omega
    rw [h1]
    have hT : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
      have hnat : 2 * T x = 3 * x + 1 := by simp only [T, hpar, ↓reduceIte]; omega
      exact_mod_cast hnat
    rw [pow_succ, pow_succ]
    apply le_of_eq
    calc (2 : ℝ) ^ t * 2 * (T x : ℝ) / ((3 : ℝ) ^ oddCount T ρ t * 3)
        = (2 : ℝ) ^ t * (2 * (T x : ℝ)) / ((3 : ℝ) ^ oddCount T ρ t * 3) := by ring
      _ = (2 : ℝ) ^ t * (3 * (x : ℝ) + 1) / ((3 : ℝ) ^ oddCount T ρ t * 3) := by rw [hT]
      _ = ((2 : ℝ) ^ t * (x : ℝ) / (3 : ℝ) ^ oddCount T ρ t) * (1 + 1 / (3 * (x : ℝ))) := by
          field_simp [h3ne, hxpos.ne']

private lemma R_le_prod (ρ : ℕ) (hpos : ∀ t, 0 < T^[t] ρ) (N : ℕ) :
    (2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N) ≤
      (ρ : ℝ) * ∏ t ∈ Finset.range N, (1 + 1 / (3 * (T^[t] ρ : ℝ))) := by
  induction N with
  | zero => simp [oddCount]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    calc (2 : ℝ) ^ (N + 1) * (T^[N + 1] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ (N + 1))
        ≤ ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) *
            (1 + 1 / (3 * (T^[N] ρ : ℝ))) := R_step ρ N (hpos N)
      _ ≤ ((ρ : ℝ) * ∏ t ∈ Finset.range N, (1 + 1 / (3 * (T^[t] ρ : ℝ)))) *
            (1 + 1 / (3 * (T^[N] ρ : ℝ))) := by
          apply mul_le_mul_of_nonneg_right ih
          positivity
      _ = (ρ : ℝ) * ((∏ t ∈ Finset.range N, (1 + 1 / (3 * (T^[t] ρ : ℝ)))) *
            (1 + 1 / (3 * (T^[N] ρ : ℝ)))) := by ring

theorem S0352 : Collatz.S.S0352 := by
  intro h240 h131
  refine ⟨46080 ^ 54, ?_⟩
  intro r hr ρ hρ2 hC hdiv hleast N
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hρ_pos_nat : 0 < ρ := by omega
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos_nat
  have hpos_all : ∀ t, 0 < T^[t] ρ := fun t => lt_of_lt_of_le hρ_pos_nat (hleast t)
  -- Find minimal k with 1440 * r ≤ 32 ^ k
  have hex : ∃ k : ℕ, 1440 * r ≤ 32 ^ k :=
    ⟨1440 * r, (Nat.lt_pow_self (by decide : 1 < 32)).le⟩
  let k := Nat.find hex
  have hk_spec : 1440 * r ≤ 32 ^ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk0', pow_zero] at hk_spec
    omega
  have hk_lt : 32 ^ (k - 1) < 1440 * r :=
    Nat.not_le.mp (Nat.find_min hex (by omega))
  have hk_ub : 32 ^ k < 46080 * r := by
    have hpow : 32 ^ k = 32 ^ (k - 1) * 32 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    omega
  have hm_le_ρ : 32 ^ (54 * k) ≤ ρ := by
    have h1 : 32 ^ (54 * k) = (32 ^ k) ^ 54 := by rw [mul_comm, pow_mul]
    have h2 : (32 ^ k) ^ 54 ≤ (46080 * r) ^ 54 := Nat.pow_le_pow_left hk_ub.le 54
    have h3 : (46080 * r) ^ 54 = 46080 ^ 54 * r ^ 54 := Nat.mul_pow 46080 r 54
    have h4 : r ^ 54 ≤ r ^ 60 := Nat.pow_le_pow_right hr (by decide : 54 ≤ 60)
    have h5 : 46080 ^ 54 * r ^ 54 ≤ 46080 ^ 54 * r ^ 60 := Nat.mul_le_mul_left _ h4
    omega
  have hsum_rec : ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] ρ : ℝ) ≤ 1 / (r : ℝ) := by
    have h131' := h131 ρ hρ_pos_nat hdiv (54 * k) N (fun t => hm_le_ρ.trans (hleast t))
    have h54 : (15 / 16 : ℝ) ^ 54 ≤ 1 / 32 := by norm_num
    have hpow : (15 / 16 : ℝ) ^ (54 * k) ≤ 1 / (32 : ℝ) ^ k := by
      rw [pow_mul]
      calc ((15 / 16 : ℝ) ^ 54) ^ k ≤ (1 / 32 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h54 k
        _ = 1 / (32 : ℝ) ^ k := by rw [one_div, one_div, inv_pow]
    have h32k_pos : (0 : ℝ) < (32 : ℝ) ^ k := by positivity
    have hk_real : (1440 : ℝ) * (r : ℝ) ≤ (32 : ℝ) ^ k := by exact_mod_cast hk_spec
    have h1440 : (1440 : ℝ) * (1 / (32 : ℝ) ^ k) ≤ 1 / (r : ℝ) := by
      calc (1440 : ℝ) * (1 / (32 : ℝ) ^ k) = 1440 / (32 : ℝ) ^ k := mul_one_div _ _
        _ = 1440 * (1 / (32 : ℝ) ^ k) := (mul_one_div _ _).symm
        _ ≤ 1440 * (1 / (1440 * (r : ℝ))) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hk_real) (by norm_num)
        _ = 1 / (r : ℝ) := by field_simp
    have h1440' : (1440 : ℝ) * (15 / 16 : ℝ) ^ (54 * k) ≤ 1440 * (1 / (32 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    linarith
  have hprod_exp : ∏ t ∈ Finset.range N, (1 + 1 / (3 * (T^[t] ρ : ℝ))) ≤
      Real.exp (∑ t ∈ Finset.range N, 1 / (3 * (T^[t] ρ : ℝ))) := by
    rw [Real.exp_sum]
    gcongr with t
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hS3 : ∑ t ∈ Finset.range N, (1 : ℝ) / (3 * (T^[t] ρ : ℝ)) ≤ 1 / ((r : ℝ) + 1) := by
    have hsum3 : ∑ t ∈ Finset.range N, (1 : ℝ) / (3 * (T^[t] ρ : ℝ)) =
        (∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] ρ : ℝ)) / 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hsum3]
    have h3r : (r : ℝ) + 1 ≤ 3 * (r : ℝ) := by linarith
    calc (∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] ρ : ℝ)) / 3
        ≤ (1 / (r : ℝ)) / 3 := by linarith
      _ = 1 / (3 * (r : ℝ)) := by ring
      _ ≤ 1 / ((r : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h3r
  have hexp_bound : Real.exp (∑ t ∈ Finset.range N, 1 / (3 * (T^[t] ρ : ℝ))) ≤ 1 + 1 / (r : ℝ) := by
    set x := ∑ t ∈ Finset.range N, (1 : ℝ) / (3 * (T^[t] ρ : ℝ))
    have hle_neg : 1 - x ≤ Real.exp (-x) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right hle_neg (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hr_div : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 - x := by
      have : (r : ℝ) / ((r : ℝ) + 1) = 1 - 1 / ((r : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hmul2 : ((r : ℝ) / ((r : ℝ) + 1)) * Real.exp x ≤ 1 := by
      calc ((r : ℝ) / ((r : ℝ) + 1)) * Real.exp x ≤ (1 - x) * Real.exp x :=
            mul_le_mul_of_nonneg_right hr_div (Real.exp_pos x).le
        _ ≤ 1 := hmul
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hmul3 : (r : ℝ) * Real.exp x ≤ (r : ℝ) + 1 := by
      have := mul_le_mul_of_nonneg_right hmul2 hr1_pos.le
      calc (r : ℝ) * Real.exp x = ((r : ℝ) / ((r : ℝ) + 1)) * Real.exp x * ((r : ℝ) + 1) := by
            field_simp
        _ ≤ 1 * ((r : ℝ) + 1) := this
        _ = (r : ℝ) + 1 := one_mul _
    calc Real.exp x = ((r : ℝ) * Real.exp x) / (r : ℝ) := by field_simp
      _ ≤ ((r : ℝ) + 1) / (r : ℝ) := div_le_div_of_nonneg_right hmul3 hr_pos.le
      _ = 1 + 1 / (r : ℝ) := by field_simp
  have hRN : (2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N) ≤
      (1 + 1 / (r : ℝ)) * (ρ : ℝ) := by
    calc (2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)
        ≤ (ρ : ℝ) * ∏ t ∈ Finset.range N, (1 + 1 / (3 * (T^[t] ρ : ℝ))) :=
          R_le_prod ρ hpos_all N
      _ ≤ (ρ : ℝ) * Real.exp (∑ t ∈ Finset.range N, 1 / (3 * (T^[t] ρ : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_exp hρ_pos.le
      _ ≤ (ρ : ℝ) * (1 + 1 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_bound hρ_pos.le
      _ = (1 + 1 / (r : ℝ)) * (ρ : ℝ) := by ring
  have hpow23 : (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) ≤ 1 + 1 / (r : ℝ) := by
    have hTN : (ρ : ℝ) ≤ (T^[N] ρ : ℝ) := by exact_mod_cast hleast N
    have hmul : (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) * (ρ : ℝ) ≤
        (1 + 1 / (r : ℝ)) * (ρ : ℝ) := by
      calc (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) * (ρ : ℝ)
          ≤ (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) * (T^[N] ρ : ℝ) := by
            apply mul_le_mul_of_nonneg_left hTN
            positivity
        _ = (2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N) := by ring
        _ ≤ (1 + 1 / (r : ℝ)) * (ρ : ℝ) := hRN
    exact le_of_mul_le_mul_right hmul hρ_pos
  have hid := h240 ρ N
  have hid_eq : (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t)) + 4 * (ρ : ℝ) + 1 =
      4 * ((2 : ℝ) ^ N * (T^[N] ρ : ℝ) / (3 : ℝ) ^ (oddCount T ρ N)) +
        (2 : ℝ) ^ N / (3 : ℝ) ^ (oddCount T ρ N) := by
    rw [hid]
    ring
  have hsum_le : ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t) ≤
      (4 * (ρ : ℝ) + 1) / (r : ℝ) := by
    have h1 : (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t)) + 4 * (ρ : ℝ) + 1 ≤
        4 * ((1 + 1 / (r : ℝ)) * (ρ : ℝ)) + (1 + 1 / (r : ℝ)) := by
      linarith
    have h2 : 4 * ((1 + 1 / (r : ℝ)) * (ρ : ℝ)) + (1 + 1 / (r : ℝ)) - 4 * (ρ : ℝ) - 1 =
        (4 * (ρ : ℝ) + 1) / (r : ℝ) := by
      ring
    linarith
  calc (r : ℝ) * ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T ρ t)
      ≤ (r : ℝ) * ((4 * (ρ : ℝ) + 1) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hr_pos.le
    _ = 4 * (ρ : ℝ) + 1 := by field_simp
    _ ≤ 4 * (ρ : ℝ) + (r : ℝ) := by linarith

end Collatz.P
