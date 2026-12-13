import Collatz.S.S0238

namespace Collatz.P

private lemma iter_T_one_le_two_238 (k : ℕ) : T^[k] 1 ≤ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h : T^[k] 1 = 0 ∨ T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by omega
    rcases h with h | h | h <;> rw [h] <;> decide

private lemma oddCount_le_steps (n k : ℕ) : oddCount T n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount]
    have : T^[k] n % 2 ≤ 1 := by omega
    omega

theorem S0238 : Collatz.S.S0238 := by
  intro h036 h035 hT03 h166 y j hy3 hj2 hrise
  set q := oddCount T y j with hq_def
  by_cases hlt : 3 ^ q < 2 ^ j
  · have hy_le : y ≤ 4614 := h036 y j (by omega) hlt hrise
    by_cases heq : T^[j] y = y
    · -- Periodic y with 3 ≤ y ≤ 4614 contradicts VerifiedUpTo 1500000000
      obtain ⟨s, hs⟩ := h166 y (by omega) (by omega)
      have hper_mul : ∀ m, T^[j * m] y = y := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, heq, ih]
      have hge : s ≤ j * (s + 1) := by
        calc s ≤ 1 * (s + 1) := by omega
          _ ≤ j * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
      have hreach : T^[j * (s + 1)] y = T^[j * (s + 1) - s] 1 := by
        calc
          T^[j * (s + 1)] y = T^[j * (s + 1) - s + s] y := by congr 1; omega
          _ = T^[j * (s + 1) - s] (T^[s] y) := Function.iterate_add_apply T (j * (s + 1) - s) s y
          _ = T^[j * (s + 1) - s] 1 := by rw [hs]
      rw [hper_mul (s + 1)] at hreach
      have hle2 := iter_T_one_le_two_238 (j * (s + 1) - s)
      omega
    · have hgt : y + 1 ≤ T^[j] y := by omega
      have hj14 : 4614 < j ^ 14 := by
        have h2 : 2 ^ 14 ≤ j ^ 14 := Nat.pow_le_pow_left hj2 14
        have hval : 4614 < 2 ^ 14 := by decide
        omega
      calc
        (j ^ 14 + 1) * y = j ^ 14 * y + y := by ring
        _ ≤ j ^ 14 * y + j ^ 14 := by omega
        _ = j ^ 14 * (y + 1) := by ring
        _ ≤ j ^ 14 * T^[j] y := Nat.mul_le_mul_left _ hgt
  · have h2j_lt_3q : 2 ^ j < 3 ^ q := by
      have hne : 2 ^ j ≠ 3 ^ q := by
        intro heq
        have hev : (2 ^ j) % 2 = 0 := by
          rw [show j = (j - 1) + 1 by omega, pow_succ]
          omega
        have hodd : (3 ^ q) % 2 = 1 := by
          induction q with
          | zero => decide
          | succ k ih => rw [pow_succ]; omega
        omega
      omega
    have hq_le : q ≤ j := oddCount_le_steps y j
    have hmax : max |(j : ℤ)| |(q : ℤ)| = (j : ℤ) := by
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      exact max_eq_left (by exact_mod_cast hq_le)
    have hrhin := h035 0 (-(j : ℤ)) (q : ℤ) (by rw [abs_neg, hmax]; exact_mod_cast hj2)
    rw [abs_neg, hmax] at hrhin
    have hlog_pos : (0 : ℝ) < (q : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
      have hlt_r : (2 : ℝ) ^ j < (3 : ℝ) ^ q := by exact_mod_cast h2j_lt_3q
      have hl := Real.log_lt_log (by positivity) hlt_r
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    push_cast at hrhin
    have habs : |(0 : ℝ) + -(j : ℝ) * Real.log 2 + (q : ℝ) * Real.log 3| =
        (q : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
      rw [show (0 : ℝ) + -(j : ℝ) * Real.log 2 + (q : ℝ) * Real.log 3 =
          (q : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 by ring]
      exact abs_of_pos hlog_pos
    rw [habs] at hrhin
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hrpow_ge : ((j : ℝ) ^ (14 : ℕ))⁻¹ ≤ (j : ℝ) ^ (-(133 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast (j : ℝ) 14, ← Real.rpow_neg hj_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hj_ge1 (by norm_num)
    have hdiv_ge : ((j : ℝ) ^ (14 : ℕ))⁻¹ ≤ (3 : ℝ) ^ q / (2 : ℝ) ^ j - 1 := by
      have hle_sub : Real.log ((3 : ℝ) ^ q / (2 : ℝ) ^ j) ≤ (3 : ℝ) ^ q / (2 : ℝ) ^ j - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog_eq : Real.log ((3 : ℝ) ^ q / (2 : ℝ) ^ j) = (q : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      linarith
    have hpow_ineq_r : ((j : ℝ) ^ 14 + 1) * (2 : ℝ) ^ j ≤ (j : ℝ) ^ 14 * (3 : ℝ) ^ q := by
      have hj14_pos : (0 : ℝ) < (j : ℝ) ^ 14 := by positivity
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdiv_ge (mul_nonneg hj14_pos.le h2j_pos.le)
      have hL : (j : ℝ) ^ 14 * (2 : ℝ) ^ j * ((j : ℝ) ^ 14)⁻¹ = (2 : ℝ) ^ j := by
        field_simp [hj14_pos.ne']
      have hR : (j : ℝ) ^ 14 * (2 : ℝ) ^ j * ((3 : ℝ) ^ q / (2 : ℝ) ^ j - 1) =
          (j : ℝ) ^ 14 * (3 : ℝ) ^ q - (j : ℝ) ^ 14 * (2 : ℝ) ^ j := by
        field_simp [h2j_pos.ne']
      linarith
    have hpow_ineq : (j ^ 14 + 1) * 2 ^ j ≤ j ^ 14 * 3 ^ q := by exact_mod_cast hpow_ineq_r
    have haff : 3 ^ q * y ≤ 2 ^ j * T^[j] y := by
      have := hT03.1 y j
      rw [← hq_def] at this
      omega
    have hmul_y : 2 ^ j * ((j ^ 14 + 1) * y) ≤ 2 ^ j * (j ^ 14 * T^[j] y) := by
      calc
        2 ^ j * ((j ^ 14 + 1) * y) = (j ^ 14 + 1) * 2 ^ j * y := by ring
        _ ≤ (j ^ 14 * 3 ^ q) * y := Nat.mul_le_mul_right y hpow_ineq
        _ = j ^ 14 * (3 ^ q * y) := by ring
        _ ≤ j ^ 14 * (2 ^ j * T^[j] y) := Nat.mul_le_mul_left _ haff
        _ = 2 ^ j * (j ^ 14 * T^[j] y) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_y (by positivity)

end Collatz.P
