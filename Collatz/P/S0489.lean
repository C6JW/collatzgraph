import Collatz.S.S0489

namespace Collatz.P.S0489Aux

open Collatz

lemma odd_run_pow_two_sub_one (k : ℕ) :
    ∀ i : ℕ, i ≤ k → T^[i] (2 ^ k - 1) = 3 ^ i * 2 ^ (k - i) - 1 := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < k := by omega
    rw [Function.iterate_succ_apply', ih (le_of_lt hi_lt)]
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    have h2eq : 3 ^ i * 2 ^ (k - i) = 2 * (3 ^ i * 2 ^ (k - (i + 1))) := by
      rw [hki, pow_succ]
      ring
    have hpos : 1 ≤ 3 ^ i * 2 ^ (k - (i + 1)) := by
      have h1 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide)
      have h2 : 1 ≤ 2 ^ (k - (i + 1)) := Nat.one_le_pow (k - (i + 1)) 2 (by decide)
      exact Nat.mul_pos h1 h2
    have hnot_even : ¬ (3 ^ i * 2 ^ (k - i) - 1) % 2 = 0 := by
      rw [h2eq]
      omega
    rw [T, ite_eq_right hnot_even, h2eq]
    have h3eq : 3 ^ (i + 1) * 2 ^ (k - (i + 1)) = 3 * (3 ^ i * 2 ^ (k - (i + 1))) := by
      rw [pow_succ']
      ring
    rw [h3eq]
    omega

lemma even_run_mul (a u : ℕ) :
    ∀ i : ℕ, i ≤ a → T^[i] (2 ^ a * u) = 2 ^ (a - i) * u := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < a := by omega
    rw [Function.iterate_succ_apply', ih (le_of_lt hi_lt)]
    have hai : a - i = (a - (i + 1)) + 1 := by omega
    have h2eq : 2 ^ (a - i) * u = 2 * (2 ^ (a - (i + 1)) * u) := by
      rw [hai, pow_succ]
      ring
    have heven : (2 * (2 ^ (a - (i + 1)) * u)) % 2 = 0 := by omega
    rw [h2eq, T, ite_eq_left heven]
    omega

lemma lte_nine_pow_two (k : ℕ) : 2 ^ (k + 3) ∣ 9 ^ (2 ^ k) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨u, hu⟩
    have h1 : 1 ≤ 9 ^ (2 ^ k) := Nat.one_le_pow _ 9 (by decide)
    have h1sq : 1 ≤ 9 ^ (2 ^ k) * 9 ^ (2 ^ k) := Nat.mul_pos h1 h1
    have hodd : 9 ^ (2 ^ k) % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have heven : 2 ∣ 9 ^ (2 ^ k) + 1 := by omega
    rcases heven with ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    have hsq : 9 ^ (2 ^ (k + 1)) = (9 ^ (2 ^ k)) * (9 ^ (2 ^ k)) := by
      rw [pow_succ, pow_mul]
      ring
    have hdiff : (9 ^ (2 ^ k)) * (9 ^ (2 ^ k)) - 1 = (9 ^ (2 ^ k) - 1) * (9 ^ (2 ^ k) + 1) := by
      zify [h1, h1sq]
      ring
    rw [hsq, hdiff, hu, hv]
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    ring

end Collatz.P.S0489Aux

open Collatz Collatz.P.S0489Aux in
theorem Collatz.P.S0489 : Collatz.S.S0489 := by
  intro C
  set r : ℕ := 2 ^ (2 * C)
  have hr_pos : 1 ≤ r := Nat.one_le_pow _ 2 (by decide)
  set n : ℕ := 2 ^ (2 * r) - 1
  set t : ℕ := r + C + 1
  have h4r_eq : 4 ^ r = 2 ^ (2 * r) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h4r_ge4 : 4 ≤ 2 ^ (2 * r) := by
    have : 2 ≤ 2 * r := by omega
    exact (show 4 = 2 ^ 2 by decide).le.trans (Nat.pow_le_pow_right (by decide) this)
  have hn_pos : 0 < n := by omega
  refine ⟨n, t, hn_pos, ?_, ?_⟩
  · have hC_le : C ≤ 4 ^ (C + 1) := by
      have h1 : C < 2 ^ C := Nat.lt_two_pow_self
      have h2 : 2 ^ C ≤ 4 ^ C := Nat.pow_le_pow_left (by decide : 2 ≤ 4) C
      have h3 : 4 ^ C ≤ 4 ^ (C + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ C)
      omega
    have hn_lt : n < 4 ^ r := by omega
    have h4C_pos : 0 < 4 ^ (C + 1) := Nat.pow_pos (by decide)
    have hmul1 : C * n ≤ 4 ^ (C + 1) * n := Nat.mul_le_mul_right n hC_le
    have hmul2 : 4 ^ (C + 1) * n < 4 ^ (C + 1) * 4 ^ r := Nat.mul_lt_mul_of_pos_left hn_lt h4C_pos
    have hpow : 4 ^ (C + 1) * 4 ^ r = 4 ^ t := by
      rw [← pow_add]
      congr 1
      omega
    omega
  · intro j hj
    by_cases hjr : j < r
    · have h2j : T^[2 * j] n % 2 = 1 := by
        rw [odd_run_pow_two_sub_one (2 * r) (2 * j) (by omega)]
        set d : ℕ := 2 * r - 2 * j - 1
        have h1 : 2 * r - 2 * j = d + 1 := by omega
        have hpos : 1 ≤ 3 ^ (2 * j) * 2 ^ d :=
          Nat.mul_pos (Nat.one_le_pow _ 3 (by decide)) (Nat.one_le_pow _ 2 (by decide))
        have h2eq : 3 ^ (2 * j) * 2 ^ (2 * r - 2 * j) = 2 * (3 ^ (2 * j) * 2 ^ d) := by
          rw [h1, pow_succ]
          ring
        rw [h2eq]
        omega
      have h2j1 : T^[2 * j + 1] n % 2 = 1 := by
        rw [odd_run_pow_two_sub_one (2 * r) (2 * j + 1) (by omega)]
        set d : ℕ := 2 * r - (2 * j + 1) - 1
        have h1 : 2 * r - (2 * j + 1) = d + 1 := by omega
        have hpos : 1 ≤ 3 ^ (2 * j + 1) * 2 ^ d :=
          Nat.mul_pos (Nat.one_le_pow _ 3 (by decide)) (Nat.one_le_pow _ 2 (by decide))
        have h2eq : 3 ^ (2 * j + 1) * 2 ^ (2 * r - (2 * j + 1)) = 2 * (3 ^ (2 * j + 1) * 2 ^ d) := by
          rw [h1, pow_succ]
          ring
        rw [h2eq]
        omega
      rw [h2j, h2j1]
    · have hT2r : T^[2 * r] n = 9 ^ r - 1 := by
        rw [odd_run_pow_two_sub_one (2 * r) (2 * r) le_rfl]
        simp only [Nat.sub_self, pow_zero, mul_one]
        rw [pow_mul]
        norm_num
      have hdvd : 2 ^ (2 * C + 3) ∣ 9 ^ r - 1 := lte_nine_pow_two (2 * C)
      rcases hdvd with ⟨u, hu⟩
      have h2r_eq : T^[2 * r] n = 2 ^ (2 * C + 3) * u := hT2r.trans hu
      have h2j : T^[2 * j] n % 2 = 0 := by
        have hsplit : 2 * j = (2 * j - 2 * r) + 2 * r := by omega
        rw [hsplit, Function.iterate_add_apply, h2r_eq,
          even_run_mul (2 * C + 3) u (2 * j - 2 * r) (by omega)]
        set d : ℕ := 2 * C + 3 - (2 * j - 2 * r) - 1
        have h1 : 2 * C + 3 - (2 * j - 2 * r) = d + 1 := by omega
        have h2eq : 2 ^ (2 * C + 3 - (2 * j - 2 * r)) * u = 2 * (2 ^ d * u) := by
          rw [h1, pow_succ]
          ring
        rw [h2eq]
        omega
      have h2j1 : T^[2 * j + 1] n % 2 = 0 := by
        have hsplit : 2 * j + 1 = (2 * j + 1 - 2 * r) + 2 * r := by omega
        rw [hsplit, Function.iterate_add_apply, h2r_eq,
          even_run_mul (2 * C + 3) u (2 * j + 1 - 2 * r) (by omega)]
        set d : ℕ := 2 * C + 3 - (2 * j + 1 - 2 * r) - 1
        have h1 : 2 * C + 3 - (2 * j + 1 - 2 * r) = d + 1 := by omega
        have h2eq : 2 ^ (2 * C + 3 - (2 * j + 1 - 2 * r)) * u = 2 * (2 ^ d * u) := by
          rw [h1, pow_succ]
          ring
        rw [h2eq]
        omega
      rw [h2j, h2j1]
