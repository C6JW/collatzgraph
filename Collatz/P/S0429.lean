import Collatz.S.S0429

namespace Collatz.P.S0429Aux

open Collatz

private lemma two_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [ite_eq_left h]; omega

private lemma two_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private lemma filter_range_succ (n k : ℕ) :
    (Finset.range (k + 1)).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) =
      if T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 then
        insert k ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1))
      else
        (Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) := by
  rw [Finset.range_add_one, Finset.filter_insert]

private lemma not_mem_filter_range (n k : ℕ) :
    k ∉ (Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) := by
  intro hm
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  omega

private lemma entry_charge_strong (n k : ℕ) :
    2 ^ k * (T^[k] n + T^[k] n % 2) * (∏ i ∈ (Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1), T^[i + 1] n) ≤
      3 ^ (oddCount T n k) * (n + n % 2) * (∏ i ∈ (Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1), (T^[i + 1] n + 1)) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.prod_empty, pow_zero,
      one_mul, mul_one, Function.iterate_zero_apply, oddCount]
    exact le_rfl
  | succ k ih =>
    set E := (Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)
    have hk_not_mem : k ∉ E := not_mem_filter_range n k
    have hfilt := filter_range_succ n k
    rw [hfilt]
    have hstep_eq : T^[k + 1] n = T (T^[k] n) := Function.iterate_succ_apply' T k n
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with hx0 | hx1
    · rcases Nat.mod_two_eq_zero_or_one (T^[k + 1] n) with hy0 | hy1
      · have hcond : ¬ (T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1) := by omega
        rw [ite_eq_right hcond]
        have hT : 2 * T^[k + 1] n = T^[k] n := by rw [hstep_eq]; exact two_T_even hx0
        rw [oddCount, hx0, Nat.add_zero, pow_succ, hy0, Nat.add_zero]
        rw [hx0, Nat.add_zero] at ih
        calc
          2 ^ k * 2 * T^[k + 1] n * ∏ i ∈ E, T^[i + 1] n
              = 2 ^ k * (2 * T^[k + 1] n) * ∏ i ∈ E, T^[i + 1] n := by ring
          _ = 2 ^ k * T^[k] n * ∏ i ∈ E, T^[i + 1] n := by rw [hT]
          _ ≤ 3 ^ oddCount T n k * (n + n % 2) * ∏ i ∈ E, (T^[i + 1] n + 1) := ih
      · have hcond : T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 := ⟨hx0, hy1⟩
        rw [ite_eq_left hcond, Finset.prod_insert hk_not_mem, Finset.prod_insert hk_not_mem]
        have hT : 2 * T^[k + 1] n = T^[k] n := by rw [hstep_eq]; exact two_T_even hx0
        rw [oddCount, hx0, Nat.add_zero, pow_succ, hy1]
        rw [hx0, Nat.add_zero] at ih
        calc
          2 ^ k * 2 * (T^[k + 1] n + 1) * (T^[k + 1] n * ∏ i ∈ E, T^[i + 1] n)
              = (2 ^ k * (2 * T^[k + 1] n) * ∏ i ∈ E, T^[i + 1] n) * (T^[k + 1] n + 1) := by ring
          _ = (2 ^ k * T^[k] n * ∏ i ∈ E, T^[i + 1] n) * (T^[k + 1] n + 1) := by rw [hT]
          _ ≤ (3 ^ oddCount T n k * (n + n % 2) * ∏ i ∈ E, (T^[i + 1] n + 1)) * (T^[k + 1] n + 1) :=
              Nat.mul_le_mul_right _ ih
          _ = 3 ^ oddCount T n k * (n + n % 2) *
                ((T^[k + 1] n + 1) * ∏ i ∈ E, (T^[i + 1] n + 1)) := by ring
    · have hcond : ¬ (T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1) := by omega
      rw [ite_eq_right hcond]
      have hT : 2 * T^[k + 1] n = 3 * T^[k] n + 1 := by rw [hstep_eq]; exact two_T_odd hx1
      have hy_le : T^[k + 1] n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hineq : 2 * (T^[k + 1] n + T^[k + 1] n % 2) ≤ 3 * (T^[k] n + 1) := by omega
      rw [oddCount, hx1, pow_succ, pow_succ]
      rw [hx1] at ih
      calc
        2 ^ k * 2 * (T^[k + 1] n + T^[k + 1] n % 2) * ∏ i ∈ E, T^[i + 1] n
            = 2 ^ k * (2 * (T^[k + 1] n + T^[k + 1] n % 2)) * ∏ i ∈ E, T^[i + 1] n := by ring
        _ ≤ 2 ^ k * (3 * (T^[k] n + 1)) * ∏ i ∈ E, T^[i + 1] n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hineq)
        _ = 3 * (2 ^ k * (T^[k] n + 1) * ∏ i ∈ E, T^[i + 1] n) := by ring
        _ ≤ 3 * (3 ^ oddCount T n k * (n + n % 2) * ∏ i ∈ E, (T^[i + 1] n + 1)) :=
            Nat.mul_le_mul_left _ ih
        _ = 3 ^ oddCount T n k * 3 * (n + n % 2) * ∏ i ∈ E, (T^[i + 1] n + 1) := by ring

end Collatz.P.S0429Aux

open Collatz Collatz.P.S0429Aux in
theorem Collatz.P.S0429 : Collatz.S.S0429 := by
  intro n k
  have h := entry_charge_strong n k
  have hle : T^[k] n ≤ T^[k] n + T^[k] n % 2 := Nat.le_add_right _ _
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)) h
