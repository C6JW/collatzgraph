import Collatz.S.S0430

namespace Collatz.P.S0430Aux

open Collatz

private def corr (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if T^[k] n % 2 = 0 then corr n k else 3 * corr n k + 2 ^ k

private lemma two_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [ite_eq_left h]; omega

private lemma two_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private lemma affine (n k : ℕ) :
    2 ^ k * T^[k] n = 3 ^ oddCount T n k * n + corr n k := by
  induction k with
  | zero => simp [corr, oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount, corr]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · have hT := two_T_even h
      rw [h, ite_eq_left rfl, Nat.add_zero, pow_succ, mul_assoc, hT]
      exact ih
    · have hT := two_T_odd h
      have hne : T^[k] n % 2 ≠ 0 := by omega
      rw [ite_eq_right hne, h, pow_succ, pow_succ]
      calc
        2 ^ k * 2 * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ = 2 ^ k * (3 * T^[k] n + 1) := by rw [hT]
        _ = 3 * (2 ^ k * T^[k] n) + 2 ^ k := by ring
        _ = 3 * (3 ^ oddCount T n k * n + corr n k) + 2 ^ k := by rw [ih]
        _ = 3 ^ oddCount T n k * 3 * n + (3 * corr n k + 2 ^ k) := by ring

private lemma corr_bound_a (n j : ℕ)
    (hrec : ∀ i, i < j → 2 ^ i * 3 ^ oddCount T n j ≤ 2 ^ j * 3 ^ oddCount T n i) :
    ∀ k, k ≤ j → 3 * corr n k * 3 ^ oddCount T n j ≤ 2 ^ j * oddCount T n k * 3 ^ oddCount T n k := by
  intro k hk
  induction k with
  | zero => simp [corr, oddCount]
  | succ k ih =>
    have hlt : k < j := Nat.lt_of_succ_le hk
    have ih' := ih (Nat.le_of_lt hlt)
    rw [corr, oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · rw [ite_eq_left h, h, Nat.add_zero]
      exact ih'
    · have hne : T^[k] n % 2 ≠ 0 := by omega
      rw [ite_eq_right hne, h, pow_succ]
      have hki := hrec k hlt
      calc
        3 * (3 * corr n k + 2 ^ k) * 3 ^ oddCount T n j
            = 3 * (3 * corr n k * 3 ^ oddCount T n j) + 3 * (2 ^ k * 3 ^ oddCount T n j) := by ring
        _ ≤ 3 * (2 ^ j * oddCount T n k * 3 ^ oddCount T n k) +
              3 * (2 ^ j * 3 ^ oddCount T n k) :=
            Nat.add_le_add (Nat.mul_le_mul_left 3 ih') (Nat.mul_le_mul_left 3 hki)
        _ = 2 ^ j * (oddCount T n k + 1) * (3 ^ oddCount T n k * 3) := by ring

private lemma card_filter_range_succ (n k : ℕ) :
    ((Finset.range (k + 1)).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card =
      ((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card +
        if T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · have hnm : k ∉ (Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1) := by
      intro hm
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    rw [Finset.card_insert_of_notMem hnm]
  · simp

private lemma corr_bound_m (n j : ℕ)
    (hrec : ∀ i, i < j → 2 ^ i * 3 ^ oddCount T n j ≤ 2 ^ j * 3 ^ oddCount T n i) :
    ∀ k, k ≤ j →
      (corr n k + (T^[k] n % 2) * 2 ^ k) * 3 ^ oddCount T n j ≤
        2 ^ j * (((Finset.range k).filter
          (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) *
          3 ^ oddCount T n k := by
  intro k hk
  induction k with
  | zero =>
    simp only [corr, Function.iterate_zero_apply, pow_zero, mul_one, oddCount,
      Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h]; simp
    · rw [h, one_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [oddCount]
      · have h0 := hrec 0 hj
        simpa [oddCount] using h0
  | succ k ih =>
    have hlt : k < j := Nat.lt_of_succ_le hk
    have ih' := ih (Nat.le_of_lt hlt)
    rw [card_filter_range_succ, corr, oddCount]
    set m := ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with hx0 | hx1
    · rcases Nat.mod_two_eq_zero_or_one (T^[k + 1] n) with hy0 | hy1
      · have hcond : ¬ (T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1) := by omega
        rw [ite_eq_left hx0, ite_eq_right hcond, hx0, hy0, Nat.add_zero, Nat.add_zero, zero_mul, Nat.add_zero]
        rw [hx0, zero_mul, Nat.add_zero] at ih'
        exact ih'
      · have hcond : T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 := ⟨hx0, hy1⟩
        rw [ite_eq_left hx0, ite_eq_left hcond, hx0, hy1, Nat.add_zero, one_mul]
        rw [hx0, zero_mul, Nat.add_zero] at ih'
        have hstep : 2 ^ (k + 1) * 3 ^ oddCount T n j ≤ 2 ^ j * 3 ^ oddCount T n k := by
          have ha_eq : oddCount T n (k + 1) = oddCount T n k := by
            rw [oddCount, hx0, Nat.add_zero]
          rcases Nat.eq_or_lt_of_le hk with heq | hlt'
          · rw [heq, ← ha_eq, heq]
          · rw [← ha_eq]
            exact hrec (k + 1) hlt'
        calc
          (corr n k + 2 ^ (k + 1)) * 3 ^ oddCount T n j
              = corr n k * 3 ^ oddCount T n j + 2 ^ (k + 1) * 3 ^ oddCount T n j := by ring
          _ ≤ 2 ^ j * (m + 1) * 3 ^ oddCount T n k + 2 ^ j * 3 ^ oddCount T n k :=
              Nat.add_le_add ih' hstep
          _ = 2 ^ j * (m + 1 + 1) * 3 ^ oddCount T n k := by ring
    · have hne : T^[k] n % 2 ≠ 0 := by omega
      have hcond : ¬ (T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1) := by omega
      rw [ite_eq_right hne, ite_eq_right hcond, hx1, Nat.add_zero, pow_succ]
      rw [hx1, one_mul] at ih'
      have hy_le : T^[k + 1] n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hcomb : 3 * corr n k + 2 ^ k + T^[k + 1] n % 2 * 2 ^ (k + 1) ≤
          3 * (corr n k + 2 ^ k) := by
        have h1 : T^[k + 1] n % 2 * 2 ^ (k + 1) ≤ 1 * 2 ^ (k + 1) :=
          Nat.mul_le_mul_right _ hy_le
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      calc
        (3 * corr n k + 2 ^ k + T^[k + 1] n % 2 * 2 ^ (k + 1)) * 3 ^ oddCount T n j
            ≤ 3 * (corr n k + 2 ^ k) * 3 ^ oddCount T n j :=
            Nat.mul_le_mul_right _ hcomb
        _ = 3 * ((corr n k + 2 ^ k) * 3 ^ oddCount T n j) := by ring
        _ ≤ 3 * (2 ^ j * (m + 1) * 3 ^ oddCount T n k) := Nat.mul_le_mul_left 3 ih'
        _ = 2 ^ j * (m + 1) * (3 ^ oddCount T n k * 3) := by ring

end Collatz.P.S0430Aux

open Collatz Collatz.P.S0430Aux in
theorem Collatz.P.S0430 : Collatz.S.S0430 := by
  intro n j hrec
  have hpos3 : 0 < 3 ^ oddCount T n j := by positivity
  have hA : 3 * corr n j ≤ 2 ^ j * oddCount T n j :=
    Nat.le_of_mul_le_mul_right (corr_bound_a n j hrec j le_rfl) hpos3
  have hB0 : corr n j * 3 ^ oddCount T n j ≤
      2 ^ j * (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) *
        3 ^ oddCount T n j := by
    have h := corr_bound_m n j hrec j le_rfl
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) h
  have hB : corr n j ≤
      2 ^ j * (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) :=
    Nat.le_of_mul_le_mul_right hB0 hpos3
  have hmin : 3 * corr n j ≤
      2 ^ j * min (oddCount T n j) (3 * (((Finset.range j).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)) := by
    rw [← Nat.mul_min_mul_left]
    exact le_min hA (by
      calc
        3 * corr n j ≤ 3 * (2 ^ j * (((Finset.range j).filter
            (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)) :=
          Nat.mul_le_mul_left 3 hB
        _ = 2 ^ j * (3 * (((Finset.range j).filter
            (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)) := by ring)
  have haff := affine n j
  calc
    3 * 2 ^ j * T^[j] n = 3 * (2 ^ j * T^[j] n) := by ring
    _ = 3 * (3 ^ oddCount T n j * n + corr n j) := by rw [haff]
    _ = 3 * 3 ^ oddCount T n j * n + 3 * corr n j := by ring
    _ ≤ 3 * 3 ^ oddCount T n j * n +
          2 ^ j * min (oddCount T n j) (3 * (((Finset.range j).filter
            (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)) :=
        Nat.add_le_add_left hmin _
