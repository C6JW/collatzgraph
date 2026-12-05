import Collatz.Known.Tasks.T003

namespace Collatz.Loop

theorem two_T_even' {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [if_pos h]; omega

theorem two_T_odd' {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

theorem T003_affine (n : ℕ) : ∀ k : ℕ,
    2 ^ k * T^[k] n = 3 ^ oddCount T n k * n + corr n k := by
  intro k
  induction k with
  | zero => simp [oddCount, corr]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · have hT := two_T_even' h
      simp only [oddCount, corr, h, if_neg (show ¬ (0 = 1) by omega), Nat.add_zero]
      calc 2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ = _ := by rw [hT, ih]
    · have hT := two_T_odd' h
      simp only [oddCount, corr, h, if_true]
      calc 2 ^ (k + 1) * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
        _ = 3 * (2 ^ k * T^[k] n) + 2 ^ k := by rw [hT]; ring
        _ = _ := by rw [ih]; ring

theorem T003_proved : T003_statement := by
  refine ⟨T003_affine, ?_⟩
  intro x p hx hp
  have hA := T003_affine x p
  have h2p : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
  constructor
  · intro hcyc
    rw [hcyc] at hA
    have hcpos : 0 < corr x p := by
      rcases Nat.eq_zero_or_pos (corr x p) with h0 | h0
      · exfalso
        have ha : oddCount T x p ≠ 0 := by
          intro ha
          rw [ha, h0] at hA
          simp at hA
          have : 2 ^ p * x = 1 * x := by simpa using hA
          have := Nat.eq_of_mul_eq_mul_right hx this
          omega
        -- some odd step: then corr positive
        have : ∀ k, oddCount T x k ≠ 0 → 0 < corr x k := by
          intro k
          induction k with
          | zero => intro h; exact absurd rfl h
          | succ k ih =>
            intro h
            rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h2 | h2
            · simp only [oddCount, h2, Nat.add_zero] at h
              simp only [corr, h2, if_neg (show ¬ (0 = 1) by omega)]
              exact ih h
            · simp only [corr, h2, if_true]
              positivity
        exact absurd (this p ha) (by omega)
      · exact h0
    have hlt : 3 ^ oddCount T x p * x < 2 ^ p * x := by omega
    have h3 : 3 ^ oddCount T x p < 2 ^ p := Nat.lt_of_mul_lt_mul_right hlt
    refine ⟨h3, ?_⟩
    rw [Nat.mul_sub, Nat.mul_comm x, Nat.mul_comm x]
    omega
  · rintro ⟨h3, heq⟩
    rw [Nat.mul_sub, Nat.mul_comm x, Nat.mul_comm x] at heq
    have hle : 3 ^ oddCount T x p * x ≤ 2 ^ p * x := Nat.mul_le_mul_right x h3.le
    have : 2 ^ p * T^[p] x = 2 ^ p * x := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this

end Collatz.Loop
