import Collatz.S.S0007

namespace Collatz.P.S0007Aux

open Collatz

theorem two_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [if_pos h]; omega

theorem two_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

theorem inv (m k : ℕ) (hm : ∀ j, j ≤ k → m ≤ T^[j] m) : ∀ j, j ≤ k →
    2 ^ j * T^[j] m * m ^ (oddCount T m j) ≤ m * (3 * m + 1) ^ (oddCount T m j) := by
  intro j
  induction j with
  | zero => intro _; simp [oddCount]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hx := hm j (by omega)
    set x := T^[j] m with hxdef
    have hs : T^[j + 1] m = T x := Function.iterate_succ_apply' T j m
    simp only [oddCount]
    rw [hs, ← hxdef]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, Nat.add_zero]
      have := two_T_even h
      calc 2 ^ (j + 1) * T x * m ^ oddCount T m j
          = 2 ^ j * (2 * T x) * m ^ oddCount T m j := by ring
        _ = 2 ^ j * x * m ^ oddCount T m j := by rw [this]
        _ ≤ _ := ih'
    · rw [h]
      have h2 := two_T_odd h
      have key : (3 * x + 1) * m ≤ x * (3 * m + 1) := by nlinarith
      calc 2 ^ (j + 1) * T x * m ^ (oddCount T m j + 1)
          = 2 ^ j * (2 * T x) * m ^ oddCount T m j * m := by ring
        _ = 2 ^ j * m ^ oddCount T m j * ((3 * x + 1) * m) := by rw [h2]; ring
        _ ≤ 2 ^ j * m ^ oddCount T m j * (x * (3 * m + 1)) :=
            Nat.mul_le_mul_left _ key
        _ = (2 ^ j * x * m ^ oddCount T m j) * (3 * m + 1) := by ring
        _ ≤ (m * (3 * m + 1) ^ oddCount T m j) * (3 * m + 1) := Nat.mul_le_mul_right _ ih'
        _ = m * (3 * m + 1) ^ (oddCount T m j + 1) := by ring

end Collatz.P.S0007Aux

theorem Collatz.P.S0007 : Collatz.S.S0007 := by
  intro m k hm hk
  have h := Collatz.P.S0007Aux.inv m k hk k le_rfl
  have hx := hk k le_rfl
  have h2 : m * (2 ^ k * m ^ Collatz.oddCount Collatz.T m k)
      ≤ m * (3 * m + 1) ^ Collatz.oddCount Collatz.T m k := by
    calc m * (2 ^ k * m ^ Collatz.oddCount Collatz.T m k)
        = 2 ^ k * m * m ^ Collatz.oddCount Collatz.T m k := by ring
      _ ≤ 2 ^ k * Collatz.T^[k] m * m ^ Collatz.oddCount Collatz.T m k := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hx
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left h2 hm
