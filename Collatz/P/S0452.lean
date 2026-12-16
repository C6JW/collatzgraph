import Collatz.S.S0452

open Collatz Collatz.D

namespace Collatz.P.S0452Aux

private theorem T3d_one_eq_T : T3d 1 = T := by
  funext n
  rfl

private theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private theorem T_iter_pos {n : ℕ} (hn : 0 < n) : ∀ k, 0 < T^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (T_iter_pos hn k)

private theorem two_mul_T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T; simp [h]; omega

private theorem two_mul_T_odd_le {n : ℕ} (h : n % 2 = 1) (hn : 0 < n) : 2 * T n ≤ 4 * n := by
  unfold T
  have : n % 2 ≠ 0 := by omega
  simp [this]
  omega

private theorem orbit_upper {x : ℕ} (hx : 0 < x) :
    ∀ k, 2 ^ k * T^[k] x ≤ 4 ^ oddCount T x k * x
  | 0 => by simp [oddCount]
  | k + 1 => by
    have ih := orbit_upper hx k
    have hpos := T_iter_pos hx k
    rw [oddCount, Function.iterate_succ_apply']
    by_cases hev : T^[k] x % 2 = 0
    · rw [hev, Nat.add_zero]
      have hmul : 2 ^ (k + 1) * T (T^[k] x) = 2 ^ k * T^[k] x := by
        rw [pow_succ, mul_assoc, two_mul_T_even hev]
      rw [hmul]
      exact ih
    · have hmod : T^[k] x % 2 = 1 := by omega
      rw [hmod, pow_succ]
      have hstep := two_mul_T_odd_le hmod hpos
      calc
        2 ^ (k + 1) * T (T^[k] x) = 2 ^ k * (2 * T (T^[k] x)) := by ring
        _ ≤ 2 ^ k * (4 * T^[k] x) := Nat.mul_le_mul_left _ hstep
        _ = 4 * (2 ^ k * T^[k] x) := by ring
        _ ≤ 4 * (4 ^ oddCount T x k * x) := Nat.mul_le_mul_left _ ih
        _ = 4 ^ oddCount T x k * 4 * x := by ring

end Collatz.P.S0452Aux

theorem Collatz.P.S0452 : Collatz.S.S0452 := by
  rintro ⟨C, hC⟩
  refine ⟨2 * C, ?_⟩
  intro x p hx3 hp hper
  have hx : 0 < x := by omega
  have hbound := hC 1 x p (by decide) (by decide) hp (by simpa [Collatz.P.S0452Aux.T3d_one_eq_T] using hper)
  simp only [Collatz.P.S0452Aux.T3d_one_eq_T, Nat.log_one_right, Nat.zero_add] at hbound
  have hup := Collatz.P.S0452Aux.orbit_upper hx p
  rw [hper] at hup
  have hpow : 2 ^ p ≤ 2 ^ (2 * oddCount T x p) := by
    have h4 : 4 ^ oddCount T x p = 2 ^ (2 * oddCount T x p) := by
      rw [pow_mul]
      norm_num
    rw [h4] at hup
    exact Nat.le_of_mul_le_mul_right hup hx
  have hp_le : p ≤ 2 * oddCount T x p :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  calc
    p ≤ 2 * oddCount T x p := hp_le
    _ ≤ 2 * (C * (((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card + 1) * (Nat.log 2 p + 1)) :=
      Nat.mul_le_mul_left 2 hbound
    _ = 2 * C * (((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card + 1) * (Nat.log 2 p + 1) := by ring
