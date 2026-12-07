import Collatz.S.S0081

open Collatz

namespace Collatz.P.S0081Aux

theorem T_pos {m : ℕ} (hm : 0 < m) : 0 < T m := by
  unfold T
  split <;> omega

theorem iterate_T_pos {m : ℕ} (hm : 0 < m) : ∀ j, 0 < T^[j] m
  | 0 => hm
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (iterate_T_pos hm j)

theorem T_two_mul (y : ℕ) : T (2 * y) = y := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem iterate_T_two_pow_mul (m : ℕ) : ∀ e, T^[e] (2 ^ e * m) = m
  | 0 => by simp
  | e + 1 => by
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, T_two_mul]
    exact iterate_T_two_pow_mul m e

theorem iterate_T_two_pow_mul_lt (m : ℕ) : ∀ e i, i < e → T^[i] (2 ^ e * m) = 2 ^ (e - i) * m
  | e, 0, _ => by simp
  | e + 1, i + 1, hi => by
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, T_two_mul]
    have hlt : i < e := by omega
    have hsub : e + 1 - (i + 1) = e - i := by omega
    rw [hsub]
    exact iterate_T_two_pow_mul_lt m e i hlt

theorem reaches_trans {a b c : ℕ} (h1 : Reaches T a b) (h2 : Reaches T b c) : Reaches T a c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩

end Collatz.P.S0081Aux

open Collatz.P.S0081Aux in
theorem Collatz.P.S0081 : Collatz.S.S0081 := by
  intro h77 hV h78 n hn
  by_contra hnot
  classical
  have hex : ∃ m, ∃ k, T^[k] n = m := ⟨n, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨k0, hk0⟩ : ∃ k, T^[k] n = m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    rw [← hk0]
    exact iterate_T_pos hn k0
  have hm_min : ∀ i, m ≤ T^[i] m := by
    intro i
    apply Nat.find_min' hex
    exact ⟨i + k0, by rw [Function.iterate_add_apply, hk0]⟩
  have hm_not : ¬ Reaches T m 1 := by
    intro hm1
    exact hnot (reaches_trans ⟨k0, hk0⟩ hm1)
  have hm_gt : 1500000000 < m := by
    by_contra hle
    exact hm_not (hV m hm_pos (by omega))
  obtain ⟨e, j, hj_le, h3, hrise⟩ := h77 m hm_pos hm_min
  have h2m_pos : 0 < 2 ^ e * m := Nat.mul_pos (by positivity) hm_pos
  obtain ⟨i, hi_lt, hodd, hdisj⟩ := h78 (2 ^ e * m) j h2m_pos h3 hrise
  have hei : e ≤ i := by
    by_contra hlt
    have heq := iterate_T_two_pow_mul_lt m e i (by omega)
    rw [heq] at hodd
    have hsub : 1 ≤ e - i := by omega
    have heven : 2 ∣ 2 ^ (e - i) * m := by
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
    omega
  have hx_eq : T^[i] (2 ^ e * m) = T^[i - e] m := by
    have hadd : i = (i - e) + e := by omega
    conv_lhs => rw [hadd]
    rw [Function.iterate_add_apply, iterate_T_two_pow_mul]
  have hm_le_x : m ≤ T^[i] (2 ^ e * m) := by
    rw [hx_eq]
    exact hm_min (i - e)
  rcases hdisj with hsmall | hpow
  · omega
  · have h1 : m ^ 25 ≤ (4 * m) ^ 20 := by
      calc m ^ 25 ≤ (T^[i] (2 ^ e * m)) ^ 25 := Nat.pow_le_pow_left hm_le_x 25
      _ ≤ j := hpow
      _ ≤ (4 * m) ^ 20 := hj_le
    have h2 : m ^ 5 * m ^ 20 ≤ 4 ^ 20 * m ^ 20 := by
      have hm25 : m ^ 5 * m ^ 20 = m ^ 25 := by rw [← pow_add]
      rw [hm25, ← mul_pow]
      exact h1
    have h3' : m ^ 5 ≤ 4 ^ 20 := Nat.le_of_mul_le_mul_right h2 (by positivity)
    have h4 : 256 ^ 5 < m ^ 5 := Nat.pow_lt_pow_left (by omega) (by omega)
    norm_num at h3' h4
    omega
