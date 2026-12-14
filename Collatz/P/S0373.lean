import Collatz.S.S0373

namespace Collatz.P.S0373Aux

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma T_le_two {n : ℕ} (hn : n ≤ 2) : T n ≤ 2 := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_le_two {n : ℕ} (hn : n ≤ 2) (k : ℕ) : T^[k] n ≤ 2 := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_le_two ih

private lemma T_iter_mul_period {x p : ℕ} (hper : T^[p] x = x) (q : ℕ) :
    T^[p * q] x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]

private lemma T_iter_mod {x p : ℕ} (hper : T^[p] x = x) (n : ℕ) :
    T^[n] x = T^[n % p] x := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [Function.iterate_add_apply, T_iter_mul_period hper]

end Collatz.P.S0373Aux

theorem Collatz.P.S0373 : Collatz.S.S0373 := by
  intro h310 h183 x p hx hp hper
  open Collatz Collatz.P.S0373Aux in
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.range p) (fun k => T^[k] x) hne
  have hk₀ : k₀ < p := Finset.mem_range.mp hk₀_mem
  set m := T^[k₀] x
  have hm_pos : 0 < m := T_iter_pos (by omega) k₀
  have hm_per : T^[p] m = m := by
    dsimp only [m]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hm_min : ∀ j, m ≤ T^[j] m := by
    intro j
    have heq : T^[j] m = T^[(j + k₀) % p] x := by
      dsimp only [m]
      rw [← Function.iterate_add_apply, T_iter_mod hper]
    rw [heq]
    exact hk₀_min ((j + k₀) % p) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have hx_eq : T^[p - k₀] m = x := by
    dsimp only [m]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hk₀), hper]
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    have hle2 : T^[p - k₀] m ≤ 2 := T_iter_le_two (by omega) (p - k₀)
    omega
  have h183_res := h183 m p hm_pos hp hm_per hm_min
  rcases h183_res with hm1 | ⟨hp_big, hm_lt⟩
  · exact absurd hm1 hm_ne_one
  · have h310_res := h310 m (p - k₀) (by omega) (fun i _ => hm_min i)
    rw [hx_eq] at h310_res
    have hp_le_p15 : p ≤ p ^ 15 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ 15 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hsum : m + (p - k₀) ≤ p ^ 16 := by
      calc m + (p - k₀)
          ≤ p ^ 15 + p := by omega
        _ ≤ p ^ 15 + p ^ 15 := Nat.add_le_add_left hp_le_p15 _
        _ = 2 * p ^ 15 := by ring
        _ ≤ p * p ^ 15 := Nat.mul_le_mul_right _ (by omega)
        _ = p ^ 16 := by rw [← pow_succ']
    calc x ≤ (m + (p - k₀)) ^ 3 := h310_res
      _ ≤ (p ^ 16) ^ 3 := Nat.pow_le_pow_left hsum 3
      _ = p ^ 48 := by rw [← pow_mul]
