import Collatz.S.S0375

namespace Collatz.P.S0375Aux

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

private lemma oddCount_pow_bound (n k : ℕ) (hn : 0 < n) :
    3 ^ (oddCount T n k) * n ≤ 2 ^ k * T^[k] n ∧
    (0 < oddCount T n k → 3 ^ (oddCount T n k) * n < 2 ^ k * T^[k] n) := by
  induction k with
  | zero =>
    simp [oddCount]
  | succ k ih =>
    obtain ⟨ih_le, ih_lt⟩ := ih
    set y := T^[k] n
    have hy : 0 < y := T_iter_pos hn k
    by_cases hmod : y % 2 = 0
    · have hodd : oddCount T n (k + 1) = oddCount T n k := by
        simp [oddCount, y, hmod]
      have h2T : 2 * T y = y := by unfold T; simp [hmod]; omega
      have hrhs : 2 ^ (k + 1) * T^[k + 1] n = 2 ^ k * y := by
        rw [pow_succ, Function.iterate_succ_apply']
        calc 2 ^ k * 2 * T y = 2 ^ k * (2 * T y) := by ring
          _ = 2 ^ k * y := by rw [h2T]
      rw [hodd, hrhs]
      exact ⟨ih_le, ih_lt⟩
    · have hmod1 : y % 2 = 1 := by omega
      have hodd : oddCount T n (k + 1) = oddCount T n k + 1 := by
        simp [oddCount, y, hmod1]
      have h2T : 2 * T y = 3 * y + 1 := by unfold T; simp [hmod]; omega
      have hstrict : 3 ^ (oddCount T n (k + 1)) * n < 2 ^ (k + 1) * T^[k + 1] n := by
        rw [hodd, pow_succ, pow_succ, Function.iterate_succ_apply']
        calc 3 ^ oddCount T n k * 3 * n
            = 3 * (3 ^ oddCount T n k * n) := by ring
          _ ≤ 3 * (2 ^ k * y) := Nat.mul_le_mul_left 3 ih_le
          _ = 2 ^ k * (3 * y) := by ring
          _ < 2 ^ k * (3 * y + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
          _ = 2 ^ k * (2 * T y) := by rw [h2T]
          _ = 2 ^ k * 2 * T y := by ring
      exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

private lemma mod_add_cancel_lt {a b k p : ℕ} (ha : a < p) (hb : b < p) (hk : k < p)
    (heq : (a + k) % p = (b + k) % p) : a = b := by
  have h1 : (a + k) % p = if a + k < p then a + k else a + k - p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have h2 : (b + k) % p = if b + k < p then b + k else b + k - p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at heq
  split_ifs at heq <;> omega

end Collatz.P.S0375Aux

theorem Collatz.P.S0375 : Collatz.S.S0375 := by
  intro h205
  obtain ⟨C, hC⟩ := h205
  use C
  intro x p hx hp hper
  open Collatz Collatz.P.S0375Aux in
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
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hle2 : T^[p - k₀] m ≤ 2 := T_iter_le_two (by omega) (p - k₀)
    omega
  have h3lt2 : 3 ^ (oddCount T m p) < 2 ^ p := by
    by_cases h0 : oddCount T m p = 0
    · rw [h0, pow_zero]
      exact Nat.one_lt_pow (by omega) (by norm_num)
    · have hlt := (oddCount_pow_bound m p hm_pos).2 (by omega)
      rw [hm_per] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
  have h205_res := hC m p hm_ge2 h3lt2 (fun j _ => hm_min j)
  set S_m := (Finset.range p).filter (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)
  set S_x := (Finset.range p).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)
  have hcard : S_m.card ≤ S_x.card := by
    let f : ℕ → ℕ := fun i => (i + k₀) % p
    have hmaps : Set.MapsTo f (S_m : Set ℕ) (S_x : Set ℕ) := by
      intro i hi
      obtain ⟨hi_r, h0, h1⟩ := Finset.mem_filter.mp hi
      have hfi_lt : f i < p := Nat.mod_lt _ hp
      have heq0 : T^[f i] x = T^[i] m := by
        dsimp only [f, m]
        rw [← T_iter_mod hper (i + k₀), Function.iterate_add_apply]
      have heq1 : T^[f i + 1] x = T^[i + 1] m := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq0]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfi_lt, by rwa [heq0], by rwa [heq1]⟩
    have hinj : Set.InjOn f (S_m : Set ℕ) := by
      intro a ha b hb heq
      have ha_lt : a < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact mod_add_cancel_lt ha_lt hb_lt hk₀ heq
    exact Finset.card_le_card_of_injOn f hmaps hinj
  calc p ≤ C * (S_m.card + 1) * (Nat.log 2 p + 1) := h205_res
    _ ≤ C * (S_x.card + 1) * (Nat.log 2 p + 1) := by
      gcongr
