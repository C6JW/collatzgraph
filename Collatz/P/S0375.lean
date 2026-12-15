import Collatz.S.S0375

namespace Collatz.P.S0375Aux

open Collatz

private lemma T_le_two {n : ℕ} (hn : n ≤ 2) : T n ≤ 2 := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_le_two {n : ℕ} (hn : n ≤ 2) (k : ℕ) : T^[k] n ≤ 2 := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_le_two ih

private lemma T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T
  split_ifs <;> omega

private lemma T_odd {n : ℕ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_mul_period {x p : ℕ} (hper : T^[p] x = x) (q : ℕ) :
    T^[p * q] x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]

private lemma T_iter_mod {x p : ℕ} (hper : T^[p] x = x) (n : ℕ) :
    T^[n] x = T^[n % p] x := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [Function.iterate_add_apply, T_iter_mul_period hper]

private lemma T_iter_per_shift {x p : ℕ} (hper : T^[p] x = x) (r : ℕ) :
    T^[p] (T^[r] x) = T^[r] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]

private lemma localMin_card_rotate {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) (r : ℕ) :
    ((Finset.range p).filter
      (fun i => T^[i] (T^[r] x) % 2 = 0 ∧ T^[i + 1] (T^[r] x) % 2 = 1)).card =
    ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card := by
  refine Finset.card_bij (fun i _ => (i + r) % p) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have h0 : T^[(i + r) % p] x = T^[i] (T^[r] x) := by
      rw [← T_iter_mod hper (i + r), Function.iterate_add_apply]
    have h1 : T^[(i + r) % p + 1] x = T^[i + 1] (T^[r] x) := by
      rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
    rw [h0, h1]
    exact hi.2
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hmod : (i + r) % p = (j + r) % p := hij
    have h1 : i = (i + r + (p - r % p)) % p := by
      have : i + r + (p - r % p) = i + p * (r / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod r p
        have := Nat.mod_lt r hp
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi.1]
    have h2 : j = (j + r + (p - r % p)) % p := by
      have : j + r + (p - r % p) = j + p * (r / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod r p
        have := Nat.mod_lt r hp
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj.1]
    rw [h1, h2, Nat.add_mod (i + r), Nat.add_mod (j + r), hmod]
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨(b + (p - r % p)) % p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hlt : (b + (p - r % p)) % p < p := Nat.mod_lt _ hp
      have hsum : ((b + (p - r % p)) % p + r) % p = b := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : b + (p - r % p) + r = b + p * (r / p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have := Nat.div_add_mod r p
          have := Nat.mod_lt r hp
          omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]
      have h0 : T^[(b + (p - r % p)) % p] (T^[r] x) = T^[b] x := by
        rw [← Function.iterate_add_apply, T_iter_mod hper, hsum]
      have h1 : T^[(b + (p - r % p)) % p + 1] (T^[r] x) = T^[b + 1] x := by
        rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
      exact ⟨hlt, h0.symm ▸ hb.2.1, h1.symm ▸ hb.2.2⟩
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b + (p - r % p) + r = b + p * (r / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod r p
        have := Nat.mod_lt r hp
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]

private lemma pow_oddCount_le (y : ℕ) : ∀ k,
    3 ^ oddCount T y k * y ≤ 2 ^ k * T^[k] y ∧
    (0 < oddCount T y k → 3 ^ oddCount T y k * y < 2 ^ k * T^[k] y)
  | 0 => ⟨by simp [oddCount], by simp [oddCount]⟩
  | k + 1 => by
    obtain ⟨hle, hlt⟩ := pow_oddCount_le y k
    by_cases hev : T^[k] y % 2 = 0
    · have hodd : oddCount T y (k + 1) = oddCount T y k := by
        simp [oddCount, hev]
      have hstep : 2 * T^[k + 1] y = T^[k] y := by
        rw [Function.iterate_succ_apply']
        exact T_even hev
      have hrhs : 2 ^ (k + 1) * T^[k + 1] y = 2 ^ k * T^[k] y := by
        calc 2 ^ (k + 1) * T^[k + 1] y = 2 ^ k * (2 * T^[k + 1] y) := by ring
          _ = 2 ^ k * T^[k] y := by rw [hstep]
      rw [hodd, hrhs]
      exact ⟨hle, hlt⟩
    · have hmod1 : T^[k] y % 2 = 1 := by omega
      have hodd : oddCount T y (k + 1) = oddCount T y k + 1 := by
        simp [oddCount, hmod1]
      have hstep : 2 * T^[k + 1] y = 3 * T^[k] y + 1 := by
        rw [Function.iterate_succ_apply']
        exact T_odd hmod1
      have hstrict : 3 ^ (oddCount T y k + 1) * y < 2 ^ (k + 1) * T^[k + 1] y := by
        have h2pos : 0 < 2 ^ k := by positivity
        calc 3 ^ (oddCount T y k + 1) * y
            = 3 * (3 ^ oddCount T y k * y) := by ring
          _ ≤ 3 * (2 ^ k * T^[k] y) := Nat.mul_le_mul_left 3 hle
          _ < 2 ^ k * (3 * T^[k] y + 1) := by nlinarith
          _ = 2 ^ k * (2 * T^[k + 1] y) := by rw [hstep]
          _ = 2 ^ (k + 1) * T^[k + 1] y := by ring
      rw [hodd]
      exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

end Collatz.P.S0375Aux

theorem Collatz.P.S0375 : Collatz.S.S0375 := by
  intro h205
  obtain ⟨C, hC⟩ := h205
  refine ⟨C, ?_⟩
  intro x p hx hp hper
  open Collatz Collatz.P.S0375Aux in
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (Finset.range p) (fun k => T^[k] x) hne
  have hr : r < p := Finset.mem_range.mp hr_mem
  set y := T^[r] x
  have hy_per : T^[p] y = y := T_iter_per_shift hper r
  have hy_min : ∀ j, y ≤ T^[j] y := by
    intro j
    have heq : T^[j] y = T^[(j + r) % p] x := by
      dsimp only [y]
      rw [← Function.iterate_add_apply, T_iter_mod hper]
    rw [heq]
    exact hr_min ((j + r) % p) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have hy_ge3 : 3 ≤ y := by
    by_contra hlt
    have hle : y ≤ 2 := by omega
    have h1 : T^[p - r] y ≤ 2 := T_iter_le_two hle (p - r)
    have h2 : T^[p - r] y = x := by
      dsimp only [y]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hr), hper]
    omega
  have h3lt2 : 3 ^ oddCount T y p < 2 ^ p := by
    by_cases h0 : oddCount T y p = 0
    · rw [h0, pow_zero]
      exact Nat.one_lt_pow (by omega) (by norm_num)
    · have hstrict := (pow_oddCount_le y p).2 (Nat.pos_of_ne_zero h0)
      rw [hy_per] at hstrict
      exact Nat.lt_of_mul_lt_mul_right hstrict
  have hres := hC y p (by omega) h3lt2 (fun j _ => hy_min j)
  rwa [localMin_card_rotate hp hper r] at hres
