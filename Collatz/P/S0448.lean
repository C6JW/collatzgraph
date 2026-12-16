import Collatz.S.S0448

open Collatz

namespace Collatz.P.S0448Aux

private theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs with h <;> omega

private theorem T_iter_pos {n : ℕ} (hn : 0 < n) : ∀ k, 0 < T^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (T_iter_pos hn k)

private theorem T_one_or_two {n : ℕ} (h : n = 1 ∨ n = 2) : T n = 1 ∨ T n = 2 := by
  rcases h with rfl | rfl
  · right; decide
  · left; decide

private theorem T_iter_one_or_two {n : ℕ} (h : n = 1 ∨ n = 2) :
    ∀ k, T^[k] n = 1 ∨ T^[k] n = 2
  | 0 => h
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_one_or_two (T_iter_one_or_two h k)

private theorem T_iter_mul_periodic {x p : ℕ} (hper : T^[p] x = x) :
    ∀ k, T^[k * p] x = x
  | 0 => by simp
  | k + 1 => by
    rw [Nat.add_mul, Nat.one_mul, add_comm, Function.iterate_add_apply,
      T_iter_mul_periodic hper k, hper]

private theorem oddCount_add (n a b : ℕ) :
    oddCount T n (a + b) = oddCount T n a + oddCount T (T^[a] n) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc]
    congr 1
    rw [add_comm a b, Function.iterate_add_apply]

private theorem oddCount_mul_periodic {x p : ℕ} (hper : T^[p] x = x) :
    ∀ k, oddCount T x (k * p) = k * oddCount T x p
  | 0 => by simp [oddCount]
  | k + 1 => by
    rw [Nat.add_mul, Nat.one_mul, oddCount_add, T_iter_mul_periodic hper k,
      oddCount_mul_periodic hper k]
    ring

private theorem two_mul_T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T; rw [if_pos h]; omega

private theorem two_mul_T_odd {n : ℕ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

private theorem orbit_bound (x : ℕ) :
    ∀ k, 3 ^ oddCount T x k * x ≤ 2 ^ k * T^[k] x ∧
      (0 < oddCount T x k → 3 ^ oddCount T x k * x < 2 ^ k * T^[k] x)
  | 0 => ⟨by simp [oddCount], by simp [oddCount]⟩
  | k + 1 => by
    obtain ⟨hle, hlt⟩ := orbit_bound x k
    rw [oddCount, Function.iterate_succ_apply']
    by_cases hev : T^[k] x % 2 = 0
    · rw [hev, Nat.add_zero]
      have hmul : 2 ^ (k + 1) * T (T^[k] x) = 2 ^ k * T^[k] x := by
        rw [pow_succ, mul_assoc, two_mul_T_even hev]
      rw [hmul]
      exact ⟨hle, hlt⟩
    · have hmod : T^[k] x % 2 = 1 := by omega
      rw [hmod, pow_succ]
      have hmul : 2 ^ (k + 1) * T (T^[k] x) = 3 * (2 ^ k * T^[k] x) + 2 ^ k := by
        calc
          2 ^ (k + 1) * T (T^[k] x)
              = 2 ^ k * (2 * T (T^[k] x)) := by ring
          _ = 2 ^ k * (3 * T^[k] x + 1) := by rw [two_mul_T_odd hmod]
          _ = 3 * (2 ^ k * T^[k] x) + 2 ^ k := by ring
      have hpos2 : 0 < 2 ^ k := by positivity
      have hstrict : 3 ^ oddCount T x k * 3 * x < 2 ^ (k + 1) * T (T^[k] x) := by
        rw [hmul]
        nlinarith
      exact ⟨hstrict.le, fun _ => hstrict⟩

end Collatz.P.S0448Aux

theorem Collatz.P.S0448 : Collatz.S.S0448 := by
  intro h446 x p hx hp hper
  by_contra hnot
  push Not at hnot
  have hge2 : ∀ i, 2 ≤ T^[i] x := by
    intro i
    have hpos := Collatz.P.S0448Aux.T_iter_pos hx i
    by_contra hlt2
    have heq1 : T^[i] x = 1 := by omega
    have h12 := Collatz.P.S0448Aux.T_iter_one_or_two (Or.inl heq1) (i * p - i)
    have hmul : i * p = (i * p - i) + i := by
      have : i ≤ i * p := Nat.le_mul_of_pos_right i hp
      omega
    rw [← Function.iterate_add_apply, ← hmul, Collatz.P.S0448Aux.T_iter_mul_periodic hper i] at h12
    rcases h12 with h1 | h2
    · exact hnot.1 h1
    · exact hnot.2 h2
  set q := oddCount T x p
  have hpow : 3 ^ q < 2 ^ p := by
    by_cases hq0 : q = 0
    · rw [hq0, pow_zero]
      exact Nat.one_lt_two_pow hp.ne'
    · have hlt := (Collatz.P.S0448Aux.orbit_bound x p).2 (Nat.pos_of_ne_zero hq0)
      rw [hper] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
  have hpowR : (3 : ℝ) ^ q < (2 : ℝ) ^ p := by exact_mod_cast hpow
  have hlog : (q : ℝ) * Real.log 3 < (p : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) hpowR
    simpa [Real.log_pow] using h1
  set δ : ℝ := (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3
  have hδ : 0 < δ := sub_pos.mpr hlog
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have hkpos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0, Nat.cast_zero] at hk
    have : 0 < 2 / δ := by positivity
    linarith
  have hpow_k : 3 ^ oddCount T x (k * p) < 2 ^ (k * p) := by
    rw [Collatz.P.S0448Aux.oddCount_mul_periodic hper k, mul_comm k q, mul_comm k p,
      pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hpow hkpos.ne'
  have hper_k : x ≤ T^[k * p] x := by
    rw [Collatz.P.S0448Aux.T_iter_mul_periodic hper k]
  have hbound := h446 x (k * p) 2 hx (le_refl 2) hpow_k hper_k (fun i _ _ => hge2 i)
  rw [Collatz.P.S0448Aux.oddCount_mul_periodic hper k] at hbound
  push_cast at hbound
  have hkd : (k : ℝ) * δ ≤ 2 := by
    have : ((k : ℝ) * (p : ℝ) * Real.log 2 - (k : ℝ) * (q : ℝ) * Real.log 3) * 2 =
        2 * ((k : ℝ) * δ) := by
      dsimp only [δ]
      ring
    linarith
  have hkgt : 2 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
  linarith
