import Collatz.S.S0221
import Collatz.P.S0004
import Collatz.P.S0108
import Collatz.P.S0183

namespace Collatz.P

private lemma iter_mod_period' {x p : ℕ} (hper : T^[p] x = x) (n : ℕ) :
    T^[n] x = T^[n % p] x := by
  have hmul : ∀ q : ℕ, T^[p * q] x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n p, Function.iterate_add_apply, hmul (n / p)]

private lemma iter_add_period_shift' {x p : ℕ} (hper : T^[p] x = x) (r : ℕ) :
    T^[p] (T^[r] x) = T^[r] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]

private lemma localMin_card_rotate' {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) (r : ℕ) :
    ((Finset.range p).filter
      (fun i => T^[i] (T^[r] x) % 2 = 0 ∧ T^[i + 1] (T^[r] x) % 2 = 1)).card =
    ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card := by
  refine Finset.card_bij (fun i _ => (i + r) % p) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have h0 : T^[(i + r) % p] x = T^[i] (T^[r] x) := by
      rw [← iter_mod_period' hper (i + r), Function.iterate_add_apply]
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
        rw [← Function.iterate_add_apply, iter_mod_period' hper, hsum]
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

private lemma cycle_has_min' {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) :
    ∃ r, r < p ∧ ∀ j, T^[r] x ≤ T^[j] (T^[r] x) := by
  let S := (Finset.range p).image (fun i => T^[i] x)
  have hne : S.Nonempty := ⟨T^[0] x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S id hne
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hyS
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  intro j
  rw [← Function.iterate_add_apply, iter_mod_period' hper (j + r)]
  exact hymin (T^[(j + r) % p] x)
    (Finset.mem_image.mpr ⟨(j + r) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)

private lemma iter_T_zero' (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; decide

private lemma iter_T_one_le_two' (k : ℕ) : T^[k] 1 ≤ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h : T^[k] 1 = 0 ∨ T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by omega
    rcases h with h | h | h <;> rw [h] <;> decide

theorem S0221 : Collatz.S.S0221 := by
  intro x p hx3 hp hper
  obtain ⟨r, hr, hmin⟩ := cycle_has_min' hp hper
  set y := T^[r] x with hy_def
  have hper_y : T^[p] y = y := iter_add_period_shift' hper r
  have hy_ge3 : 3 ≤ y := by
    by_contra hlt
    have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    have hreach : T^[p - r] y = x := by
      rw [hy_def, ← Function.iterate_add_apply, show p - r + r = p by omega, hper]
    rcases hy_cases with hy0 | hy1 | hy2
    · rw [hy0, iter_T_zero'] at hreach; omega
    · have := iter_T_one_le_two' (p - r); rw [← hy1, hreach] at this; omega
    · have h1 := hmin 1
      have hT2 : T^[1] 2 = 1 := by decide
      rw [hy2, hT2] at h1
      omega
  have h183y := Collatz.P.S0183 y p (by omega) hp hper_y hmin
  have ⟨_, hy_lt⟩ : 100000 < p ∧ y < p ^ 15 := by
    rcases h183y with hy1 | hok
    · omega
    · exact hok
  have hK_gt : 5 * p < 8 * oddCount T y p := by
    by_contra hle
    have := Collatz.P.S0004 y p (by omega) hp hper_y (by omega)
    omega
  have htel := Collatz.P.S0108 y p hy_ge3 hp hper_y
  have hm_eq : ((Finset.range p).filter
      (fun i => T^[i] y % 2 = 0 ∧ T^[i + 1] y % 2 = 1)).card =
      ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card :=
    localMin_card_rotate' hp hper r
  set m := ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card
  rw [hm_eq] at htel
  have hpow8 : (2 ^ oddCount T y p) ^ 8 ≤ ((y + 1) ^ (2 ^ m)) ^ 8 :=
    Nat.pow_le_pow_left htel 8
  have hy1_le : y + 1 ≤ p ^ 15 := by omega
  calc
    2 ^ (5 * p) ≤ 2 ^ (8 * oddCount T y p) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (2 ^ oddCount T y p) ^ 8 := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ ((y + 1) ^ (2 ^ m)) ^ 8 := hpow8
    _ ≤ ((p ^ 15) ^ (2 ^ m)) ^ 8 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hy1_le _) 8
    _ = p ^ (120 * 2 ^ m) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring

end Collatz.P
