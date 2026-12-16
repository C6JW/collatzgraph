import Collatz.S.S0476

namespace Collatz.P.S0476Aux

open Collatz

lemma T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  rw [T]
  split_ifs <;> omega

lemma T_iter_pos {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < T^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

lemma T_iter_one_le_two (m : ℕ) : T^[m] 1 ≤ 2 := by
  have h : T^[m] 1 = 1 ∨ T^[m] 1 = 2 := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases ih with h | h
      · right; rw [Function.iterate_succ_apply', h]; rfl
      · left; rw [Function.iterate_succ_apply', h]; rfl
  omega

lemma iter_mod_period {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) (n : ℕ) :
    T^[n] x = T^[n % p] x := by
  have hmul : ∀ q : ℕ, T^[q * p] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  conv_lhs => rw [← Nat.div_add_mod n p]
  rw [add_comm, mul_comm p (n / p), Function.iterate_add_apply, hmul]

lemma add_cancel_mod (i0 p : ℕ) (hp : 0 < p) : (i0 + (p - i0 % p)) % p = 0 := by
  have hlt : i0 % p < p := Nat.mod_lt i0 hp
  have hdiv : p * (i0 / p) + i0 % p = i0 := Nat.div_add_mod i0 p
  have heq : i0 + (p - i0 % p) = (i0 / p + 1) * p := by
    have : i0 + (p - i0 % p) = p * (i0 / p) + p := by omega
    linarith
  rw [heq, Nat.mul_mod_left]

lemma sw_shift_period {x p : ℕ} (hp : 0 < p) (hper : T^[p] x = x) (i0 : ℕ) :
    ((Finset.range p).filter
      (fun i => T^[i] (T^[i0] x) % 2 = 0 ∧ T^[i + 1] (T^[i0] x) % 2 = 1)).card =
    ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card := by
  have h0 : (i0 + (p - i0 % p)) % p = 0 := add_cancel_mod i0 p hp
  refine Finset.card_bij (fun i _ => (i + i0) % p) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hp, ?_, ?_⟩
    · have h1 : T^[i] (T^[i0] x) = T^[(i + i0) % p] x := by
        rw [← Function.iterate_add_apply, iter_mod_period hp hper]
      rw [← h1]
      exact hi.2.1
    · have h2 : T^[i + 1] (T^[i0] x) = T^[(i + i0) % p + 1] x := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← Function.iterate_add_apply, iter_mod_period hp hper]
      rw [← h2]
      exact hi.2.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have hmod : (a + i0) % p = (b + i0) % p := hab
    have h1 : a % p = b % p := by
      have hsub : (a + i0 + (p - i0 % p)) % p = (b + i0 + (p - i0 % p)) % p := by
        rw [Nat.add_mod (a + i0), Nat.add_mod (b + i0), hmod]
      have hcancel : ∀ u : ℕ, (u + i0 + (p - i0 % p)) % p = u % p := by
        intro u
        rw [show u + i0 + (p - i0 % p) = u + (i0 + (p - i0 % p)) by omega,
          Nat.add_mod, h0, add_zero, Nat.mod_mod]
      rw [hcancel, hcancel] at hsub
      exact hsub
    rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h1
    exact h1
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    let a := (b + (p - i0 % p)) % p
    have ha_lt : a < p := Nat.mod_lt _ hp
    have ha_eq : (a + i0) % p = b := by
      dsimp only [a]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show b + (p - i0 % p) + i0 = b + (i0 + (p - i0 % p)) by omega,
        Nat.add_mod, h0, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb.1]
    refine ⟨a, ?_, ha_eq⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ha_lt, ?_, ?_⟩
    · have h1 : T^[a] (T^[i0] x) = T^[b] x := by
        rw [← Function.iterate_add_apply, iter_mod_period hp hper, ha_eq]
      rw [h1]
      exact hb.2.1
    · have h2 : T^[a + 1] (T^[i0] x) = T^[b + 1] x := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← Function.iterate_add_apply, iter_mod_period hp hper, ha_eq]
      rw [h2]
      exact hb.2.2

end Collatz.P.S0476Aux

open Collatz Collatz.P.S0476Aux in
theorem Collatz.P.S0476 : Collatz.S.S0476 := by
  rintro ⟨C, h472⟩ h183
  refine ⟨C + 15, ?_⟩
  intro x p hx hp hper
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image (Finset.range p) (fun i => T^[i] x) hne
  have hi0_lt : i0 < p := Finset.mem_range.mp hi0_mem
  set m : ℕ := T^[i0] x
  have hm_pos : 0 < m := T_iter_pos (by omega) i0
  have hm_per : T^[p] m = m := by
    dsimp only [m]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hm_min : ∀ j : ℕ, m ≤ T^[j] m := by
    intro j
    have heq : T^[j] m = T^[(j + i0) % p] x := by
      dsimp only [m]
      rw [← Function.iterate_add_apply, iter_mod_period hp hper]
    rw [heq]
    exact hi0_min _ (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have hm_ne1 : m ≠ 1 := by
    intro h1
    have hx_eq : x = T^[p - i0] 1 := by
      rw [← h1]
      dsimp only [m]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hi0_lt), hper]
    have hle2 : T^[p - i0] 1 ≤ 2 := T_iter_one_le_two (p - i0)
    omega
  have hmp : m < p ^ 15 := by
    rcases h183 m p hm_pos hp hm_per hm_min with h1 | ⟨_, hlt⟩
    · exact (hm_ne1 h1).elim
    · exact hlt
  have hlog_bound : Nat.log 2 m ≤ 15 * (Nat.log 2 p + 1) := by
    have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
    have hpow : p ^ 15 < 2 ^ (15 * (Nat.log 2 p + 1)) := by
      calc
        p ^ 15 < (2 ^ (Nat.log 2 p + 1)) ^ 15 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ = 2 ^ (15 * (Nat.log 2 p + 1)) := by rw [← pow_mul, mul_comm]
    have hm_lt : m < 2 ^ (15 * (Nat.log 2 p + 1)) := hmp.trans hpow
    have hlt_log : Nat.log 2 m < 15 * (Nat.log 2 p + 1) :=
      Nat.log_lt_of_lt_pow (by omega) hm_lt
    omega
  have h472_mp := h472 m p hm_pos
  have hsw : ((Finset.range p).filter
      (fun i => T^[i] m % 2 = 0 ∧ T^[i + 1] m % 2 = 1)).card =
      ((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card :=
    sw_shift_period hp hper i0
  rw [hsw] at h472_mp
  set s : ℕ :=
    ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card
  have h15 : 15 * (Nat.log 2 p + 1) ≤ 15 * (s + 1) * (Nat.log 2 p + 1) := by
    have : 15 ≤ 15 * (s + 1) := Nat.le_mul_of_pos_right 15 (Nat.succ_pos s)
    exact Nat.mul_le_mul_right _ this
  calc
    p ≤ Nat.log 2 m + C * (s + 1) * (Nat.log 2 p + 1) := h472_mp
    _ ≤ 15 * (s + 1) * (Nat.log 2 p + 1) + C * (s + 1) * (Nat.log 2 p + 1) := by omega
    _ = (C + 15) * (s + 1) * (Nat.log 2 p + 1) := by ring
