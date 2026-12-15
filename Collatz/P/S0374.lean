import Collatz.S.S0374

namespace Collatz.P.S0374Aux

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

private lemma T_odd_succ {n : ℕ} (h : n % 2 = 1) : 2 * (T n + 1) = 3 * (n + 1) := by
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

private lemma T_iter_ge_three {x p : ℕ} (hx : 3 ≤ x) (hp : 0 < p)
    (hper : T^[p] x = x) (k : ℕ) : 3 ≤ T^[k] x := by
  rw [T_iter_mod hper]
  by_contra hlt
  have hle : T^[k % p] x ≤ 2 := by omega
  have h1 : T^[p - k % p] (T^[k % p] x) ≤ 2 := T_iter_le_two hle (p - k % p)
  have h2 : T^[p - k % p] (T^[k % p] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hp)), hper]
  omega

private lemma even_run {z : ℕ} : ∀ n, (∀ t < n, T^[t] z % 2 = 0) → 2 ^ n * T^[n] z = z
  | 0, _ => by simp
  | n + 1, hev => by
    have hstep : 2 * T^[n + 1] z = T^[n] z := by
      rw [Function.iterate_succ_apply']
      exact T_even (hev n (Nat.lt_succ_self n))
    have ih := even_run n (fun t ht => hev t (Nat.lt_succ_of_lt ht))
    calc 2 ^ (n + 1) * T^[n + 1] z
        = 2 ^ n * (2 * T^[n + 1] z) := by ring
      _ = 2 ^ n * T^[n] z := by rw [hstep]
      _ = z := ih

private lemma odd_run {z : ℕ} : ∀ n, (∀ t < n, T^[t] z % 2 = 1) →
    2 ^ n * (T^[n] z + 1) = 3 ^ n * (z + 1)
  | 0, _ => by simp
  | n + 1, hodd => by
    have hstep : 2 * (T^[n + 1] z + 1) = 3 * (T^[n] z + 1) := by
      rw [Function.iterate_succ_apply']
      exact T_odd_succ (hodd n (Nat.lt_succ_self n))
    have ih := odd_run n (fun t ht => hodd t (Nat.lt_succ_of_lt ht))
    calc 2 ^ (n + 1) * (T^[n + 1] z + 1)
        = 2 ^ n * (2 * (T^[n + 1] z + 1)) := by ring
      _ = 3 * (2 ^ n * (T^[n] z + 1)) := by rw [hstep]; ring
      _ = 3 * (3 ^ n * (z + 1)) := by rw [ih]
      _ = 3 ^ (n + 1) * (z + 1) := by ring

end Collatz.P.S0374Aux

theorem Collatz.P.S0374 : Collatz.S.S0374 := by
  intro h372
  refine ⟨96, ?_⟩
  intro x p hx hp hper
  open Collatz Collatz.P.S0374Aux in
  set L := 48 * (Nat.log 2 p + 1)
  set M := (Finset.range p).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)
  have hbound : ∀ r, T^[r] x ≤ p ^ 48 := fun r =>
    h372 (T^[r] x) p (T_iter_ge_three hx hp hper r) hp (T_iter_per_shift hper r)
  have hp48_lt : p ^ 48 < 2 ^ L := by
    have hlog : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    calc p ^ 48 < (2 ^ (Nat.log 2 p + 1)) ^ 48 := Nat.pow_lt_pow_left hlog (by norm_num)
      _ = 2 ^ L := by rw [← pow_mul, Nat.mul_comm]
  have heven_hit : ∀ r, T^[r] x % 2 = 0 →
      ∃ k < L, T^[k] (T^[r] x) % 2 = 0 ∧ T^[k + 1] (T^[r] x) % 2 = 1 := by
    intro r hrev
    have hex : ∃ t < L, T^[t] (T^[r] x) % 2 = 1 := by
      by_contra hall
      push Not at hall
      have hall0 : ∀ t < L, T^[t] (T^[r] x) % 2 = 0 := fun t ht => by
        have := hall t ht; omega
      have heq := even_run L hall0
      have hge1 : 1 ≤ T^[L] (T^[r] x) := by
        rw [← Function.iterate_add_apply]
        have := T_iter_ge_three hx hp hper (L + r)
        omega
      have hle : 2 ^ L ≤ T^[r] x := by
        calc 2 ^ L = 2 ^ L * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ L * T^[L] (T^[r] x) := Nat.mul_le_mul_left _ hge1
          _ = T^[r] x := heq
      have := hbound r
      omega
    classical
    let t := Nat.find hex
    have ht : t < L ∧ T^[t] (T^[r] x) % 2 = 1 := Nat.find_spec hex
    have ht_ne : t ≠ 0 := by
      intro h0
      have h1 := ht.2
      rw [h0] at h1
      simp only [Function.iterate_zero_apply] at h1
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht_ne
    refine ⟨k, by omega, ?_, by simpa [hk] using ht.2⟩
    have hmin := Nat.find_min hex (show k < t by omega)
    push Not at hmin
    have := hmin (by omega)
    omega
  have hnext : ∀ i < p, ∃ k < 2 * L, (i + k) % p ∈ M := by
    intro i _hi
    have hex_ev : ∃ s < L + 1, T^[s] (T^[i] x) % 2 = 0 := by
      by_contra hall
      push Not at hall
      have hall1 : ∀ s < L + 1, T^[s] (T^[i] x) % 2 = 1 := fun s hs => by
        have := hall s hs; omega
      have heq := odd_run (L + 1) hall1
      have hcop : Nat.Coprime (2 ^ (L + 1)) (3 ^ (L + 1)) :=
        Nat.Coprime.pow (L + 1) (L + 1) (by decide)
      have hdvd : 2 ^ (L + 1) ∣ T^[i] x + 1 := by
        have hmul : 2 ^ (L + 1) ∣ 3 ^ (L + 1) * (T^[i] x + 1) :=
          ⟨T^[L + 1] (T^[i] x) + 1, heq.symm⟩
        exact hcop.dvd_of_dvd_mul_left hmul
      have hle : 2 ^ (L + 1) ≤ T^[i] x + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hpow : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L)
      have := hbound i
      omega
    obtain ⟨s, hs_lt, hs_ev⟩ := hex_ev
    have hs_ev' : T^[s + i] x % 2 = 0 := by rwa [Function.iterate_add_apply]
    obtain ⟨k, hk_lt, hk0, hk1⟩ := heven_hit (s + i) hs_ev'
    refine ⟨s + k, by omega, ?_⟩
    simp only [M, Finset.mem_filter, Finset.mem_range]
    have h0 : T^[(i + (s + k)) % p] x = T^[k] (T^[s + i] x) := by
      rw [← T_iter_mod hper, ← Function.iterate_add_apply]
      congr 1; omega
    have h1 : T^[(i + (s + k)) % p + 1] x = T^[k + 1] (T^[s + i] x) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h0]
    exact ⟨Nat.mod_lt _ hp, h0.symm ▸ hk0, h1.symm ▸ hk1⟩
  have hsub : Finset.range p ⊆
      (M ×ˢ Finset.range (2 * L)).image (fun jk => (jk.1 + (p - jk.2 % p)) % p) := by
    intro i hi
    have hi_lt : i < p := Finset.mem_range.mp hi
    obtain ⟨k, hk_lt, hmem⟩ := hnext i hi_lt
    refine Finset.mem_image.mpr ⟨((i + k) % p, k), Finset.mem_product.mpr ⟨hmem, Finset.mem_range.mpr hk_lt⟩, ?_⟩
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i + k + (p - k % p) = i + p * (k / p + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.div_add_mod k p
      have := Nat.mod_lt k hp
      omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt]
  have hcard : p ≤ M.card * (2 * L) := by
    calc p = (Finset.range p).card := (Finset.card_range p).symm
      _ ≤ ((M ×ˢ Finset.range (2 * L)).image (fun jk => (jk.1 + (p - jk.2 % p)) % p)).card :=
        Finset.card_le_card hsub
      _ ≤ (M ×ˢ Finset.range (2 * L)).card := Finset.card_image_le
      _ = M.card * (2 * L) := by rw [Finset.card_product, Finset.card_range]
  calc p ≤ M.card * (2 * L) := hcard
    _ = 96 * M.card * (Nat.log 2 p + 1) := by dsimp only [L]; ring
    _ ≤ 96 * (M.card + 1) * (Nat.log 2 p + 1) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      omega
