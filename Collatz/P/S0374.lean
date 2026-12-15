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

private lemma two_mul_T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T
  simp [h]
  omega

private lemma two_mul_T_odd_succ {n : ℕ} (h : n % 2 = 1) : 2 * (T n + 1) = 3 * (n + 1) := by
  unfold T
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]
  omega

private lemma even_run_mul (y L : ℕ) (h : ∀ j < L, T^[j] y % 2 = 0) :
    2 ^ L * T^[L] y = y := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hL : T^[L] y % 2 = 0 := h L (Nat.lt_succ_self L)
    have hprev : ∀ j < L, T^[j] y % 2 = 0 := fun j hj => h j (Nat.lt_succ_of_lt hj)
    calc 2 ^ (L + 1) * T^[L + 1] y
        = 2 ^ L * (2 * T (T^[L] y)) := by rw [pow_succ, Function.iterate_succ_apply']; ring
      _ = 2 ^ L * T^[L] y := by rw [two_mul_T_even hL]
      _ = y := ih hprev

private lemma odd_run_mul (y L : ℕ) (h : ∀ j < L, T^[j] y % 2 = 1) :
    2 ^ L * (T^[L] y + 1) = 3 ^ L * (y + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hL : T^[L] y % 2 = 1 := h L (Nat.lt_succ_self L)
    have hprev : ∀ j < L, T^[j] y % 2 = 1 := fun j hj => h j (Nat.lt_succ_of_lt hj)
    calc 2 ^ (L + 1) * (T^[L + 1] y + 1)
        = 2 ^ L * (2 * (T (T^[L] y) + 1)) := by rw [pow_succ, Function.iterate_succ_apply']; ring
      _ = 2 ^ L * (3 * (T^[L] y + 1)) := by rw [two_mul_T_odd_succ hL]
      _ = 3 * (2 ^ L * (T^[L] y + 1)) := by ring
      _ = 3 * (3 ^ L * (y + 1)) := by rw [ih hprev]
      _ = 3 ^ (L + 1) * (y + 1) := by rw [pow_succ]; ring

end Collatz.P.S0374Aux

theorem Collatz.P.S0374 : Collatz.S.S0374 := by
  intro h372
  use 96
  intro x p hx hp hper
  open Collatz Collatz.P.S0374Aux in
  have hge3 : ∀ r, 3 ≤ T^[r] x := by
    intro r
    by_contra hlt
    have hle2 : T^[r] x ≤ 2 := by omega
    have hrm : T^[r % p] x ≤ 2 := by rwa [← T_iter_mod hper r]
    have hrm_lt : r % p < p := Nat.mod_lt r hp
    have hx_eq : T^[p - r % p] (T^[r % p] x) = x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hrm_lt), hper]
    have hx_le2 : x ≤ 2 := by
      rw [← hx_eq]
      exact T_iter_le_two hrm (p - r % p)
    omega
  have hper_iter : ∀ r, T^[p] (T^[r] x) = T^[r] x := by
    intro r
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hbound : ∀ r, T^[r] x ≤ p ^ 48 := fun r => h372 (T^[r] x) p (hge3 r) hp (hper_iter r)
  set B := 48 * (Nat.log 2 p + 1)
  have hB_pos : 0 < B := by positivity
  have hp_lt : p ^ 48 < 2 ^ B := by
    have h1 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    calc p ^ 48 < (2 ^ (Nat.log 2 p + 1)) ^ 48 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ B := by rw [← pow_mul, Nat.mul_comm]
  have hno_even_run : ∀ r, ¬ (∀ j < B + 1, T^[r + j] x % 2 = 0) := by
    intro r hev
    have hev' : ∀ j < B + 1, T^[j] (T^[r] x) % 2 = 0 := by
      intro j hj
      rw [← Function.iterate_add_apply, Nat.add_comm]
      exact hev j hj
    have hmul := even_run_mul (T^[r] x) (B + 1) hev'
    have hpos : 1 ≤ T^[B + 1] (T^[r] x) := by
      rw [← Function.iterate_add_apply]
      have := hge3 (B + 1 + r)
      omega
    have hle : 2 ^ (B + 1) ≤ T^[r] x := by
      calc 2 ^ (B + 1) = 2 ^ (B + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (B + 1) * T^[B + 1] (T^[r] x) := Nat.mul_le_mul_left _ hpos
        _ = T^[r] x := hmul
    have htr : T^[r] x ≤ p ^ 48 := hbound r
    have hpow : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B)
    omega
  have hno_odd_run : ∀ r, ¬ (∀ j < B + 1, T^[r + j] x % 2 = 1) := by
    intro r hodd
    have hodd' : ∀ j < B + 1, T^[j] (T^[r] x) % 2 = 1 := by
      intro j hj
      rw [← Function.iterate_add_apply, Nat.add_comm]
      exact hodd j hj
    have hmul := odd_run_mul (T^[r] x) (B + 1) hodd'
    have hdvd1 : 2 ^ (B + 1) ∣ 3 ^ (B + 1) * (T^[r] x + 1) := ⟨T^[B + 1] (T^[r] x) + 1, hmul.symm⟩
    have hcop : Nat.Coprime (2 ^ (B + 1)) (3 ^ (B + 1)) :=
      (by decide : Nat.Coprime 2 3).pow (B + 1) (B + 1)
    have hdvd2 : 2 ^ (B + 1) ∣ T^[r] x + 1 := hcop.dvd_of_dvd_mul_left hdvd1
    have hle : 2 ^ (B + 1) ≤ T^[r] x + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd2
    have htr : T^[r] x ≤ p ^ 48 := hbound r
    have hpow : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B)
    omega
  set W := 2 * B
  have hW_pos : 0 < W := by omega
  have hwindow : ∀ i, ∃ j, i ≤ j ∧ j < i + W ∧ T^[j] x % 2 = 0 ∧ T^[j + 1] x % 2 = 1 := by
    intro i
    by_contra hno
    push Not at hno
    have hex_even : ∃ d < B + 1, T^[i + d] x % 2 = 0 := by
      by_contra hall_odd
      push Not at hall_odd
      apply hno_odd_run i
      intro j hj
      have := hall_odd j hj
      omega
    obtain ⟨d, hd, hdeven⟩ := hex_even
    have hall_even : ∀ t < B + 1, T^[i + d + t] x % 2 = 0 := by
      intro t ht
      induction t with
      | zero => simpa using hdeven
      | succ t ih =>
        have iht : T^[i + d + t] x % 2 = 0 := ih (by omega)
        have hstep := hno (i + d + t) (by omega) (by omega) iht
        have heq : i + d + (t + 1) = (i + d + t) + 1 := by omega
        rw [heq]
        omega
    exact hno_even_run (i + d) hall_even
  set S := (Finset.range p).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)
  have hcard : p / W ≤ S.card := by
    let f : ℕ → ℕ := fun q => Classical.choose (hwindow (q * W))
    have hf_spec : ∀ q, q * W ≤ f q ∧ f q < q * W + W ∧ T^[f q] x % 2 = 0 ∧ T^[f q + 1] x % 2 = 1 :=
      fun q => Classical.choose_spec (hwindow (q * W))
    have hmaps : Set.MapsTo f (Finset.range (p / W) : Set ℕ) (S : Set ℕ) := by
      intro q hq
      have hq_lt : q < p / W := Finset.mem_range.mp hq
      obtain ⟨_, hlt, h0, h1⟩ := hf_spec q
      have hfp : f q < p := by
        have h1' : (q + 1) * W ≤ (p / W) * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hq_lt)
        have h2' : (p / W) * W ≤ p := Nat.div_mul_le_self p W
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfp, h0, h1⟩
    have hinj : Set.InjOn f (Finset.range (p / W) : Set ℕ) := by
      intro q₁ _ q₂ _ heq
      obtain ⟨hle1, hlt1, _, _⟩ := hf_spec q₁
      obtain ⟨hle2, hlt2, _, _⟩ := hf_spec q₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (q₁ + 1) * W ≤ q₂ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hlt)
        linarith
      · have : (q₂ + 1) * W ≤ q₁ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hgt)
        linarith
    have := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using this
  have hp_le : p ≤ (p / W + 1) * W := by
    have hmod : p % W < W := Nat.mod_lt p hW_pos
    have hdiv : W * (p / W) + p % W = p := Nat.div_add_mod p W
    nlinarith
  calc p ≤ (p / W + 1) * W := hp_le
    _ ≤ (S.card + 1) * W := Nat.mul_le_mul_right W (Nat.add_le_add_right hcard 1)
    _ = 96 * (S.card + 1) * (Nat.log 2 p + 1) := by dsimp only [W, B]; ring
