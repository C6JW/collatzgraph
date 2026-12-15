import Collatz.S.S0401
import Collatz.S.S0400
import Collatz.P.S0287
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Multiplicative density of Collatz basins (`S0400`)

For every `m > 0` not divisible by `3` and every `q > 0`, there is `X` such that every
window `[x, x + x/q]` with `x ≥ X` contains some `n` whose `T`-orbit hits `m`.
-/

namespace Collatz.P.S0401Aux

open Collatz Collatz.Loop Collatz.P.S0287Aux

/-- Bernoulli-type lower bound in `ℕ`: `(u + 1)^u ≥ 2 * u^u` for `u ≥ 1`. -/
private theorem bernoulli_two (u : ℕ) (hu : 1 ≤ u) : 2 * u ^ u ≤ (u + 1) ^ u := by
  have hgen : ∀ n : ℕ, u ^ (n + 1) + n * u ^ n ≤ (u + 1) ^ n * u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (u + 1) n]
      have h1 : (u + 1) ^ n * u * (u + 1) = (u + 1) ^ n * (u + 1) * u := by ring
      rw [← h1]
      have h2 := Nat.mul_le_mul_right (u + 1) ih
      have h3 : (u ^ (n + 1) + n * u ^ n) * (u + 1) =
          u ^ (n + 1 + 1) + (n + 1) * u ^ (n + 1) + n * u ^ n := by
        simp only [pow_succ]; ring
      exact le_trans (by rw [h3]; exact Nat.le_add_right _ _) h2
  have h := hgen u
  have hmul : 2 * u ^ u * u ≤ (u + 1) ^ u * u := by
    have : 2 * u ^ u * u = u ^ (u + 1) + u * u ^ u := by rw [pow_succ]; ring
    linarith
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Step A: One backward `T`-step from `y` with `2^a * y ≥ 2^B` and `3 * y' + 1 = 2^a * y`. -/
private theorem backward_step (y B : ℕ) (hy : 0 < y) (hy3 : y % 3 ≠ 0) (hB : 1 ≤ B) :
    ∃ a y' : ℕ, B ≤ a ∧ 0 < y' ∧ y' % 3 ≠ 0 ∧ 3 * y' + 1 = 2 ^ a * y ∧ Reaches T y' y := by
  obtain ⟨a, haB, _, hmod⟩ := align_three 2 y 4 B hy3 (by decide)
  have h9 : (2 ^ a * y) % 9 = 4 := by simpa [Nat.ModEq] using hmod
  let y' := (2 ^ a * y - 1) / 3
  have ha1 : 1 ≤ a := le_trans hB haB
  have h2a_ge : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
  have hprod_ge : 2 ≤ 2 ^ a * y := by nlinarith
  have h3y' : 3 * y' + 1 = 2 ^ a * y := by dsimp only [y']; omega
  have hy'_pos : 0 < y' := by omega
  have hy'3 : y' % 3 ≠ 0 := by dsimp only [y']; omega
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have h2eq : 2 * (2 ^ a' * y) = 3 * y' + 1 := by
    rw [pow_succ'] at h3y'; linarith
  have hy'_odd : y' % 2 = 1 := by omega
  have hTy' : T y' = 2 ^ a' * y := by
    unfold T
    rw [ite_eq_right (by omega : ¬ y' % 2 = 0)]
    omega
  refine ⟨a' + 1, y', haB, hy'_pos, hy'3, h3y', ?_⟩
  refine ⟨a' + 1, ?_⟩
  rw [Function.iterate_succ_apply, hTy', iterate_T_two_pow]

/-- Step B: Iterating `k` backward steps gives `y_k, A_k` approximating `2^{A_k} * m / 3^k`
within relative error `k / P`. -/
private theorem approx_seq (m P : ℕ) (hm : 0 < m) (hm3 : m % 3 ≠ 0) (hP : 1 ≤ P) :
    ∀ k : ℕ, k ≤ P →
      ∃ y A : ℕ, 0 < y ∧ y % 3 ≠ 0 ∧ Reaches T y m ∧
        3 ^ k * y ≤ 2 ^ A * m ∧
        (P - k) * (2 ^ A * m) ≤ P * (3 ^ k * y) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨m, 0, hm, hm3, ⟨0, rfl⟩, by simp, by simp⟩
  | succ k ih =>
    intro hkP
    obtain ⟨y, A, hy, hy3, hreach, hle, hge⟩ := ih (by omega)
    obtain ⟨a, y', haP, hy', hy'3, h3y', hstep⟩ := backward_step y (P + 1) hy hy3 (by omega)
    refine ⟨y', A + a, hy', hy'3, reaches_trans hstep hreach, ?_, ?_⟩
    · calc 3 ^ (k + 1) * y' = 3 ^ k * (3 * y') := by rw [pow_succ]; ring
        _ ≤ 3 ^ k * (2 ^ a * y) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ a * (3 ^ k * y) := by ring
        _ ≤ 2 ^ a * (2 ^ A * m) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ (A + a) * m := by rw [pow_add]; ring
    · have hP_le : P ≤ 2 ^ a * y := by
        have h1 : P < 2 ^ P := Nat.lt_pow_self (by decide : 1 < 2)
        have h2 : 2 ^ P ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ a ≤ 2 ^ a * y := Nat.le_mul_of_pos_right _ hy
        omega
      have hstep_err : (P - 1) * (2 ^ a * y) ≤ P * (3 * y') := by
        have hmul : P * (3 * y') + P = P * (2 ^ a * y) := by rw [← h3y']; ring
        have hmul2 : (P - 1) * (2 ^ a * y) + 2 ^ a * y = P * (2 ^ a * y) := by
          cases P with
          | zero => omega
          | succ P' => simp only [Nat.succ_sub_one]; ring
        omega
      have hquad : P * (P - (k + 1)) ≤ (P - 1) * (P - k) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkP
        have hPk1 : P - (k + 1) = r := by omega
        have hPk : P - k = r + 1 := by omega
        have hP1 : P - 1 = k + r := by omega
        rw [hPk1, hPk, hP1, hr]
        nlinarith
      have hmulP : P * ((P - (k + 1)) * (2 ^ (A + a) * m)) ≤ P * (P * (3 ^ (k + 1) * y')) := by
        calc P * ((P - (k + 1)) * (2 ^ (A + a) * m))
            = (P * (P - (k + 1))) * (2 ^ (A + a) * m) := by ring
          _ ≤ ((P - 1) * (P - k)) * (2 ^ (A + a) * m) :=
              Nat.mul_le_mul_right _ hquad
          _ = (P - 1) * 2 ^ a * ((P - k) * (2 ^ A * m)) := by rw [pow_add]; ring
          _ ≤ (P - 1) * 2 ^ a * (P * (3 ^ k * y)) := Nat.mul_le_mul_left _ hge
          _ = P * 3 ^ k * ((P - 1) * (2 ^ a * y)) := by ring
          _ ≤ P * 3 ^ k * (P * (3 * y')) := Nat.mul_le_mul_left _ hstep_err
          _ = P * (P * (3 ^ (k + 1) * y')) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmulP (by omega)

/-- Step C: Pigeonhole gives `d ≥ 1` and `e` with `3^d / 2^e` or `2^e / 3^d` strictly in
`(1, 1 + 1/K)`. -/
private theorem close_pow_two_three (K : ℕ) (hK : 1 ≤ K) :
    ∃ d e : ℕ, 1 ≤ d ∧
      ((2 ^ e < 3 ^ d ∧ K * 3 ^ d < (K + 1) * 2 ^ e) ∨
       (3 ^ d < 2 ^ e ∧ K * 2 ^ e < (K + 1) * 3 ^ d)) := by
  let e_fn : ℕ → ℕ := fun i => Nat.log 2 (3 ^ i)
  have he_le : ∀ i, 2 ^ (e_fn i) ≤ 3 ^ i :=
    fun i => Nat.pow_log_le_self 2 (by positivity)
  have he_lt : ∀ i, 3 ^ i < 2 ^ (e_fn i + 1) :=
    fun i => Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ i)
  let bucket : Fin (K + 1) → Fin K := fun i =>
    ⟨K * (3 ^ i.val - 2 ^ (e_fn i.val)) / 2 ^ (e_fn i.val), by
      apply Nat.div_lt_of_lt_mul
      have h1 := he_le i.val
      have h2 := he_lt i.val
      rw [pow_succ] at h2
      have hsub : 3 ^ i.val - 2 ^ (e_fn i.val) < 2 ^ (e_fn i.val) := by omega
      nlinarith⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i0, j0, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hlt_or : i0.val < j0.val ∨ j0.val < i0.val := by
    have : i0.val ≠ j0.val := fun h => hne (Fin.ext h)
    omega
  obtain ⟨i, j, hij, hbeq'⟩ : ∃ i j : Fin (K + 1), i.val < j.val ∧ bucket i = bucket j := by
    rcases hlt_or with h | h
    · exact ⟨i0, j0, h, hbeq⟩
    · exact ⟨j0, i0, h, hbeq.symm⟩
  let b := (bucket i).val
  have hb_i_lo : (K + b) * 2 ^ (e_fn i.val) ≤ K * 3 ^ i.val := by
    have h1 : b * 2 ^ (e_fn i.val) ≤ K * (3 ^ i.val - 2 ^ (e_fn i.val)) :=
      Nat.div_mul_le_self _ _
    have h2 := he_le i.val
    have h3 : K * (3 ^ i.val - 2 ^ (e_fn i.val)) + K * 2 ^ (e_fn i.val) = K * 3 ^ i.val := by
      rw [← mul_add, Nat.sub_add_cancel h2]
    linarith
  have hb_i_hi : K * 3 ^ i.val < (K + b + 1) * 2 ^ (e_fn i.val) := by
    have hpos : 0 < 2 ^ (e_fn i.val) := by positivity
    have h1 : K * (3 ^ i.val - 2 ^ (e_fn i.val)) < (b + 1) * 2 ^ (e_fn i.val) := by
      have := Nat.lt_mul_div_succ (K * (3 ^ i.val - 2 ^ (e_fn i.val))) hpos
      dsimp only [b, bucket]
      linarith
    have h2 := he_le i.val
    have h3 : K * (3 ^ i.val - 2 ^ (e_fn i.val)) + K * 2 ^ (e_fn i.val) = K * 3 ^ i.val := by
      rw [← mul_add, Nat.sub_add_cancel h2]
    linarith
  have hb_j_lo : (K + b) * 2 ^ (e_fn j.val) ≤ K * 3 ^ j.val := by
    have h1 : b * 2 ^ (e_fn j.val) ≤ K * (3 ^ j.val - 2 ^ (e_fn j.val)) := by
      have hb_eq : b = (bucket j).val := congrArg Fin.val hbeq'
      rw [hb_eq]
      exact Nat.div_mul_le_self _ _
    have h2 := he_le j.val
    have h3 : K * (3 ^ j.val - 2 ^ (e_fn j.val)) + K * 2 ^ (e_fn j.val) = K * 3 ^ j.val := by
      rw [← mul_add, Nat.sub_add_cancel h2]
    linarith
  have hb_j_hi : K * 3 ^ j.val < (K + b + 1) * 2 ^ (e_fn j.val) := by
    have hpos : 0 < 2 ^ (e_fn j.val) := by positivity
    have h1 : K * (3 ^ j.val - 2 ^ (e_fn j.val)) < (b + 1) * 2 ^ (e_fn j.val) := by
      have hb_eq : b = (bucket j).val := congrArg Fin.val hbeq'
      rw [hb_eq]
      have := Nat.lt_mul_div_succ (K * (3 ^ j.val - 2 ^ (e_fn j.val))) hpos
      dsimp only [bucket]
      linarith
    have h2 := he_le j.val
    have h3 : K * (3 ^ j.val - 2 ^ (e_fn j.val)) + K * 2 ^ (e_fn j.val) = K * 3 ^ j.val := by
      rw [← mul_add, Nat.sub_add_cancel h2]
    linarith
  let d := j.val - i.val
  have hd : 1 ≤ d := by omega
  have he_mono : e_fn i.val ≤ e_fn j.val :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
  let e := e_fn j.val - e_fn i.val
  have hj_pow : 3 ^ j.val = 3 ^ i.val * 3 ^ d := by
    rw [← pow_add, show i.val + d = j.val by omega]
  have he_pow : 2 ^ (e_fn j.val) = 2 ^ (e_fn i.val) * 2 ^ e := by
    rw [← pow_add, show e_fn i.val + e = e_fn j.val by omega]
  have hupper : (K + b) * 3 ^ d < (K + b + 1) * 2 ^ e := by
    have hmul : (K + b) * 2 ^ (e_fn i.val) * (K * 3 ^ j.val) <
        (K * 3 ^ i.val) * ((K + b + 1) * 2 ^ (e_fn j.val)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hb_i_lo) (Nat.mul_lt_mul_of_pos_left hb_j_hi (by positivity))
    rw [hj_pow, he_pow] at hmul
    have hfactor : (K + b) * 3 ^ d * (K * 3 ^ i.val * 2 ^ (e_fn i.val)) <
        (K + b + 1) * 2 ^ e * (K * 3 ^ i.val * 2 ^ (e_fn i.val)) := by linarith
    exact lt_of_mul_lt_mul_right hfactor (Nat.zero_le _)
  have hlower : (K + b) * 2 ^ e < (K + b + 1) * 3 ^ d := by
    have hmul : (K + b) * 2 ^ (e_fn j.val) * (K * 3 ^ i.val) <
        (K * 3 ^ j.val) * ((K + b + 1) * 2 ^ (e_fn i.val)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hb_j_lo) (Nat.mul_lt_mul_of_pos_left hb_i_hi (by positivity))
    rw [hj_pow, he_pow] at hmul
    have hfactor : (K + b) * 2 ^ e * (K * 3 ^ i.val * 2 ^ (e_fn i.val)) <
        (K + b + 1) * 3 ^ d * (K * 3 ^ i.val * 2 ^ (e_fn i.val)) := by linarith
    exact lt_of_mul_lt_mul_right hfactor (Nat.zero_le _)
  have hne_pow : 3 ^ d ≠ 2 ^ e := by
    intro heq
    cases he_z : e with
    | zero =>
      have h3 : 3 ≤ 3 ^ d := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)
      rw [he_z, pow_zero] at heq
      omega
    | succ e' =>
      have hodd : 3 ^ d % 2 = 1 := by
        have hcop : Nat.Coprime (3 ^ d) 2 := (show Nat.Coprime 3 2 by decide).pow_left d
        have hnd : ¬ 2 ∣ 3 ^ d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
        omega
      have heven : 2 ^ (e' + 1) % 2 = 0 := by rw [pow_succ']; omega
      rw [he_z] at heq
      rw [heq] at hodd
      omega
  refine ⟨d, e, hd, ?_⟩
  rcases lt_or_gt_of_ne hne_pow with hlt | hgt
  · right
    refine ⟨hlt, ?_⟩
    nlinarith
  · left
    refine ⟨hgt, ?_⟩
    nlinarith

/-- Build a finite table of `(y_t, A_t)` for `t = 0, ..., Tmax` along with a uniform upper bound
`S0` on `A_t`. -/
private theorem approx_table (m P d Tmax : ℕ) (hm : 0 < m) (hm3 : m % 3 ≠ 0)
    (hP : 1 ≤ P) (hNP : d * Tmax ≤ P) :
    ∃ (y A : ℕ → ℕ) (S0 : ℕ),
      ∀ t ≤ Tmax,
        0 < y t ∧ Reaches T (y t) m ∧ A t ≤ S0 ∧
        3 ^ (d * t) * y t ≤ 2 ^ (A t) * m ∧
        (P - d * t) * (2 ^ (A t) * m) ≤ P * (3 ^ (d * t) * y t) := by
  induction Tmax with
  | zero =>
    obtain ⟨y0, A0, hy0, _, hreach0, hle0, hge0⟩ := approx_seq m P hm hm3 hP 0 (by omega)
    refine ⟨fun _ => y0, fun _ => A0, A0, ?_⟩
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨hy0, hreach0, le_rfl, hle0, hge0⟩
  | succ Tmax ih =>
    obtain ⟨y, A, S0, hprev⟩ := ih (by nlinarith)
    obtain ⟨y1, A1, hy1, _, hreach1, hle1, hge1⟩ :=
      approx_seq m P hm hm3 hP (d * (Tmax + 1)) hNP
    refine ⟨fun t => if t = Tmax + 1 then y1 else y t,
            fun t => if t = Tmax + 1 then A1 else A t,
            max S0 A1, ?_⟩
    intro t ht
    by_cases hteq : t = Tmax + 1
    · subst hteq
      simp only [↓reduceIte]
      exact ⟨hy1, hreach1, le_max_right _ _, hle1, hge1⟩
    · simp only [hteq, ↓reduceIte]
      obtain ⟨hy, hr, hA, hle, hge⟩ := hprev t (by omega)
      exact ⟨hy, hr, le_trans hA (le_max_left _ _), hle, hge⟩

/-- Step D: Find `t ≤ Tmax` and `w ≥ S0` such that `2^w * M0 / 3^(d*t) ∈ [L, R]`. -/
private theorem hit_window (K d e S0 Tmax M0 L R : ℕ) (hK : 1 ≤ K) (hM0 : 0 < M0)
    (hT1 : 2 ^ e ≤ Tmax) (hT2 : 3 ^ d ≤ Tmax)
    (hS0L : 2 ^ S0 * M0 ≤ L) (hKR : (K + 1) * L ≤ K * R) (hLR : L ≤ R)
    (hcase : (2 ^ e < 3 ^ d ∧ K * 3 ^ d < (K + 1) * 2 ^ e) ∨
             (3 ^ d < 2 ^ e ∧ K * 2 ^ e < (K + 1) * 3 ^ d)) :
    ∃ t w : ℕ, t ≤ Tmax ∧ S0 ≤ w ∧
      3 ^ (d * t) * L ≤ 2 ^ w * M0 ∧ 2 ^ w * M0 ≤ 3 ^ (d * t) * R := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hS0L
  rcases hcase with ⟨hlt, hratio⟩ | ⟨hlt, hratio⟩
  · -- Case 1: 2^e < 3^d and K * 3^d < (K + 1) * 2^e
    have hex_w : ∃ w, L ≤ 2 ^ w * M0 :=
      ⟨L, (Nat.lt_two_pow_self (n := L)).le.trans (Nat.le_mul_of_pos_right _ hM0)⟩
    classical
    let w0 := Nat.find hex_w
    have hw0_ge : L ≤ 2 ^ w0 * M0 := Nat.find_spec hex_w
    have hS0_w0 : S0 ≤ w0 := by
      by_contra hlt_w
      push Not at hlt_w
      have hstrict : 2 ^ w0 < 2 ^ S0 := Nat.pow_lt_pow_right (by decide) hlt_w
      have : 2 ^ w0 * M0 < 2 ^ S0 * M0 := Nat.mul_lt_mul_of_pos_right hstrict hM0
      omega
    have hw0_lt : 2 ^ w0 * M0 < 2 * L := by
      by_cases hw0_z : w0 = 0
      · rw [hw0_z] at hw0_ge ⊢
        have h1 : 2 ^ 0 * M0 ≤ 2 ^ S0 * M0 :=
          Nat.mul_le_mul_right M0 (Nat.one_le_pow S0 2 (by decide))
        omega
      · have hprev : ¬ L ≤ 2 ^ (w0 - 1) * M0 := Nat.find_min hex_w (by omega)
        have hpow : 2 ^ w0 = 2 * 2 ^ (w0 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow, mul_assoc]; omega
    have hTmax_lt : 2 ^ (w0 + e * Tmax) * M0 < 3 ^ (d * Tmax) * L := by
      have hbern : 2 * (2 ^ e) ^ (2 ^ e) ≤ (3 ^ d) ^ (2 ^ e) := by
        calc 2 * (2 ^ e) ^ (2 ^ e) ≤ (2 ^ e + 1) ^ (2 ^ e) :=
              bernoulli_two (2 ^ e) (Nat.one_le_pow e 2 (by decide))
          _ ≤ (3 ^ d) ^ (2 ^ e) := Nat.pow_le_pow_left (by omega) (2 ^ e)
      have hmono : (2 ^ e) ^ (Tmax - 2 ^ e) ≤ (3 ^ d) ^ (Tmax - 2 ^ e) :=
        Nat.pow_le_pow_left (by omega) _
      have h2pow : 2 * (2 ^ e) ^ Tmax ≤ (3 ^ d) ^ Tmax := by
        have h1 : (2 ^ e) ^ Tmax = (2 ^ e) ^ (2 ^ e) * (2 ^ e) ^ (Tmax - 2 ^ e) := by
          rw [← pow_add, Nat.add_sub_of_le hT1]
        have h2 : (3 ^ d) ^ Tmax = (3 ^ d) ^ (2 ^ e) * (3 ^ d) ^ (Tmax - 2 ^ e) := by
          rw [← pow_add, Nat.add_sub_of_le hT1]
        rw [h1, h2, ← mul_assoc]
        exact Nat.mul_le_mul hbern hmono
      calc 2 ^ (w0 + e * Tmax) * M0
          = (2 ^ e) ^ Tmax * (2 ^ w0 * M0) := by rw [pow_add, pow_mul]; ring
        _ < (2 ^ e) ^ Tmax * (2 * L) := Nat.mul_lt_mul_of_pos_left hw0_lt (by positivity)
        _ = (2 * (2 ^ e) ^ Tmax) * L := by ring
        _ ≤ (3 ^ d) ^ Tmax * L := Nat.mul_le_mul_right L h2pow
        _ = 3 ^ (d * Tmax) * L := by rw [pow_mul]
    have hex_drop : ∃ t, 2 ^ (w0 + e * t) * M0 < 3 ^ (d * t) * L := ⟨Tmax, hTmax_lt⟩
    let t1 := Nat.find hex_drop
    have ht1_spec : 2 ^ (w0 + e * t1) * M0 < 3 ^ (d * t1) * L := Nat.find_spec hex_drop
    have ht1_le : t1 ≤ Tmax := Nat.find_min' hex_drop hTmax_lt
    have ht1_pos : 0 < t1 := by
      by_contra h0
      have ht0 : t1 = 0 := by omega
      rw [ht0] at ht1_spec
      simp at ht1_spec
      omega
    let t := t1 - 1
    have ht_le : t ≤ Tmax := by omega
    have ht_ge : 3 ^ (d * t) * L ≤ 2 ^ (w0 + e * t) * M0 := by
      have := Nat.find_min hex_drop (show t < t1 by omega)
      omega
    have ht_up : 2 ^ (w0 + e * t) * M0 ≤ 3 ^ (d * t) * R := by
      have ht1_eq : t1 = t + 1 := by omega
      rw [ht1_eq] at ht1_spec
      have h1 : K * (2 ^ e * (2 ^ (w0 + e * t) * M0)) <
          K * (3 ^ d * (3 ^ (d * t) * L)) := by
        have heq1 : 2 ^ e * (2 ^ (w0 + e * t) * M0) = 2 ^ (w0 + e * (t + 1)) * M0 := by
          rw [mul_add, mul_one, ← add_assoc, pow_add]; ring
        have heq2 : 3 ^ d * (3 ^ (d * t) * L) = 3 ^ (d * (t + 1)) * L := by
          rw [mul_add, mul_one, pow_add]; ring
        rw [heq1, heq2]
        exact Nat.mul_lt_mul_of_pos_left ht1_spec (by omega)
      have h2 : K * (3 ^ d * (3 ^ (d * t) * L)) ≤
          (K + 1) * 2 ^ e * (3 ^ (d * t) * L) := by
        have := Nat.mul_le_mul_right (3 ^ (d * t) * L) hratio.le
        linarith
      have h3 : 2 ^ e * (K * (2 ^ (w0 + e * t) * M0)) <
          2 ^ e * ((K + 1) * (3 ^ (d * t) * L)) := by linarith
      have h4 : K * (2 ^ (w0 + e * t) * M0) < (K + 1) * (3 ^ (d * t) * L) :=
        lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
      have h5 : (K + 1) * (3 ^ (d * t) * L) ≤ K * (3 ^ (d * t) * R) := by
        have := Nat.mul_le_mul_left (3 ^ (d * t)) hKR
        linarith
      exact le_of_lt (lt_of_mul_lt_mul_left (lt_of_lt_of_le h4 h5) (Nat.zero_le _))
    exact ⟨t, w0 + e * t, ht_le, by omega, ht_ge, ht_up⟩
  · -- Case 2: 3^d < 2^e and K * 2^e < (K + 1) * 3^d
    have hex_gt : ∃ w, L < 2 ^ w * M0 :=
      ⟨L + 1, by
        have h1 : L + 1 < 2 ^ (L + 1) := Nat.lt_pow_self (by decide : 1 < 2)
        have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 1) * M0 := Nat.le_mul_of_pos_right _ hM0
        omega⟩
    classical
    let w1 := Nat.find hex_gt
    have hw1_gt : L < 2 ^ w1 * M0 := Nat.find_spec hex_gt
    have hw1_pos : 0 < w1 := by
      by_contra h0
      have hw0 : w1 = 0 := by omega
      rw [hw0] at hw1_gt
      have h1 : 2 ^ 0 * M0 ≤ 2 ^ S0 * M0 :=
        Nat.mul_le_mul_right M0 (Nat.one_le_pow S0 2 (by decide))
      omega
    let w0 := w1 - 1
    have hw0_le : 2 ^ w0 * M0 ≤ L := by
      have := Nat.find_min hex_gt (show w0 < w1 by omega)
      omega
    have hw0_double : L < 2 * (2 ^ w0 * M0) := by
      have hpow : 2 ^ w1 = 2 * 2 ^ w0 := by
        rw [← pow_succ', show w0 + 1 = w1 by omega]
      rw [hpow] at hw1_gt; linarith
    have hS0_w0 : S0 ≤ w0 := by
      by_contra hlt_w
      push Not at hlt_w
      have h1 : w1 ≤ S0 := by omega
      have h2 : 2 ^ w1 * M0 ≤ 2 ^ S0 * M0 :=
        Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right (by decide) h1)
      omega
    have hTmax_ge : 3 ^ (d * Tmax) * L ≤ 2 ^ (w0 + e * Tmax) * M0 := by
      have hbern : 2 * (3 ^ d) ^ (3 ^ d) ≤ (2 ^ e) ^ (3 ^ d) := by
        calc 2 * (3 ^ d) ^ (3 ^ d) ≤ (3 ^ d + 1) ^ (3 ^ d) :=
              bernoulli_two (3 ^ d) (Nat.one_le_pow d 3 (by decide))
          _ ≤ (2 ^ e) ^ (3 ^ d) := Nat.pow_le_pow_left (by omega) (3 ^ d)
      have hmono : (3 ^ d) ^ (Tmax - 3 ^ d) ≤ (2 ^ e) ^ (Tmax - 3 ^ d) :=
        Nat.pow_le_pow_left (by omega) _
      have h2pow : 2 * (3 ^ d) ^ Tmax ≤ (2 ^ e) ^ Tmax := by
        have h1 : (3 ^ d) ^ Tmax = (3 ^ d) ^ (3 ^ d) * (3 ^ d) ^ (Tmax - 3 ^ d) := by
          rw [← pow_add, Nat.add_sub_of_le hT2]
        have h2 : (2 ^ e) ^ Tmax = (2 ^ e) ^ (3 ^ d) * (2 ^ e) ^ (Tmax - 3 ^ d) := by
          rw [← pow_add, Nat.add_sub_of_le hT2]
        rw [h1, h2, ← mul_assoc]
        exact Nat.mul_le_mul hbern hmono
      calc 3 ^ (d * Tmax) * L = (3 ^ d) ^ Tmax * L := by rw [pow_mul]
        _ ≤ (3 ^ d) ^ Tmax * (2 * (2 ^ w0 * M0)) := Nat.mul_le_mul_left _ hw0_double.le
        _ = (2 * (3 ^ d) ^ Tmax) * (2 ^ w0 * M0) := by ring
        _ ≤ (2 ^ e) ^ Tmax * (2 ^ w0 * M0) := Nat.mul_le_mul_right _ h2pow
        _ = 2 ^ (w0 + e * Tmax) * M0 := by rw [pow_add, pow_mul]; ring
    have hex_hit : ∃ t, 3 ^ (d * t) * L ≤ 2 ^ (w0 + e * t) * M0 := ⟨Tmax, hTmax_ge⟩
    let t := Nat.find hex_hit
    have ht_ge : 3 ^ (d * t) * L ≤ 2 ^ (w0 + e * t) * M0 := Nat.find_spec hex_hit
    have ht_le : t ≤ Tmax := Nat.find_min' hex_hit hTmax_ge
    have ht_up : 2 ^ (w0 + e * t) * M0 ≤ 3 ^ (d * t) * R := by
      cases ht_eq : t with
      | zero =>
        simp only [mul_zero, pow_zero, one_mul, add_zero]
        exact le_trans hw0_le hLR
      | succ t' =>
        have hprev : 2 ^ (w0 + e * t') * M0 < 3 ^ (d * t') * L := by
          have hlt' : t' < Nat.find hex_hit := by
            change t' < t; omega
          have := Nat.find_min hex_hit hlt'
          omega
        have h1 : K * (2 ^ (w0 + e * (t' + 1)) * M0) <
            K * 2 ^ e * (3 ^ (d * t') * L) := by
          have heq : 2 ^ (w0 + e * (t' + 1)) * M0 = 2 ^ e * (2 ^ (w0 + e * t') * M0) := by
            rw [mul_add, mul_one, ← add_assoc, pow_add]; ring
          rw [heq, ← mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left hprev (by positivity)
        have h2 : K * 2 ^ e * (3 ^ (d * t') * L) ≤
            (K + 1) * 3 ^ d * (3 ^ (d * t') * L) :=
          Nat.mul_le_mul_right _ hratio.le
        have h3 : (K + 1) * 3 ^ d * (3 ^ (d * t') * L) =
            (K + 1) * (3 ^ (d * (t' + 1)) * L) := by
          rw [mul_add, mul_one, pow_add]; ring
        have h4 : (K + 1) * (3 ^ (d * (t' + 1)) * L) ≤ K * (3 ^ (d * (t' + 1)) * R) := by
          have := Nat.mul_le_mul_left (3 ^ (d * (t' + 1))) hKR
          linarith
        exact le_of_lt (lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 (by linarith)) (Nat.zero_le _))
    exact ⟨t, w0 + e * t, ht_le, by omega, ht_ge, ht_up⟩

end Collatz.P.S0401Aux

open Collatz Collatz.Loop Collatz.P.S0287Aux Collatz.P.S0401Aux in
private theorem s0400_dense : Collatz.S.S0400 := by
  intro m hm hm3 q hq
  have hm3_mod : m % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
  set K := 4 * q
  have hK : 1 ≤ K := by omega
  obtain ⟨d, e, _, hcase⟩ := close_pow_two_three K hK
  set Tmax := max (2 ^ e) (3 ^ d)
  set N := d * Tmax
  set P := (4 * q + 1) * (N + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  have hNP : d * Tmax ≤ P := by
    change N ≤ (4 * q + 1) * (N + 1)
    nlinarith
  have hP_err : 4 * q * P ≤ (4 * q + 1) * (P - N) := by
    have hPN : P - N = 4 * q * (N + 1) + 1 := by
      have : P = 4 * q * (N + 1) + N + 1 := by dsimp only [P]; ring
      omega
    rw [hPN]
    have hPeq : P = (4 * q + 1) * (N + 1) := rfl
    nlinarith
  obtain ⟨y, A, S0, htab⟩ := approx_table m P d Tmax hm hm3_mod hP1 hNP
  set M0 := 4 * q * m
  have hM0_pos : 0 < M0 := Nat.mul_pos (Nat.mul_pos (by decide) hq) hm
  refine ⟨2 ^ S0 * M0, ?_⟩
  intro x hx
  set L := (4 * q + 1) * x
  set R := (4 * q + 3) * x
  have hS0L : 2 ^ S0 * M0 ≤ L := by dsimp only [L]; nlinarith
  have hKR : (K + 1) * L ≤ K * R := by dsimp only [K, L, R]; nlinarith
  have hLR : L ≤ R := by dsimp only [L, R]; nlinarith
  obtain ⟨t, w, ht_le, hS0_w, hlo, hhi⟩ :=
    hit_window K d e S0 Tmax M0 L R hK hM0_pos (le_max_left _ _) (le_max_right _ _)
      hS0L hKR hLR hcase
  obtain ⟨_, hreach_y, hA_le, hle_y, hge_y⟩ := htab t ht_le
  set s := w - A t
  have hs_add : s + A t = w := Nat.sub_add_cancel (le_trans hA_le hS0_w)
  set n := 2 ^ s * y t
  have hdt_le_N : d * t ≤ N := Nat.mul_le_mul_left d ht_le
  have hP_t : 4 * q * P ≤ (4 * q + 1) * (P - d * t) := by
    have : P - N ≤ P - d * t := by omega
    nlinarith
  have h4q_y : 4 * q * (2 ^ (A t) * m) ≤ (4 * q + 1) * (3 ^ (d * t) * y t) := by
    have h1 : P * (4 * q * (2 ^ (A t) * m)) ≤ P * ((4 * q + 1) * (3 ^ (d * t) * y t)) := by
      calc P * (4 * q * (2 ^ (A t) * m))
          = (4 * q * P) * (2 ^ (A t) * m) := by ring
        _ ≤ ((4 * q + 1) * (P - d * t)) * (2 ^ (A t) * m) := Nat.mul_le_mul_right _ hP_t
        _ = (4 * q + 1) * ((P - d * t) * (2 ^ (A t) * m)) := by ring
        _ ≤ (4 * q + 1) * (P * (3 ^ (d * t) * y t)) := Nat.mul_le_mul_left _ hge_y
        _ = P * ((4 * q + 1) * (3 ^ (d * t) * y t)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have h2w_eq : 2 ^ w * M0 = 4 * q * (2 ^ s * (2 ^ (A t) * m)) := by
    have hM0_eq : M0 = 4 * q * m := rfl
    rw [hM0_eq, ← hs_add, pow_add]; ring
  refine ⟨n, ?_, ?_, ?_⟩
  · -- x ≤ n
    have h1 : (4 * q + 1) * (3 ^ (d * t) * x) ≤ (4 * q + 1) * (3 ^ (d * t) * n) := by
      calc (4 * q + 1) * (3 ^ (d * t) * x) = 3 ^ (d * t) * L := by dsimp only [L]; ring
        _ ≤ 2 ^ w * M0 := hlo
        _ = 2 ^ s * (4 * q * (2 ^ (A t) * m)) := by rw [h2w_eq]; ring
        _ ≤ 2 ^ s * ((4 * q + 1) * (3 ^ (d * t) * y t)) := Nat.mul_le_mul_left _ h4q_y
        _ = (4 * q + 1) * (3 ^ (d * t) * n) := by dsimp only [n]; ring
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h1 (by omega)) (by positivity)
  · -- q * n ≤ (q + 1) * x
    have h1 : 4 * (3 ^ (d * t) * (q * n)) ≤ 4 * (3 ^ (d * t) * ((q + 1) * x)) := by
      calc 4 * (3 ^ (d * t) * (q * n))
          = 4 * q * (2 ^ s * (3 ^ (d * t) * y t)) := by dsimp only [n]; ring
        _ ≤ 4 * q * (2 ^ s * (2 ^ (A t) * m)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle_y)
        _ = 2 ^ w * M0 := h2w_eq.symm
        _ ≤ 3 ^ (d * t) * R := hhi
        _ = 3 ^ (d * t) * ((4 * q + 3) * x) := rfl
        _ ≤ 3 ^ (d * t) * ((4 * q + 4) * x) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = 4 * (3 ^ (d * t) * ((q + 1) * x)) := by ring
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h1 (by omega)) (by positivity)
  · -- Reaches T n m
    exact reaches_trans ⟨s, iterate_T_two_pow (y t) s⟩ hreach_y

open Collatz Collatz.Loop Collatz.P.S0287Aux in
theorem Collatz.P.S0401 : Collatz.S.S0401 := by
  intro ⟨q, hq, hwin⟩ n0 hn0
  obtain ⟨m, hm3, hreach_m⟩ := unit_ahead n0 hn0
  have hm_pos : 0 < m := by omega
  have hm_nd3 : ¬ 3 ∣ m := fun ⟨t, ht⟩ => by omega
  obtain ⟨X, hX⟩ := s0400_dense m hm_pos hm_nd3 q hq
  obtain ⟨x, hxX, hx_win⟩ := hwin X
  obtain ⟨n, hxn, hqn, t, ht⟩ := hX x hxX
  have hn1 : Reaches T n 1 := hx_win n hxn hqn
  have hm1 : Reaches T m 1 := ht ▸ forward hn1 t
  exact reaches_trans hreach_m hm1
