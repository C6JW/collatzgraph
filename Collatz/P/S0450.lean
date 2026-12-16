import Collatz.S.S0450

namespace Collatz.P.S0450Aux

open Collatz Collatz.D

def coeff (L i : ℕ) : ℕ :=
  if i % L = 0 then 9 ^ (L - 1) else 9 ^ (i % L - 1) * 16 ^ (L - i % L)

def d1 (n : ℕ) : ℕ := 16 ^ n - 9 ^ n
def d2 (n : ℕ) : ℕ := 16 ^ (n + 1) - 9 ^ (n + 1)
def dVal (n : ℕ) : ℕ := d1 n * d2 n

def state (n k : ℕ) : ℕ :=
  dVal n + 3 * coeff n k * d2 n + 4 * coeff (n + 1) k * d1 n

def midState (n k : ℕ) : ℕ :=
  dVal n + 4 * coeff n (k + 1) * d2 n + 3 * coeff (n + 1) k * d1 n

private lemma nine_pow_le_sixteen_pow (L : ℕ) : 9 ^ L ≤ 16 ^ L :=
  Nat.pow_le_pow_left (by decide) L

private lemma nine_pow_mod_four (k : ℕ) : 9 ^ k % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma sixteen_pow_mod_four {L : ℕ} (hL : 1 ≤ L) : 16 ^ L % 4 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.pow_succ, Nat.mul_mod]
  simp

private lemma sub_pow_mod_four {L : ℕ} (hL : 1 ≤ L) : (16 ^ L - 9 ^ L) % 4 = 3 := by
  have hle := nine_pow_le_sixteen_pow L
  have h16 := sixteen_pow_mod_four hL
  have h9 := nine_pow_mod_four L
  omega

private lemma sub_pow_mod_two {L : ℕ} (hL : 1 ≤ L) : (16 ^ L - 9 ^ L) % 2 = 1 := by
  have h := sub_pow_mod_four hL
  omega

private lemma sixteen_pow_mod_three (k : ℕ) : 16 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma nine_pow_mod_three {L : ℕ} (hL : 1 ≤ L) : 9 ^ L % 3 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.pow_succ, Nat.mul_mod]
  simp

private lemma sub_pow_mod_three {L : ℕ} (hL : 1 ≤ L) : (16 ^ L - 9 ^ L) % 3 = 1 := by
  have hle := nine_pow_le_sixteen_pow L
  have h16 := sixteen_pow_mod_three L
  have h9 := nine_pow_mod_three hL
  omega

private lemma dVal_mod_two {n : ℕ} (hn : 1 ≤ n) : dVal n % 2 = 1 := by
  unfold dVal d1 d2
  rw [Nat.mul_mod, sub_pow_mod_two hn, sub_pow_mod_two (by omega)]

private lemma dVal_mod_three {n : ℕ} (hn : 1 ≤ n) : dVal n % 3 = 1 := by
  unfold dVal d1 d2
  rw [Nat.mul_mod, sub_pow_mod_three hn, sub_pow_mod_three (by omega)]

private lemma coeff_step_zero {L i : ℕ} (hL : 2 ≤ L) (hi : i % L = 0) :
    9 * coeff L i + (16 ^ L - 9 ^ L) = 16 * coeff L (i + 1) := by
  have hi1 : (i + 1) % L = 1 := by
    rw [Nat.add_mod, hi, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hi1_ne : (i + 1) % L ≠ 0 := by omega
  unfold coeff
  rw [ite_eq_left hi, ite_eq_right hi1_ne, hi1]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  have h9 : 9 * 9 ^ (L - 1) = 9 ^ L := by
    conv_rhs => rw [show L = L - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h16 : 16 * 16 ^ (L - 1) = 16 ^ L := by
    conv_rhs => rw [show L = L - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hle := nine_pow_le_sixteen_pow L
  omega

private lemma coeff_step_pos {L i : ℕ} (hL : 2 ≤ L) (hi : i % L ≠ 0) :
    9 * coeff L i = 16 * coeff L (i + 1) := by
  have hlt : i % L < L := Nat.mod_lt i (by omega)
  unfold coeff
  rw [ite_eq_right hi]
  by_cases hlast : i % L + 1 = L
  · have hi1 : (i + 1) % L = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast, Nat.mod_self]
    rw [ite_eq_left hi1]
    have hs1 : L - i % L = 1 := by omega
    rw [hs1, Nat.pow_one]
    have h9 : 9 * 9 ^ (i % L - 1) = 9 ^ (L - 1) := by
      rw [show L - 1 = (i % L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc
      9 * (9 ^ (i % L - 1) * 16) = (9 * 9 ^ (i % L - 1)) * 16 := by rw [Nat.mul_assoc]
      _ = 9 ^ (L - 1) * 16 := by rw [h9]
      _ = 16 * 9 ^ (L - 1) := Nat.mul_comm _ _
  · have hi1 : (i + 1) % L = i % L + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega)]
    have hi1_ne : (i + 1) % L ≠ 0 := by omega
    rw [ite_eq_right hi1_ne, hi1, Nat.add_sub_cancel]
    have h9 : 9 * 9 ^ (i % L - 1) = 9 ^ (i % L) := by
      conv_rhs => rw [show i % L = (i % L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h16 : 16 ^ (L - i % L) = 16 * 16 ^ (L - (i % L + 1)) := by
      conv_lhs => rw [show L - i % L = (L - (i % L + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc
      9 * (9 ^ (i % L - 1) * 16 ^ (L - i % L))
          = (9 * 9 ^ (i % L - 1)) * (16 * 16 ^ (L - (i % L + 1))) := by
              rw [Nat.mul_assoc, h16]
      _ = 9 ^ (i % L) * (16 * 16 ^ (L - (i % L + 1))) := by rw [h9]
      _ = 16 * (9 ^ (i % L) * 16 ^ (L - (i % L + 1))) := by
              rw [Nat.mul_left_comm]

private lemma coeff_mod_four_of_zero {L i : ℕ} (hi : i % L = 0) :
    coeff L i % 4 = 1 := by
  unfold coeff
  rw [ite_eq_left hi]
  exact nine_pow_mod_four (L - 1)

private lemma coeff_mod_two_of_ne_zero {L i : ℕ} (hL : 2 ≤ L) (hi : i % L ≠ 0) :
    coeff L i % 2 = 0 := by
  have hlt : i % L < L := Nat.mod_lt i (by omega)
  unfold coeff
  rw [ite_eq_right hi, Nat.mul_mod]
  have h16 : 16 ^ (L - i % L) % 2 = 0 := by
    have h4 := sixteen_pow_mod_four (L := L - i % L) (by omega)
    omega
  rw [h16, Nat.mul_zero]

private lemma two_step {L i B v : ℕ} (hL : 2 ≤ L) (hB : B % 2 = 1) :
    let A := 16 ^ L - 9 ^ L
    let X := A * B + 3 * coeff L i * B + 4 * v
    let Y := A * B + 4 * coeff L (i + 1) * B + 3 * v
    (T3d (A * B))^[2] X = Y ∧
    X % 2 = (if i % L = 0 then 0 else 1) ∧
    (T3d (A * B) X) % 2 = (if i % L = 0 then 1 else 0) := by
  intro A X Y
  have hA4 : A % 4 = 3 := sub_pow_mod_four (by omega)
  have hA2 : A % 2 = 1 := by omega
  by_cases hi : i % L = 0
  · have hu4 : coeff L i % 4 = 1 := coeff_mod_four_of_zero hi
    have hX4 : X % 4 = 2 := by
      have hAB4 : (A + 3 * coeff L i) % 4 = 2 := by omega
      have hXeq : X = (A + 3 * coeff L i) * B + 4 * v := by
        dsimp only [X]
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [hXeq, Nat.add_mod, Nat.mul_mod, hAB4, Nat.mul_mod 4 v 4]
      have hB4 : B % 4 = 1 ∨ B % 4 = 3 := by omega
      rcases hB4 with hB4 | hB4 <;> rw [hB4] <;> omega
    have hX2 : X % 2 = 0 := by omega
    have hT1 : T3d (A * B) X = X / 2 := by unfold T3d; rw [ite_eq_left hX2]
    have hT1_odd : (T3d (A * B) X) % 2 = 1 := by rw [hT1]; omega
    have hT2 : (T3d (A * B))^[2] X = (3 * (X / 2) + A * B) / 2 := by
      change T3d (A * B) (T3d (A * B) X) = _
      rw [hT1]
      unfold T3d
      rw [ite_eq_right (by omega : (X / 2) % 2 ≠ 0)]
    have hstep := coeff_step_zero hL hi
    have h4Y : 3 * X + 2 * (A * B) = 4 * Y := by
      dsimp only [X, Y, A]
      have h1 : (9 * coeff L i + (16 ^ L - 9 ^ L)) * B = 16 * coeff L (i + 1) * B := by
        rw [hstep]
      have h33 : 3 * (3 * coeff L i * B) = 9 * coeff L i * B := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have h44 : 4 * (4 * coeff L (i + 1) * B) = 16 * coeff L (i + 1) * B := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, h33, h44]
      rw [Nat.add_mul] at h1
      omega
    have hYeq : (3 * (X / 2) + A * B) / 2 = Y := by omega
    refine ⟨by rw [hT2, hYeq], ?_, ?_⟩
    · simp [hi, hX2]
    · simp [hi, hT1_odd]
  · have hu2 : coeff L i % 2 = 0 := coeff_mod_two_of_ne_zero hL hi
    have hX2 : X % 2 = 1 := by
      dsimp only [X]
      rw [Nat.add_mod, Nat.add_mod (A * B), Nat.mul_mod A B, hA2, hB,
        Nat.mul_mod (3 * coeff L i) B, Nat.mul_mod 3 (coeff L i), hu2]
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
      omega
    have hstep := coeff_step_pos hL hi
    have h4Y : 3 * X + A * B = 4 * Y := by
      dsimp only [X, Y, A]
      have h1 : 9 * coeff L i * B = 16 * coeff L (i + 1) * B := by rw [hstep]
      have h33 : 3 * (3 * coeff L i * B) = 9 * coeff L i * B := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have h44 : 4 * (4 * coeff L (i + 1) * B) = 16 * coeff L (i + 1) * B := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, h33, h44]
      omega
    have hT1 : T3d (A * B) X = 2 * Y := by
      unfold T3d
      rw [ite_eq_right (by omega : X % 2 ≠ 0)]
      omega
    have hT1_even : (T3d (A * B) X) % 2 = 0 := by rw [hT1]; omega
    have hT2 : (T3d (A * B))^[2] X = Y := by
      change T3d (A * B) (T3d (A * B) X) = Y
      rw [hT1]
      unfold T3d
      rw [ite_eq_left (by omega : (2 * Y) % 2 = 0)]
      omega
    refine ⟨hT2, ?_, ?_⟩
    · simp [hi, hX2]
    · simp [hi, hT1_even]

private lemma first_half {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[2] (state n k) = midState n k ∧
    (state n k) % 2 = (if k % n = 0 then 0 else 1) ∧
    (T3d (dVal n) (state n k)) % 2 = (if k % n = 0 then 1 else 0) := by
  have hB : d2 n % 2 = 1 := sub_pow_mod_two (by omega)
  simpa only [dVal, d1, state, midState, Nat.mul_assoc] using
    two_step (L := n) (i := k) (B := d2 n) (v := coeff (n + 1) k * d1 n) hn hB

private lemma second_half {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[2] (midState n k) = state n (k + 1) ∧
    (midState n k) % 2 = (if k % (n + 1) = 0 then 0 else 1) ∧
    (T3d (dVal n) (midState n k)) % 2 = (if k % (n + 1) = 0 then 1 else 0) := by
  have hB : d1 n % 2 = 1 := sub_pow_mod_two (by omega)
  have hcomm : d2 n * d1 n = dVal n := Nat.mul_comm (d2 n) (d1 n)
  have hX : d2 n * d1 n + 3 * coeff (n + 1) k * d1 n + 4 * (coeff n (k + 1) * d2 n) = midState n k := by
    unfold midState
    rw [hcomm, ← Nat.mul_assoc 4]
    omega
  have hY : d2 n * d1 n + 4 * coeff (n + 1) (k + 1) * d1 n + 3 * (coeff n (k + 1) * d2 n) = state n (k + 1) := by
    unfold state
    rw [hcomm, ← Nat.mul_assoc 3]
    omega
  have h := two_step (L := n + 1) (i := k) (B := d1 n) (v := coeff n (k + 1) * d2 n) (by omega) hB
  dsimp only at h
  change (T3d (d2 n * d1 n))^[2] (d2 n * d1 n + 3 * coeff (n + 1) k * d1 n + 4 * (coeff n (k + 1) * d2 n)) =
      d2 n * d1 n + 4 * coeff (n + 1) (k + 1) * d1 n + 3 * (coeff n (k + 1) * d2 n) ∧
    (d2 n * d1 n + 3 * coeff (n + 1) k * d1 n + 4 * (coeff n (k + 1) * d2 n)) % 2 = _ ∧
    T3d (d2 n * d1 n) (d2 n * d1 n + 3 * coeff (n + 1) k * d1 n + 4 * (coeff n (k + 1) * d2 n)) % 2 = _ at h
  rw [hX, hY, hcomm] at h
  exact h

private lemma four_step {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[4] (state n k) = state n (k + 1) := by
  have h1 := (first_half (n := n) (k := k) hn).1
  have h2 := (second_half (n := n) (k := k) hn).1
  rw [show (4 : ℕ) = 2 + 2 from rfl, Function.iterate_add_apply, h1, h2]

private lemma iter_four {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[4 * k] (state n 0) = state n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, Function.iterate_add_apply, ih, four_step hn]

private lemma coeff_periodic (L m : ℕ) : coeff L (L * m) = coeff L 0 := by
  unfold coeff
  rw [Nat.mul_mod_right, Nat.zero_mod]

private lemma state_period {n : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[4 * (n * (n + 1))] (state n 0) = state n 0 := by
  rw [iter_four hn]
  unfold state
  have h1 : coeff n (n * (n + 1)) = coeff n 0 := coeff_periodic n (n + 1)
  have h2 : coeff (n + 1) (n * (n + 1)) = coeff (n + 1) 0 := by
    rw [Nat.mul_comm]
    exact coeff_periodic (n + 1) n
  rw [h1, h2]

private lemma parity_at {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ((T3d (dVal n))^[t] (state n 0)) % 2 =
      match t % 4 with
      | 0 => if (t / 4) % n = 0 then 0 else 1
      | 1 => if (t / 4) % n = 0 then 1 else 0
      | 2 => if (t / 4) % (n + 1) = 0 then 0 else 1
      | _ => if (t / 4) % (n + 1) = 0 then 1 else 0 := by
  set k := t / 4
  set r := t % 4
  have ht : t = r + 4 * k := by omega
  have hiter : (T3d (dVal n))^[t] (state n 0) = (T3d (dVal n))^[r] (state n k) := by
    rw [ht, Function.iterate_add_apply, iter_four hn]
  rw [hiter]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · rw [hr]; exact (first_half hn).2.1
  · rw [hr]; exact (first_half hn).2.2
  · rw [hr]; change ((T3d (dVal n))^[2] (state n k)) % 2 = _
    rw [(first_half hn).1]; exact (second_half hn).2.1
  · rw [hr]; change ((T3d (dVal n))^[1 + 2] (state n k)) % 2 = _
    rw [Function.iterate_add_apply, (first_half hn).1]
    exact (second_half hn).2.2

private lemma parity_pair_sum {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ((T3d (dVal n))^[2 * t] (state n 0)) % 2 +
    ((T3d (dVal n))^[2 * t + 1] (state n 0)) % 2 = 1 := by
  rw [parity_at hn (2 * t), parity_at hn (2 * t + 1)]
  have hmod : (2 * t) % 4 = 0 ∨ (2 * t) % 4 = 2 := by omega
  rcases hmod with hm | hm
  · have hm1 : (2 * t + 1) % 4 = 1 := by omega
    have hd : (2 * t + 1) / 4 = (2 * t) / 4 := by omega
    simp only [hm, hm1, hd]
    split_ifs <;> omega
  · have hm1 : (2 * t + 1) % 4 = 3 := by omega
    have hd : (2 * t + 1) / 4 = (2 * t) / 4 := by omega
    simp only [hm, hm1, hd]
    split_ifs <;> omega

private lemma oddCount_even_steps {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    oddCount (T3d (dVal n)) (state n 0) (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, oddCount, oddCount, ih]
    have h := parity_pair_sum hn q
    omega

private lemma primitive {n : ℕ} (hn : 3 ≤ n) :
    ∀ i j : ℕ, i < j → j < 4 * (n * (n + 1)) →
      (T3d (dVal n))^[i] (state n 0) ≠ (T3d (dVal n))^[j] (state n 0) := by
  intro i j hij hj heq
  set m := n * (n + 1)
  set s := j - i
  have hs_pos : 0 < s := by omega
  have hs_lt : s < 4 * m := by omega
  have hper : (T3d (dVal n))^[4 * m] (state n 0) = state n 0 := state_period (by omega)
  have hshift : ∀ t : ℕ, (T3d (dVal n))^[t + s] (state n 0) = (T3d (dVal n))^[t] (state n 0) := by
    intro t
    have hstep := congrArg (fun z => (T3d (dVal n))^[t + (4 * m - i)] z) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hstep
    have h1 : t + (4 * m - i) + i = t + 4 * m := by omega
    have h2 : t + (4 * m - i) + j = (t + s) + 4 * m := by omega
    rw [h1, h2, Function.iterate_add_apply, Function.iterate_add_apply, hper] at hstep
    exact hstep.symm
  have hpar : ∀ t : ℕ, ((T3d (dVal n))^[t + s] (state n 0)) % 2 = ((T3d (dVal n))^[t] (state n 0)) % 2 :=
    fun t => congrArg (· % 2) (hshift t)
  have hp3 : ((T3d (dVal n))^[3] (state n 0)) % 2 = 1 := by
    rw [parity_at (by omega) 3]
    simp
  have hp4 : ((T3d (dVal n))^[4] (state n 0)) % 2 = 1 := by
    rw [parity_at (by omega) 4]
    have h1n : 1 % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [h1n]
  have hs_even : s % 2 = 0 := by
    by_contra hs_odd
    set u := (3 + s) / 2
    have hu : 2 * u = 3 + s := by omega
    have hu1 : 2 * u + 1 = 4 + s := by omega
    have hsum := parity_pair_sum (by omega : 2 ≤ n) u
    rw [hu1, hu, hpar 3, hpar 4, hp3, hp4] at hsum
    omega
  set c := s / 2
  have hsc : s = 2 * c := by omega
  have hw : ∀ t : ℕ, ((T3d (dVal n))^[2 * (t + c) + 1] (state n 0)) % 2 =
      ((T3d (dVal n))^[2 * t + 1] (state n 0)) % 2 := by
    intro t
    have : 2 * (t + c) + 1 = (2 * t + 1) + s := by omega
    rw [this]
    exact hpar (2 * t + 1)
  have hw_even : ∀ k : ℕ, ((T3d (dVal n))^[2 * (2 * k) + 1] (state n 0)) % 2 =
      if k % n = 0 then 1 else 0 := by
    intro k
    rw [parity_at (by omega)]
    have hm : (2 * (2 * k) + 1) % 4 = 1 := by omega
    have hd : (2 * (2 * k) + 1) / 4 = k := by omega
    rw [hm, hd]
    rfl
  have hw_odd : ∀ k : ℕ, ((T3d (dVal n))^[2 * (2 * k + 1) + 1] (state n 0)) % 2 =
      if k % (n + 1) = 0 then 1 else 0 := by
    intro k
    rw [parity_at (by omega)]
    have hm : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
    have hd : (2 * (2 * k + 1) + 1) / 4 = k := by omega
    rw [hm, hd]
    rfl
  have hc_even : c % 2 = 0 := by
    by_contra hc_odd
    set k0 := c / 2
    have hck : c = 2 * k0 + 1 := by omega
    have h0 := hw 0
    rw [Nat.zero_add, hck, hw_odd k0, show (2 * 0 + 1 : ℕ) = 2 * (2 * 0) + 1 by rfl, hw_even 0] at h0
    simp only [Nat.zero_mod, ↓reduceIte] at h0
    have hd1 : k0 % (n + 1) = 0 := by
      by_contra hne; rw [ite_eq_right hne] at h0; omega
    have h2n := hw (2 * n)
    have h2n_l : 2 * n + c = 2 * (k0 + n) + 1 := by omega
    rw [h2n_l, hw_odd (k0 + n), hw_even n, Nat.mod_self, ite_eq_left rfl] at h2n
    have hd2 : (k0 + n) % (n + 1) = 0 := by
      by_contra hne; rw [ite_eq_right hne] at h2n; omega
    have hmodn : n % (n + 1) = n := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, hd1, Nat.zero_add, Nat.mod_mod, hmodn] at hd2
    omega
  set k0 := c / 2
  have hck : c = 2 * k0 := by omega
  have hk0_pos : 0 < k0 := by omega
  have hk0_lt : k0 < m := by omega
  have h0 := hw 0
  rw [Nat.zero_add, hck, hw_even k0, show (2 * 0 + 1 : ℕ) = 2 * (2 * 0) + 1 by rfl, hw_even 0] at h0
  simp only [Nat.zero_mod, ↓reduceIte] at h0
  have hdn : n ∣ k0 := Nat.dvd_of_mod_eq_zero (by by_contra hne; rw [ite_eq_right hne] at h0; omega)
  have h1 := hw 1
  have h1_l : 1 + c = 2 * k0 + 1 := by omega
  rw [h1_l, hw_odd k0, show (2 * 1 + 1 : ℕ) = 2 * (2 * 0 + 1) + 1 by rfl, hw_odd 0] at h1
  simp only [Nat.zero_mod, ↓reduceIte] at h1
  have hdn1 : (n + 1) ∣ k0 := Nat.dvd_of_mod_eq_zero (by by_contra hne; rw [ite_eq_right hne] at h1; omega)
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hdm : m ∣ k0 := hcop.mul_dvd_of_dvd_of_dvd hdn hdn1
  have hle := Nat.le_of_dvd hk0_pos hdm
  omega

private lemma dVal_lt_pow (n : ℕ) : dVal n < 2 ^ (8 * n + 4) := by
  have h1 : d1 n < 16 ^ n := by
    unfold d1
    have hpos : 0 < 9 ^ n := Nat.pos_of_ne_zero (by positivity)
    have hle := nine_pow_le_sixteen_pow n
    omega
  have h2 : d2 n < 16 ^ (n + 1) := by
    unfold d2
    have hpos : 0 < 9 ^ (n + 1) := Nat.pos_of_ne_zero (by positivity)
    have hle := nine_pow_le_sixteen_pow (n + 1)
    omega
  have hprod : d1 n * d2 n < 16 ^ n * 16 ^ (n + 1) := Nat.mul_lt_mul'' h1 h2
  have hpow : 16 ^ n * 16 ^ (n + 1) = 2 ^ (8 * n + 4) := by
    rw [← Nat.pow_add, show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_mul]
    congr 1
    omega
  unfold dVal
  omega

end Collatz.P.S0450Aux

open Collatz Collatz.D Collatz.P.S0450Aux in
theorem Collatz.P.S0450 : Collatz.S.S0450 := by
  intro B
  set n := 4 * B + 3
  have hn : 3 ≤ n := by omega
  refine ⟨dVal n, state n 0, 4 * (n * (n + 1)), dVal_mod_two (by omega), ?_, ?_,
    state_period (by omega), primitive hn, ?_⟩
  · have h := dVal_mod_three (n := n) (by omega)
    omega
  · have hpos : 0 < n * (n + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  · have hodd : oddCount (T3d (dVal n)) (state n 0) (4 * (n * (n + 1))) = 2 * (n * (n + 1)) := by
      rw [show 4 * (n * (n + 1)) = 2 * (2 * (n * (n + 1))) by omega]
      exact oddCount_even_steps (by omega) (2 * (n * (n + 1)))
    rw [hodd]
    have hlog : Nat.log 2 (dVal n) < 8 * n + 4 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by
        have h := dVal_mod_two (n := n) (by omega)
        omega)).mpr (dVal_lt_pow n)
    have hle : B * (Nat.log 2 (dVal n) + 1) ≤ B * (8 * n + 4) :=
      Nat.mul_le_mul_left B (by omega)
    have hstrict : B * (8 * n + 4) < 2 * (n * (n + 1)) := by
      have h1 : B * (8 * n + 4) = 32 * (B * B) + 28 * B := by
        calc
          B * (8 * n + 4) = B * (32 * B + 28) := by congr 1; omega
          _ = B * (32 * B) + B * 28 := Nat.mul_add _ _ _
          _ = 32 * (B * B) + 28 * B := by rw [Nat.mul_left_comm B 32 B, Nat.mul_comm B 28]
      have h2 : 2 * (n * (n + 1)) = 32 * (B * B) + 56 * B + 24 := by
        calc
          2 * (n * (n + 1)) = 2 * ((4 * B + 3) * (4 * B + 4)) := by congr 1
          _ = 2 * (4 * B * (4 * B) + 4 * B * 4 + 3 * (4 * B) + 3 * 4) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
                omega
          _ = 2 * (16 * (B * B) + 28 * B + 12) := by
                have hbb : 4 * B * (4 * B) = 16 * (B * B) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm B 4 B, ← Nat.mul_assoc]
                omega
          _ = 32 * (B * B) + 56 * B + 24 := by omega
      omega
    exact Nat.lt_of_le_of_lt hle hstrict
