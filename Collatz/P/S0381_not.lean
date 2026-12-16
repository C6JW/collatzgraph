import Collatz.S.S0381
import Mathlib.Tactic

namespace Collatz.P.S0381NotAux

open Collatz Collatz.D

def coeff (L i : ℕ) : ℕ :=
  if i % L = 0 then 729 ^ (L - 1) else 729 ^ (i % L - 1) * 1024 ^ (L - i % L)

def d1 (n : ℕ) : ℕ := 1024 ^ n - 729 ^ n
def d2 (n : ℕ) : ℕ := 1024 ^ (n + 1) - 729 ^ (n + 1)
def dVal (n : ℕ) : ℕ := 5 * (d1 n * d2 n)

def state (n k : ℕ) : ℕ :=
  19 * (d1 n * d2 n) + 27 * (20 * coeff n k * d2 n) + 32 * (20 * coeff (n + 1) k * d1 n)

def midState (n k : ℕ) : ℕ :=
  19 * (d1 n * d2 n) + 32 * (20 * coeff n (k + 1) * d2 n) + 27 * (20 * coeff (n + 1) k * d1 n)

private lemma pow_729_le_1024 (L : ℕ) : 729 ^ L ≤ 1024 ^ L :=
  Nat.pow_le_pow_left (by decide) L

private lemma pow_729_mod_four (k : ℕ) : 729 ^ k % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma pow_1024_mod_four {L : ℕ} (hL : 1 ≤ L) : 1024 ^ L % 4 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.pow_succ, Nat.mul_mod]
  simp

private lemma sub_pow_mod_four {L : ℕ} (hL : 1 ≤ L) : (1024 ^ L - 729 ^ L) % 4 = 3 := by
  have hle := pow_729_le_1024 L
  have h1 := pow_1024_mod_four hL
  have h2 := pow_729_mod_four L
  omega

private lemma sub_pow_mod_two {L : ℕ} (hL : 1 ≤ L) : (1024 ^ L - 729 ^ L) % 2 = 1 := by
  have h := sub_pow_mod_four hL
  omega

private lemma pow_1024_mod_three (k : ℕ) : 1024 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private lemma pow_729_mod_three {L : ℕ} (hL : 1 ≤ L) : 729 ^ L % 3 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.pow_succ, Nat.mul_mod]
  simp

private lemma sub_pow_mod_three {L : ℕ} (hL : 1 ≤ L) : (1024 ^ L - 729 ^ L) % 3 = 1 := by
  have hle := pow_729_le_1024 L
  have h1 := pow_1024_mod_three L
  have h2 := pow_729_mod_three hL
  omega

private lemma dVal_mod_two {n : ℕ} (hn : 1 ≤ n) : dVal n % 2 = 1 := by
  unfold dVal d1 d2
  rw [Nat.mul_mod, Nat.mul_mod (1024 ^ n - 729 ^ n), sub_pow_mod_two hn,
    sub_pow_mod_two (by omega)]

private lemma dVal_mod_three {n : ℕ} (hn : 1 ≤ n) : dVal n % 3 = 2 := by
  unfold dVal d1 d2
  rw [Nat.mul_mod, Nat.mul_mod (1024 ^ n - 729 ^ n), sub_pow_mod_three hn,
    sub_pow_mod_three (by omega)]

private lemma coeff_step_zero {L i : ℕ} (hL : 2 ≤ L) (hi : i % L = 0) :
    729 * coeff L i + (1024 ^ L - 729 ^ L) = 1024 * coeff L (i + 1) := by
  have hi1 : (i + 1) % L = 1 := by
    rw [Nat.add_mod, hi, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hi1_ne : (i + 1) % L ≠ 0 := by omega
  unfold coeff
  rw [ite_eq_left hi, ite_eq_right hi1_ne, hi1]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  have h729 : 729 * 729 ^ (L - 1) = 729 ^ L := by
    conv_rhs => rw [show L = L - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h1024 : 1024 * 1024 ^ (L - 1) = 1024 ^ L := by
    conv_rhs => rw [show L = L - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hle := pow_729_le_1024 L
  omega

private lemma coeff_step_pos {L i : ℕ} (hL : 2 ≤ L) (hi : i % L ≠ 0) :
    729 * coeff L i = 1024 * coeff L (i + 1) := by
  have hlt : i % L < L := Nat.mod_lt i (by omega)
  unfold coeff
  rw [ite_eq_right hi]
  by_cases hlast : i % L + 1 = L
  · have hi1 : (i + 1) % L = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast, Nat.mod_self]
    rw [ite_eq_left hi1]
    have hs1 : L - i % L = 1 := by omega
    rw [hs1, Nat.pow_one]
    have h729 : 729 * 729 ^ (i % L - 1) = 729 ^ (L - 1) := by
      rw [show L - 1 = (i % L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc
      729 * (729 ^ (i % L - 1) * 1024) = (729 * 729 ^ (i % L - 1)) * 1024 := by rw [Nat.mul_assoc]
      _ = 729 ^ (L - 1) * 1024 := by rw [h729]
      _ = 1024 * 729 ^ (L - 1) := Nat.mul_comm _ _
  · have hi1 : (i + 1) % L = i % L + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega)]
    have hi1_ne : (i + 1) % L ≠ 0 := by omega
    rw [ite_eq_right hi1_ne, hi1, Nat.add_sub_cancel]
    have h729 : 729 * 729 ^ (i % L - 1) = 729 ^ (i % L) := by
      conv_rhs => rw [show i % L = (i % L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h1024 : 1024 ^ (L - i % L) = 1024 * 1024 ^ (L - (i % L + 1)) := by
      conv_lhs => rw [show L - i % L = (L - (i % L + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc
      729 * (729 ^ (i % L - 1) * 1024 ^ (L - i % L))
          = (729 * 729 ^ (i % L - 1)) * (1024 * 1024 ^ (L - (i % L + 1))) := by
              rw [Nat.mul_assoc, h1024]
      _ = 729 ^ (i % L) * (1024 * 1024 ^ (L - (i % L + 1))) := by rw [h729]
      _ = 1024 * (729 ^ (i % L) * 1024 ^ (L - (i % L + 1))) := by
              rw [Nat.mul_left_comm]

private lemma coeff_mod_four_of_zero {L i : ℕ} (hi : i % L = 0) :
    coeff L i % 4 = 1 := by
  unfold coeff
  rw [ite_eq_left hi]
  exact pow_729_mod_four (L - 1)

private lemma coeff_mod_two_of_ne_zero {L i : ℕ} (hL : 2 ≤ L) (hi : i % L ≠ 0) :
    coeff L i % 2 = 0 := by
  have hlt : i % L < L := Nat.mod_lt i (by omega)
  unfold coeff
  rw [ite_eq_right hi, Nat.mul_mod]
  have h1024 : 1024 ^ (L - i % L) % 2 = 0 := by
    have h4 := pow_1024_mod_four (L := L - i % L) (by omega)
    omega
  rw [h1024, Nat.mul_zero]

private lemma five_step {L i B v : ℕ} (hL : 2 ≤ L) (hB : B % 2 = 1) :
    let A := 1024 ^ L - 729 ^ L
    let D := 5 * (A * B)
    let X := 19 * (A * B) + 27 * (20 * coeff L i * B) + 32 * v
    let Y := 19 * (A * B) + 32 * (20 * coeff L (i + 1) * B) + 27 * v
    (T3d D)^[5] X = Y ∧
    X % 2 = 1 ∧
    (T3d D X) % 2 = 1 ∧
    ((T3d D)^[2] X) % 2 = (if i % L = 0 then 0 else 1) ∧
    ((T3d D)^[3] X) % 2 = (if i % L = 0 then 1 else 0) ∧
    ((T3d D)^[4] X) % 2 = 0 ∧
    (∀ r < 5, 2 * D ≤ (T3d D)^[r] X) := by
  intro A D X Y
  have hA4 : A % 4 = 3 := sub_pow_mod_four (by omega)
  have hA2 : A % 2 = 1 := by omega
  have hAB2 : (A * B) % 2 = 1 := by rw [Nat.mul_mod, hA2, hB]
  set cB := coeff L i * B
  set cB' := coeff L (i + 1) * B
  have hX_eq : X = 19 * (A * B) + 540 * cB + 32 * v := by
    dsimp only [X, cB]; ring
  have hY_eq : Y = 19 * (A * B) + 640 * cB' + 27 * v := by
    dsimp only [Y, cB']; ring
  have hD_eq : D = 5 * (A * B) := rfl
  have hX2 : X % 2 = 1 := by omega
  set X1 := 31 * (A * B) + 810 * cB + 48 * v
  have hT1 : T3d D X = X1 := by
    unfold T3d
    rw [ite_eq_right (by omega : X % 2 ≠ 0)]
    omega
  have hX1_2 : X1 % 2 = 1 := by omega
  set X2 := 49 * (A * B) + 1215 * cB + 72 * v
  have hT2 : (T3d D)^[2] X = X2 := by
    change T3d D (T3d D X) = X2
    rw [hT1]
    unfold T3d
    rw [ite_eq_right (by omega : X1 % 2 ≠ 0)]
    omega
  by_cases hi : i % L = 0
  · have hu4 : coeff L i % 4 = 1 := coeff_mod_four_of_zero hi
    have hX2_4 : X2 % 4 = 2 := by
      have hABc4 : (49 * A + 1215 * coeff L i) % 4 = 2 := by omega
      have hX2eq : X2 = (49 * A + 1215 * coeff L i) * B + 72 * v := by
        dsimp only [X2, cB]; ring
      rw [hX2eq, Nat.add_mod, Nat.mul_mod, hABc4]
      have hB4 : B % 4 = 1 ∨ B % 4 = 3 := by omega
      rcases hB4 with hB4 | hB4 <;> rw [hB4] <;> omega
    have hX2_2 : X2 % 2 = 0 := by omega
    have hT3 : (T3d D)^[3] X = X2 / 2 := by
      change T3d D ((T3d D)^[2] X) = X2 / 2
      rw [hT2]
      unfold T3d
      rw [ite_eq_left hX2_2]
    have hT3_odd : (X2 / 2) % 2 = 1 := by omega
    have hstep := coeff_step_zero hL hi
    have h1 : 729 * cB + A * B = 1024 * cB' := by
      have := congrArg (· * B) hstep
      dsimp only [cB, cB', A]
      linarith
    have h8Y : 3 * X2 + 2 * D = 8 * Y := by dsimp only [X2]; linarith only [h1, hY_eq, hD_eq]
    have hT4 : (T3d D)^[4] X = 2 * Y := by
      change T3d D ((T3d D)^[3] X) = 2 * Y
      rw [hT3]
      unfold T3d
      rw [ite_eq_right (by rw [hT3_odd]; decide : (X2 / 2) % 2 ≠ 0)]
      have h2x : 2 * (X2 / 2) = X2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hX2_2)
      have h4 : 3 * (X2 / 2) + D = 2 * (2 * Y) := by linarith only [h2x, h8Y]
      rw [h4]
      exact Nat.mul_div_cancel_left (2 * Y) (by decide)
    have hT5 : (T3d D)^[5] X = Y := by
      change T3d D ((T3d D)^[4] X) = Y
      rw [hT4]
      unfold T3d
      rw [ite_eq_left (Nat.mul_mod_right 2 Y)]
      exact Nat.mul_div_cancel_left Y (by decide)
    have hge0 : 2 * D ≤ X := by linarith only [hX_eq, hD_eq]
    have hge1 : 2 * D ≤ X1 := by dsimp only [X1]; linarith only [hD_eq]
    have hge2 : 2 * D ≤ X2 := by dsimp only [X2]; linarith only [hD_eq]
    have hge3 : 2 * D ≤ X2 / 2 := by
      have h4 : 4 * D ≤ X2 := by dsimp only [X2]; linarith only [hD_eq]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith only [h4])
    have hge4 : 2 * D ≤ 2 * Y := by linarith only [hY_eq, hD_eq]
    refine ⟨hT5, hX2, by rw [hT1]; exact hX1_2, ?_, ?_, ?_, ?_⟩
    · rw [hT2, ite_eq_left hi]; exact hX2_2
    · rw [hT3, ite_eq_left hi]; exact hT3_odd
    · rw [hT4]; exact Nat.mul_mod_right 2 Y
    · intro r hr
      have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr5 with rfl | rfl | rfl | rfl | rfl
      · exact hge0
      · change 2 * D ≤ T3d D X; rw [hT1]; exact hge1
      · rw [hT2]; exact hge2
      · rw [hT3]; exact hge3
      · rw [hT4]; exact hge4
  · have hu2 : coeff L i % 2 = 0 := coeff_mod_two_of_ne_zero hL hi
    have hcb : cB % 2 = 0 := by dsimp only [cB]; rw [Nat.mul_mod, hu2]; simp
    have hX2_2 : X2 % 2 = 1 := by omega
    have hstep := coeff_step_pos hL hi
    have h1 : 729 * cB = 1024 * cB' := by
      have := congrArg (· * B) hstep
      dsimp only [cB, cB']
      linarith
    have h8Y : 3 * X2 + D = 8 * Y := by dsimp only [X2]; linarith only [h1, hY_eq, hD_eq]
    have hT3 : (T3d D)^[3] X = 4 * Y := by
      change T3d D ((T3d D)^[2] X) = 4 * Y
      rw [hT2]
      unfold T3d
      rw [ite_eq_right (by rw [hX2_2]; decide : X2 % 2 ≠ 0)]
      rw [h8Y, show 8 * Y = 2 * (4 * Y) by ring]
      exact Nat.mul_div_cancel_left (4 * Y) (by decide)
    have hT4 : (T3d D)^[4] X = 2 * Y := by
      change T3d D ((T3d D)^[3] X) = 2 * Y
      rw [hT3]
      unfold T3d
      rw [ite_eq_left (by rw [show 4 * Y = 2 * (2 * Y) by ring]; exact Nat.mul_mod_right 2 (2 * Y))]
      rw [show 4 * Y = 2 * (2 * Y) by ring]
      exact Nat.mul_div_cancel_left (2 * Y) (by decide)
    have hT5 : (T3d D)^[5] X = Y := by
      change T3d D ((T3d D)^[4] X) = Y
      rw [hT4]
      unfold T3d
      rw [ite_eq_left (Nat.mul_mod_right 2 Y)]
      exact Nat.mul_div_cancel_left Y (by decide)
    have hge0 : 2 * D ≤ X := by linarith only [hX_eq, hD_eq]
    have hge1 : 2 * D ≤ X1 := by dsimp only [X1]; linarith only [hD_eq]
    have hge2 : 2 * D ≤ X2 := by dsimp only [X2]; linarith only [hD_eq]
    have hge3 : 2 * D ≤ 4 * Y := by linarith only [hY_eq, hD_eq]
    have hge4 : 2 * D ≤ 2 * Y := by linarith only [hY_eq, hD_eq]
    refine ⟨hT5, hX2, by rw [hT1]; exact hX1_2, ?_, ?_, ?_, ?_⟩
    · rw [hT2, ite_eq_right hi]; exact hX2_2
    · rw [hT3, ite_eq_right hi]; rw [show 4 * Y = 2 * (2 * Y) by ring]; exact Nat.mul_mod_right 2 (2 * Y)
    · rw [hT4]; exact Nat.mul_mod_right 2 Y
    · intro r hr
      have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr5 with rfl | rfl | rfl | rfl | rfl
      · exact hge0
      · change 2 * D ≤ T3d D X; rw [hT1]; exact hge1
      · rw [hT2]; exact hge2
      · rw [hT3]; exact hge3
      · rw [hT4]; exact hge4

private lemma first_half {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[5] (state n k) = midState n k ∧
    (state n k) % 2 = 1 ∧
    (T3d (dVal n) (state n k)) % 2 = 1 ∧
    ((T3d (dVal n))^[2] (state n k)) % 2 = (if k % n = 0 then 0 else 1) ∧
    ((T3d (dVal n))^[3] (state n k)) % 2 = (if k % n = 0 then 1 else 0) ∧
    ((T3d (dVal n))^[4] (state n k)) % 2 = 0 ∧
    (∀ r < 5, 2 * dVal n ≤ (T3d (dVal n))^[r] (state n k)) := by
  have hB : d2 n % 2 = 1 := sub_pow_mod_two (by omega)
  simpa only [dVal, d1, state, midState] using
    five_step (L := n) (i := k) (B := d2 n) (v := 20 * coeff (n + 1) k * d1 n) hn hB

private lemma second_half {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[5] (midState n k) = state n (k + 1) ∧
    (midState n k) % 2 = 1 ∧
    (T3d (dVal n) (midState n k)) % 2 = 1 ∧
    ((T3d (dVal n))^[2] (midState n k)) % 2 = (if k % (n + 1) = 0 then 0 else 1) ∧
    ((T3d (dVal n))^[3] (midState n k)) % 2 = (if k % (n + 1) = 0 then 1 else 0) ∧
    ((T3d (dVal n))^[4] (midState n k)) % 2 = 0 ∧
    (∀ r < 5, 2 * dVal n ≤ (T3d (dVal n))^[r] (midState n k)) := by
  have hB : d1 n % 2 = 1 := sub_pow_mod_two (by omega)
  have hcomm : d2 n * d1 n = d1 n * d2 n := Nat.mul_comm (d2 n) (d1 n)
  have hD : 5 * ((1024 ^ (n + 1) - 729 ^ (n + 1)) * d1 n) = dVal n := by
    change 5 * (d2 n * d1 n) = dVal n
    unfold dVal; rw [hcomm]
  have hX : 19 * ((1024 ^ (n + 1) - 729 ^ (n + 1)) * d1 n) +
      27 * (20 * coeff (n + 1) k * d1 n) +
      32 * (20 * coeff n (k + 1) * d2 n) = midState n k := by
    unfold midState
    have hd2 : 1024 ^ (n + 1) - 729 ^ (n + 1) = d2 n := rfl
    rw [hd2, hcomm]; omega
  have hY : 19 * ((1024 ^ (n + 1) - 729 ^ (n + 1)) * d1 n) +
      32 * (20 * coeff (n + 1) (k + 1) * d1 n) +
      27 * (20 * coeff n (k + 1) * d2 n) = state n (k + 1) := by
    unfold state
    have hd2 : 1024 ^ (n + 1) - 729 ^ (n + 1) = d2 n := rfl
    rw [hd2, hcomm]; omega
  have h := five_step (L := n + 1) (i := k) (B := d1 n) (v := 20 * coeff n (k + 1) * d2 n)
    (by omega) hB
  dsimp only at h
  rw [hD, hX, hY] at h
  exact h

private lemma ten_step {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[10] (state n k) = state n (k + 1) := by
  have h1 := (first_half (n := n) (k := k) hn).1
  have h2 := (second_half (n := n) (k := k) hn).1
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h1, h2]

private lemma iter_ten {n k : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[10 * k] (state n 0) = state n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 10 * (k + 1) = 10 + 10 * k by omega, Function.iterate_add_apply, ih, ten_step hn]

private lemma coeff_periodic (L m : ℕ) : coeff L (L * m) = coeff L 0 := by
  unfold coeff
  rw [Nat.mul_mod_right, Nat.zero_mod]

private lemma state_period {n : ℕ} (hn : 2 ≤ n) :
    (T3d (dVal n))^[10 * (n * (n + 1))] (state n 0) = state n 0 := by
  rw [iter_ten hn]
  unfold state
  have h1 : coeff n (n * (n + 1)) = coeff n 0 := coeff_periodic n (n + 1)
  have h2 : coeff (n + 1) (n * (n + 1)) = coeff (n + 1) 0 := by
    rw [Nat.mul_comm]
    exact coeff_periodic (n + 1) n
  rw [h1, h2]

private lemma orbit_ge_two_d {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    2 * dVal n ≤ (T3d (dVal n))^[t] (state n 0) := by
  set k := t / 10
  set r := t % 10
  have ht : t = r + 10 * k := by omega
  rw [ht, Function.iterate_add_apply, iter_ten hn]
  by_cases hr : r < 5
  · exact (first_half hn).2.2.2.2.2.2 r hr
  · have hr' : r = (r - 5) + 5 := by omega
    rw [hr', Function.iterate_add_apply, (first_half hn).1]
    exact (second_half hn).2.2.2.2.2.2 (r - 5) (by omega)

private lemma parity_at {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ((T3d (dVal n))^[t] (state n 0)) % 2 =
      match t % 10 with
      | 0 => 1
      | 1 => 1
      | 2 => if (t / 10) % n = 0 then 0 else 1
      | 3 => if (t / 10) % n = 0 then 1 else 0
      | 4 => 0
      | 5 => 1
      | 6 => 1
      | 7 => if (t / 10) % (n + 1) = 0 then 0 else 1
      | 8 => if (t / 10) % (n + 1) = 0 then 1 else 0
      | _ => 0 := by
  set k := t / 10
  set r := t % 10
  have ht : t = r + 10 * k := by omega
  have hiter : (T3d (dVal n))^[t] (state n 0) = (T3d (dVal n))^[r] (state n k) := by
    rw [ht, Function.iterate_add_apply, iter_ten hn]
  rw [hiter]
  have hr : r < 10 := Nat.mod_lt t (by decide)
  interval_cases r
  · exact (first_half hn).2.1
  · exact (first_half hn).2.2.1
  · exact (first_half hn).2.2.2.1
  · exact (first_half hn).2.2.2.2.1
  · exact (first_half hn).2.2.2.2.2.1
  · rw [(first_half hn).1]; exact (second_half hn).2.1
  · rw [show (6 : ℕ) = 1 + 5 from rfl, Function.iterate_add_apply, (first_half hn).1]
    exact (second_half hn).2.2.1
  · rw [show (7 : ℕ) = 2 + 5 from rfl, Function.iterate_add_apply, (first_half hn).1]
    exact (second_half hn).2.2.2.1
  · rw [show (8 : ℕ) = 3 + 5 from rfl, Function.iterate_add_apply, (first_half hn).1]
    exact (second_half hn).2.2.2.2.1
  · rw [show (9 : ℕ) = 4 + 5 from rfl, Function.iterate_add_apply, (first_half hn).1]
    exact (second_half hn).2.2.2.2.2.1

private lemma parity_mod5 {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (t % 5 = 0 → ((T3d (dVal n))^[t] (state n 0)) % 2 = 1) ∧
    (t % 5 = 1 → ((T3d (dVal n))^[t] (state n 0)) % 2 = 1) ∧
    (t % 5 = 4 → ((T3d (dVal n))^[t] (state n 0)) % 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [parity_at hn t]
    have h10 : t % 10 = 0 ∨ t % 10 = 5 := by omega
    rcases h10 with h10 | h10 <;> simp [h10]
  · intro h
    rw [parity_at hn t]
    have h10 : t % 10 = 1 ∨ t % 10 = 6 := by omega
    rcases h10 with h10 | h10 <;> simp [h10]
  · intro h
    rw [parity_at hn t]
    have h10 : t % 10 = 4 ∨ t % 10 = 9 := by omega
    rcases h10 with h10 | h10 <;> simp [h10]

private lemma oddCount_five_block {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    oddCount (T3d (dVal n)) (state n 0) (5 * q) = 3 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h5 : 5 * (q + 1) = 5 * q + 5 := by omega
    rw [h5, oddCount, oddCount, oddCount, oddCount, oddCount, ih]
    rw [parity_at hn (5 * q), parity_at hn (5 * q + 1), parity_at hn (5 * q + 2),
      parity_at hn (5 * q + 3), parity_at hn (5 * q + 4)]
    have hmod : (5 * q) % 10 = 0 ∨ (5 * q) % 10 = 5 := by omega
    rcases hmod with hm | hm
    · have hm1 : (5 * q + 1) % 10 = 1 := by omega
      have hm2 : (5 * q + 2) % 10 = 2 := by omega
      have hm3 : (5 * q + 3) % 10 = 3 := by omega
      have hm4 : (5 * q + 4) % 10 = 4 := by omega
      have hd2 : (5 * q + 2) / 10 = (5 * q + 3) / 10 := by omega
      simp only [hm, hm1, hm2, hm3, hm4, hd2]
      split_ifs <;> omega
    · have hm1 : (5 * q + 1) % 10 = 6 := by omega
      have hm2 : (5 * q + 2) % 10 = 7 := by omega
      have hm3 : (5 * q + 3) % 10 = 8 := by omega
      have hm4 : (5 * q + 4) % 10 = 9 := by omega
      have hd2 : (5 * q + 2) / 10 = (5 * q + 3) / 10 := by omega
      simp only [hm, hm1, hm2, hm3, hm4, hd2]
      split_ifs <;> omega

private lemma primitive {n : ℕ} (hn : 3 ≤ n) :
    ∀ i j : ℕ, i < j → j < 10 * (n * (n + 1)) →
      (T3d (dVal n))^[i] (state n 0) ≠ (T3d (dVal n))^[j] (state n 0) := by
  intro i j hij hj heq
  set m := n * (n + 1)
  set s := j - i
  have hs_pos : 0 < s := by omega
  have hs_lt : s < 10 * m := by omega
  have hper : (T3d (dVal n))^[10 * m] (state n 0) = state n 0 := state_period (by omega)
  have hshift : ∀ t : ℕ, (T3d (dVal n))^[t + s] (state n 0) = (T3d (dVal n))^[t] (state n 0) := by
    intro t
    have hstep := congrArg (fun z => (T3d (dVal n))^[t + (10 * m - i)] z) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hstep
    have h1 : t + (10 * m - i) + i = t + 10 * m := by omega
    have h2 : t + (10 * m - i) + j = (t + s) + 10 * m := by omega
    rw [h1, h2, Function.iterate_add_apply, Function.iterate_add_apply, hper] at hstep
    exact hstep.symm
  have hpar : ∀ t : ℕ, ((T3d (dVal n))^[t + s] (state n 0)) % 2 =
      ((T3d (dVal n))^[t] (state n 0)) % 2 :=
    fun t => congrArg (· % 2) (hshift t)
  have hs_mod5 : s % 5 = 0 := by
    have hr : s % 5 < 5 := Nat.mod_lt s (by decide)
    by_contra hne
    have hcases : s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · have ha := (parity_mod5 (by omega : 2 ≤ n) (4 + s)).1 (by omega)
      have hb := (parity_mod5 (by omega : 2 ≤ n) 4).2.2 (by omega)
      have hc := hpar 4
      omega
    · have ha := (parity_mod5 (by omega : 2 ≤ n) (4 + s)).2.1 (by omega)
      have hb := (parity_mod5 (by omega : 2 ≤ n) 4).2.2 (by omega)
      have hc := hpar 4
      omega
    · have ha := (parity_mod5 (by omega : 2 ≤ n) (1 + s)).2.2 (by omega)
      have hb := (parity_mod5 (by omega : 2 ≤ n) 1).2.1 (by omega)
      have hc := hpar 1
      omega
    · have ha := (parity_mod5 (by omega : 2 ≤ n) (0 + s)).2.2 (by omega)
      have hb := (parity_mod5 (by omega : 2 ≤ n) 0).1 (by omega)
      have hc := hpar 0
      omega
  set c := s / 5
  have hsc : s = 5 * c := by omega
  have hw : ∀ t : ℕ, ((T3d (dVal n))^[5 * (t + c) + 2] (state n 0)) % 2 =
      ((T3d (dVal n))^[5 * t + 2] (state n 0)) % 2 := by
    intro t
    have : 5 * (t + c) + 2 = (5 * t + 2) + s := by omega
    rw [this]
    exact hpar (5 * t + 2)
  have hw_even : ∀ k : ℕ, ((T3d (dVal n))^[5 * (2 * k) + 2] (state n 0)) % 2 =
      if k % n = 0 then 0 else 1 := by
    intro k
    rw [parity_at (by omega)]
    have hm : (5 * (2 * k) + 2) % 10 = 2 := by omega
    have hd : (5 * (2 * k) + 2) / 10 = k := by omega
    rw [hm, hd]
    rfl
  have hw_odd : ∀ k : ℕ, ((T3d (dVal n))^[5 * (2 * k + 1) + 2] (state n 0)) % 2 =
      if k % (n + 1) = 0 then 0 else 1 := by
    intro k
    rw [parity_at (by omega)]
    have hm : (5 * (2 * k + 1) + 2) % 10 = 7 := by omega
    have hd : (5 * (2 * k + 1) + 2) / 10 = k := by omega
    rw [hm, hd]
    rfl
  have hc_even : c % 2 = 0 := by
    by_contra hc_odd
    set r := c / 2
    have hcr : c = 2 * r + 1 := by omega
    have h0 := hw 0
    rw [Nat.zero_add, hcr] at h0
    have h0e := hw_even 0
    have h0o := hw_odd r
    simp only [Nat.mul_zero, Nat.zero_mod, ↓reduceIte] at h0e
    have hr0 : r % (n + 1) = 0 := by
      rw [h0o, h0e] at h0
      by_cases h : r % (n + 1) = 0
      · exact h
      · rw [ite_eq_right h] at h0; omega
    have hn_step := hw (2 * n)
    have h1 : 2 * n + c = 2 * (n + r) + 1 := by omega
    rw [h1] at hn_step
    have hne := hw_even n
    have hno := hw_odd (n + r)
    simp only [Nat.mod_self, ↓reduceIte] at hne
    have hnr0 : (n + r) % (n + 1) = 0 := by
      rw [hno, hne] at hn_step
      by_cases h : (n + r) % (n + 1) = 0
      · exact h
      · rw [ite_eq_right h] at hn_step; omega
    have hmod_n : n % (n + 1) = 0 := by
      rw [Nat.add_mod, hr0, Nat.add_zero, Nat.mod_mod] at hnr0
      exact hnr0
    rw [Nat.mod_eq_of_lt (by omega)] at hmod_n
    omega
  set r := c / 2
  have hcr : c = 2 * r := by omega
  have hr_pos : 0 < r := by omega
  have hr_lt : r < m := by omega
  have hr_mod_n : r % n = 0 := by
    have h0 := hw 0
    rw [Nat.zero_add, hcr] at h0
    have h0e := hw_even 0
    have hre := hw_even r
    simp only [Nat.mul_zero, Nat.zero_mod, ↓reduceIte] at h0e
    rw [hre, h0e] at h0
    by_cases h : r % n = 0
    · exact h
    · rw [ite_eq_right h] at h0; omega
  have hr_mod_n1 : r % (n + 1) = 0 := by
    have h1 := hw 1
    have h1eq : 1 + c = 2 * r + 1 := by omega
    rw [h1eq] at h1
    have h1o := hw_odd 0
    have hro := hw_odd r
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mod, ↓reduceIte] at h1o
    rw [hro, h1o] at h1
    by_cases h : r % (n + 1) = 0
    · exact h
    · rw [ite_eq_right h] at h1; omega
  have hdvd1 : n ∣ r := Nat.dvd_of_mod_eq_zero hr_mod_n
  have hdvd2 : (n + 1) ∣ r := Nat.dvd_of_mod_eq_zero hr_mod_n1
  have hcop : Nat.Coprime n (n + 1) := by simp
  have hdvd : m ∣ r := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
  have hle : m ≤ r := Nat.le_of_dvd hr_pos hdvd
  omega

private lemma iter_mod_period {f : ℕ → ℕ} {x P : ℕ} (hper : f^[P] x = x) (t : ℕ) :
    f^[t] x = f^[t % P] x := by
  have hmul : ∀ q, f^[P * q] x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hper]
  have ht : t = t % P + P * (t / P) := by
    have := Nat.div_add_mod t P
    omega
  conv_lhs => rw [ht]
  rw [Function.iterate_add_apply, hmul]

private lemma oddCount_mono (f : ℕ → ℕ) (x : ℕ) {a b : ℕ} (hab : a ≤ b) :
    oddCount f x a ≤ oddCount f x b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [oddCount]
    omega

private lemma oddCount_succ_shift (f : ℕ → ℕ) (x k : ℕ) :
    oddCount f x (k + 1) = x % 2 + oddCount f (f x) k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, ih, oddCount, Function.iterate_succ_apply]
    omega

private lemma oddCount_period_shift {f : ℕ → ℕ} {x P : ℕ} (hper : f^[P] x = x) (t : ℕ) :
    oddCount f (f^[t] x) P = oddCount f x P := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hper_t : f^[P] (f^[t] x) = f^[t] x := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
    have h1 := oddCount_succ_shift f (f^[t] x) P
    have h2 : oddCount f (f^[t] x) (P + 1) = oddCount f (f^[t] x) P + (f^[P] (f^[t] x)) % 2 := rfl
    rw [hper_t] at h2
    rw [Function.iterate_succ_apply']
    omega

private lemma pow_two_gt_ten_mul (C : ℕ) : 10 * C < 2 ^ (C + 4) := by
  have h : C < 2 ^ C := Nat.lt_two_pow_self
  have h16 : 2 ^ (C + 4) = 16 * 2 ^ C := by
    rw [Nat.pow_add]
    ring
  omega

private lemma ratio_bound (m : ℕ) : 2 ^ (m / 3) * 729 ^ m ≤ 1024 ^ m := by
  set q := m / 3
  set r := m % 3
  have hm : m = 3 * q + r := by omega
  have hbase : 2 * 729 ^ 3 ≤ 1024 ^ 3 := by decide
  have hq : (2 * 729 ^ 3) ^ q ≤ (1024 ^ 3) ^ q := Nat.pow_le_pow_left hbase q
  have hr : 729 ^ r ≤ 1024 ^ r := pow_729_le_1024 r
  calc
    2 ^ q * 729 ^ m = 2 ^ q * 729 ^ (3 * q + r) := by rw [hm]
    _ = 2 ^ q * ((729 ^ 3) ^ q * 729 ^ r) := by rw [Nat.pow_add, Nat.pow_mul]
    _ = (2 * 729 ^ 3) ^ q * 729 ^ r := by rw [Nat.mul_pow]; ring
    _ ≤ (1024 ^ 3) ^ q * 1024 ^ r := Nat.mul_le_mul hq hr
    _ = 1024 ^ (3 * q + r) := by rw [Nat.pow_add, Nat.pow_mul]
    _ = 1024 ^ m := by rw [← hm]

end Collatz.P.S0381NotAux

namespace Collatz.P

open Collatz Collatz.D Collatz.P.S0381NotAux

theorem S0381_not : ¬ Collatz.S.S0381 := by
  intro h
  obtain ⟨C, hC⟩ := h
  set n := C + 70
  have hn : 3 ≤ n := by omega
  set m := n * (n + 1)
  set P := 10 * m
  have hP_pos : 0 < P := by positivity
  set d := dVal n
  have hd2 : d % 2 = 1 := dVal_mod_two (by omega)
  have hd3 : d % 3 ≠ 0 := by
    have := dVal_mod_three (n := n) (by omega)
    omega
  have hper : (T3d d)^[P] (state n 0) = state n 0 := state_period (by omega)
  have hne : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.mpr hP_pos⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ :=
    Finset.exists_min_image (Finset.range P) (fun t => (T3d d)^[t] (state n 0)) hne
  have ht0_lt : t0 < P := Finset.mem_range.mp ht0_mem
  set x := (T3d d)^[t0] (state n 0)
  have hx_ge : 2 * d ≤ x := orbit_ge_two_d (by omega) t0
  have hodd_le : oddCount (T3d d) x (P - 1) ≤ 6 * m := by
    calc
      oddCount (T3d d) x (P - 1) ≤ oddCount (T3d d) x P :=
        oddCount_mono (T3d d) x (Nat.sub_le P 1)
      _ = oddCount (T3d d) (state n 0) P := oddCount_period_shift hper t0
      _ = oddCount (T3d d) (state n 0) (5 * (2 * m)) := by
        rw [show P = 5 * (2 * m) by omega]
      _ = 3 * (2 * m) := oddCount_five_block (by omega) (2 * m)
      _ = 6 * m := by omega
  have hd_le : d ≤ 5 * 1024 ^ (2 * n + 1) := by
    have h1 : d1 n ≤ 1024 ^ n := Nat.sub_le _ _
    have h2 : d2 n ≤ 1024 ^ (n + 1) := Nat.sub_le _ _
    have hmul : d1 n * d2 n ≤ 1024 ^ n * 1024 ^ (n + 1) := Nat.mul_le_mul h1 h2
    have hpow : 1024 ^ n * 1024 ^ (n + 1) = 1024 ^ (2 * n + 1) := by
      rw [← Nat.pow_add, show n + (n + 1) = 2 * n + 1 by omega]
    dsimp only [d, dVal]
    omega
  have hineq : C * d * 3 ^ (oddCount (T3d d) x (P - 1)) < 2 ^ (P - 1) := by
    have hpow3 : 3 ^ (oddCount (T3d d) x (P - 1)) ≤ 729 ^ m := by
      calc
        3 ^ (oddCount (T3d d) x (P - 1)) ≤ 3 ^ (6 * m) :=
          Nat.pow_le_pow_right (by decide) hodd_le
        _ = (3 ^ 6) ^ m := Nat.pow_mul 3 6 m
        _ = 729 ^ m := by rw [show (3 : ℕ) ^ 6 = 729 by decide]
    have h2P : 2 * 2 ^ (P - 1) = 1024 ^ m := by
      calc
        2 * 2 ^ (P - 1) = 2 ^ ((P - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ = 2 ^ P := by rw [Nat.sub_add_cancel hP_pos]
        _ = (2 ^ 10) ^ m := by rw [show P = 10 * m from rfl, Nat.pow_mul]
        _ = 1024 ^ m := by rw [show (2 : ℕ) ^ 10 = 1024 by decide]
    have hexp : 20 * n + C + 14 ≤ m / 3 := by
      have hm_ge : 3 * (20 * n + C + 14) ≤ m := by
        dsimp only [m, n]
        nlinarith
      omega
    have hC_bound : 2 * C * d < 2 ^ (m / 3) := by
      calc
        2 * C * d ≤ 2 * C * (5 * 1024 ^ (2 * n + 1)) := Nat.mul_le_mul_left _ hd_le
        _ = 10 * C * 1024 ^ (2 * n + 1) := by ring
        _ = 10 * C * 2 ^ (20 * n + 10) := by
          rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← Nat.pow_mul,
            show 10 * (2 * n + 1) = 20 * n + 10 by omega]
        _ < 2 ^ (C + 4) * 2 ^ (20 * n + 10) :=
          Nat.mul_lt_mul_of_pos_right (pow_two_gt_ten_mul C) (by positivity)
        _ = 2 ^ (20 * n + C + 14) := by rw [← Nat.pow_add, show C + 4 + (20 * n + 10) = 20 * n + C + 14 by omega]
        _ ≤ 2 ^ (m / 3) := Nat.pow_le_pow_right (by decide) hexp
    have hmain : 2 * (C * d * 3 ^ (oddCount (T3d d) x (P - 1))) < 2 * 2 ^ (P - 1) := by
      calc
        2 * (C * d * 3 ^ (oddCount (T3d d) x (P - 1)))
            = (2 * C * d) * 3 ^ (oddCount (T3d d) x (P - 1)) := by ring
        _ ≤ (2 * C * d) * 729 ^ m := Nat.mul_le_mul_left _ hpow3
        _ < 2 ^ (m / 3) * 729 ^ m :=
          Nat.mul_lt_mul_of_pos_right hC_bound (by positivity)
        _ ≤ 1024 ^ m := ratio_bound m
        _ = 2 * 2 ^ (P - 1) := h2P.symm
    omega
  rcases hC d x (P - 1) hd2 hd3 hx_ge hineq with ⟨j, hj, hlt⟩ | ⟨i, j, hij, hj, heq⟩
  · have hstep : (T3d d)^[j] x = (T3d d)^[(j + t0) % P] (state n 0) := by
      dsimp only [x]
      rw [← Function.iterate_add_apply]
      exact iter_mod_period hper (j + t0)
    have hge := ht0_min ((j + t0) % P) (Finset.mem_range.mpr (Nat.mod_lt _ hP_pos))
    rw [hstep] at hlt
    omega
  · have hi_eq : (T3d d)^[i] x = (T3d d)^[(i + t0) % P] (state n 0) := by
      dsimp only [x]
      rw [← Function.iterate_add_apply]
      exact iter_mod_period hper (i + t0)
    have hj_eq : (T3d d)^[j] x = (T3d d)^[(j + t0) % P] (state n 0) := by
      dsimp only [x]
      rw [← Function.iterate_add_apply]
      exact iter_mod_period hper (j + t0)
    rw [hi_eq, hj_eq] at heq
    set a := (i + t0) % P
    set b := (j + t0) % P
    have ha : a < P := Nat.mod_lt _ hP_pos
    have hb : b < P := Nat.mod_lt _ hP_pos
    have hab : a ≠ b := by
      intro h_ab
      set v := j - i
      have hv_pos : 0 < v := by omega
      have hv_lt : v < P := by omega
      have hsum : (a + v) % P = a := by
        calc
          (a + v) % P = ((i + t0) % P + v % P) % P := by
            rw [Nat.mod_eq_of_lt hv_lt]
          _ = ((i + t0) + v) % P := (Nat.add_mod _ _ _).symm
          _ = (j + t0) % P := by rw [show i + t0 + v = j + t0 by omega]
          _ = a := h_ab.symm
      by_cases hlt_av : a + v < P
      · rw [Nat.mod_eq_of_lt hlt_av] at hsum
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
        omega
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact primitive hn a b hlt hb heq
    · exact primitive hn b a hgt ha heq.symm

end Collatz.P
