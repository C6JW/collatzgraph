import Collatz.S.S0362
import Collatz.P.S0125

namespace Collatz.P.S0362Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux

private noncomputable def M : R := X ^ 2 + X + 1

private lemma poly_seven : poly 7 = M := by
  rw [expand 7, show 7 / 2 = 3 by decide, expand 3, show 3 / 2 = 1 by decide, poly_one]
  have h7 : ((7 : ℕ) : ZMod 2) = 1 := by decide
  have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
  rw [h7, h3, map_one]
  unfold M
  ring

private lemma poly_five : poly 5 = X ^ 2 + 1 := by
  rw [expand 5, show 5 / 2 = 2 by decide, poly_two]
  have h5 : ((5 : ℕ) : ZMod 2) = 1 := by decide
  rw [h5, map_one]
  ring

private lemma poly_fifteen : poly 15 = X ^ 3 + X ^ 2 + X + 1 := by
  rw [expand 15, show 15 / 2 = 7 by decide, poly_seven]
  have h15 : ((15 : ℕ) : ZMod 2) = 1 := by decide
  rw [h15, map_one]
  unfold M
  ring

private lemma poly_twenty : poly 20 = X ^ 4 + X ^ 2 := by
  rw [show (20 : ℕ) = 2 * (2 * 5) by decide, poly_double, poly_double, poly_five]
  ring

private lemma poly_twentyseven : poly 27 = M * (X ^ 2 + 1) := by
  rw [show (27 : ℕ) = clMulG 7 5 by decide, poly_mul, poly_seven, poly_five]

private lemma poly_pow_two_mul (k a : ℕ) : poly (2 ^ k * a) = X ^ k * poly a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, poly_double, ih, pow_succ', mul_assoc]

private lemma char_two_add_self (p : R) : p + p = 0 := by
  have h : (2 : R) = 0 := by
    change ((2 : ℕ) : R) = 0
    rw [← map_natCast C 2]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  calc
    p + p = (2 : R) * p := by ring
    _ = 0 := by rw [h, zero_mul]

private lemma add_pow_two_pow (a b : R) : ∀ j : ℕ, (a + b) ^ (2 ^ j) = a ^ (2 ^ j) + b ^ (2 ^ j)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow a b j, add_pow_char (p := 2)]

private lemma M_pow_two_pow (j : ℕ) : M ^ (2 ^ j) = X ^ (2 * 2 ^ j) + X ^ (2 ^ j) + 1 := by
  unfold M
  rw [add_pow_two_pow, add_pow_two_pow, one_pow, ← pow_mul]

private lemma oddCount_add (f : ℕ → ℕ) (n a b : ℕ) :
    oddCount f n (a + b) = oddCount f n a + oddCount f (f^[a] n) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, add_comm a b, Function.iterate_add_apply]
    omega

private lemma oddCount_succ_start (f : ℕ → ℕ) (n k : ℕ) :
    oddCount f n (k + 1) = n % 2 + oddCount f (f n) k := by
  simpa [oddCount, add_comm 1 k] using oddCount_add f n 1 k

private lemma oddCount_period_mul {f : ℕ → ℕ} {b p : ℕ} (hper : f^[p] b = b) (q : ℕ) :
    f^[p * q] b = b ∧ oddCount f b (p * q) = q * oddCount f b p := by
  induction q with
  | zero => simp [oddCount]
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih.1, oddCount_add, ih.1, ih.2]
    exact ⟨rfl, by ring⟩

private lemma superpose :
    ∀ (k : ℕ) (n b : ℕ) (H : R),
      poly n = X ^ k * H + poly b →
      (∀ i, i < k → (CLG 7)^[i] n % 2 = (CLG 7)^[i] b % 2) ∧
      oddCount (CLG 7) n k = oddCount (CLG 7) b k ∧
      poly ((CLG 7)^[k] n) = M ^ (oddCount (CLG 7) b k) * H + poly ((CLG 7)^[k] b)
  | 0, n, b, H, h => ⟨fun _ hi => by omega, rfl, by simpa [oddCount] using h⟩
  | k + 1, n, b, H, h => by
    have hcoeff0 := congrArg (fun p : R => p.coeff 0) h
    have hpar : n % 2 = b % 2 := by
      apply parity_eq
      simpa [S0125Aux.coeff_zero, pow_succ', mul_assoc] using hcoeff0
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have hn : n % 2 = 0 := by omega
      have hstep : poly (CLG 7 n) = X ^ k * H + poly (CLG 7 b) := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
        rw [step_even hn, h, mul_add, step_even hb, pow_succ', mul_assoc]
      obtain ⟨hbits, hcnt, hpoly⟩ := superpose k (CLG 7 n) (CLG 7 b) H hstep
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hpar
        | succ i =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact hbits i (by omega)
      · rw [oddCount_succ_start, oddCount_succ_start, hpar, hcnt]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ_start, hb,
          zero_add]
        exact hpoly
    · have hn : n % 2 = 1 := by omega
      have hstep : poly (CLG 7 n) = X ^ k * (M * H) + poly (CLG 7 b) := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
        rw [step_odd (m := 7) (by decide) hn, poly_seven, h, mul_add X,
          step_odd (m := 7) (by decide) hb, poly_seven, pow_succ']
        ring
      obtain ⟨hbits, hcnt, hpoly⟩ := superpose k (CLG 7 n) (CLG 7 b) (M * H) hstep
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hpar
        | succ i =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact hbits i (by omega)
      · rw [oddCount_succ_start, oddCount_succ_start, hpar, hcnt]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ_start, hb,
          hpoly, add_comm 1, pow_succ]
        ring

private lemma poly_pow_two_mul_add :
    ∀ (k a b : ℕ), b < 2 ^ k → poly (2 ^ k * a + b) = X ^ k * poly a + poly b
  | 0, a, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | k + 1, a, b, hb => by
    have hdiv : (2 ^ (k + 1) * a + b) / 2 = 2 ^ k * a + b / 2 := by
      rw [pow_succ', mul_assoc]; omega
    have hmod : (2 ^ (k + 1) * a + b) % 2 = b % 2 := by
      rw [pow_succ', mul_assoc]; omega
    have hcast : ((2 ^ (k + 1) * a + b : ℕ) : ZMod 2) = (b : ZMod 2) := by
      rw [← cast_bit, hmod, cast_bit]
    have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
    rw [expand (2 ^ (k + 1) * a + b), hdiv, hcast, poly_pow_two_mul_add k a (b / 2) hb',
      expand b, pow_succ']
    ring

private def fam0 (r : ℕ) : ℕ := if r = 0 then 2 else 5 * 2 ^ r + 7
private def famH (K r : ℕ) : ℕ := (2 ^ K * 5) ^^^ (fam0 r)
private def famU (r : ℕ) : ℕ := (2 ^ r * 27) ^^^ 20

private lemma poly_fam0 (r : ℕ) (hr : r = 0 ∨ 4 ≤ r) :
    poly (fam0 r) = (X ^ 2 + 1) * X ^ r + M := by
  rcases hr with rfl | hr4
  · simp only [fam0, ↓reduceIte, poly_two, pow_zero, mul_one, M]
    calc
      (X : R) = (X ^ 2 + X ^ 2) + (1 + 1) + X := by
        rw [char_two_add_self, char_two_add_self, zero_add, zero_add]
      _ = X ^ 2 + 1 + (X ^ 2 + X + 1) := by ring
  · have hne : r ≠ 0 := by omega
    have h7 : 7 < 2 ^ r := by
      have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp only [fam0, hne, ↓reduceIte]
    rw [show 5 * 2 ^ r + 7 = 2 ^ r * 5 + 7 by ring, poly_pow_two_mul_add r 5 7 h7,
      poly_five, poly_seven]
    ring

private lemma poly_famH (K r : ℕ) (hr : r = 0 ∨ 4 ≤ r) :
    poly (famH K r) = (X ^ 2 + 1) * (X ^ K + X ^ r) + M := by
  unfold famH
  rw [poly_xor, poly_pow_two_mul, poly_five, poly_fam0 r hr]
  ring

private lemma poly_famU (r : ℕ) :
    poly (famU r) = X ^ r * (M * (X ^ 2 + 1)) + poly 20 := by
  unfold famU
  rw [poly_xor, poly_pow_two_mul, poly_twentyseven]

private lemma base_seven_2 : (CLG 7)^[2] 7 = 5 ∧ oddCount (CLG 7) 7 2 = 1 := by decide
private lemma base_twenty_2 : (CLG 7)^[2] 20 = 5 ∧ oddCount (CLG 7) 20 2 = 0 := by decide
private lemma base_five_8 : (CLG 7)^[8] 5 = 5 ∧ oddCount (CLG 7) 5 8 = 4 := by decide
private lemma base_five_6 : (CLG 7)^[6] 5 = 20 ∧ oddCount (CLG 7) 5 6 = 4 := by decide
private lemma base_fifteen_8 : (CLG 7)^[8] 15 = 2 ∧ oddCount (CLG 7) 15 8 = 3 := by decide
private lemma base_two_4 : (CLG 7)^[4] 2 = 2 ∧ oddCount (CLG 7) 2 4 = 2 := by decide

private lemma base_m2 :
    ((CLG 7)^[2 * 2 ^ 2] (fam0 4) = famH 4 0 ∧ oddCount (CLG 7) (fam0 4) (2 * 2 ^ 2) = 2 ^ 2) ∧
    ((CLG 7)^[4 * 2 ^ 2] (fam0 4) = fam0 4 ∧ oddCount (CLG 7) (fam0 4) (4 * 2 ^ 2) = 2 * 2 ^ 2) := by
  decide

private lemma base_m3_8 :
    ((CLG 7)^[2 * 2 ^ 3] (fam0 8) = famH 8 0 ∧ oddCount (CLG 7) (fam0 8) (2 * 2 ^ 3) = 2 ^ 3) ∧
    ((CLG 7)^[4 * 2 ^ 3] (fam0 8) = fam0 8 ∧ oddCount (CLG 7) (fam0 8) (4 * 2 ^ 3) = 2 * 2 ^ 3) := by
  decide

private lemma seven_pow_two_run (m : ℕ) (hm : 3 ≤ m) :
    (CLG 7)^[2 ^ m] 7 = 20 ∧ oddCount (CLG 7) 7 (2 ^ m) = 2 ^ (m - 1) + 1 := by
  have h2m : 8 * 2 ^ (m - 3) = 2 ^ m := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (m - 3) = m by omega]
  have h2m1 : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hpos : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
  have h5_run : (CLG 7)^[2 ^ m - 2] 5 = 20 ∧ oddCount (CLG 7) 5 (2 ^ m - 2) = 2 ^ (m - 1) := by
    have hsplit : 2 ^ m - 2 = 8 * (2 ^ (m - 3) - 1) + 6 := by omega
    rw [hsplit, add_comm, Function.iterate_add_apply, (oddCount_period_mul base_five_8.1 _).1,
      base_five_6.1]
    refine ⟨rfl, ?_⟩
    rw [add_comm, oddCount_add, (oddCount_period_mul base_five_8.1 _).1,
      (oddCount_period_mul base_five_8.1 _).2, base_five_8.2, base_five_6.2]
    omega
  have hsum : 2 ^ m = (2 ^ m - 2) + 2 := by omega
  have h1 : (CLG 7)^[2 ^ m] 7 = 20 := by
    rw [hsum, Function.iterate_add_apply, base_seven_2.1, h5_run.1]
  have h2 : oddCount (CLG 7) 7 (2 ^ m) = 2 ^ (m - 1) + 1 := by
    rw [show 2 ^ m = 2 + (2 ^ m - 2) by omega, oddCount_add, base_seven_2.1, base_seven_2.2,
      h5_run.2]
    omega
  exact ⟨h1, h2⟩

private lemma two_pow_two_run (k : ℕ) (hk : 2 ≤ k) :
    (CLG 7)^[2 ^ k] 2 = 2 ∧ oddCount (CLG 7) 2 (2 ^ k) = 2 ^ (k - 1) := by
  have h4 : 4 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (k - 2) = k by omega]
  have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [← h4]
  have h := oddCount_period_mul base_two_4.1 (2 ^ (k - 2))
  rw [base_two_4.2] at h
  exact ⟨h.1, by rw [h.2]; omega⟩

private lemma famU_shift {r P y c : ℕ} (hr : 4 ≤ r) (hP : 2 ≤ P)
    (hy : (CLG 7)^[P] (fam0 r) = y) (hc : oddCount (CLG 7) (fam0 r) P = c) :
    (CLG 7)^[P] (famU r) = y ∧ oddCount (CLG 7) (famU r) P = c - 1 := by
  have hpoly0 : poly (fam0 r) = X ^ 2 * (X ^ (r - 2) * (X ^ 2 + 1)) + poly 7 := by
    rw [poly_fam0 r (Or.inr hr), poly_seven, ← mul_assoc, ← pow_add, show 2 + (r - 2) = r by omega]
    ring
  have hs0 := superpose 2 (fam0 r) 7 (X ^ (r - 2) * (X ^ 2 + 1)) hpoly0
  have hpolyU : poly (famU r) = X ^ 2 * (X ^ (r - 2) * (M * (X ^ 2 + 1))) + poly 20 := by
    rw [poly_famU]
    conv_lhs => rw [show r = 2 + (r - 2) by omega, pow_add]
    ring
  have hsU := superpose 2 (famU r) 20 (X ^ (r - 2) * (M * (X ^ 2 + 1))) hpolyU
  have heq2 : (CLG 7)^[2] (famU r) = (CLG 7)^[2] (fam0 r) := by
    apply poly_inj
    rw [hsU.2.2, hs0.2.2, base_twenty_2.1, base_twenty_2.2, base_seven_2.1, base_seven_2.2,
      pow_zero, pow_one]
    ring
  have hcnt0 : oddCount (CLG 7) (fam0 r) 2 = 1 := hs0.2.1.trans base_seven_2.2
  have hcntU : oddCount (CLG 7) (famU r) 2 = 0 := hsU.2.1.trans base_twenty_2.2
  have hyU : (CLG 7)^[P] (famU r) = y := by
    rw [show P = (P - 2) + 2 by omega, Function.iterate_add_apply, heq2,
      ← Function.iterate_add_apply, show (P - 2) + 2 = P by omega, hy]
  have hcU : oddCount (CLG 7) (famU r) P = c - 1 := by
    have h1 : oddCount (CLG 7) (fam0 r) P = 1 + oddCount (CLG 7) ((CLG 7)^[2] (fam0 r)) (P - 2) := by
      conv_lhs => rw [show P = 2 + (P - 2) by omega]
      rw [oddCount_add, hcnt0]
    have h2 : oddCount (CLG 7) (famU r) P = 0 + oddCount (CLG 7) ((CLG 7)^[2] (famU r)) (P - 2) := by
      conv_lhs => rw [show P = 2 + (P - 2) by omega]
      rw [oddCount_add, hcntU]
    rw [heq2] at h2
    omega
  exact ⟨hyU, hcU⟩

private lemma orbit_pow_two_half (m : ℕ) (hm : 4 ≤ m)
    (hprev : (CLG 7)^[2 * 2 ^ (m - 2)] (fam0 (2 ^ (m - 2))) = famH (2 ^ (m - 2)) 0 ∧
      oddCount (CLG 7) (fam0 (2 ^ (m - 2))) (2 * 2 ^ (m - 2)) = 2 ^ (m - 2)) :
    (CLG 7)^[2 * 2 ^ m] (fam0 (2 ^ m)) = famH (2 ^ m) 0 ∧
    oddCount (CLG 7) (fam0 (2 ^ m)) (2 * 2 ^ m) = 2 ^ m := by
  let K : ℕ := 2 ^ m
  have hK2 : 2 * 2 ^ (m - 1) = K := by
    simp only [K]; rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hK4 : 4 * 2 ^ (m - 2) = K := by
    simp only [K, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (m - 2) = m by omega]
  have hK8 : 8 * 2 ^ (m - 3) = K := by
    simp only [K, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (m - 3) = m by omega]
  have hK16 : 16 ≤ K := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hm2_ge4 : 4 ≤ 2 ^ (m - 2) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Stage 1: 0 -> K (K steps on b = 7)
  have hpoly0 : poly (fam0 K) = X ^ K * (X ^ 2 + 1) + poly 7 := by
    rw [poly_fam0 K (Or.inr (by omega)), poly_seven]; ring
  have h7_run := seven_pow_two_run m (by omega)
  have hs1 := superpose K (fam0 K) 7 (X ^ 2 + 1) hpoly0
  set xK := (CLG 7)^[K] (fam0 K) with hxK_def
  have hcnt1 : oddCount (CLG 7) (fam0 K) K = 2 ^ (m - 1) + 1 := hs1.2.1.trans h7_run.2
  have hpolyK : poly xK = X ^ 8 * ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) + poly 15 := by
    have h := hs1.2.2
    rw [h7_run.1, h7_run.2, pow_succ, M_pow_two_pow (m - 1), hK2, poly_twenty] at h
    rw [poly_fifteen, h]
    have h8le : 8 ≤ 2 ^ (m - 1) := by omega
    have hX1 : X ^ 8 * X ^ (K - 8) = (X : R) ^ K := by
      rw [← pow_add, show 8 + (K - 8) = K by omega]
    have hX2 : X ^ 8 * X ^ (2 ^ (m - 1) - 8) = (X : R) ^ (2 ^ (m - 1)) := by
      rw [← pow_add, show 8 + (2 ^ (m - 1) - 8) = 2 ^ (m - 1) by omega]
    have hMadd : M * (X ^ 2 + 1) + (X ^ 4 + X ^ 2) = X ^ 3 + X ^ 2 + X + 1 := by
      unfold M
      calc
        (X ^ 2 + X + 1) * (X ^ 2 + 1) + (X ^ 4 + X ^ 2)
            = (X ^ 4 + X ^ 4) + (X ^ 2 + X ^ 2) + (X ^ 3 + X ^ 2 + X + 1) := by ring
        _ = X ^ 3 + X ^ 2 + X + 1 := by rw [char_two_add_self, char_two_add_self, zero_add, zero_add]
    calc
      (X ^ K + X ^ (2 ^ (m - 1)) + 1) * M * (X ^ 2 + 1) + (X ^ 4 + X ^ 2)
          = (X ^ K + X ^ (2 ^ (m - 1))) * (M * (X ^ 2 + 1)) +
            (M * (X ^ 2 + 1) + (X ^ 4 + X ^ 2)) := by ring
      _ = (X ^ 8 * X ^ (K - 8) + X ^ 8 * X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1)) +
            (X ^ 3 + X ^ 2 + X + 1) := by rw [hX1, hX2, hMadd]
      _ = X ^ 8 * ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) +
            (X ^ 3 + X ^ 2 + X + 1) := by ring
  -- Stage 2: K -> K + 8 (8 steps on b = 15)
  have hs2 := superpose 8 xK 15 ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) hpolyK
  set xK8 := (CLG 7)^[8] xK with hxK8_def
  have hcnt2 : oddCount (CLG 7) xK 8 = 3 := hs2.2.1.trans base_fifteen_8.2
  have hpolyK8 : poly xK8 =
      X ^ (2 ^ (m - 1) - 8) * ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) + poly 2 := by
    have h := hs2.2.2
    rw [base_fifteen_8.1, base_fifteen_8.2] at h
    rw [h]
    have hX3 : X ^ (2 ^ (m - 1) - 8) * X ^ (2 ^ (m - 1)) = (X : R) ^ (K - 8) := by
      rw [← pow_add, show 2 ^ (m - 1) - 8 + 2 ^ (m - 1) = K - 8 by omega]
    calc
      M ^ 3 * ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) + poly 2
          = (X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * M ^ 4 * (X ^ 2 + 1) + poly 2 := by ring
      _ = (X ^ (2 ^ (m - 1) - 8) * X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1) - 8) * 1) *
            M ^ 4 * (X ^ 2 + 1) + poly 2 := by rw [hX3, mul_one]
      _ = X ^ (2 ^ (m - 1) - 8) * ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) + poly 2 := by ring
  -- Stage 3: K + 8 -> 3K/2 (2^(m-1) - 8 steps on b = 2)
  have h2_run : (CLG 7)^[2 ^ (m - 1) - 8] 2 = 2 ∧
      oddCount (CLG 7) 2 (2 ^ (m - 1) - 8) = 2 ^ (m - 2) - 4 := by
    have hdiv4 : 2 ^ (m - 1) - 8 = 4 * (2 ^ (m - 3) - 2) := by omega
    rw [hdiv4]
    have h := oddCount_period_mul base_two_4.1 (2 ^ (m - 3) - 2)
    rw [base_two_4.2] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have : 2 ≤ 2 ^ (m - 3) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (m - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hs3 := superpose (2 ^ (m - 1) - 8) xK8 2
    ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) hpolyK8
  set x3K2 := (CLG 7)^[2 ^ (m - 1) - 8] xK8 with hx3K2_def
  have hcnt3 : oddCount (CLG 7) xK8 (2 ^ (m - 1) - 8) = 2 ^ (m - 2) - 4 := hs3.2.1.trans h2_run.2
  have hpoly3K2 : poly x3K2 =
      X ^ (2 * 2 ^ (m - 2)) * ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) +
        poly (fam0 (2 ^ (m - 2))) := by
    have h := hs3.2.2
    rw [h2_run.1, h2_run.2, poly_two] at h
    rw [h, poly_fam0 (2 ^ (m - 2)) (Or.inr hm2_ge4)]
    have hMpow : M ^ (2 ^ (m - 2) - 4) * M ^ 4 = M ^ (2 ^ (m - 2)) := by
      rw [← pow_add, show 2 ^ (m - 2) - 4 + 4 = 2 ^ (m - 2) by omega]
    have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by omega
    calc
      M ^ (2 ^ (m - 2) - 4) * ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) + X
          = M ^ (2 ^ (m - 2)) * (X ^ (2 ^ (m - 1)) + 1) * (X ^ 2 + 1) + X := by
            rw [← hMpow]; ring
      _ = (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2)) + 1) * (X ^ (2 ^ (m - 1)) + 1) * (X ^ 2 + 1) + X := by
            rw [M_pow_two_pow (m - 2), h2m2]
      _ = (X ^ (2 ^ (m - 1)) * (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) +
            (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) +
            X ^ (2 ^ (m - 2)) + 1) * (X ^ 2 + 1) + X := by ring
      _ = X ^ (2 * 2 ^ (m - 2)) * ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) +
            ((X ^ 2 + 1) * X ^ (2 ^ (m - 2)) + M) := by
            rw [char_two_add_self, add_zero, h2m2]; unfold M; ring
  -- Stage 4: 3K/2 -> 2K (2 * 2^(m-2) steps on b = fam0 (2^(m-2)))
  have hs4 := superpose (2 * 2 ^ (m - 2)) x3K2 (fam0 (2 ^ (m - 2)))
    ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) hpoly3K2
  set x2K := (CLG 7)^[2 * 2 ^ (m - 2)] x3K2 with hx2K_def
  have hcnt4 : oddCount (CLG 7) x3K2 (2 * 2 ^ (m - 2)) = 2 ^ (m - 2) := hs4.2.1.trans hprev.2
  have hpoly2K : poly x2K = poly (famH K 0) := by
    have h := hs4.2.2
    rw [hprev.1, hprev.2, poly_famH (2 ^ (m - 2)) 0 (Or.inl rfl), M_pow_two_pow (m - 2)] at h
    rw [h, poly_famH K 0 (Or.inl rfl)]
    have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by omega
    have hX1 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) = (X : R) ^ K := by
      rw [← pow_add, show 2 ^ (m - 1) + 2 ^ (m - 1) = K by omega]
    have hX2 : X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 2)) = (X : R) ^ (2 ^ (m - 1)) := by
      rw [← pow_add, show 2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ (m - 1) by omega]
    rw [h2m2, pow_zero]
    calc
      (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2)) + 1) *
          ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) +
          ((X ^ 2 + 1) * (X ^ (2 ^ (m - 2)) + 1) + M)
          = (X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) +
              (X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 2)) + X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 2))) +
              X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 2)) +
              X ^ (2 ^ (m - 1)) +
              (X ^ (2 ^ (m - 2)) + X ^ (2 ^ (m - 2))) + 1) * (X ^ 2 + 1) + M := by ring
      _ = (X ^ K + (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) + 1) * (X ^ 2 + 1) + M := by
            rw [char_two_add_self, char_two_add_self, hX1, hX2]; ring
      _ = (X ^ 2 + 1) * (X ^ K + 1) + M := by
            rw [char_two_add_self, add_zero]; ring
  have hx2K_eq : (CLG 7)^[2 * 2 ^ m] (fam0 K) = x2K := by
    have hsum : 2 * 2 ^ m = 2 * 2 ^ (m - 2) + ((2 ^ (m - 1) - 8) + (8 + K)) := by omega
    rw [hsum, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  have hcnt_tot : oddCount (CLG 7) (fam0 K) (2 * 2 ^ m) = 2 ^ m := by
    have h1 : 2 * 2 ^ m = K + (8 + ((2 ^ (m - 1) - 8) + 2 * 2 ^ (m - 2))) := by omega
    rw [h1, oddCount_add, hcnt1, oddCount_add, ← hxK_def, hcnt2,
      oddCount_add, ← hxK8_def, hcnt3, ← hx3K2_def, hcnt4]
    omega
  exact ⟨hx2K_eq.trans (poly_inj hpoly2K), hcnt_tot⟩

private lemma orbit_pow_two_second_half (m : ℕ) (hm : 3 ≤ m)
    (hprev : (CLG 7)^[2 * 2 ^ (m - 1)] (fam0 (2 ^ (m - 1))) = famH (2 ^ (m - 1)) 0 ∧
      oddCount (CLG 7) (fam0 (2 ^ (m - 1))) (2 * 2 ^ (m - 1)) = 2 ^ (m - 1)) :
    (CLG 7)^[2 * 2 ^ m] (famH (2 ^ m) 0) = fam0 (2 ^ m) ∧
    oddCount (CLG 7) (famH (2 ^ m) 0) (2 * 2 ^ m) = 2 ^ m := by
  let K : ℕ := 2 ^ m
  have hK2 : 2 * 2 ^ (m - 1) = K := by
    simp only [K]; rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hm1_ge4 : 4 ≤ 2 ^ (m - 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpolyQ : poly (famH K 0) = X ^ K * (X ^ 2 + 1) + poly 2 := by
    rw [poly_famH K 0 (Or.inl rfl), poly_two, pow_zero]
    unfold M
    calc
      (X ^ 2 + 1) * (X ^ K + 1) + (X ^ 2 + X + 1)
          = X ^ K * (X ^ 2 + 1) + (X ^ 2 + X ^ 2) + (1 + 1) + X := by ring
      _ = X ^ K * (X ^ 2 + 1) + X := by rw [char_two_add_self, char_two_add_self, add_zero, add_zero]
  have h2_run := two_pow_two_run m (by omega)
  have hsA := superpose K (famH K 0) 2 (X ^ 2 + 1) hpolyQ
  set x3K := (CLG 7)^[K] (famH K 0) with hx3K_def
  have hcntA : oddCount (CLG 7) (famH K 0) K = 2 ^ (m - 1) := hsA.2.1.trans h2_run.2
  have hpoly3K : poly x3K = X ^ (2 * 2 ^ (m - 1)) * (X ^ 2 + 1) + poly (fam0 (2 ^ (m - 1))) := by
    have h := hsA.2.2
    rw [h2_run.1, h2_run.2, poly_two, M_pow_two_pow (m - 1)] at h
    rw [h, poly_fam0 (2 ^ (m - 1)) (Or.inr hm1_ge4), hK2]
    unfold M
    ring
  have hsB := superpose (2 * 2 ^ (m - 1)) x3K (fam0 (2 ^ (m - 1))) (X ^ 2 + 1) hpoly3K
  have hcntB : oddCount (CLG 7) x3K (2 * 2 ^ (m - 1)) = 2 ^ (m - 1) := hsB.2.1.trans hprev.2
  have hpoly4K : poly ((CLG 7)^[2 * 2 ^ (m - 1)] x3K) = poly (fam0 K) := by
    have h := hsB.2.2
    rw [hprev.1, hprev.2, poly_famH (2 ^ (m - 1)) 0 (Or.inl rfl),
      M_pow_two_pow (m - 1), hK2] at h
    rw [hK2, h, poly_fam0 K (Or.inr (by omega)), pow_zero]
    calc
      (X ^ K + X ^ (2 ^ (m - 1)) + 1) * (X ^ 2 + 1) +
          ((X ^ 2 + 1) * (X ^ (2 ^ (m - 1)) + 1) + M)
          = (X ^ 2 + 1) * X ^ K +
            ((X ^ 2 + 1) * X ^ (2 ^ (m - 1)) + (X ^ 2 + 1) * X ^ (2 ^ (m - 1))) +
            ((X ^ 2 + 1) + (X ^ 2 + 1)) + M := by ring
      _ = (X ^ 2 + 1) * X ^ K + M := by
            rw [char_two_add_self, char_two_add_self, add_zero, add_zero]
  have h2K : 2 * 2 ^ m = 2 * 2 ^ (m - 1) + K := by omega
  have heq : (CLG 7)^[2 * 2 ^ m] (famH K 0) = fam0 K := by
    rw [h2K, Function.iterate_add_apply, ← hx3K_def]
    exact poly_inj hpoly4K
  have hcnt : oddCount (CLG 7) (famH K 0) (2 * 2 ^ m) = 2 ^ m := by
    rw [show 2 * 2 ^ m = K + 2 * 2 ^ (m - 1) by omega, oddCount_add, hcntA, ← hx3K_def, hcntB]
    omega
  exact ⟨heq, hcnt⟩

private lemma full_orbit_ind :
    ∀ m : ℕ, 2 ≤ m →
      ∀ K : ℕ, 2 ^ m ≤ K → K < 2 ^ (m + 1) → K % 4 = 0 →
        ((CLG 7)^[2 * 2 ^ m] (fam0 K) = famH K (K - 2 ^ m) ∧
          oddCount (CLG 7) (fam0 K) (2 * 2 ^ m) = 2 ^ m) ∧
        ((CLG 7)^[4 * 2 ^ m] (fam0 K) = fam0 K ∧
          oddCount (CLG 7) (fam0 K) (4 * 2 ^ m) = 2 * 2 ^ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm K hK_lo hK_hi hK_mod
    by_cases hm2 : m = 2
    · subst hm2
      have hK4 : K = 4 := by omega
      subst hK4
      exact base_m2
    have hm3 : 3 ≤ m := by omega
    -- Helper: any r < 2^a (with 2 ≤ a ≤ m and 4 ∣ r) has period dividing 2^(a+1) with oddCount 2^a
    have hsmall : ∀ (a r : ℕ), 2 ≤ a → a ≤ m → r < 2 ^ a → r % 4 = 0 →
        (CLG 7)^[2 ^ (a + 1)] (fam0 r) = fam0 r ∧
        oddCount (CLG 7) (fam0 r) (2 ^ (a + 1)) = 2 ^ a := by
      intro a r ha ham hra hrmod
      by_cases hr0 : r = 0
      · subst hr0
        simpa [fam0] using two_pow_two_run (a + 1) (by omega)
      · have hr4 : 4 ≤ r := by omega
        let b := Nat.log 2 r
        have hb_lo : 2 ^ b ≤ r := Nat.pow_log_le_self 2 hr0
        have hb_hi : r < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) r
        have hb2 : 2 ≤ b := by
          have : 2 ^ 2 ≤ r := by omega
          exact (Nat.le_log_iff_pow_le (by decide) hr0).2 this
        have hba : b < a := by
          by_contra h
          have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hih_b := (ih b (by omega) hb2 r hb_lo hb_hi hrmod).2
        have hmul_eq : 4 * 2 ^ b * 2 ^ (a - 1 - b) = 2 ^ (a + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
          congr 1; omega
        have hres := oddCount_period_mul hih_b.1 (2 ^ (a - 1 - b))
        rw [hmul_eq, hih_b.2] at hres
        refine ⟨hres.1, ?_⟩
        rw [hres.2, show 2 * 2 ^ b = 2 ^ (b + 1) by rw [← pow_succ'], ← pow_add]
        congr 1; omega
    let r := K - 2 ^ m
    have hKr : K = 2 ^ m + r := by omega
    have hr_lt : r < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      omega
    have hr_mod : r % 4 = 0 := by
      have h4 : 4 ∣ 2 ^ m := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      omega
    have h2m1 : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    -- Case 0: r = 0 (K = 2^m)
    by_cases hr0 : r = 0
    · have hKeq : K = 2 ^ m := by omega
      subst hKeq
      have hr0_eq : 2 ^ m - 2 ^ m = 0 := Nat.sub_self _
      rw [hr0_eq]
      by_cases hm3_eq : m = 3
      · subst hm3_eq; exact base_m3_8
      have hm4 : 4 ≤ m := by omega
      have hprev2 := (ih (m - 2) (by omega) (by omega) (2 ^ (m - 2)) le_rfl
        (Nat.pow_lt_pow_right (by decide) (by omega))
        (by
          have : 4 ∣ 2 ^ (m - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
          omega)).1
      rw [Nat.sub_self] at hprev2
      have hprev1 := (ih (m - 1) (by omega) (by omega) (2 ^ (m - 1)) le_rfl
        (Nat.pow_lt_pow_right (by decide) (by omega))
        (by
          have : 4 ∣ 2 ^ (m - 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
          omega)).1
      rw [Nat.sub_self] at hprev1
      have hhalf := orbit_pow_two_half m hm4 hprev2
      have hsec := orbit_pow_two_second_half m hm3 hprev1
      refine ⟨hhalf, ?_, ?_⟩
      · rw [show 4 * 2 ^ m = 2 * 2 ^ m + 2 * 2 ^ m by omega,
          Function.iterate_add_apply, hhalf.1, hsec.1]
      · rw [show 4 * 2 ^ m = 2 * 2 ^ m + 2 * 2 ^ m by omega,
          oddCount_add, hhalf.1, hhalf.2, hsec.2]
        omega
    -- Now r ≥ 4
    have hr4 : 4 ≤ r := by omega
    have hK4 : 4 ≤ K := by omega
    -- First half: (0 -> 2^m -> 2*2^m)
    have hhalf : (CLG 7)^[2 * 2 ^ m] (fam0 K) = famH K r ∧
        oddCount (CLG 7) (fam0 K) (2 * 2 ^ m) = 2 ^ m := by
      -- Step 1: 0 -> 2^m via superpose against 7
      have hpoly0 : poly (fam0 K) = X ^ (2 ^ m) * (X ^ r * (X ^ 2 + 1)) + poly 7 := by
        rw [poly_fam0 K (Or.inr hK4), poly_seven, hKr, pow_add]; ring
      have h7_run := seven_pow_two_run m hm3
      have hs1 := superpose (2 ^ m) (fam0 K) 7 (X ^ r * (X ^ 2 + 1)) hpoly0
      set xM := (CLG 7)^[2 ^ m] (fam0 K) with hxM_def
      have hcnt1 : oddCount (CLG 7) (fam0 K) (2 ^ m) = 2 ^ (m - 1) + 1 := hs1.2.1.trans h7_run.2
      have hpolyM : poly xM =
          X ^ (2 ^ (m - 1) + r) * ((X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) + poly (famU r) := by
        have h := hs1.2.2
        rw [h7_run.1, h7_run.2, pow_succ, M_pow_two_pow (m - 1), h2m1] at h
        rw [h, poly_famU, pow_add]
        have hX : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) = (X : R) ^ (2 ^ m) := by
          rw [← pow_add, show 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m by omega]
        rw [← hX]
        ring
      by_cases hr_hi : 2 ^ (m - 1) ≤ r
      · -- Case 1: 2^(m-1) ≤ r < 2^m
        let r' := r - 2 ^ (m - 1)
        have hr_eq : r = 2 ^ (m - 1) + r' := by omega
        have hr'_or : r' = 0 ∨ 4 ≤ r' := by
          have : r' % 4 = 0 := by
            have h4 : 4 ∣ 2 ^ (m - 1) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
            omega
          omega
        have hih_r := (ih (m - 1) (by omega) (by omega) r hr_hi (by omega) hr_mod).1
        have h2m_ge2 : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        have hu := famU_shift (P := 2 ^ m) hr4 h2m_ge2 (by simpa [h2m1] using hih_r.1)
          (by simpa [h2m1] using hih_r.2)
        have hpolyM' : poly xM =
            X ^ (2 ^ m) * (X ^ r' * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) + poly (famU r) := by
          rw [hpolyM, show 2 ^ (m - 1) + r = 2 ^ m + r' by omega, pow_add]; ring
        have hs2 := superpose (2 ^ m) xM (famU r)
          (X ^ r' * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) hpolyM'
        have hcnt2 : oddCount (CLG 7) xM (2 ^ m) = 2 ^ (m - 1) - 1 := hs2.2.1.trans hu.2
        have hpoly2M : poly ((CLG 7)^[2 ^ m] xM) = poly (famH K r) := by
          have h := hs2.2.2
          rw [hu.1, hu.2, poly_famH r r' hr'_or] at h
          rw [h, poly_famH K r (Or.inr hr4)]
          have hMpow : M ^ (2 ^ (m - 1) - 1) * M = M ^ (2 ^ (m - 1)) := by
            rw [← pow_succ, show 2 ^ (m - 1) - 1 + 1 = 2 ^ (m - 1) by
              have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow; omega]
          have hX1 : X ^ (2 ^ m) * X ^ (2 ^ (m - 1)) * X ^ r' = (X : R) ^ K := by
            rw [← pow_add, ← pow_add, show 2 ^ m + 2 ^ (m - 1) + r' = K by omega]
          have hX2 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) = (X : R) ^ (2 ^ m) := by
            rw [← pow_add, show 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m by omega]
          calc
            M ^ (2 ^ (m - 1) - 1) * (X ^ r' * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) +
                ((X ^ 2 + 1) * (X ^ r + X ^ r') + M)
                = M ^ (2 ^ (m - 1)) * (X ^ (2 ^ (m - 1)) + 1) * X ^ r' * (X ^ 2 + 1) +
                  (X ^ 2 + 1) * (X ^ r + X ^ r') + M := by rw [← hMpow]; ring
            _ = (X ^ (2 ^ m) + X ^ (2 ^ (m - 1)) + 1) * (X ^ (2 ^ (m - 1)) + 1) * X ^ r' * (X ^ 2 + 1) +
                  (X ^ 2 + 1) * (X ^ r + X ^ r') + M := by rw [M_pow_two_pow (m - 1), h2m1]
            _ = (X ^ (2 ^ m) * X ^ (2 ^ (m - 1)) * X ^ r' +
                  (X ^ (2 ^ m) + X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1))) * X ^ r' +
                  (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) * X ^ r' +
                  (X ^ r' + X ^ r') + X ^ r) * (X ^ 2 + 1) + M := by ring
            _ = (X ^ 2 + 1) * (X ^ K + X ^ r) + M := by
                  rw [hX1, hX2, char_two_add_self, char_two_add_self, char_two_add_self]
                  ring
        refine ⟨?_, ?_⟩
        · rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega, Function.iterate_add_apply, ← hxM_def]
          exact poly_inj hpoly2M
        · rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega, oddCount_add, hcnt1, ← hxM_def, hcnt2]
          have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
          omega
      · -- Case 2 & 3: 4 ≤ r < 2^(m-1) (so m ≥ 4)
        have hm4 : 4 ≤ m := by
          by_contra h
          have : m = 3 := by omega
          subst this; omega
        have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        have hpolyM' : poly xM =
            X ^ (2 ^ (m - 1)) * (X ^ r * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) + poly (famU r) := by
          rw [hpolyM, pow_add]; ring
        by_cases hr_mid : 2 ^ (m - 2) ≤ r
        · -- Case 2: 2^(m-2) ≤ r < 2^(m-1)
          let r' := r - 2 ^ (m - 2)
          have hr_eq : r = 2 ^ (m - 2) + r' := by omega
          have hr'_mod : r' % 4 = 0 := by
            have h4 : 4 ∣ 2 ^ (m - 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
            omega
          have hr'_or : r' = 0 ∨ 4 ≤ r' := by omega
          have hih_r := (ih (m - 2) (by omega) (by omega) r hr_mid (by omega) hr_mod).1
          have h2m1_ge2 : 2 ≤ 2 ^ (m - 1) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hu := famU_shift (P := 2 ^ (m - 1)) hr4 h2m1_ge2 (by simpa [h2m2] using hih_r.1)
            (by simpa [h2m2] using hih_r.2)
          have hs2 := superpose (2 ^ (m - 1)) xM (famU r)
            (X ^ r * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) hpolyM'
          set x32 := (CLG 7)^[2 ^ (m - 1)] xM with hx32_def
          have hcnt2 : oddCount (CLG 7) xM (2 ^ (m - 1)) = 2 ^ (m - 2) - 1 := hs2.2.1.trans hu.2
          have hpoly32 : poly x32 =
              X ^ (2 ^ (m - 1)) * ((X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r) + X ^ r') * (X ^ 2 + 1)) +
                poly (fam0 r') := by
            have h := hs2.2.2
            rw [hu.1, hu.2, poly_famH r r' hr'_or] at h
            rw [h, poly_fam0 r' hr'_or]
            have hMpow : M ^ (2 ^ (m - 2) - 1) * M = M ^ (2 ^ (m - 2)) := by
              rw [← pow_succ, show 2 ^ (m - 2) - 1 + 1 = 2 ^ (m - 2) by
                have : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow; omega]
            have hX1 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) * X ^ r =
                X ^ (2 ^ (m - 1)) * (X : R) ^ (2 ^ (m - 1) + r) := by
              rw [pow_add]; ring
            have hX2 : X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 1)) * X ^ r =
                X ^ (2 ^ (m - 1)) * (X : R) ^ (2 ^ (m - 2) + r) := by
              rw [pow_add]; ring
            have hX3 : X ^ (2 ^ (m - 2)) * X ^ r = X ^ (2 ^ (m - 1)) * (X : R) ^ r' := by
              rw [← pow_add, ← pow_add, show 2 ^ (m - 2) + r = 2 ^ (m - 1) + r' by omega]
            calc
              M ^ (2 ^ (m - 2) - 1) * (X ^ r * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) +
                  ((X ^ 2 + 1) * (X ^ r + X ^ r') + M)
                  = M ^ (2 ^ (m - 2)) * (X ^ (2 ^ (m - 1)) + 1) * X ^ r * (X ^ 2 + 1) +
                    (X ^ 2 + 1) * (X ^ r + X ^ r') + M := by rw [← hMpow]; ring
              _ = (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2)) + 1) * (X ^ (2 ^ (m - 1)) + 1) * X ^ r * (X ^ 2 + 1) +
                    (X ^ 2 + 1) * (X ^ r + X ^ r') + M := by rw [M_pow_two_pow (m - 2), h2m2]
              _ = (X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) * X ^ r +
                    X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 1)) * X ^ r +
                    (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) * X ^ r +
                    X ^ (2 ^ (m - 2)) * X ^ r +
                    (X ^ r + X ^ r) + X ^ r') * (X ^ 2 + 1) + M := by ring
              _ = (X ^ (2 ^ (m - 1)) * (X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r) + X ^ r') + X ^ r') *
                    (X ^ 2 + 1) + M := by
                    rw [hX1, hX2, hX3, char_two_add_self, char_two_add_self]; ring
              _ = X ^ (2 ^ (m - 1)) * ((X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r) + X ^ r') * (X ^ 2 + 1)) +
                    ((X ^ 2 + 1) * X ^ r' + M) := by ring
          have hr'_per := hsmall (m - 2) r' (by omega) (by omega) (by omega) hr'_mod
          have hr'_per' : (CLG 7)^[2 ^ (m - 1)] (fam0 r') = fam0 r' ∧
              oddCount (CLG 7) (fam0 r') (2 ^ (m - 1)) = 2 ^ (m - 2) := by
            simpa [show m - 2 + 1 = m - 1 by omega] using hr'_per
          have hs3 := superpose (2 ^ (m - 1)) x32 (fam0 r')
            ((X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r) + X ^ r') * (X ^ 2 + 1)) hpoly32
          have hcnt3 : oddCount (CLG 7) x32 (2 ^ (m - 1)) = 2 ^ (m - 2) := hs3.2.1.trans hr'_per'.2
          have hpoly2M : poly ((CLG 7)^[2 ^ (m - 1)] x32) = poly (famH K r) := by
            have h := hs3.2.2
            rw [hr'_per'.1, hr'_per'.2, poly_fam0 r' hr'_or, M_pow_two_pow (m - 2), h2m2] at h
            rw [h, poly_famH K r (Or.inr hr4)]
            set a : R := X ^ (2 ^ (m - 2))
            have ha2 : a ^ 2 = (X : R) ^ (2 ^ (m - 1)) := by
              simp only [a, ← pow_mul, show 2 ^ (m - 2) * 2 = 2 ^ (m - 1) by omega]
            have hXr : (X : R) ^ r = a * X ^ r' := by
              simp only [a, ← pow_add, show 2 ^ (m - 2) + r' = r by omega]
            have hX1 : (X : R) ^ (2 ^ (m - 1) + r) = a ^ 3 * X ^ r' := by
              simp only [a, ← pow_mul, ← pow_add, show 2 ^ (m - 2) * 3 + r' = 2 ^ (m - 1) + r by omega]
            have hX2 : (X : R) ^ (2 ^ (m - 2) + r) = a ^ 2 * X ^ r' := by
              simp only [a, ← pow_mul, ← pow_add, show 2 ^ (m - 2) * 2 + r' = 2 ^ (m - 2) + r by omega]
            have hXK : (X : R) ^ K = a ^ 5 * X ^ r' := by
              simp only [a, ← pow_mul, ← pow_add, show 2 ^ (m - 2) * 5 + r' = K by omega]
            rw [← ha2, hX1, hX2, hXr, hXK]
            calc
              (a ^ 2 + a + 1) * ((a ^ 3 * X ^ r' + a ^ 2 * X ^ r' + X ^ r') * (X ^ 2 + 1)) +
                  ((X ^ 2 + 1) * X ^ r' + M)
                  = (a ^ 5 + (a ^ 4 + a ^ 4) + (a ^ 3 + a ^ 3) + (a ^ 2 + a ^ 2) + a + (1 + 1)) *
                      X ^ r' * (X ^ 2 + 1) + M := by ring
              _ = (X ^ 2 + 1) * (a ^ 5 * X ^ r' + a * X ^ r') + M := by
                    rw [char_two_add_self, char_two_add_self, char_two_add_self, char_two_add_self]
                    ring
          refine ⟨?_, ?_⟩
          · rw [show 2 * 2 ^ m = 2 ^ (m - 1) + (2 ^ (m - 1) + 2 ^ m) by omega,
              Function.iterate_add_apply, Function.iterate_add_apply, ← hxM_def, ← hx32_def]
            exact poly_inj hpoly2M
          · rw [show 2 * 2 ^ m = 2 ^ m + (2 ^ (m - 1) + 2 ^ (m - 1)) by omega,
              oddCount_add, hcnt1, oddCount_add, ← hxM_def, hcnt2, ← hx32_def, hcnt3]
            have : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
            omega
        · -- Case 3: 4 ≤ r < 2^(m-2) (so m ≥ 5)
          have hm5 : 5 ≤ m := by
            by_contra h
            have : m = 4 := by omega
            subst this; omega
          have hr_per := hsmall (m - 2) r (by omega) (by omega) (by omega) hr_mod
          have hr_per' : (CLG 7)^[2 ^ (m - 1)] (fam0 r) = fam0 r ∧
              oddCount (CLG 7) (fam0 r) (2 ^ (m - 1)) = 2 ^ (m - 2) := by
            simpa [show m - 2 + 1 = m - 1 by omega] using hr_per
          have hu := famU_shift hr4 (by omega) hr_per'.1 hr_per'.2
          have hs2 := superpose (2 ^ (m - 1)) xM (famU r)
            (X ^ r * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) hpolyM'
          set x32 := (CLG 7)^[2 ^ (m - 1)] xM with hx32_def
          have hcnt2 : oddCount (CLG 7) xM (2 ^ (m - 1)) = 2 ^ (m - 2) - 1 := hs2.2.1.trans hu.2
          let s := 2 ^ (m - 2) + r
          have hs_ge4 : 4 ≤ s := by omega
          have hs_mod : s % 4 = 0 := by
            have h4 : 4 ∣ 2 ^ (m - 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
            omega
          have hpoly32 : poly x32 =
              X ^ (2 ^ (m - 1)) * ((X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r)) * (X ^ 2 + 1)) +
                poly (fam0 s) := by
            have h := hs2.2.2
            rw [hu.1, hu.2, poly_fam0 r (Or.inr hr4)] at h
            rw [h, poly_fam0 s (Or.inr hs_ge4)]
            have hMpow : M ^ (2 ^ (m - 2) - 1) * M = M ^ (2 ^ (m - 2)) := by
              rw [← pow_succ, show 2 ^ (m - 2) - 1 + 1 = 2 ^ (m - 2) by
                have : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow; omega]
            have hX1 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) * X ^ r =
                X ^ (2 ^ (m - 1)) * (X : R) ^ (2 ^ (m - 1) + r) := by
              rw [pow_add]; ring
            have hX2 : X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 1)) * X ^ r =
                X ^ (2 ^ (m - 1)) * (X : R) ^ (2 ^ (m - 2) + r) := by
              rw [pow_add]; ring
            have hXs : X ^ (2 ^ (m - 2)) * X ^ r = (X : R) ^ s := by
              simp only [s, pow_add]
            calc
              M ^ (2 ^ (m - 2) - 1) * (X ^ r * (X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1))) +
                  ((X ^ 2 + 1) * X ^ r + M)
                  = M ^ (2 ^ (m - 2)) * (X ^ (2 ^ (m - 1)) + 1) * X ^ r * (X ^ 2 + 1) +
                    (X ^ 2 + 1) * X ^ r + M := by rw [← hMpow]; ring
              _ = (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2)) + 1) * (X ^ (2 ^ (m - 1)) + 1) * X ^ r * (X ^ 2 + 1) +
                    (X ^ 2 + 1) * X ^ r + M := by rw [M_pow_two_pow (m - 2), h2m2]
              _ = (X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) * X ^ r +
                    X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 1)) * X ^ r +
                    (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) * X ^ r +
                    X ^ (2 ^ (m - 2)) * X ^ r + (X ^ r + X ^ r)) * (X ^ 2 + 1) + M := by ring
              _ = X ^ (2 ^ (m - 1)) * ((X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r)) * (X ^ 2 + 1)) +
                    ((X ^ 2 + 1) * X ^ s + M) := by
                    rw [hX1, hX2, hXs, char_two_add_self, char_two_add_self]; ring
          have hih_s := (ih (m - 2) (by omega) (by omega) s (by omega)
            (by rw [show m - 2 + 1 = m - 1 by omega]; omega) hs_mod).1
          have hs_sub : s - 2 ^ (m - 2) = r := by omega
          rw [h2m2, hs_sub] at hih_s
          have hs3 := superpose (2 ^ (m - 1)) x32 (fam0 s)
            ((X ^ (2 ^ (m - 1) + r) + X ^ (2 ^ (m - 2) + r)) * (X ^ 2 + 1)) hpoly32
          have hcnt3 : oddCount (CLG 7) x32 (2 ^ (m - 1)) = 2 ^ (m - 2) := hs3.2.1.trans hih_s.2
          have hpoly2M : poly ((CLG 7)^[2 ^ (m - 1)] x32) = poly (famH K r) := by
            have h := hs3.2.2
            rw [hih_s.1, hih_s.2, poly_famH s r (Or.inr hr4), M_pow_two_pow (m - 2), h2m2] at h
            rw [h, poly_famH K r (Or.inr hr4)]
            set a : R := X ^ (2 ^ (m - 2))
            have ha2 : a ^ 2 = (X : R) ^ (2 ^ (m - 1)) := by
              simp only [a, ← pow_mul, show 2 ^ (m - 2) * 2 = 2 ^ (m - 1) by omega]
            have hX1 : (X : R) ^ (2 ^ (m - 1) + r) = a ^ 2 * X ^ r := by
              rw [pow_add, ← ha2]
            have hX2 : (X : R) ^ (2 ^ (m - 2) + r) = a * X ^ r := by
              simp only [a, pow_add]
            have hXs : (X : R) ^ s = a * X ^ r := by
              simp only [s, a, pow_add]
            have hXK : (X : R) ^ K = a ^ 4 * X ^ r := by
              simp only [a, ← pow_mul, ← pow_add, show 2 ^ (m - 2) * 4 + r = K by omega]
            rw [← ha2, hX1, hX2, hXK]
            calc
              (a ^ 2 + a + 1) * ((a ^ 2 * X ^ r + a * X ^ r) * (X ^ 2 + 1)) +
                  ((X ^ 2 + 1) * (a * X ^ r + X ^ r) + M)
                  = (a ^ 4 + (a ^ 3 + a ^ 3) + (a ^ 2 + a ^ 2) + (a + a) + 1) * X ^ r * (X ^ 2 + 1) + M := by ring
              _ = (X ^ 2 + 1) * (a ^ 4 * X ^ r + X ^ r) + M := by
                    rw [char_two_add_self, char_two_add_self, char_two_add_self]; ring
          refine ⟨?_, ?_⟩
          · rw [show 2 * 2 ^ m = 2 ^ (m - 1) + (2 ^ (m - 1) + 2 ^ m) by omega,
              Function.iterate_add_apply, Function.iterate_add_apply, ← hxM_def, ← hx32_def]
            exact poly_inj hpoly2M
          · rw [show 2 * 2 ^ m = 2 ^ m + (2 ^ (m - 1) + 2 ^ (m - 1)) by omega,
              oddCount_add, hcnt1, oddCount_add, ← hxM_def, hcnt2, ← hx32_def, hcnt3]
            have : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
            omega
    -- Second half: (2*2^m -> 3*2^m -> 4*2^m) starting from famH K r
    have hsec : (CLG 7)^[2 * 2 ^ m] (famH K r) = fam0 K ∧
        oddCount (CLG 7) (famH K r) (2 * 2 ^ m) = 2 ^ m := by
      have hpolyH : poly (famH K r) = X ^ (2 ^ m) * (X ^ r * (X ^ 2 + 1)) + poly (fam0 r) := by
        rw [poly_famH K r (Or.inr hr4), poly_fam0 r (Or.inr hr4), hKr, pow_add]; ring
      by_cases hr_hi : 2 ^ (m - 1) ≤ r
      · -- Case 1: 2^(m-1) ≤ r < 2^m
        let r' := r - 2 ^ (m - 1)
        have hr'_mod : r' % 4 = 0 := by
          have h4 : 4 ∣ 2 ^ (m - 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
          omega
        have hr'_or : r' = 0 ∨ 4 ≤ r' := by omega
        have hih_r := (ih (m - 1) (by omega) (by omega) r hr_hi (by omega) hr_mod).1
        rw [h2m1] at hih_r
        have hsA := superpose (2 ^ m) (famH K r) (fam0 r) (X ^ r * (X ^ 2 + 1)) hpolyH
        set x3M := (CLG 7)^[2 ^ m] (famH K r) with hx3M_def
        have hcntA : oddCount (CLG 7) (famH K r) (2 ^ m) = 2 ^ (m - 1) := hsA.2.1.trans hih_r.2
        have hpoly3M : poly x3M =
            X ^ (2 ^ m) * ((X ^ r + X ^ r') * (X ^ 2 + 1)) + poly (fam0 r') := by
          have h := hsA.2.2
          rw [hih_r.1, hih_r.2, poly_famH r r' hr'_or, M_pow_two_pow (m - 1), h2m1] at h
          rw [h, poly_fam0 r' hr'_or]
          have hX1 : X ^ (2 ^ (m - 1)) * X ^ r = X ^ (2 ^ m) * (X : R) ^ r' := by
            rw [← pow_add, ← pow_add, show 2 ^ (m - 1) + r = 2 ^ m + r' by omega]
          calc
            (X ^ (2 ^ m) + X ^ (2 ^ (m - 1)) + 1) * (X ^ r * (X ^ 2 + 1)) +
                ((X ^ 2 + 1) * (X ^ r + X ^ r') + M)
                = (X ^ (2 ^ m) * X ^ r + X ^ (2 ^ (m - 1)) * X ^ r +
                    (X ^ r + X ^ r) + X ^ r') * (X ^ 2 + 1) + M := by ring
            _ = X ^ (2 ^ m) * ((X ^ r + X ^ r') * (X ^ 2 + 1)) +
                  ((X ^ 2 + 1) * X ^ r' + M) := by
                  rw [hX1, char_two_add_self]; ring
        have hr'_per := hsmall (m - 1) r' (by omega) (by omega) (by omega) hr'_mod
        have hr'_per' : (CLG 7)^[2 ^ m] (fam0 r') = fam0 r' ∧
            oddCount (CLG 7) (fam0 r') (2 ^ m) = 2 ^ (m - 1) := by
          simpa [show m - 1 + 1 = m by omega] using hr'_per
        have hsB := superpose (2 ^ m) x3M (fam0 r') ((X ^ r + X ^ r') * (X ^ 2 + 1)) hpoly3M
        have hcntB : oddCount (CLG 7) x3M (2 ^ m) = 2 ^ (m - 1) := hsB.2.1.trans hr'_per'.2
        have hpoly4M : poly ((CLG 7)^[2 ^ m] x3M) = poly (fam0 K) := by
          have h := hsB.2.2
          rw [hr'_per'.1, hr'_per'.2, poly_fam0 r' hr'_or, M_pow_two_pow (m - 1), h2m1] at h
          rw [h, poly_fam0 K (Or.inr hK4)]
          set a : R := X ^ (2 ^ (m - 1))
          have ha2 : a ^ 2 = (X : R) ^ (2 ^ m) := by
            simp only [a, ← pow_mul, show 2 ^ (m - 1) * 2 = 2 ^ m by omega]
          have hXr : (X : R) ^ r = a * X ^ r' := by
            simp only [a, ← pow_add, show 2 ^ (m - 1) + r' = r by omega]
          have hXK : (X : R) ^ K = a ^ 3 * X ^ r' := by
            simp only [a, ← pow_mul, ← pow_add, show 2 ^ (m - 1) * 3 + r' = K by omega]
          rw [← ha2, hXr, hXK]
          calc
            (a ^ 2 + a + 1) * ((a * X ^ r' + X ^ r') * (X ^ 2 + 1)) + ((X ^ 2 + 1) * X ^ r' + M)
                = (a ^ 3 + (a ^ 2 + a ^ 2) + (a + a) + (1 + 1)) * X ^ r' * (X ^ 2 + 1) + M := by ring
            _ = (X ^ 2 + 1) * (a ^ 3 * X ^ r') + M := by
                  rw [char_two_add_self, char_two_add_self, char_two_add_self]; ring
        refine ⟨?_, ?_⟩
        · rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega, Function.iterate_add_apply, ← hx3M_def]
          exact poly_inj hpoly4M
        · rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega, oddCount_add, hcntA, ← hx3M_def, hcntB]
          omega
      · -- Case 2 & 3: 4 ≤ r < 2^(m-1)
        have hr_per := hsmall (m - 1) r (by omega) (by omega) (by omega) hr_mod
        have hr_per' : (CLG 7)^[2 ^ m] (fam0 r) = fam0 r ∧
            oddCount (CLG 7) (fam0 r) (2 ^ m) = 2 ^ (m - 1) := by
          simpa [show m - 1 + 1 = m by omega] using hr_per
        have hsA := superpose (2 ^ m) (famH K r) (fam0 r) (X ^ r * (X ^ 2 + 1)) hpolyH
        set x3M := (CLG 7)^[2 ^ m] (famH K r) with hx3M_def
        have hcntA : oddCount (CLG 7) (famH K r) (2 ^ m) = 2 ^ (m - 1) := hsA.2.1.trans hr_per'.2
        let s := 2 ^ (m - 1) + r
        have hs_ge4 : 4 ≤ s := by omega
        have hs_mod : s % 4 = 0 := by
          have h4 : 4 ∣ 2 ^ (m - 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
          omega
        have hpoly3M : poly x3M =
            X ^ (2 ^ m) * (X ^ r * (X ^ 2 + 1)) + poly (fam0 s) := by
          have h := hsA.2.2
          rw [hr_per'.1, hr_per'.2, poly_fam0 r (Or.inr hr4), M_pow_two_pow (m - 1), h2m1] at h
          rw [h, poly_fam0 s (Or.inr hs_ge4)]
          have hXs : X ^ (2 ^ (m - 1)) * X ^ r = (X : R) ^ s := by simp only [s, pow_add]
          calc
            (X ^ (2 ^ m) + X ^ (2 ^ (m - 1)) + 1) * (X ^ r * (X ^ 2 + 1)) +
                ((X ^ 2 + 1) * X ^ r + M)
                = (X ^ (2 ^ m) * X ^ r + X ^ (2 ^ (m - 1)) * X ^ r + (X ^ r + X ^ r)) *
                    (X ^ 2 + 1) + M := by ring
            _ = X ^ (2 ^ m) * (X ^ r * (X ^ 2 + 1)) + ((X ^ 2 + 1) * X ^ s + M) := by
                  rw [hXs, char_two_add_self]; ring
        have hih_s := (ih (m - 1) (by omega) (by omega) s (by omega)
          (by rw [show m - 1 + 1 = m by omega]; omega) hs_mod).1
        have hs_sub : s - 2 ^ (m - 1) = r := by omega
        rw [h2m1, hs_sub] at hih_s
        have hsB := superpose (2 ^ m) x3M (fam0 s) (X ^ r * (X ^ 2 + 1)) hpoly3M
        have hcntB : oddCount (CLG 7) x3M (2 ^ m) = 2 ^ (m - 1) := hsB.2.1.trans hih_s.2
        have hpoly4M : poly ((CLG 7)^[2 ^ m] x3M) = poly (fam0 K) := by
          have h := hsB.2.2
          rw [hih_s.1, hih_s.2, poly_famH s r (Or.inr hr4), M_pow_two_pow (m - 1), h2m1] at h
          rw [h, poly_fam0 K (Or.inr hK4)]
          have hXs : X ^ (2 ^ (m - 1)) * X ^ r = (X : R) ^ s := by simp only [s, pow_add]
          have hXK : X ^ (2 ^ m) * X ^ r = (X : R) ^ K := by rw [← pow_add, ← hKr]
          calc
            (X ^ (2 ^ m) + X ^ (2 ^ (m - 1)) + 1) * (X ^ r * (X ^ 2 + 1)) +
                ((X ^ 2 + 1) * (X ^ s + X ^ r) + M)
                = (X ^ (2 ^ m) * X ^ r + (X ^ (2 ^ (m - 1)) * X ^ r + X ^ s) + (X ^ r + X ^ r)) *
                    (X ^ 2 + 1) + M := by ring
            _ = (X ^ 2 + 1) * X ^ K + M := by
                  rw [hXs, hXK, char_two_add_self, char_two_add_self]; ring
        refine ⟨?_, ?_⟩
        · rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega, Function.iterate_add_apply, ← hx3M_def]
          exact poly_inj hpoly4M
        · rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega, oddCount_add, hcntA, ← hx3M_def, hcntB]
          omega
    refine ⟨hhalf, ?_, ?_⟩
    · rw [show 4 * 2 ^ m = 2 * 2 ^ m + 2 * 2 ^ m by omega,
        Function.iterate_add_apply, hhalf.1, hsec.1]
    · rw [show 4 * 2 ^ m = 2 * 2 ^ m + 2 * 2 ^ m by omega,
        oddCount_add, hhalf.1, hhalf.2, hsec.2]
      omega

end Collatz.P.S0362Aux

open Collatz.D.CarryLessGeneral Collatz.P.S0362Aux in
theorem Collatz.P.S0362 : Collatz.S.S0362 := by
  intro K hK4 hKmod
  have hKne : K ≠ 0 := by omega
  let m := Nat.log 2 K
  have hm_lo : 2 ^ m ≤ K := Nat.pow_log_le_self 2 hKne
  have hm_hi : K < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) K
  have hm2 : 2 ≤ m := by
    have : 2 ^ 2 ≤ K := by omega
    exact (Nat.le_log_iff_pow_le (by decide) hKne).2 this
  have h := (full_orbit_ind m hm2 K hm_lo hm_hi hKmod).2.1
  simpa [fam0, hKne] using h
