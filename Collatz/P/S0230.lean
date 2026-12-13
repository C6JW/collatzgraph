import Collatz.S.S0230
import Collatz.P.S0125

namespace Collatz.P.S0230Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux

private noncomputable def M : R := X ^ 2 + X + 1

private lemma poly_seven : poly 7 = M := by
  rw [expand 7, show 7 / 2 = 3 by decide, expand 3, show 3 / 2 = 1 by decide, poly_one]
  have h7 : ((7 : ℕ) : ZMod 2) = 1 := by decide
  have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
  rw [h7, h3, map_one]
  unfold M
  ring

private lemma poly_five_230 : poly 5 = X ^ 2 + 1 := by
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
  rw [show (20 : ℕ) = 2 * (2 * 5) by decide, poly_double, poly_double, poly_five_230]
  ring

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

private def famN (m : ℕ) : ℕ := 2 ^ (2 ^ m) * 5 + 7
private def famQ (m : ℕ) : ℕ := 2 ^ (2 ^ m) * 5 + 2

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

private lemma poly_famN (m : ℕ) (hm : 2 ≤ m) :
    poly (famN m) = (X ^ 2 + 1) * X ^ (2 ^ m) + M := by
  have hK : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h7 : 7 < 2 ^ (2 ^ m) := by
    have : 2 ^ 3 ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold famN
  rw [poly_pow_two_mul_add (2 ^ m) 5 7 h7, poly_five_230, poly_seven]
  ring

private lemma poly_famQ (m : ℕ) (hm : 2 ≤ m) :
    poly (famQ m) = (X ^ 2 + 1) * X ^ (2 ^ m) + X := by
  have hK : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h2 : 2 < 2 ^ (2 ^ m) := by
    have : 2 ^ 2 ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold famQ
  rw [poly_pow_two_mul_add (2 ^ m) 5 2 h2, poly_five_230, poly_two]
  ring

private lemma base_seven_2 : (CLG 7)^[2] 7 = 5 ∧ oddCount (CLG 7) 7 2 = 1 := by decide
private lemma base_five_8 : (CLG 7)^[8] 5 = 5 ∧ oddCount (CLG 7) 5 8 = 4 := by decide
private lemma base_five_6 : (CLG 7)^[6] 5 = 20 ∧ oddCount (CLG 7) 5 6 = 4 := by decide
private lemma base_fifteen_8 : (CLG 7)^[8] 15 = 2 ∧ oddCount (CLG 7) 15 8 = 3 := by decide
private lemma base_two_4 : (CLG 7)^[4] 2 = 2 ∧ oddCount (CLG 7) 2 4 = 2 := by decide

private lemma base_m2 : (CLG 7)^[2 * 2 ^ 2] (famN 2) = famQ 2 ∧ oddCount (CLG 7) (famN 2) (2 * 2 ^ 2) = 2 ^ 2 := by
  decide

private lemma base_m3 : (CLG 7)^[2 * 2 ^ 3] (famN 3) = famQ 3 ∧ oddCount (CLG 7) (famN 3) (2 * 2 ^ 3) = 2 ^ 3 := by
  decide

private lemma half_orbit :
    ∀ m : ℕ, 2 ≤ m →
      (CLG 7)^[2 * 2 ^ m] (famN m) = famQ m ∧ oddCount (CLG 7) (famN m) (2 * 2 ^ m) = 2 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h2 : m = 2
    · subst h2; exact base_m2
    by_cases h3 : m = 3
    · subst h3; exact base_m3
    have hm4 : 4 ≤ m := by omega
    let K : ℕ := 2 ^ m
    have hK_eq : K = 2 ^ m := rfl
    have hK2 : 2 ^ (m - 1) * 2 = K := by
      simp only [K]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hK4 : 2 ^ (m - 2) * 4 = K := by
      simp only [K, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      rw [show m - 2 + 2 = m by omega]
    have hK8 : 2 ^ (m - 3) * 8 = K := by
      simp only [K, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      rw [show m - 3 + 3 = m by omega]
    have hK16 : 16 ≤ K := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4
    -- Stage 1: t = 0 -> 2
    have hpoly0 : poly (famN m) = X ^ 2 * (X ^ (K - 2) * (X ^ 2 + 1)) + poly 7 := by
      rw [poly_famN m hm, poly_seven, ← mul_assoc, ← pow_add, show 2 + (K - 2) = K by omega]
      ring
    have hs1 := superpose 2 (famN m) 7 (X ^ (K - 2) * (X ^ 2 + 1)) hpoly0
    set x2 := (CLG 7)^[2] (famN m) with hx2_def
    have hcnt1 : oddCount (CLG 7) (famN m) 2 = 1 := hs1.2.1.trans base_seven_2.2
    have hpoly2 : poly x2 = X ^ (K - 2) * (M * (X ^ 2 + 1)) + poly 5 := by
      have h := hs1.2.2
      rw [base_seven_2.1, base_seven_2.2, pow_one] at h
      simpa [x2] using h.trans (by ring)
    -- Stage 2: t = 2 -> K (K - 2 steps on b = 5)
    have h5_run : (CLG 7)^[K - 2] 5 = 20 ∧ oddCount (CLG 7) 5 (K - 2) = 2 ^ (m - 1) := by
      have hpos : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
      have hsplit : K - 2 = 8 * (2 ^ (m - 3) - 1) + 6 := by omega
      rw [hsplit, add_comm, Function.iterate_add_apply, (oddCount_period_mul base_five_8.1 _).1,
        base_five_6.1]
      refine ⟨rfl, ?_⟩
      rw [add_comm, oddCount_add, (oddCount_period_mul base_five_8.1 _).1,
        (oddCount_period_mul base_five_8.1 _).2, base_five_8.2, base_five_6.2]
      omega
    have hs2 := superpose (K - 2) x2 5 (M * (X ^ 2 + 1)) hpoly2
    set xK := (CLG 7)^[K - 2] x2 with hxK_def
    have hcnt2 : oddCount (CLG 7) x2 (K - 2) = 2 ^ (m - 1) := hs2.2.1.trans h5_run.2
    have hpolyK : poly xK = X ^ 8 * ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) + poly 15 := by
      have h := hs2.2.2
      rw [h5_run.1, h5_run.2, poly_twenty, M_pow_two_pow (m - 1)] at h
      rw [poly_fifteen, h]
      have h2m1 : 2 * 2 ^ (m - 1) = K := by omega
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
      rw [h2m1]
      calc
        (X ^ K + X ^ (2 ^ (m - 1)) + 1) * (M * (X ^ 2 + 1)) + (X ^ 4 + X ^ 2)
            = (X ^ K + X ^ (2 ^ (m - 1))) * (M * (X ^ 2 + 1)) +
              (M * (X ^ 2 + 1) + (X ^ 4 + X ^ 2)) := by ring
        _ = (X ^ 8 * X ^ (K - 8) + X ^ 8 * X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1)) +
              (X ^ 3 + X ^ 2 + X + 1) := by rw [hX1, hX2, hMadd]
        _ = X ^ 8 * ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) +
              (X ^ 3 + X ^ 2 + X + 1) := by ring
    -- Stage 3: t = K -> K + 8 (8 steps on b = 15)
    have hs3 := superpose 8 xK 15 ((X ^ (K - 8) + X ^ (2 ^ (m - 1) - 8)) * (M * (X ^ 2 + 1))) hpolyK
    set xK8 := (CLG 7)^[8] xK with hxK8_def
    have hcnt3 : oddCount (CLG 7) xK 8 = 3 := hs3.2.1.trans base_fifteen_8.2
    have hpolyK8 : poly xK8 =
        X ^ (2 ^ (m - 1) - 8) * ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) + poly 2 := by
      have h := hs3.2.2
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
    -- Stage 4: t = K + 8 -> 3K/2 (2^(m-1) - 8 steps on b = 2)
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
    have hs4 := superpose (2 ^ (m - 1) - 8) xK8 2
      ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) hpolyK8
    set x3K2 := (CLG 7)^[2 ^ (m - 1) - 8] xK8 with hx3K2_def
    have hcnt4 : oddCount (CLG 7) xK8 (2 ^ (m - 1) - 8) = 2 ^ (m - 2) - 4 := hs4.2.1.trans h2_run.2
    have hpoly3K2 : poly x3K2 =
        X ^ (2 * 2 ^ (m - 2)) * ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) +
          poly (famN (m - 2)) := by
      have h := hs4.2.2
      rw [h2_run.1, h2_run.2, poly_two] at h
      rw [h, poly_famN (m - 2) (by omega)]
      have hMpow : M ^ (2 ^ (m - 2) - 4) * M ^ 4 = M ^ (2 ^ (m - 2)) := by
        rw [← pow_add, show 2 ^ (m - 2) - 4 + 4 = 2 ^ (m - 2) by omega]
      have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by omega
      have hX_sum1 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) = (X : R) ^ K := by
        rw [← pow_add, show 2 ^ (m - 1) + 2 ^ (m - 1) = K by omega]
      have hX_sum2 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 2)) = (X : R) ^ (2 ^ (m - 1) + 2 ^ (m - 2)) := by
        rw [← pow_add]
      calc
        M ^ (2 ^ (m - 2) - 4) * ((X ^ (2 ^ (m - 1)) + 1) * M ^ 4 * (X ^ 2 + 1)) + X
            = M ^ (2 ^ (m - 2)) * (X ^ (2 ^ (m - 1)) + 1) * (X ^ 2 + 1) + X := by
              rw [← hMpow]; ring
        _ = (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2)) + 1) * (X ^ (2 ^ (m - 1)) + 1) * (X ^ 2 + 1) + X := by
              rw [M_pow_two_pow (m - 2), h2m2]
        _ = (X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) +
              X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 2)) +
              (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) +
              X ^ (2 ^ (m - 2)) + 1) * (X ^ 2 + 1) + X := by ring
        _ = (X ^ (2 ^ (m - 1)) * (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) +
              X ^ (2 ^ (m - 2)) + 1) * (X ^ 2 + 1) + X := by
              rw [char_two_add_self, add_zero]; ring
        _ = X ^ (2 * 2 ^ (m - 2)) * ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) +
              ((X ^ 2 + 1) * X ^ (2 ^ (m - 2)) + M) := by
              rw [h2m2]; unfold M; ring
    -- Stage 5: t = 3K/2 -> 2K (2 * 2^(m-2) steps on b = famN (m-2), using strong IH!)
    have hIH := ih (m - 2) (by omega) (by omega)
    have hs5 := superpose (2 * 2 ^ (m - 2)) x3K2 (famN (m - 2))
      ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) hpoly3K2
    set x2K := (CLG 7)^[2 * 2 ^ (m - 2)] x3K2 with hx2K_def
    have hcnt5 : oddCount (CLG 7) x3K2 (2 * 2 ^ (m - 2)) = 2 ^ (m - 2) := hs5.2.1.trans hIH.2
    have hpoly2K : poly x2K = poly (famQ m) := by
      have h := hs5.2.2
      rw [hIH.1, hIH.2, poly_famQ (m - 2) (by omega), M_pow_two_pow (m - 2)] at h
      rw [h, poly_famQ m hm]
      have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by omega
      have hX_sum1 : X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) = (X : R) ^ K := by
        rw [← pow_add, show 2 ^ (m - 1) + 2 ^ (m - 1) = K by omega]
      have hX_sum2 : X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 2)) = (X : R) ^ (2 ^ (m - 1)) := by
        rw [← pow_add, show 2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ (m - 1) by omega]
      rw [h2m2]
      calc
        (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2)) + 1) *
            ((X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1)) +
            ((X ^ 2 + 1) * X ^ (2 ^ (m - 2)) + X)
            = ((X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 1)) +
                (X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 2)) + X ^ (2 ^ (m - 1)) * X ^ (2 ^ (m - 2))) +
                X ^ (2 ^ (m - 2)) * X ^ (2 ^ (m - 2))) +
                X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 2))) * (X ^ 2 + 1) +
                X ^ (2 ^ (m - 2)) * (X ^ 2 + 1) + X := by ring
        _ = (X ^ K + (X ^ (2 ^ (m - 1)) + X ^ (2 ^ (m - 1))) +
              (X ^ (2 ^ (m - 2)) + X ^ (2 ^ (m - 2)))) * (X ^ 2 + 1) + X := by
              rw [char_two_add_self, add_zero, hX_sum1, hX_sum2]; ring
        _ = (X ^ 2 + 1) * X ^ (2 ^ m) + X := by
              rw [char_two_add_self, char_two_add_self, add_zero, add_zero, hK_eq]; ring
    -- Combine all 5 stages!
    have hx2K_eq : (CLG 7)^[2 * 2 ^ m] (famN m) = x2K := by
      have hsum : 2 * 2 ^ m = 2 * 2 ^ (m - 2) + ((2 ^ (m - 1) - 8) + (8 + ((K - 2) + 2))) := by omega
      rw [hsum, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply]
    have hcnt_tot : oddCount (CLG 7) (famN m) (2 * 2 ^ m) = 2 ^ m := by
      have h1 : 2 * 2 ^ m = 2 + ((K - 2) + (8 + ((2 ^ (m - 1) - 8) + 2 * 2 ^ (m - 2)))) := by omega
      rw [h1, oddCount_add, hcnt1, oddCount_add, ← hx2_def, hcnt2,
        oddCount_add, ← hxK_def, hcnt3, oddCount_add, ← hxK8_def, hcnt4, ← hx3K2_def, hcnt5]
      omega
    exact ⟨hx2K_eq.trans (poly_inj hpoly2K), hcnt_tot⟩

private lemma full_cycle (m : ℕ) (hm : 3 ≤ m) :
    (CLG 7)^[4 * 2 ^ m] (famN m) = famN m := by
  let K : ℕ := 2 ^ m
  have hK2 : 2 * 2 ^ (m - 1) = K := by
    simp only [K]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hK4 : 4 * 2 ^ (m - 2) = K := by
    simp only [K, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    rw [show 2 + (m - 2) = m by omega]
  have hhalf_m := half_orbit m (by omega)
  have hhalf_prev := half_orbit (m - 1) (by omega)
  -- Stage A: 2K -> 3K (K steps on b = 2)
  have hpolyQ : poly (famQ m) = X ^ K * (X ^ 2 + 1) + poly 2 := by
    rw [poly_famQ m (by omega), poly_two]
    ring
  have h2_run : (CLG 7)^[K] 2 = 2 ∧ oddCount (CLG 7) 2 K = 2 ^ (m - 1) := by
    rw [← hK4]
    have h := oddCount_period_mul base_two_4.1 (2 ^ (m - 2))
    rw [base_two_4.2] at h
    exact ⟨h.1, by rw [h.2]; omega⟩
  have hsA := superpose K (famQ m) 2 (X ^ 2 + 1) hpolyQ
  set x3K := (CLG 7)^[K] (famQ m) with hx3K_def
  have hpoly3K : poly x3K = X ^ (2 * 2 ^ (m - 1)) * (X ^ 2 + 1) + poly (famN (m - 1)) := by
    have h := hsA.2.2
    rw [h2_run.1, h2_run.2, poly_two, M_pow_two_pow (m - 1)] at h
    rw [h, poly_famN (m - 1) (by omega), hK2]
    unfold M
    ring
  -- Stage B: 3K -> 4K (2 * 2^(m-1) = K steps on b = famN (m-1))
  have hsB := superpose (2 * 2 ^ (m - 1)) x3K (famN (m - 1)) (X ^ 2 + 1) hpoly3K
  have hpoly4K : poly ((CLG 7)^[2 * 2 ^ (m - 1)] x3K) = poly (famN m) := by
    have h := hsB.2.2
    rw [hhalf_prev.1, hhalf_prev.2, poly_famQ (m - 1) (by omega),
      M_pow_two_pow (m - 1), hK2] at h
    rw [hK2, h, poly_famN m (by omega)]
    unfold M
    calc
      (X ^ K + X ^ (2 ^ (m - 1)) + 1) * (X ^ 2 + 1) + ((X ^ 2 + 1) * X ^ (2 ^ (m - 1)) + X)
          = (X ^ 2 + 1) * X ^ K +
            ((X ^ 2 + 1) * X ^ (2 ^ (m - 1)) + (X ^ 2 + 1) * X ^ (2 ^ (m - 1))) +
            (X ^ 2 + X + 1) := by ring
      _ = (X ^ 2 + 1) * X ^ (2 ^ m) + (X ^ 2 + X + 1) := by
            rw [char_two_add_self, add_zero]
  have h4K : 4 * 2 ^ m = 2 * 2 ^ (m - 1) + (K + 2 * 2 ^ m) := by omega
  rw [h4K, Function.iterate_add_apply, Function.iterate_add_apply, hhalf_m.1, ← hx3K_def]
  exact poly_inj hpoly4K

private lemma first_three_parities (m : ℕ) (hm : 3 ≤ m) :
    famN m % 2 = 1 ∧ CLG 7 (famN m) % 2 = 0 ∧ (CLG 7)^[2] (famN m) % 2 = 1 := by
  have hK : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hpoly0 : poly (famN m) = X ^ 2 * (X ^ (2 ^ m - 2) * (X ^ 2 + 1)) + poly 7 := by
    rw [poly_famN m (by omega), poly_seven, ← mul_assoc, ← pow_add,
      show 2 + (2 ^ m - 2) = 2 ^ m by omega]
    ring
  have hs := superpose 2 (famN m) 7 (X ^ (2 ^ m - 2) * (X ^ 2 + 1)) hpoly0
  have hb0 : famN m % 2 = 1 := by simpa using hs.1 0 (by omega)
  have hb1 : CLG 7 (famN m) % 2 = 0 := by
    have h := hs.1 1 (by omega)
    have h71 : CLG 7 7 % 2 = 0 := by decide
    simpa [h71] using h
  have hb2 : (CLG 7)^[2] (famN m) % 2 = 1 := by
    have h := hs.2.2
    rw [base_seven_2.1, base_seven_2.2, pow_one] at h
    have hc := congrArg (fun p : R => p.coeff 0) h
    have hX : (X ^ (2 ^ m - 2) : R).coeff 0 = 0 := by
      rw [coeff_X_pow, ite_eq_right (by omega)]
    have hmul0 : (M * (X ^ (2 ^ m - 2) * (X ^ 2 + 1))).coeff 0 = 0 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hX, zero_mul, mul_zero]
    have h50 : (poly 5).coeff 0 = 1 := by rw [coeff_zero]; decide
    apply parity_eq (b := 1)
    simpa [coeff_zero, hmul0, h50] using hc
  exact ⟨hb0, hb1, hb2⟩

private lemma iter_mod_period_230 {n p : ℕ} (hper : (CLG 7)^[p] n = n) (k : ℕ) :
    (CLG 7)^[k % p] n = (CLG 7)^[k] n := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hmul : ∀ q, (CLG 7)^[p * q] n = n := fun q => (oddCount_period_mul hper q).1
    conv_rhs => rw [← Nat.mod_add_div k p]
    rw [Function.iterate_add_apply, hmul (k / p)]

end Collatz.P.S0230Aux

open Collatz.D.CarryLessGeneral Collatz.P.S0230Aux in
theorem Collatz.P.S0230 : Collatz.S.S0230 := by
  intro B
  let m := B + 3
  let n := famN m
  let p := 4 * 2 ^ m
  have hm3 : 3 ≤ m := by omega
  have hgt : B < n := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m < 2 ^ (2 ^ m) := Nat.lt_two_pow_self
    simp only [n, famN]
    omega
  have hp : 0 < p := by positivity
  have hper : (CLG 7)^[p] n = n := full_cycle m hm3
  obtain ⟨hb0, hb1, hb2⟩ := first_three_parities m hm3
  refine ⟨n, p, hgt, hp, hper, ?_⟩
  intro j
  have hp_ge4 : 4 ≤ p := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hpj_ev : (p * (j + 1)) % 2 = 0 := by
    simp only [p]
    rw [show 4 * 2 ^ m * (j + 1) = 2 * (2 * 2 ^ m * (j + 1)) by ring]
    omega
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · -- j even: pick i so j + 2*i = p * (j + 1)
    have hge : j ≤ p * (j + 1) := by
      calc j ≤ 1 * (j + 1) := by omega
        _ ≤ p * (j + 1) := Nat.mul_le_mul_right (j + 1) (by omega)
    let i := (p * (j + 1) - j) / 2
    refine ⟨i, ?_⟩
    have hsum : j + 2 * i = p * (j + 1) := by omega
    have h0 : (CLG 7)^[j + 2 * i] n = n := by
      rw [hsum]
      exact (oddCount_period_mul hper (j + 1)).1
    have h1 : (CLG 7)^[j + 2 * i + 1] n = CLG 7 n := by
      rw [Function.iterate_succ_apply', h0]
    rw [h0, h1, hb0, hb1]
    decide
  · -- j odd: pick i so j + 2*i = p * (j + 1) + 1
    have hge : j ≤ p * (j + 1) + 1 := by
      calc j ≤ 1 * (j + 1) := by omega
        _ ≤ p * (j + 1) := Nat.mul_le_mul_right (j + 1) (by omega)
        _ ≤ p * (j + 1) + 1 := by omega
    let i := (p * (j + 1) + 1 - j) / 2
    refine ⟨i, ?_⟩
    have hsum : j + 2 * i = p * (j + 1) + 1 := by omega
    have h0 : (CLG 7)^[j + 2 * i] n = CLG 7 n := by
      rw [hsum, Function.iterate_succ_apply', (oddCount_period_mul hper (j + 1)).1]
    have h1 : (CLG 7)^[j + 2 * i + 1] n = (CLG 7)^[2] n := by
      rw [Function.iterate_succ_apply', h0]
      rfl
    rw [h0, h1, hb1, hb2]
    decide
