import Collatz.S.S0359
import Collatz.P.S0125
import Collatz.P.S0128
import Mathlib.Algebra.Polynomial.Derivative

namespace Collatz.P.S0359Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux

private lemma char_two_add_self (p : R) : p + p = 0 := by
  have h : (2 : R) = 0 := by
    change ((2 : ℕ) : R) = 0
    rw [← map_natCast C 2]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  calc
    p + p = (2 : R) * p := by ring
    _ = 0 := by rw [h, zero_mul]

private lemma deriv_sq (p : R) : Polynomial.derivative (p ^ 2) = 0 := by
  rw [pow_two, Polynomial.derivative_mul, mul_comm p, char_two_add_self]

private lemma deriv_sq_mul (p q : R) :
    Polynomial.derivative (p ^ 2 * q) = p ^ 2 * Polynomial.derivative q := by
  rw [Polynomial.derivative_mul, deriv_sq, zero_mul, zero_add]

private noncomputable def delta5 (P : R) : R :=
  Polynomial.derivative ((poly 5 + X) * P)

private lemma two_step_even {n : ℕ} (h0 : n % 2 = 0) (h1 : CLG 5 n % 2 = 0) :
    X ^ 2 * delta5 (poly ((CLG 5)^[2] n)) = delta5 (poly n) := by
  have he1 : X * poly (CLG 5 n) = poly n := step_even h0
  have he2 : X * poly ((CLG 5)^[2] n) = poly (CLG 5 n) := by
    simpa [Function.iterate_succ_apply'] using step_even (m := 5) h1
  have hP : X ^ 2 * ((poly 5 + X) * poly ((CLG 5)^[2] n)) = (poly 5 + X) * poly n := by
    calc
      X ^ 2 * ((poly 5 + X) * poly ((CLG 5)^[2] n))
          = (poly 5 + X) * (X * (X * poly ((CLG 5)^[2] n))) := by ring
      _ = (poly 5 + X) * (X * poly (CLG 5 n)) := by rw [he2]
      _ = (poly 5 + X) * poly n := by rw [he1]
  have h := congrArg Polynomial.derivative hP
  rw [Polynomial.derivative_mul, deriv_sq, zero_mul, zero_add] at h
  exact h

private lemma two_step_odd {n : ℕ} (h0 : n % 2 = 1) (h1 : CLG 5 n % 2 = 1) :
    X ^ 2 * delta5 (poly ((CLG 5)^[2] n)) = (poly 5) ^ 2 * delta5 (poly n) := by
  have hm : 5 % 2 = 1 := by decide
  have ho1 : X * poly (CLG 5 n) = poly 5 * poly n + 1 := step_odd hm h0
  have ho2 : X * poly ((CLG 5)^[2] n) = poly 5 * poly (CLG 5 n) + 1 := by
    simpa [Function.iterate_succ_apply'] using step_odd hm h1
  have hP : X ^ 2 * ((poly 5 + X) * poly ((CLG 5)^[2] n)) =
      (poly 5) ^ 2 * ((poly 5 + X) * poly n) + (poly 5 + X) ^ 2 := by
    calc
      X ^ 2 * ((poly 5 + X) * poly ((CLG 5)^[2] n))
          = (poly 5 + X) * (X * (X * poly ((CLG 5)^[2] n))) := by ring
      _ = (poly 5 + X) * (X * (poly 5 * poly (CLG 5 n) + 1)) := by rw [ho2]
      _ = (poly 5 + X) * (poly 5 * (X * poly (CLG 5 n)) + X) := by ring
      _ = (poly 5 + X) * (poly 5 * (poly 5 * poly n + 1) + X) := by rw [ho1]
      _ = (poly 5) ^ 2 * ((poly 5 + X) * poly n) + (poly 5 + X) ^ 2 := by ring
  have h := congrArg Polynomial.derivative hP
  rw [deriv_sq_mul, Polynomial.derivative_add, deriv_sq_mul, deriv_sq, add_zero] at h
  exact h

private lemma X_dvd_of_coeff_zero {Q : R} (h : Q.coeff 0 = 0) : X ∣ Q := by
  rw [Polynomial.X_dvd_iff]
  exact h

private lemma pow_X_dvd_of_mul {F : R} (hF : F.coeff 0 = 1) :
    ∀ k (Q : R), X ^ k ∣ F * Q → X ^ k ∣ Q
  | 0, _, _ => one_dvd _
  | k + 1, Q, h => by
    have hX : X ∣ F * Q := dvd_trans (dvd_pow_self X (Nat.succ_ne_zero k)) h
    have h0 : (F * Q).coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX
    rw [Polynomial.mul_coeff_zero, hF, one_mul] at h0
    obtain ⟨Q', hQ'⟩ := X_dvd_of_coeff_zero h0
    have hm : X ^ k ∣ F * Q' := by
      obtain ⟨H, hH⟩ := h
      refine ⟨H, ?_⟩
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      calc
        X * (F * Q') = F * (X * Q') := by ring
        _ = F * Q := by rw [← hQ']
        _ = X ^ (k + 1) * H := hH
        _ = X * (X ^ k * H) := by rw [pow_succ']; ring
    obtain ⟨K, hK⟩ := pow_X_dvd_of_mul hF k Q' hm
    refine ⟨K, ?_⟩
    rw [hQ', hK, pow_succ', mul_assoc]

private lemma pow_X_dvd_delta5_fin :
    ∀ k n : ℕ, (∀ i < k, (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2) →
      X ^ (2 * k) ∣ delta5 (poly n)
  | 0, _, _ => one_dvd _
  | k + 1, n, hd => by
    have h01 : n % 2 = CLG 5 n % 2 := by simpa using hd 0 (Nat.zero_lt_succ k)
    have hd2 : ∀ i < k, (CLG 5)^[2 * i] ((CLG 5)^[2] n) % 2 =
        (CLG 5)^[2 * i + 1] ((CLG 5)^[2] n) % 2 := by
      intro i hi
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      have h := hd (i + 1) (by omega)
      simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
        show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using h
    have ih := pow_X_dvd_delta5_fin k ((CLG 5)^[2] n) hd2
    have hmul : X ^ (2 * (k + 1)) ∣ X ^ 2 * delta5 (poly ((CLG 5)^[2] n)) := by
      obtain ⟨H, hH⟩ := ih
      refine ⟨H, ?_⟩
      rw [hH, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have he1 : CLG 5 n % 2 = 0 := by omega
      rwa [two_step_even he he1] at hmul
    · have ho1 : CLG 5 n % 2 = 1 := by omega
      rw [two_step_odd ho ho1] at hmul
      have hF : ((poly 5) ^ 2).coeff 0 = 1 := by
        rw [pow_two, Polynomial.mul_coeff_zero, coeff_zero, bit_one (by decide), mul_one]
      exact pow_X_dvd_of_mul hF (2 * (k + 1)) (delta5 (poly n)) hmul

private lemma two_pow_natDegree_le : ∀ n : ℕ, n ≠ 0 → 2 ^ (poly n).natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      simp
    · have hhalf : n / 2 ≠ 0 := by omega
      have hih := ih (n / 2) (by omega) hhalf
      have hne : poly (n / 2) ≠ 0 := by
        intro h0
        exact hhalf (poly_inj (h0.trans poly_zero.symm))
      have hXne : (X : R) ≠ 0 := Polynomial.X_ne_zero
      have hdeg_mul : (X * poly (n / 2)).natDegree = (poly (n / 2)).natDegree + 1 := by
        rw [Polynomial.natDegree_mul hXne hne, Polynomial.natDegree_X, add_comm]
      have hdeg_lt : (C (n : ZMod 2)).natDegree < (X * poly (n / 2)).natDegree := by
        rw [Polynomial.natDegree_C, hdeg_mul]
        omega
      have hdeg : (poly n).natDegree = (poly (n / 2)).natDegree + 1 := by
        rw [expand n, Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, hdeg_mul]
      rw [hdeg, pow_succ]
      omega

private lemma natDegree_poly5_add_X : (poly 5 + X).natDegree = 2 := by
  have h5 : poly 5 + X = X ^ 2 + X + 1 := by
    rw [Collatz.P.S0128Aux.poly_five]; ring
  rw [h5]
  have h1 : (X + 1 : R).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have h2 : (X ^ 2 : R).natDegree = 2 := by simp
  have hlt : (X + 1 : R).natDegree < (X ^ 2 : R).natDegree := by omega
  rw [show (X ^ 2 + X + 1 : R) = X ^ 2 + (X + 1) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h2]

private lemma natDegree_delta5_le (P : R) : (delta5 P).natDegree ≤ P.natDegree + 1 := by
  unfold delta5
  have h1 : (Polynomial.derivative ((poly 5 + X) * P)).natDegree ≤
      ((poly 5 + X) * P).natDegree - 1 := Polynomial.natDegree_derivative_le ((poly 5 + X) * P)
  have h2 : ((poly 5 + X) * P).natDegree ≤ (poly 5 + X).natDegree + P.natDegree :=
    Polynomial.natDegree_mul_le
  rw [natDegree_poly5_add_X] at h2
  omega

private lemma step_eq_of_delta5_eq_zero {n : ℕ} (h : delta5 (poly n) = 0) :
    n % 2 = CLG 5 n % 2 := by
  have hm : 5 % 2 = 1 := by decide
  have hc1 : ((poly 5 + X) * poly n).coeff 1 = 0 := by
    have h0 := congrArg (fun q : R => q.coeff 0) h
    rw [delta5, Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0
    simpa using h0
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hstep : (poly 5 + X) * poly n = X * ((poly 5 + X) * poly (CLG 5 n)) := by
      rw [← step_even (m := 5) he]; ring
    rw [hstep, Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
      S0125Aux.coeff_zero, bit_one hm, Polynomial.coeff_X_zero, add_zero, one_mul, S0125Aux.coeff_zero] at hc1
    have h1 : CLG 5 n % 2 = 0 := parity_eq (b := 0) (by simpa using hc1)
    omega
  · have hstep : (poly 5 + X) * poly n = X * (poly (CLG 5 n) + poly n) + 1 := by
      have hs := step_odd hm ho
      have h1 : poly 5 * poly n = X * poly (CLG 5 n) + 1 := by
        calc
          poly 5 * poly n = (poly 5 * poly n + 1) + 1 := by
            rw [add_assoc, char_two_add_self, add_zero]
          _ = X * poly (CLG 5 n) + 1 := by rw [← hs]
      calc
        (poly 5 + X) * poly n = poly 5 * poly n + X * poly n := by ring
        _ = (X * poly (CLG 5 n) + 1) + X * poly n := by rw [h1]
        _ = X * (poly (CLG 5 n) + poly n) + 1 := by ring
    rw [hstep, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_one,
      ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero, Polynomial.coeff_add,
      S0125Aux.coeff_zero, S0125Aux.coeff_zero] at hc1
    have h1 : (n : ZMod 2) = (CLG 5 n : ZMod 2) := by
      have h2 := congrArg (· + (n : ZMod 2)) hc1
      have hnn : (n : ZMod 2) + (n : ZMod 2) = 0 := by
        have := congrArg (fun p : R => p.coeff 0) (char_two_add_self (poly n))
        simpa [coeff_zero] using this
      simpa [add_assoc, hnn] using h2.symm
    exact parity_eq h1

private lemma delta5_two_step_eq_zero {n : ℕ} (h : delta5 (poly n) = 0) :
    delta5 (poly ((CLG 5)^[2] n)) = 0 := by
  have heq := step_eq_of_delta5_eq_zero h
  have hX2 : (X ^ 2 : R) ≠ 0 := pow_ne_zero 2 (Polynomial.X_ne_zero (R := ZMod 2))
  apply mul_left_cancel₀ hX2
  rw [mul_zero]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [two_step_even he (by omega), h]
  · rw [two_step_odd ho (by omega), h, mul_zero]

private lemma doubled_of_delta5_eq_zero :
    ∀ i n : ℕ, delta5 (poly n) = 0 →
      (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2
  | 0, n, h => by simpa using step_eq_of_delta5_eq_zero h
  | i + 1, n, h => by
    have h2 := delta5_two_step_eq_zero h
    have ih := doubled_of_delta5_eq_zero i ((CLG 5)^[2] n) h2
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at ih
    simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
      show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using ih

private lemma clg5_zero_iter (k : ℕ) : (CLG 5)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [CLG]

end Collatz.P.S0359Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0359Aux in
theorem Collatz.P.S0359 : Collatz.S.S0359 := by
  intro n hbound
  by_cases hn : n = 0
  · subst hn
    intro i
    rw [clg5_zero_iter, clg5_zero_iter]
  · let d := (poly n).natDegree
    let k := (d + 1) / 2 + 1
    have hfin : ∀ i < k, (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2 := by
      intro i hi
      apply hbound i
      have h2i : 2 * i ≤ d + 1 := by omega
      have hpow : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hle1 : 2 ^ (2 * i) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) h2i
      have hle2 : 2 ^ d ≤ n := two_pow_natDegree_le n hn
      rw [hpow]
      calc
        2 ^ (2 * i) ≤ 2 ^ (d + 1) := hle1
        _ = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        _ ≤ 2 * n := by omega
    have hdvd : X ^ (2 * k) ∣ delta5 (poly n) := pow_X_dvd_delta5_fin k n hfin
    have hdelta : delta5 (poly n) = 0 := by
      by_contra hne
      obtain ⟨H, hH⟩ := hdvd
      have hH_ne : H ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hH
        exact hne hH
      have hX_ne : (X ^ (2 * k) : R) ≠ 0 := pow_ne_zero _ (Polynomial.X_ne_zero (R := ZMod 2))
      have hdeg := congrArg Polynomial.natDegree hH
      rw [Polynomial.natDegree_mul hX_ne hH_ne, Polynomial.natDegree_X_pow] at hdeg
      have hdeg_le : (delta5 (poly n)).natDegree ≤ d + 1 := natDegree_delta5_le (poly n)
      omega
    intro i
    exact doubled_of_delta5_eq_zero i n hdelta
