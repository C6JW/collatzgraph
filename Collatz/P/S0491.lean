import Collatz.S.S0491
import Collatz.P.S0125

namespace Collatz.P.S0491Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.StretchCL Collatz.P.S0125Aux

private lemma poly_pow_two_mul (k n : ℕ) : poly (2 ^ k * n) = X ^ k * poly n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, poly_double, ih, pow_succ', mul_assoc]

private lemma poly_pow_two (k : ℕ) : poly (2 ^ k) = X ^ k := by
  simpa using poly_pow_two_mul k 1

private lemma poly_bit_add_pow_two {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    poly (a % 2 + 2 ^ k * b) = C (a : ZMod 2) + X ^ k * poly b := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [S0125Aux.expand]
  have hmod : (a % 2 + 2 ^ (k' + 1) * b) % 2 = a % 2 := by
    rw [pow_succ', mul_assoc]
    omega
  have hdiv : (a % 2 + 2 ^ (k' + 1) * b) / 2 = 2 ^ k' * b := by
    rw [pow_succ', mul_assoc]
    omega
  have hc : ((a % 2 + 2 ^ (k' + 1) * b : ℕ) : ZMod 2) = (a : ZMod 2) := by
    rw [← cast_bit, hmod, cast_bit]
  rw [hc, hdiv, poly_pow_two_mul, pow_succ', mul_assoc]

private lemma poly_spreadAux (f k g : ℕ) (hk : 1 ≤ k) (hg : g ≤ f) :
    poly (spreadAux f k g) = (poly g).comp (X ^ k) := by
  induction f generalizing g with
  | zero =>
    have h : g = 0 := by omega
    subst h
    simp [spreadAux]
  | succ f ih =>
    rw [spreadAux, poly_bit_add_pow_two hk, ih (g / 2) (by omega)]
    conv_rhs => rw [S0125Aux.expand g]
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp]

lemma poly_spread {k : ℕ} (hk : 1 ≤ k) (g : ℕ) :
    poly (spread k g) = (poly g).comp (X ^ k) :=
  poly_spreadAux g k g hk le_rfl

private lemma poly_clPow (m j : ℕ) : poly (clPow m j) = (poly m) ^ j := by
  induction j with
  | zero => simp [clPow]
  | succ j ih =>
    rw [clPow, Function.iterate_succ_apply', poly_mul, ← clPow, ih, pow_succ']

private lemma poly_stretchMul_zero (m : ℕ) : poly (stretchMul m 0) = 0 := by
  simp [stretchMul]

private lemma poly_stretchMul_succ (m j : ℕ) :
    poly (stretchMul m (j + 1)) = poly m * poly (stretchMul m j) + X ^ j := by
  rw [stretchMul, poly_xor, poly_mul, poly_pow_two]

private lemma poly_stretchMul_dual (m j : ℕ) :
    poly (stretchMul m (j + 1)) = X * poly (stretchMul m j) + (poly m) ^ j := by
  induction j with
  | zero =>
    simp [poly_stretchMul_succ, poly_stretchMul_zero]
  | succ j ih =>
    conv_lhs => rw [poly_stretchMul_succ, ih]
    conv_rhs => rw [poly_stretchMul_succ]
    ring

private lemma poly_stretchMul_coeff_zero {m : ℕ} (hm : m % 2 = 1) {j : ℕ} (hj : 1 ≤ j) :
    (poly (stretchMul m j)).coeff 0 = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  induction r with
  | zero =>
    simp [poly_stretchMul_succ, poly_stretchMul_zero]
  | succ r ih =>
    rw [poly_stretchMul_succ, coeff_add, mul_coeff_zero, S0125Aux.coeff_zero, bit_one hm,
      one_mul, ih (by omega), coeff_X_pow, ite_eq_right (by omega), add_zero]

private lemma comp_X_pow_coeff_zero {k : ℕ} (hk : 1 ≤ k) (p : R) :
    (p.comp (X ^ k)).coeff 0 = p.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]

private lemma pow_coeff_zero (p : R) (j : ℕ) : (p ^ j).coeff 0 = (p.coeff 0) ^ j := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private lemma even_of_X_mul {n : ℕ} {q : R} (h : poly n = X * q) : n % 2 = 0 := by
  apply parity_eq (b := 0)
  simpa [S0125Aux.coeff_zero] using congrArg (fun p : R => p.coeff 0) h

private lemma odd_of_coeff_zero {n : ℕ} (h : (poly n).coeff 0 = 1) : n % 2 = 1 := by
  apply parity_eq (b := 1)
  simpa [S0125Aux.coeff_zero] using h

end Collatz.P.S0491Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.StretchCL Collatz.P.S0125Aux Collatz.P.S0491Aux in
theorem Collatz.P.S0491 : Collatz.S.S0491 := by
  intro k m m' g hk hm hpow
  set d := clMulG (stretchMul m k) (spread k g)
  set u := CLG m' g
  have hpowP : (poly m) ^ k = (poly m').comp (X ^ k) := by
    have h := congrArg poly hpow
    rwa [poly_clPow, poly_spread hk] at h
  have hm0 : (poly m).coeff 0 = 1 := by rw [S0125Aux.coeff_zero, bit_one hm]
  have hm' : m' % 2 = 1 := by
    apply odd_of_coeff_zero
    rw [← comp_X_pow_coeff_zero hk (poly m'), ← hpowP, pow_coeff_zero, hm0, one_pow]
  rcases Nat.mod_two_eq_zero_or_one g with hg | hg
  · have hgu : (poly g).comp (X ^ k) = X ^ k * (poly u).comp (X ^ k) := by
      have h := congrArg (fun p : R => p.comp (X ^ k)) (step_even (m := m') hg)
      simpa [u, Polynomial.mul_comp, Polynomial.X_comp] using h.symm
    have hinv : ∀ j : ℕ, j ≤ k →
        poly ((CLG m)^[j] d) = X ^ (k - j) * (poly (stretchMul m k) * (poly u).comp (X ^ k)) := by
      intro j hj
      induction j with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero, d, poly_mul, poly_spread hk, hgu]
        ring
      | succ j ih =>
        have hprev := ih (by omega)
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        have heven : (CLG m)^[j] d % 2 = 0 := by
          apply even_of_X_mul (q := X ^ (k - (j + 1)) * (poly (stretchMul m k) * (poly u).comp (X ^ k)))
          rw [hprev, hsub, pow_succ', mul_assoc]
        rw [Function.iterate_succ_apply']
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
        rw [step_even heven, hprev, hsub, pow_succ', mul_assoc]
    refine ⟨?_, ?_⟩
    · intro j hj
      have hprev := hinv j hj.le
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
      have heven : (CLG m)^[j] d % 2 = 0 := by
        apply even_of_X_mul (q := X ^ r * (poly (stretchMul m k) * (poly u).comp (X ^ k)))
        rw [hprev, hr, pow_succ', mul_assoc]
      omega
    · apply poly_inj
      have hk_eq := hinv k le_rfl
      simpa [Nat.sub_self, poly_mul, poly_spread hk, u] using hk_eq
  · have hgu : X ^ k * (poly u).comp (X ^ k) = (poly m) ^ k * (poly g).comp (X ^ k) + 1 := by
      have h := congrArg (fun p : R => p.comp (X ^ k)) (step_odd hm' hg)
      simpa [u, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp, hpowP] using h
    have hinv : ∀ j : ℕ, j ≤ k →
        poly ((CLG m)^[j] d) =
          (poly m) ^ j * poly (stretchMul m (k - j)) * (poly g).comp (X ^ k) +
            X ^ (k - j) * poly (stretchMul m j) * (poly u).comp (X ^ k) := by
      intro j hj
      induction j with
      | zero =>
        simp [d, poly_mul, poly_spread hk, poly_stretchMul_zero]
      | succ j ih =>
        have hprev := ih (by omega)
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        have hodd : (CLG m)^[j] d % 2 = 1 := by
          apply odd_of_coeff_zero
          rw [hprev, coeff_add, mul_coeff_zero, mul_coeff_zero, pow_coeff_zero, hm0, one_pow,
            one_mul, poly_stretchMul_coeff_zero hm (by omega), one_mul,
            comp_X_pow_coeff_zero hk, S0125Aux.coeff_zero, bit_one hg,
            mul_coeff_zero, mul_coeff_zero, coeff_X_pow, ite_eq_right (by omega),
            zero_mul, zero_mul, add_zero]
        rw [Function.iterate_succ_apply']
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
        rw [step_odd hm hodd, hprev]
        have hdual := poly_stretchMul_dual m (k - (j + 1))
        have hsucc := poly_stretchMul_succ m j
        have hmk : (poly m) * (poly m) ^ j * (poly m) ^ (k - (j + 1)) = (poly m) ^ k := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have hxk : (X : R) ^ k = (X : R) ^ (k - (j + 1)) * (X : R) ^ (j + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc poly m * ((poly m) ^ j * poly (stretchMul m (k - j)) * (poly g).comp (X ^ k) +
                X ^ (k - j) * poly (stretchMul m j) * (poly u).comp (X ^ k)) + 1
            = poly m * ((poly m) ^ j * (X * poly (stretchMul m (k - (j + 1))) + (poly m) ^ (k - (j + 1))) *
                (poly g).comp (X ^ k) +
                (X * X ^ (k - (j + 1))) * poly (stretchMul m j) * (poly u).comp (X ^ k)) + 1 := by
              rw [hsub, hdual, pow_succ']
          _ = X * ((poly m) ^ (j + 1) * poly (stretchMul m (k - (j + 1))) * (poly g).comp (X ^ k)) +
              ((poly m) ^ k * (poly g).comp (X ^ k) + 1) +
              X * X ^ (k - (j + 1)) * (poly m * poly (stretchMul m j)) * (poly u).comp (X ^ k) := by
              rw [← hmk]
              ring
          _ = X * ((poly m) ^ (j + 1) * poly (stretchMul m (k - (j + 1))) * (poly g).comp (X ^ k)) +
              X ^ k * (poly u).comp (X ^ k) +
              X * X ^ (k - (j + 1)) * (poly m * poly (stretchMul m j)) * (poly u).comp (X ^ k) := by
              rw [← hgu]
          _ = X * ((poly m) ^ (j + 1) * poly (stretchMul m (k - (j + 1))) * (poly g).comp (X ^ k) +
              X ^ (k - (j + 1)) * (poly m * poly (stretchMul m j) + X ^ j) * (poly u).comp (X ^ k)) := by
              rw [hxk, pow_succ']
              ring
          _ = X * ((poly m) ^ (j + 1) * poly (stretchMul m (k - (j + 1))) * (poly g).comp (X ^ k) +
              X ^ (k - (j + 1)) * poly (stretchMul m (j + 1)) * (poly u).comp (X ^ k)) := by
              rw [← hsucc]
    refine ⟨?_, ?_⟩
    · intro j hj
      have hprev := hinv j hj.le
      have hodd : (CLG m)^[j] d % 2 = 1 := by
        apply odd_of_coeff_zero
        rw [hprev, coeff_add, mul_coeff_zero, mul_coeff_zero, pow_coeff_zero, hm0, one_pow,
          one_mul, poly_stretchMul_coeff_zero hm (by omega), one_mul,
          comp_X_pow_coeff_zero hk, S0125Aux.coeff_zero, bit_one hg,
          mul_coeff_zero, mul_coeff_zero, coeff_X_pow, ite_eq_right (by omega),
          zero_mul, zero_mul, add_zero]
      omega
    · apply poly_inj
      have hk_eq := hinv k le_rfl
      simpa [Nat.sub_self, poly_stretchMul_zero, poly_mul, poly_spread hk, u] using hk_eq
