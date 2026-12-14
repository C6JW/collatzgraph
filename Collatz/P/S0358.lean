import Collatz.S.S0358
import Collatz.P.S0125
import Mathlib.Algebra.Polynomial.Derivative

namespace Collatz.P.S0358Aux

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

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma poly_surj_aux : ∀ d (p : R), (∀ i, d ≤ i → p.coeff i = 0) → ∃ g : ℕ, poly g = p
  | 0, p, hp => by
    refine ⟨0, ?_⟩
    rw [poly_zero]
    ext i
    simp [hp i (Nat.zero_le i)]
  | d + 1, p, hp => by
    let q : R := ∑ i ∈ Finset.range d, C (p.coeff (i + 1)) * X ^ i
    have hq_coeff : ∀ i, q.coeff i = if i < d then p.coeff (i + 1) else 0 := by
      intro i
      rw [show q = ∑ j ∈ Finset.range d, C (p.coeff (j + 1)) * X ^ j from rfl, coeff_finset_sum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hi : i < d
      · rw [ite_eq_left hi]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
      · rw [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro j hj
        have hjd : j < d := Finset.mem_range.mp hj
        have : i ≠ j := by omega
        simp [this]
    have hq_zero : ∀ i, d ≤ i → q.coeff i = 0 := by
      intro i hi
      rw [hq_coeff i, ite_eq_right (by omega)]
    obtain ⟨g', hg'⟩ := poly_surj_aux d q hq_zero
    let b : ℕ := (p.coeff 0).val
    have hb_lt : b < 2 := ZMod.val_lt (p.coeff 0)
    have hb_cast : ((b + 2 * g' : ℕ) : ZMod 2) = p.coeff 0 := by
      rw [← cast_bit, show (b + 2 * g') % 2 = b by omega]
      exact ZMod.natCast_zmod_val (p.coeff 0)
    refine ⟨b + 2 * g', ?_⟩
    rw [expand (b + 2 * g'), show (b + 2 * g') / 2 = g' by omega, hg', hb_cast]
    ext i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, hq_coeff i]
      by_cases hi : i < d
      · simp [hi]
      · simp [hi, hp (i + 1) (by omega)]

private lemma poly_surj (p : R) : ∃ g : ℕ, poly g = p := by
  refine poly_surj_aux (p.natDegree + 1) p ?_
  intro i hi
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma sum_sq_char_two {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char (p := 2), ih]

private lemma zmod2_sq : ∀ c : ZMod 2, c ^ 2 = c := by decide

private lemma eq_sq_of_deriv_eq_zero (p : R) (hp : Polynomial.derivative p = 0) :
    ∃ A : R, p = A ^ 2 := by
  let A : R := ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff (2 * k)) * X ^ k
  refine ⟨A, ?_⟩
  have hA2 : A ^ 2 = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff (2 * k)) * X ^ (2 * k) := by
    simp only [A, sum_sq_char_two]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← map_pow, zmod2_sq, ← pow_mul, mul_comm k 2]
  rw [hA2]
  ext i
  rw [coeff_finset_sum]
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · let k := i / 2
    have hi : i = 2 * k := by omega
    rw [hi]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro j _ hjk
        have : 2 * k ≠ 2 * j := by omega
        simp [coeff_C_mul, coeff_X_pow, this]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hjd : j < p.natDegree + 1 := Finset.mem_range.mp hj
      have : 2 * k ≠ 2 * j := by omega
      simp [coeff_C_mul, coeff_X_pow, this]
  · let k := i / 2
    have hi : i = 2 * k + 1 := by omega
    have hcoeff : p.coeff i = 0 := by
      have h0 := congrArg (fun q : R => q.coeff (2 * k)) hp
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0
      have hcast : ((2 * k : ZMod 2) + 1) = 1 := by
        have h2k : ((2 * k : ℕ) : ZMod 2) = 0 := by
          rw [← cast_bit, show (2 * k) % 2 = 0 by omega]; rfl
        simpa [Nat.cast_mul] using congrArg (· + (1 : ZMod 2)) h2k
      rw [hi]
      simpa [hcast] using h0
    rw [hcoeff]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have : i ≠ 2 * j := by omega
    simp [coeff_C_mul, coeff_X_pow, this]

private noncomputable def deltaM (m : ℕ) (P : R) : R :=
  Polynomial.derivative ((poly m + X) * P)

private lemma two_step_even {m n : ℕ} (h0 : n % 2 = 0) (h1 : CLG m n % 2 = 0) :
    X ^ 2 * deltaM m (poly ((CLG m)^[2] n)) = deltaM m (poly n) := by
  have he1 : X * poly (CLG m n) = poly n := step_even h0
  have he2 : X * poly ((CLG m)^[2] n) = poly (CLG m n) := by
    simpa [Function.iterate_succ_apply'] using step_even (m := m) h1
  have hP : X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) = (poly m + X) * poly n := by
    calc
      X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n))
          = (poly m + X) * (X * (X * poly ((CLG m)^[2] n))) := by ring
      _ = (poly m + X) * (X * poly (CLG m n)) := by rw [he2]
      _ = (poly m + X) * poly n := by rw [he1]
  have h := congrArg Polynomial.derivative hP
  rw [Polynomial.derivative_mul, deriv_sq, zero_mul, zero_add] at h
  exact h

private lemma two_step_odd {m n : ℕ} (hm : m % 2 = 1) (h0 : n % 2 = 1) (h1 : CLG m n % 2 = 1) :
    X ^ 2 * deltaM m (poly ((CLG m)^[2] n)) = (poly m) ^ 2 * deltaM m (poly n) := by
  have ho1 : X * poly (CLG m n) = poly m * poly n + 1 := step_odd hm h0
  have ho2 : X * poly ((CLG m)^[2] n) = poly m * poly (CLG m n) + 1 := by
    simpa [Function.iterate_succ_apply'] using step_odd hm h1
  have hP : X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) =
      (poly m) ^ 2 * ((poly m + X) * poly n) + (poly m + X) ^ 2 := by
    calc
      X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n))
          = (poly m + X) * (X * (X * poly ((CLG m)^[2] n))) := by ring
      _ = (poly m + X) * (X * (poly m * poly (CLG m n) + 1)) := by rw [ho2]
      _ = (poly m + X) * (poly m * (X * poly (CLG m n)) + X) := by ring
      _ = (poly m + X) * (poly m * (poly m * poly n + 1) + X) := by rw [ho1]
      _ = (poly m) ^ 2 * ((poly m + X) * poly n) + (poly m + X) ^ 2 := by ring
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

private lemma pow_X_dvd_deltaM {m : ℕ} (hm : m % 2 = 1) :
    ∀ k n : ℕ, (∀ i : ℕ, (CLG m)^[2 * i] n % 2 = (CLG m)^[2 * i + 1] n % 2) →
      X ^ (2 * k) ∣ deltaM m (poly n)
  | 0, _, _ => one_dvd _
  | k + 1, n, hd => by
    have h01 : n % 2 = CLG m n % 2 := by simpa using hd 0
    have hd2 : ∀ i : ℕ, (CLG m)^[2 * i] ((CLG m)^[2] n) % 2 =
        (CLG m)^[2 * i + 1] ((CLG m)^[2] n) % 2 := by
      intro i
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      have h := hd (i + 1)
      simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
        show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using h
    have ih := pow_X_dvd_deltaM hm k ((CLG m)^[2] n) hd2
    have hmul : X ^ (2 * (k + 1)) ∣ X ^ 2 * deltaM m (poly ((CLG m)^[2] n)) := by
      obtain ⟨H, hH⟩ := ih
      refine ⟨H, ?_⟩
      rw [hH, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have he1 : CLG m n % 2 = 0 := by omega
      rwa [two_step_even he he1] at hmul
    · have ho1 : CLG m n % 2 = 1 := by omega
      rw [two_step_odd hm ho ho1] at hmul
      have hF : ((poly m) ^ 2).coeff 0 = 1 := by
        rw [pow_two, Polynomial.mul_coeff_zero, coeff_zero, bit_one hm, mul_one]
      exact pow_X_dvd_of_mul hF (2 * (k + 1)) (deltaM m (poly n)) hmul

private lemma deltaM_eq_zero_of_doubled {m n : ℕ} (hm : m % 2 = 1)
    (hd : ∀ i : ℕ, (CLG m)^[2 * i] n % 2 = (CLG m)^[2 * i + 1] n % 2) :
    deltaM m (poly n) = 0 := by
  by_contra hne
  let k := (deltaM m (poly n)).natDegree + 1
  obtain ⟨H, hH⟩ := pow_X_dvd_deltaM hm k n hd
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hH
    exact hne hH
  have hX_ne : (X ^ (2 * k) : R) ≠ 0 := pow_ne_zero _ (Polynomial.X_ne_zero (R := ZMod 2))
  have hdeg := congrArg Polynomial.natDegree hH
  rw [Polynomial.natDegree_mul hX_ne hH_ne, Polynomial.natDegree_X_pow] at hdeg
  omega

private lemma step_eq_of_deltaM_eq_zero {m n : ℕ} (hm : m % 2 = 1)
    (h : deltaM m (poly n) = 0) : n % 2 = CLG m n % 2 := by
  have hc1 : ((poly m + X) * poly n).coeff 1 = 0 := by
    have h0 := congrArg (fun q : R => q.coeff 0) h
    rw [deltaM, Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0
    simpa using h0
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hstep : (poly m + X) * poly n = X * ((poly m + X) * poly (CLG m n)) := by
      rw [← step_even (m := m) he]; ring
    rw [hstep, Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
      S0125Aux.coeff_zero, bit_one hm, Polynomial.coeff_X_zero, add_zero, one_mul, S0125Aux.coeff_zero] at hc1
    have h1 : CLG m n % 2 = 0 := parity_eq (b := 0) (by simpa using hc1)
    omega
  · have hstep : (poly m + X) * poly n = X * (poly (CLG m n) + poly n) + 1 := by
      have hs := step_odd hm ho
      have h1 : poly m * poly n = X * poly (CLG m n) + 1 := by
        calc
          poly m * poly n = (poly m * poly n + 1) + 1 := by
            rw [add_assoc, char_two_add_self, add_zero]
          _ = X * poly (CLG m n) + 1 := by rw [← hs]
      calc
        (poly m + X) * poly n = poly m * poly n + X * poly n := by ring
        _ = (X * poly (CLG m n) + 1) + X * poly n := by rw [h1]
        _ = X * (poly (CLG m n) + poly n) + 1 := by ring
    rw [hstep, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_one,
      ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero, Polynomial.coeff_add,
      S0125Aux.coeff_zero, S0125Aux.coeff_zero] at hc1
    have h1 : (n : ZMod 2) = (CLG m n : ZMod 2) := by
      have h2 := congrArg (· + (n : ZMod 2)) hc1
      have hnn : (n : ZMod 2) + (n : ZMod 2) = 0 := by
        have := congrArg (fun p : R => p.coeff 0) (char_two_add_self (poly n))
        simpa [coeff_zero] using this
      simpa [add_assoc, hnn] using h2.symm
    exact parity_eq h1

private lemma deltaM_two_step_eq_zero {m n : ℕ} (hm : m % 2 = 1)
    (h : deltaM m (poly n) = 0) : deltaM m (poly ((CLG m)^[2] n)) = 0 := by
  have heq := step_eq_of_deltaM_eq_zero hm h
  have hX2 : (X ^ 2 : R) ≠ 0 := pow_ne_zero 2 (Polynomial.X_ne_zero (R := ZMod 2))
  apply mul_left_cancel₀ hX2
  rw [mul_zero]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [two_step_even he (by omega), h]
  · rw [two_step_odd hm ho (by omega), h, mul_zero]

private lemma doubled_of_deltaM_eq_zero {m : ℕ} (hm : m % 2 = 1) :
    ∀ i n : ℕ, deltaM m (poly n) = 0 →
      (CLG m)^[2 * i] n % 2 = (CLG m)^[2 * i + 1] n % 2
  | 0, n, h => by simpa using step_eq_of_deltaM_eq_zero hm h
  | i + 1, n, h => by
    have h2 := deltaM_two_step_eq_zero hm h
    have ih := doubled_of_deltaM_eq_zero hm i ((CLG m)^[2] n) h2
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at ih
    simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
      show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using ih

end Collatz.P.S0358Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0358Aux in
theorem Collatz.P.S0358 : Collatz.S.S0358 := by
  intro m n hm
  constructor
  · intro hd
    have hdelta : deltaM m (poly n) = 0 := deltaM_eq_zero_of_doubled hm hd
    obtain ⟨A, hA⟩ := eq_sq_of_deriv_eq_zero ((poly m + X) * poly n) hdelta
    obtain ⟨a, ha⟩ := poly_surj A
    refine ⟨a, m ^^^ 2, ?_, ?_⟩
    · intro h0
      have hxor := poly_xor m 2
      rw [h0, poly_zero, poly_two] at hxor
      have hc := congrArg (fun p : R => p.coeff 0) hxor
      simp [S0125Aux.coeff_zero, bit_one hm] at hc
    · apply poly_inj
      rw [poly_mul, poly_mul, poly_mul, poly_mul, poly_xor, poly_two, ha]
      calc
        poly n * ((poly m + X) * (poly m + X))
            = (poly m + X) * ((poly m + X) * poly n) := by ring
        _ = (poly m + X) * A ^ 2 := by rw [hA]
        _ = (poly m + X) * (A * A) := by rw [pow_two]
  · rintro ⟨a, b, hb, hmul⟩
    have hpoly : poly n * (poly b) ^ 2 = (poly m + X) * (poly a) ^ 2 := by
      have hp := congrArg poly hmul
      simpa [poly_mul, poly_xor, poly_two, pow_two] using hp
    have hmul2 : ((poly m + X) * poly n) * (poly b) ^ 2 = ((poly m + X) * poly a) ^ 2 := by
      calc
        ((poly m + X) * poly n) * (poly b) ^ 2
            = (poly m + X) * (poly n * (poly b) ^ 2) := by ring
        _ = (poly m + X) * ((poly m + X) * (poly a) ^ 2) := by rw [hpoly]
        _ = ((poly m + X) * poly a) ^ 2 := by ring
    have hd := congrArg Polynomial.derivative hmul2
    rw [Polynomial.derivative_mul, deriv_sq, mul_zero, add_zero, deriv_sq] at hd
    have hb0 : poly b ≠ 0 := by
      intro h0
      exact hb (poly_inj (h0.trans poly_zero.symm))
    have hdelta : deltaM m (poly n) = 0 := by
      exact mul_right_cancel₀ (pow_ne_zero 2 hb0) (by simpa [deltaM] using hd)
    intro i
    exact doubled_of_deltaM_eq_zero hm i n hdelta
