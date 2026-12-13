import Collatz.S.S0231
import Collatz.P.S0125
import Collatz.P.S0128
import Mathlib.Algebra.Polynomial.Derivative

namespace Collatz.P.S0231Aux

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

private lemma derivative_eq_sq (p : R) : ∃ G : R, Polynomial.derivative p = G ^ 2 := by
  let q := Polynomial.derivative p
  let G : R := ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff (2 * k)) * X ^ k
  refine ⟨G, ?_⟩
  have hG2 : G ^ 2 = ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff (2 * k)) * X ^ (2 * k) := by
    simp only [G, sum_sq_char_two]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← map_pow, zmod2_sq, ← pow_mul, mul_comm k 2]
  rw [hG2]
  ext i
  rw [coeff_finset_sum]
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · let k := i / 2
    have hi : i = 2 * k := by omega
    rw [hi]
    by_cases hk : k < q.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [coeff_C_mul, coeff_X_pow]; rfl
      · intro j _ hjk
        have : 2 * k ≠ 2 * j := by omega
        simp [coeff_C_mul, coeff_X_pow, this]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    · dsimp only [q] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hjd : j < (Polynomial.derivative p).natDegree + 1 := Finset.mem_range.mp hj
      have : 2 * k ≠ 2 * j := by omega
      simp [coeff_C_mul, coeff_X_pow, this]
  · have hq0 : q.coeff i = 0 := by
      simp only [q, Polynomial.coeff_derivative]
      have hcast : ((i : ZMod 2) + 1) = 0 := by
        rw [← Nat.cast_succ, ← cast_bit]
        have : (i + 1) % 2 = 0 := by omega
        rw [this]; rfl
      rw [hcast, mul_zero]
    rw [hq0]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have : i ≠ 2 * j := by omega
    simp [coeff_C_mul, coeff_X_pow, this]

private noncomputable def delta (P : R) : R :=
  P + (X ^ 2 + X + 1) * Polynomial.derivative P

private lemma deriv_X_sq : Polynomial.derivative (X ^ 2 : R) = 0 := by
  rw [pow_two, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_one,
    char_two_add_self]

private lemma deriv_X_four : Polynomial.derivative (X ^ 4 : R) = 0 := by
  rw [show (X ^ 4 : R) = X ^ 2 * X ^ 2 by ring, Polynomial.derivative_mul, deriv_X_sq,
    zero_mul, mul_zero, add_zero]

private lemma deriv_quad : Polynomial.derivative (X ^ 2 + X + 1 : R) = 1 := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, deriv_X_sq,
    Polynomial.derivative_X, Polynomial.derivative_one, zero_add, add_zero]

private lemma two_step_even {n : ℕ} (h0 : n % 2 = 0) (h1 : CLG 5 n % 2 = 0) :
    X ^ 2 * delta (poly ((CLG 5)^[2] n)) = delta (poly n) := by
  have he1 : X * poly (CLG 5 n) = poly n := step_even h0
  have he2 : X * poly ((CLG 5)^[2] n) = poly (CLG 5 n) := by
    simpa [Function.iterate_succ_apply'] using step_even (m := 5) h1
  have hP : X ^ 2 * poly ((CLG 5)^[2] n) = poly n := by
    calc
      X ^ 2 * poly ((CLG 5)^[2] n) = X * (X * poly ((CLG 5)^[2] n)) := by ring
      _ = X * poly (CLG 5 n) := by rw [he2]
      _ = poly n := he1
  have hD : X ^ 2 * Polynomial.derivative (poly ((CLG 5)^[2] n)) =
      Polynomial.derivative (poly n) := by
    have h := congrArg Polynomial.derivative hP
    rw [Polynomial.derivative_mul, deriv_X_sq, zero_mul, zero_add] at h
    exact h
  unfold delta
  calc
    X ^ 2 * (poly ((CLG 5)^[2] n) + (X ^ 2 + X + 1) * Polynomial.derivative (poly ((CLG 5)^[2] n)))
        = X ^ 2 * poly ((CLG 5)^[2] n) +
          (X ^ 2 + X + 1) * (X ^ 2 * Polynomial.derivative (poly ((CLG 5)^[2] n))) := by ring
    _ = poly n + (X ^ 2 + X + 1) * Polynomial.derivative (poly n) := by rw [hP, hD]

private lemma two_step_odd {n : ℕ} (h0 : n % 2 = 1) (h1 : CLG 5 n % 2 = 1) :
    X ^ 2 * delta (poly ((CLG 5)^[2] n)) = (1 + X ^ 4) * delta (poly n) := by
  have h5 : poly 5 = 1 + X ^ 2 := Collatz.P.S0128Aux.poly_five
  have ho1 : X * poly (CLG 5 n) = (1 + X ^ 2) * poly n + 1 := by
    simpa [h5] using step_odd (m := 5) (by decide) h0
  have ho2 : X * poly ((CLG 5)^[2] n) = (1 + X ^ 2) * poly (CLG 5 n) + 1 := by
    simpa [h5, Function.iterate_succ_apply'] using step_odd (m := 5) (by decide) h1
  have hsq : (1 + X ^ 2 : R) ^ 2 = 1 + X ^ 4 := by
    rw [add_pow_char (p := 2), one_pow, ← pow_mul]
  have hP : X ^ 2 * poly ((CLG 5)^[2] n) = (1 + X ^ 4) * poly n + (X ^ 2 + X + 1) := by
    calc
      X ^ 2 * poly ((CLG 5)^[2] n) = X * (X * poly ((CLG 5)^[2] n)) := by ring
      _ = X * ((1 + X ^ 2) * poly (CLG 5 n) + 1) := by rw [ho2]
      _ = (1 + X ^ 2) * (X * poly (CLG 5 n)) + X := by ring
      _ = (1 + X ^ 2) * ((1 + X ^ 2) * poly n + 1) + X := by rw [ho1]
      _ = (1 + X ^ 2) ^ 2 * poly n + (X ^ 2 + X + 1) := by ring
      _ = (1 + X ^ 4) * poly n + (X ^ 2 + X + 1) := by rw [hsq]
  have hD : X ^ 2 * Polynomial.derivative (poly ((CLG 5)^[2] n)) =
      (1 + X ^ 4) * Polynomial.derivative (poly n) + 1 := by
    have h := congrArg Polynomial.derivative hP
    rw [Polynomial.derivative_mul, deriv_X_sq, zero_mul, zero_add,
      Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_one, deriv_X_four,
      zero_add, zero_mul, zero_add, deriv_quad] at h
    exact h
  unfold delta
  calc
    X ^ 2 * (poly ((CLG 5)^[2] n) + (X ^ 2 + X + 1) * Polynomial.derivative (poly ((CLG 5)^[2] n)))
        = X ^ 2 * poly ((CLG 5)^[2] n) +
          (X ^ 2 + X + 1) * (X ^ 2 * Polynomial.derivative (poly ((CLG 5)^[2] n))) := by ring
    _ = ((1 + X ^ 4) * poly n + (X ^ 2 + X + 1)) +
          (X ^ 2 + X + 1) * ((1 + X ^ 4) * Polynomial.derivative (poly n) + 1) := by rw [hP, hD]
    _ = (1 + X ^ 4) * (poly n + (X ^ 2 + X + 1) * Polynomial.derivative (poly n)) +
          ((X ^ 2 + X + 1) + (X ^ 2 + X + 1)) := by ring
    _ = (1 + X ^ 4) * (poly n + (X ^ 2 + X + 1) * Polynomial.derivative (poly n)) := by
          rw [char_two_add_self, add_zero]

private lemma X_dvd_of_coeff_zero {Q : R} (h : Q.coeff 0 = 0) : X ∣ Q := by
  rw [Polynomial.X_dvd_iff]
  exact h

private lemma pow_X_dvd_of_mul {F : R} (hF : F.coeff 0 = 1) :
    ∀ m (Q : R), X ^ m ∣ F * Q → X ^ m ∣ Q
  | 0, _, _ => one_dvd _
  | m + 1, Q, h => by
    have hX : X ∣ F * Q := dvd_trans (dvd_pow_self X (Nat.succ_ne_zero m)) h
    have h0 : (F * Q).coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX
    rw [Polynomial.mul_coeff_zero, hF, one_mul] at h0
    obtain ⟨Q', hQ'⟩ := X_dvd_of_coeff_zero h0
    have hm : X ^ m ∣ F * Q' := by
      obtain ⟨H, hH⟩ := h
      refine ⟨H, ?_⟩
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      calc
        X * (F * Q') = F * (X * Q') := by ring
        _ = F * Q := by rw [← hQ']
        _ = X ^ (m + 1) * H := hH
        _ = X * (X ^ m * H) := by rw [pow_succ']; ring
    obtain ⟨K, hK⟩ := pow_X_dvd_of_mul hF m Q' hm
    refine ⟨K, ?_⟩
    rw [hQ', hK, pow_succ', mul_assoc]

private lemma pow_X_dvd_delta :
    ∀ k n : ℕ, (∀ i : ℕ, (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2) →
      X ^ (2 * k) ∣ delta (poly n)
  | 0, _, _ => one_dvd _
  | k + 1, n, hd => by
    have h01 : n % 2 = CLG 5 n % 2 := by simpa using hd 0
    have hd2 : ∀ i : ℕ, (CLG 5)^[2 * i] ((CLG 5)^[2] n) % 2 =
        (CLG 5)^[2 * i + 1] ((CLG 5)^[2] n) % 2 := by
      intro i
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      have h := hd (i + 1)
      simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
        show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using h
    have ih := pow_X_dvd_delta k ((CLG 5)^[2] n) hd2
    have hmul : X ^ (2 * (k + 1)) ∣ X ^ 2 * delta (poly ((CLG 5)^[2] n)) := by
      obtain ⟨H, hH⟩ := ih
      refine ⟨H, ?_⟩
      rw [hH, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have he1 : CLG 5 n % 2 = 0 := by omega
      rwa [two_step_even he he1] at hmul
    · have ho1 : CLG 5 n % 2 = 1 := by omega
      rw [two_step_odd ho ho1] at hmul
      have hF : (1 + X ^ 4 : R).coeff 0 = 1 := by simp [coeff_X_pow]
      exact pow_X_dvd_of_mul hF (2 * (k + 1)) (delta (poly n)) hmul

private lemma delta_eq_zero_of_doubled {n : ℕ}
    (hd : ∀ i : ℕ, (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2) :
    delta (poly n) = 0 := by
  by_contra hne
  let k := (delta (poly n)).natDegree + 1
  obtain ⟨H, hH⟩ := pow_X_dvd_delta k n hd
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hH
    exact hne hH
  have hX_ne : (X ^ (2 * k) : R) ≠ 0 := pow_ne_zero _ (Polynomial.X_ne_zero (R := ZMod 2))
  have hdeg := congrArg Polynomial.natDegree hH
  rw [Polynomial.natDegree_mul hX_ne hH_ne, Polynomial.natDegree_X_pow] at hdeg
  omega

end Collatz.P.S0231Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0231Aux in
theorem Collatz.P.S0231 : Collatz.S.S0231 := by
  intro n hd
  have hdelta : poly n + (X ^ 2 + X + 1) * Polynomial.derivative (poly n) = 0 :=
    delta_eq_zero_of_doubled hd
  have hP : poly n = (X ^ 2 + X + 1) * Polynomial.derivative (poly n) := by
    have := congrArg (fun q : R => q + (X ^ 2 + X + 1) * Polynomial.derivative (poly n)) hdelta
    simpa [add_assoc, char_two_add_self] using this
  obtain ⟨G, hG⟩ := derivative_eq_sq (poly n)
  obtain ⟨g, hg⟩ := poly_surj G
  refine ⟨g, poly_inj ?_⟩
  have h57 : poly (5 ^^^ 2) = X ^ 2 + X + 1 := by
    rw [poly_xor, Collatz.P.S0128Aux.poly_five, poly_two]
    ring
  rw [poly_mul, poly_mul, h57, hg, hP, hG, pow_two]
  ring
