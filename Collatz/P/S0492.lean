import Collatz.S.S0492
import Collatz.P.S0125

namespace Collatz.P.S0492Aux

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
    rw [pow_succ', mul_assoc]; omega
  have hdiv : (a % 2 + 2 ^ (k' + 1) * b) / 2 = 2 ^ k' * b := by
    rw [pow_succ', mul_assoc]; omega
  have hc : ((a % 2 + 2 ^ (k' + 1) * b : ℕ) : ZMod 2) = (a : ZMod 2) := by
    rw [← cast_bit, hmod, cast_bit]
  rw [hc, hdiv, poly_pow_two_mul, pow_succ', mul_assoc]

private lemma poly_spreadAux (f k g : ℕ) (hk : 1 ≤ k) (hg : g ≤ f) :
    poly (spreadAux f k g) = (poly g).comp (X ^ k) := by
  induction f generalizing g with
  | zero =>
    have h : g = 0 := by omega
    subst h; simp [spreadAux]
  | succ f ih =>
    rw [spreadAux, poly_bit_add_pow_two hk, ih (g / 2) (by omega)]
    conv_rhs => rw [S0125Aux.expand g]
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp]

private lemma poly_spread3 (g : ℕ) : poly (spread 3 g) = (poly g).comp (X ^ 3) :=
  poly_spreadAux g 3 g (by omega) le_rfl

private lemma poly_surj (p : R) : ∃ g : ℕ, poly g = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨a, rfl⟩
    rcases hq with ⟨b, rfl⟩
    exact ⟨a ^^^ b, poly_xor a b⟩
  | monomial n a =>
    have ha : a = 0 ∨ a = 1 := by
      have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact h a
    rcases ha with rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨2 ^ n, ?_⟩
      rw [Polynomial.monomial_one_right_eq_X_pow]
      exact poly_pow_two n

private lemma poly_nine : poly 9 = X ^ 3 + 1 := by
  rw [show (9 : ℕ) = 2 ^ 3 ^^^ 2 ^ 0 by decide, poly_xor, poly_pow_two, poly_pow_two, pow_zero]

private lemma poly_87 : poly 87 = X ^ 6 + X ^ 4 + X ^ 2 + X + 1 := by
  rw [show (87 : ℕ) = 2 ^ 6 ^^^ (2 ^ 4 ^^^ (2 ^ 2 ^^^ (2 ^ 1 ^^^ 2 ^ 0))) by decide]
  simp only [poly_xor, poly_pow_two, poly_two, poly_one, pow_one, pow_zero]
  ring

private lemma two_R : (2 : R) = 0 := by
  rw [show (2 : R) = 1 + 1 by norm_num, CharTwo.add_self_eq_zero]

private lemma poly_nine_cube : (poly 9) ^ 3 = X ^ 9 + X ^ 6 + X ^ 3 + 1 := by
  rw [poly_nine]
  have h2 := two_R
  linear_combination (X ^ 6 + X ^ 3) * h2

private lemma poly_nine_factor : (poly 9 + X) * poly 87 = X ^ 9 + X ^ 6 + 1 := by
  rw [poly_nine, poly_87]
  have h2 := two_R
  linear_combination (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * h2

private lemma poly_nine_A : (poly 9) ^ 2 + poly 9 * X + X ^ 2 = poly 87 := by
  rw [poly_nine, poly_87]
  have h2 := two_R
  linear_combination X ^ 3 * h2

private lemma three_step_odd {n : ℕ} (h0 : n % 2 = 1) (h1 : CLG 9 n % 2 = 1)
    (h2 : CLG 9 (CLG 9 n) % 2 = 1) :
    X ^ 3 * ((poly 9 + X) * poly ((CLG 9)^[3] n)) =
      (poly 9) ^ 3 * ((poly 9 + X) * poly n) + (X ^ 9 + X ^ 6 + 1) := by
  have hm : (9 : ℕ) % 2 = 1 := by decide
  change X ^ 3 * ((poly 9 + X) * poly (CLG 9 (CLG 9 (CLG 9 n)))) = _
  have s1 := step_odd hm h0
  have s2 := step_odd hm h1
  have s3 := step_odd hm h2
  have hA := poly_nine_A
  have hfac := poly_nine_factor
  calc X ^ 3 * ((poly 9 + X) * poly (CLG 9 (CLG 9 (CLG 9 n))))
      = (poly 9 + X) * (X ^ 2 * (X * poly (CLG 9 (CLG 9 (CLG 9 n))))) := by ring
    _ = (poly 9 + X) * (X ^ 2 * (poly 9 * poly (CLG 9 (CLG 9 n)) + 1)) := by rw [s3]
    _ = (poly 9 + X) * (poly 9 * X * (X * poly (CLG 9 (CLG 9 n))) + X ^ 2) := by ring
    _ = (poly 9 + X) * (poly 9 * X * (poly 9 * poly (CLG 9 n) + 1) + X ^ 2) := by rw [s2]
    _ = (poly 9 + X) * ((poly 9) ^ 2 * (X * poly (CLG 9 n)) + poly 9 * X + X ^ 2) := by ring
    _ = (poly 9 + X) * ((poly 9) ^ 2 * (poly 9 * poly n + 1) + poly 9 * X + X ^ 2) := by rw [s1]
    _ = (poly 9) ^ 3 * ((poly 9 + X) * poly n) +
        (poly 9 + X) * ((poly 9) ^ 2 + poly 9 * X + X ^ 2) := by ring
    _ = (poly 9) ^ 3 * ((poly 9 + X) * poly n) + (X ^ 9 + X ^ 6 + 1) := by rw [hA, hfac]

private lemma coeff_X_pow_mul (p : R) (k j : ℕ) :
    (X ^ k * p).coeff j = if k ≤ j then p.coeff (j - k) else 0 := by
  rw [mul_comm, coeff_mul_X_pow']

private lemma coeff_nonmul3_zero :
    ∀ i n : ℕ,
      (∀ t : ℕ, (CLG 9)^[3 * t] n % 2 = (CLG 9)^[3 * t + 1] n % 2 ∧
        (CLG 9)^[3 * t + 1] n % 2 = (CLG 9)^[3 * t + 2] n % 2) →
      ∀ r : ℕ, (r = 1 ∨ r = 2) →
        ((poly 9 + X) * poly n).coeff (3 * i + r) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro n htr r hr
    have htr3 : ∀ t : ℕ, (CLG 9)^[3 * t] ((CLG 9)^[3] n) % 2 =
        (CLG 9)^[3 * t + 1] ((CLG 9)^[3] n) % 2 ∧
        (CLG 9)^[3 * t + 1] ((CLG 9)^[3] n) % 2 =
        (CLG 9)^[3 * t + 2] ((CLG 9)^[3] n) % 2 := by
      intro t
      have ht := htr (t + 1)
      simpa [← Function.iterate_add_apply, show 3 * (t + 1) = 3 * t + 3 by omega,
        show 3 * (t + 1) + 1 = (3 * t + 1) + 3 by omega,
        show 3 * (t + 1) + 2 = (3 * t + 2) + 3 by omega] using ht
    have h012 := htr 0
    simp only [Nat.mul_zero, zero_add, Function.iterate_zero, id_eq, Function.iterate_one] at h012
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn0
    · have hn1 : CLG 9 n % 2 = 0 := by omega
      have hn2 : CLG 9 (CLG 9 n) % 2 = 0 := by
        have := h012.2
        simpa [Function.iterate_succ_apply'] using this.symm.trans hn1
      have hF : (poly 9 + X) * poly n = X ^ 3 * ((poly 9 + X) * poly ((CLG 9)^[3] n)) := by
        change (poly 9 + X) * poly n = X ^ 3 * ((poly 9 + X) * poly (CLG 9 (CLG 9 (CLG 9 n))))
        rw [← step_even (m := 9) hn0, ← step_even (m := 9) hn1, ← step_even (m := 9) hn2]; ring
      rw [hF, coeff_X_pow_mul]
      split_ifs with hge
      · have hi : 1 ≤ i := by omega
        have hsub : 3 * i + r - 3 = 3 * (i - 1) + r := by omega
        rw [hsub]
        exact ih (i - 1) (by omega) ((CLG 9)^[3] n) htr3 r hr
      · rfl
    · have hn1 : CLG 9 n % 2 = 1 := by omega
      have hn2 : CLG 9 (CLG 9 n) % 2 = 1 := by
        have := h012.2
        simpa [Function.iterate_succ_apply'] using this.symm.trans hn1
      have heq := three_step_odd hn0 hn1 hn2
      rw [poly_nine_cube] at heq
      have hcoeff := congrArg (fun p : R => p.coeff (3 * i + r)) heq
      set F := (poly 9 + X) * poly n
      set F3 := (poly 9 + X) * poly ((CLG 9)^[3] n)
      have hlhs : (X ^ 3 * F3).coeff (3 * i + r) = 0 := by
        rw [coeff_X_pow_mul]
        split_ifs with hge
        · have hi : 1 ≤ i := by omega
          have hsub : 3 * i + r - 3 = 3 * (i - 1) + r := by omega
          rw [hsub]
          exact ih (i - 1) (by omega) ((CLG 9)^[3] n) htr3 r hr
        · rfl
      have hconst : (X ^ 9 + X ^ 6 + 1 : R).coeff (3 * i + r) = 0 := by
        rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero, add_zero]
      have hmul : ((X ^ 9 + X ^ 6 + X ^ 3 + 1) * F).coeff (3 * i + r) = F.coeff (3 * i + r) := by
        have hdist : (X ^ 9 + X ^ 6 + X ^ 3 + 1) * F =
            X ^ 9 * F + X ^ 6 * F + X ^ 3 * F + F := by ring
        rw [hdist, coeff_add, coeff_add, coeff_add, coeff_X_pow_mul, coeff_X_pow_mul, coeff_X_pow_mul]
        have h9 : (if 9 ≤ 3 * i + r then F.coeff (3 * i + r - 9) else 0) = 0 := by
          split_ifs with hge
          · rw [show 3 * i + r - 9 = 3 * (i - 3) + r by omega]
            exact ih (i - 3) (by omega) n htr r hr
          · rfl
        have h6 : (if 6 ≤ 3 * i + r then F.coeff (3 * i + r - 6) else 0) = 0 := by
          split_ifs with hge
          · rw [show 3 * i + r - 6 = 3 * (i - 2) + r by omega]
            exact ih (i - 2) (by omega) n htr r hr
          · rfl
        have h3 : (if 3 ≤ 3 * i + r then F.coeff (3 * i + r - 3) else 0) = 0 := by
          split_ifs with hge
          · rw [show 3 * i + r - 3 = 3 * (i - 1) + r by omega]
            exact ih (i - 1) (by omega) n htr r hr
          · rfl
        rw [h9, h6, h3, zero_add, zero_add, zero_add]
      rw [hlhs, coeff_add, hmul, hconst, add_zero] at hcoeff
      exact hcoeff.symm

private lemma comp_X3_of_coeff_zero {F : R} (hF : ∀ k : ℕ, k % 3 ≠ 0 → F.coeff k = 0) :
    ∃ H : R, H.comp (X ^ 3) = F := by
  refine ⟨∑ i ∈ Finset.range (F.natDegree / 3 + 1), monomial i (F.coeff (3 * i)), ?_⟩
  ext k
  rw [Polynomial.sum_comp]
  change (Polynomial.lcoeff (ZMod 2) k) _ = F.coeff k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.monomial_comp, ← pow_mul]
  by_cases hmod : k % 3 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, k = 3 * q := ⟨k / 3, by omega⟩
    by_cases hq : q < F.natDegree / 3 + 1
    · rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hne
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hq) hnot
    · have hgt : F.natDegree < 3 * q := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · rw [hF k hmod]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma monic_D : (X ^ 3 + X ^ 2 + 1 : R).Monic := by
  have hdeg : (X ^ 2 + 1 : R).degree < (X ^ 3 : R).degree := by
    calc (X ^ 2 + 1 : R).degree ≤ max (X ^ 2 : R).degree (1 : R).degree := degree_add_le _ _
      _ = 2 := by simp [degree_one]
      _ < 3 := by decide
      _ = (X ^ 3 : R).degree := by simp
  rw [add_assoc]
  exact (monic_X_pow 3).add_of_left hdeg

private lemma degree_D : (X ^ 3 + X ^ 2 + 1 : R).degree = 3 := by
  have hdeg : (X ^ 2 + 1 : R).degree < (X ^ 3 : R).degree := by
    calc (X ^ 2 + 1 : R).degree ≤ max (X ^ 2 : R).degree (1 : R).degree := degree_add_le _ _
      _ = 2 := by simp [degree_one]
      _ < 3 := by decide
      _ = (X ^ 3 : R).degree := by simp
  rw [add_assoc, degree_add_eq_left_of_degree_lt hdeg, degree_X_pow]
  rfl

private lemma natDegree_nine_plus_X : (poly 9 + X).natDegree = 3 := by
  rw [poly_nine]
  have hdeg : (1 + X : R).degree < (X ^ 3 : R).degree := by
    calc (1 + X : R).degree ≤ max (1 : R).degree (X : R).degree := degree_add_le _ _
      _ = 1 := by simp [degree_one, degree_X]
      _ < 3 := by decide
      _ = (X ^ 3 : R).degree := by simp
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

private lemma nine_plus_X_ne_zero : poly 9 + X ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_nine_plus_X, natDegree_zero] at this
  omega

private lemma rem_zero_of_dvd {Rem S : R} (hdeg : Rem.degree < 3)
    (heq : (poly 9 + X) * S = Rem.comp (X ^ 3)) : Rem = 0 := by
  set c0 := Rem.coeff 0
  set c1 := Rem.coeff 1
  set c2 := Rem.coeff 2
  have hRem : Rem = C c0 + C c1 * X + C c2 * X ^ 2 := by
    ext k
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk
    · simp [c0]
    · simp [c1]
    · simp [c2]
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hk)),
        coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow,
        ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : 1 ≠ k),
        ite_eq_right (by omega : k ≠ 2)]
      simp
  have hcomp : Rem.comp (X ^ 3) = C c0 + C c1 * X ^ 3 + C c2 * X ^ 6 := by
    rw [hRem]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.pow_comp]
    ring
  have h2 := two_R
  have hred : Rem.comp (X ^ 3) =
      (poly 9 + X) * (C c1 + C c2 * (poly 9 + X)) +
        (C (c0 + c1 + c2) + C c1 * X + C c2 * X ^ 2) := by
    rw [hcomp, poly_nine]
    simp only [map_add]
    linear_combination -(C c1 * X + C c1 + C c2 * X ^ 4 + C c2 * X ^ 3 + C c2 * X ^ 2 + C c2 * X + C c2) * h2
  set T := S + (C c1 + C c2 * (poly 9 + X))
  set L := C (c0 + c1 + c2) + C c1 * X + C c2 * X ^ 2
  have hTL : (poly 9 + X) * T = L := by
    have h0 : (poly 9 + X) * S + (poly 9 + X) * (C c1 + C c2 * (poly 9 + X)) = L := by
      rw [heq, hred]
      linear_combination ((poly 9 + X) * (C c1 + C c2 * (poly 9 + X))) * h2
    simpa [T, mul_add] using h0
  have hT0 : T = 0 := by
    by_contra hTne
    have hdeg_lhs : 3 ≤ ((poly 9 + X) * T).natDegree := by
      rw [natDegree_mul nine_plus_X_ne_zero hTne, natDegree_nine_plus_X]
      omega
    have hdeg_rhs : L.natDegree ≤ 2 := by
      calc L.natDegree
          ≤ max (C (c0 + c1 + c2) + C c1 * X).natDegree (C c2 * X ^ 2).natDegree := natDegree_add_le _ _
        _ ≤ max (max (C (c0 + c1 + c2)).natDegree (C c1 * X).natDegree) (C c2 * X ^ 2).natDegree :=
            max_le_max_right _ (natDegree_add_le _ _)
        _ ≤ 2 := by
            refine max_le (max_le ?_ ?_) ?_
            · simp
            · exact le_trans (natDegree_C_mul_le _ _) (by simp)
            · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    rw [hTL] at hdeg_lhs
    omega
  have hL0 : L = 0 := by rw [← hTL, hT0, mul_zero]
  have hc2 : c2 = 0 := by simpa [L] using congrArg (fun p : R => p.coeff 2) hL0
  have hc1 : c1 = 0 := by simpa [L] using congrArg (fun p : R => p.coeff 1) hL0
  have hc0 : c0 = 0 := by
    have h := congrArg (fun p : R => p.coeff 0) hL0
    simpa [L, hc1, hc2] using h
  rw [hRem, hc0, hc1, hc2]
  simp

end Collatz.P.S0492Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.StretchCL Collatz.P.S0125Aux Collatz.P.S0492Aux in
theorem Collatz.P.S0492 : Collatz.S.S0492 := by
  intro n htr
  have hF0 : ∀ k : ℕ, k % 3 ≠ 0 → ((poly 9 + X) * poly n).coeff k = 0 := by
    intro k hk
    have hsplit : k = 3 * (k / 3) + k % 3 ∧ (k % 3 = 1 ∨ k % 3 = 2) := by omega
    rw [hsplit.1]
    exact coeff_nonmul3_zero (k / 3) n htr (k % 3) hsplit.2
  obtain ⟨H, hH⟩ := comp_X3_of_coeff_zero hF0
  set D : R := X ^ 3 + X ^ 2 + 1
  set Q : R := H /ₘ D
  set Rem : R := H %ₘ D
  have hdiv : Rem + D * Q = H := Polynomial.modByMonic_add_div H D
  have hdegRem : Rem.degree < 3 := by
    rw [← degree_D]
    exact Polynomial.degree_modByMonic_lt H monic_D
  have hDcomp : D.comp (X ^ 3) = (poly 9 + X) * poly 87 := by
    rw [poly_nine_factor]
    simp only [D, Polynomial.add_comp, Polynomial.X_comp, Polynomial.pow_comp, Polynomial.one_comp]
    ring
  have hcomp_eq : Rem.comp (X ^ 3) + (poly 9 + X) * poly 87 * Q.comp (X ^ 3) =
      (poly 9 + X) * poly n := by
    have h := congrArg (fun p : R => p.comp (X ^ 3)) hdiv
    simpa [Polynomial.add_comp, Polynomial.mul_comp, hDcomp, hH] using h
  have h2 := two_R
  have hS : (poly 9 + X) * (poly n + poly 87 * Q.comp (X ^ 3)) = Rem.comp (X ^ 3) := by
    linear_combination -hcomp_eq + ((poly 9 + X) * poly 87 * Q.comp (X ^ 3)) * h2
  have hRem0 : Rem = 0 := rem_zero_of_dvd hdegRem hS
  have hmul_eq : (poly 9 + X) * poly n = (poly 9 + X) * (poly 87 * Q.comp (X ^ 3)) := by
    rw [← hcomp_eq, hRem0, Polynomial.zero_comp, zero_add]
    ring
  have hpn : poly n = poly 87 * Q.comp (X ^ 3) :=
    mul_left_cancel₀ nine_plus_X_ne_zero hmul_eq
  obtain ⟨g, hg⟩ := poly_surj Q
  refine ⟨g, poly_inj ?_⟩
  rw [hpn, ← hg, poly_mul, poly_spread3]
