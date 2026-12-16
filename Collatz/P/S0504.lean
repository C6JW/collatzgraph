import Collatz.S.S0504
import Collatz.P.S0125
import Collatz.P.S0365
import Mathlib.Algebra.Polynomial.Derivative

namespace Collatz.P.S0504Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma poly_two_pow : ∀ k : ℕ, poly (2 ^ k) = X ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ', poly_double, poly_two_pow k, pow_succ']

private lemma poly_surj (P : R) : ∃ n : ℕ, poly n = P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨a, ha⟩ := ihp
    obtain ⟨b, hb⟩ := ihq
    exact ⟨a ^^^ b, by rw [poly_xor, ha, hb]⟩
  | monomial k c =>
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · have hc1 : c = 1 := zmod2_eq_one_of_ne_zero hc
      exact ⟨2 ^ k, by rw [hc1, poly_two_pow, Polynomial.monomial_one_right_eq_X_pow]⟩

private lemma poly_iter_sq (z : ℕ) : ∀ k : ℕ, poly ((fun w => clMulG w w)^[k] z) = (poly z) ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', poly_mul, poly_iter_sq z k, ← pow_add, pow_succ]
    congr 1; ring

private lemma isCoprime_of_coeff_zero_eq_one {M : R} (hM0 : M.coeff 0 = 1) : IsCoprime M X := by
  have h0 : (M + 1).coeff 0 = 0 := by
    rw [coeff_add, hM0, Polynomial.coeff_one_zero]
    decide
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
  refine ⟨1, Q, ?_⟩
  calc
    1 * M + Q * X = M + X * Q := by ring
    _ = M + (M + 1) := by rw [← hQ]
    _ = (M + M) + 1 := by ring
    _ = 1 := by rw [char_two_add_self, zero_add]

private lemma dvd_of_pow_dvd_pow {A B : R} {k : ℕ} (hk : 0 < k) (h : A ^ k ∣ B ^ k) : A ∣ B := by
  set g := EuclideanDomain.gcd A B
  by_cases hg : g = 0
  · have hA : A = 0 := EuclideanDomain.gcd_eq_zero_iff.mp hg |>.1
    have hB : B = 0 := EuclideanDomain.gcd_eq_zero_iff.mp hg |>.2
    rw [hA, hB]
  · obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨B', hB'⟩ := EuclideanDomain.gcd_dvd_right A B
    have hcop : IsCoprime A' B' := by
      refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
      apply mul_left_cancel₀ hg
      calc
        g * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B')
            = (g * A') * EuclideanDomain.gcdA A B + (g * B') * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA', ← hB']
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab A B).symm
        _ = g * 1 := (mul_one g).symm
    have hpow_dvd : A' ^ k ∣ B' ^ k := by
      obtain ⟨C, hC⟩ := h
      refine ⟨C, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero k hg)
      calc
        g ^ k * B' ^ k = (g * B') ^ k := (mul_pow g B' k).symm
        _ = B ^ k := by rw [← hB']
        _ = A ^ k * C := hC
        _ = (g * A') ^ k * C := by rw [hA']
        _ = g ^ k * (A' ^ k * C) := by rw [mul_pow]; ring
    have hcop_pow : IsCoprime (A' ^ k) (B' ^ k) := (hcop.pow_left).pow_right
    have hdvd1 : A' ^ k ∣ 1 := hcop_pow.dvd_of_dvd_mul_left (by simpa using hpow_dvd)
    have hA'_dvd1 : A' ∣ 1 := dvd_trans (dvd_pow_self A' (by omega)) hdvd1
    obtain ⟨U, hU⟩ := hA'_dvd1
    refine ⟨U * B', ?_⟩
    calc
      B = g * B' := hB'
      _ = g * (1 * B') := by ring
      _ = g * (A' * U * B') := by rw [hU]
      _ = (g * A') * (U * B') := by ring
      _ = A * (U * B') := by rw [← hA']

private lemma dvd_pow_natDegree_of_dvd_pow :
    ∀ d : ℕ, ∀ P Q : R, P ≠ 0 → P.natDegree = d → ∀ n : ℕ, P ∣ Q ^ n → P ∣ Q ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P Q hP hdeg n hdvd
    set g := EuclideanDomain.gcd P Q
    have hg_ne : g ≠ 0 := by
      intro h0
      exact hP (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨P', hP'⟩ := EuclideanDomain.gcd_dvd_left P Q
    obtain ⟨Q', hQ'⟩ := EuclideanDomain.gcd_dvd_right P Q
    have hP'_ne : P' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hP'; exact hP hP'
    have hcop : IsCoprime P' Q' := by
      refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc
        g * (EuclideanDomain.gcdA P Q * P' + EuclideanDomain.gcdB P Q * Q')
            = (g * P') * EuclideanDomain.gcdA P Q + (g * Q') * EuclideanDomain.gcdB P Q := by ring
        _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by rw [← hP', ← hQ']
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab P Q).symm
        _ = g * 1 := (mul_one g).symm
    have hdeg_split : d = g.natDegree + P'.natDegree := by
      rw [← hdeg, hP', Polynomial.natDegree_mul hg_ne hP'_ne]
    by_cases hg0 : g.natDegree = 0
    · have hg_eq1 : g = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hg0
        have hc : g.coeff 0 ≠ 0 := by
          intro h0; rw [h0, map_zero] at hC; exact hg_ne hC
        have hc1 : g.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc
        rw [hC, hc1, map_one]
      change P = g * P' at hP'
      change Q = g * Q' at hQ'
      rw [hg_eq1, one_mul] at hP' hQ'
      rw [← hP', ← hQ'] at hcop
      have hcop_n : IsCoprime P (Q ^ n) := hcop.pow_right
      have hP1 : P ∣ 1 := hcop_n.dvd_of_dvd_mul_left (by simpa using hdvd)
      exact dvd_trans hP1 (one_dvd _)
    · have hlt : P'.natDegree < d := by omega
      have hP'_dvd_Qn : P' ∣ Q ^ n := dvd_trans ⟨g, by rw [mul_comm, ← hP']⟩ hdvd
      have hP'_dvd_pow : P' ∣ Q ^ P'.natDegree := ih P'.natDegree hlt P' Q hP'_ne rfl n hP'_dvd_Qn
      have hg_dvd_Q : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
      have hmul : P ∣ Q ^ (P'.natDegree + 1) := by
        rw [hP', pow_succ']
        exact mul_dvd_mul hg_dvd_Q hP'_dvd_pow
      exact dvd_trans hmul (pow_dvd_pow Q (by omega))

private lemma factor_two_pow : ∀ a : ℕ, 0 < a → ∃ j u : ℕ, a = 2 ^ j * u ∧ u % 2 = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · obtain ⟨j, u, hju, hu⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨j + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← hju]
      omega
    · exact ⟨0, a, by simp, ho⟩

private lemma iter_mod_period {m x p : ℕ} (hper : (CLG m)^[p] x = x) (n : ℕ) :
    (CLG m)^[n % p] x = (CLG m)^[n] x := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hmul : ∀ q, (CLG m)^[p * q] x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    conv_rhs => rw [← Nat.mod_add_div n p]
    rw [Function.iterate_add_apply, hmul (n / p)]

private lemma rotate_minima_card {m x p : ℕ} (hp : 0 < p) (hper : (CLG m)^[p] x = x) (r : ℕ) :
    ((Finset.range p).filter
        (fun i => (CLG m)^[i] ((CLG m)^[r] x) % 2 = 0 ∧ (CLG m)^[i + 1] ((CLG m)^[r] x) % 2 = 1)).card =
    ((Finset.range p).filter
        (fun i => (CLG m)^[i] x % 2 = 0 ∧ (CLG m)^[i + 1] x % 2 = 1)).card := by
  refine Finset.card_bij (fun i _ => (i + r) % p) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hp, ?_⟩
    have h0 : (CLG m)^[(i + r) % p] x = (CLG m)^[i] ((CLG m)^[r] x) := by
      rw [iter_mod_period hper, Function.iterate_add_apply]
    have h1 : (CLG m)^[(i + r) % p + 1] x = (CLG m)^[i + 1] ((CLG m)^[r] x) := by
      rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
    rw [h0, h1]
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    have hme : i₁ + r ≡ i₂ + r [MOD p] := hEq
    have hme' : i₁ ≡ i₂ [MOD p] := Nat.ModEq.add_right_cancel' r hme
    change i₁ % p = i₂ % p at hme'
    rwa [Nat.mod_eq_of_lt hi₁.1, Nat.mod_eq_of_lt hi₂.1] at hme'
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    let i := (b + p - r % p) % p
    have hi_lt : i < p := Nat.mod_lt _ hp
    have himod : (i + r) % p = b := by
      have hrlt : r % p < p := Nat.mod_lt r hp
      have h1 : (i + r) % p = ((b + p - r % p) + r % p) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (b + p - r % p), Nat.mod_mod]
      rw [h1, show b + p - r % p + r % p = b + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb.1]
    refine ⟨i, ?_, himod⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hi_lt, ?_⟩
    have h0 : (CLG m)^[i] ((CLG m)^[r] x) = (CLG m)^[b] x := by
      rw [← Function.iterate_add_apply, ← iter_mod_period hper, himod]
    have h1 : (CLG m)^[i + 1] ((CLG m)^[r] x) = (CLG m)^[b + 1] x := by
      rw [Function.iterate_succ_apply', h0, Function.iterate_succ_apply']
    rw [h0, h1]
    exact hb.2

private lemma step_Z_odd' {m n : ℕ} (hm : m % 2 = 1) (ho : n % 2 = 1) :
    X * Z m (poly (CLG m n)) = poly m * Z m (poly n) := by
  unfold Z
  calc
    X * ((poly m + X) * poly (CLG m n) + 1)
        = (poly m + X) * (X * poly (CLG m n)) + X := by ring
    _ = (poly m + X) * (poly m * poly n + 1) + X := by rw [step_odd hm ho]
    _ = poly m * ((poly m + X) * poly n + 1) + (X + X) := by ring
    _ = poly m * ((poly m + X) * poly n + 1) := by rw [char_two_add_self, add_zero]

private lemma iter_odd_Z {m : ℕ} (hm : m % 2 = 1) (y : ℕ) :
    ∀ k, (∀ i, i < k → (CLG m)^[i] y % 2 = 1) →
      X ^ k * Z m (poly ((CLG m)^[k] y)) = (poly m) ^ k * Z m (poly y)
  | 0, _ => by simp
  | k + 1, ho => by
    have ih := iter_odd_Z hm y k (fun i hi => ho i (by omega))
    have hstep := step_Z_odd' hm (ho k (by omega))
    rw [Function.iterate_succ_apply']
    calc
      X ^ (k + 1) * Z m (poly (CLG m ((CLG m)^[k] y)))
          = X ^ k * (X * Z m (poly (CLG m ((CLG m)^[k] y)))) := by rw [pow_succ]; ring
      _ = X ^ k * (poly m * Z m (poly ((CLG m)^[k] y))) := by rw [hstep]
      _ = poly m * (X ^ k * Z m (poly ((CLG m)^[k] y))) := by ring
      _ = poly m * ((poly m) ^ k * Z m (poly y)) := by rw [ih]
      _ = (poly m) ^ (k + 1) * Z m (poly y) := by rw [pow_succ']; ring

private lemma iter_even_poly {m : ℕ} (z : ℕ) :
    ∀ k, (∀ i, i < k → (CLG m)^[i] z % 2 = 0) →
      X ^ k * poly ((CLG m)^[k] z) = poly z
  | 0, _ => by simp
  | k + 1, he => by
    have ih := iter_even_poly z k (fun i hi => he i (by omega))
    have hstep : X * poly (CLG m ((CLG m)^[k] z)) = poly ((CLG m)^[k] z) :=
      step_even (he k (by omega))
    rw [Function.iterate_succ_apply']
    calc
      X ^ (k + 1) * poly (CLG m ((CLG m)^[k] z))
          = X ^ k * (X * poly (CLG m ((CLG m)^[k] z))) := by rw [pow_succ]; ring
      _ = X ^ k * poly ((CLG m)^[k] z) := by rw [hstep]
      _ = poly z := ih

private lemma odd_u_eq_one_of_dvd {m u : ℕ} (hm : m % 2 = 1) (hm5 : 5 ≤ m) (hu : u % 2 = 1)
    (hdvd : (poly m) ^ u + X ^ (Nat.log 2 m * u) ∣ X ^ ((Nat.log 2 m - 1) * u) + 1) :
    u = 1 := by
  by_contra hu_ne
  have hu3 : 3 ≤ u := by omega
  set d := Nat.log 2 m with hd_def
  set l := m - 2 ^ d with hl_def
  have hd_eq : (poly m).natDegree = d := poly_natDegree_eq_log m (by omega)
  have hd_ge2 : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
  have h2d_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hl_pos : 0 < l := by
    have h2d_even : 2 ^ d % 2 = 0 := by
      have : d = (d - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    omega
  have hl_lt : l < 2 ^ d := by rw [pow_succ'] at hm_lt; omega
  have hm_poly : poly m = X ^ d + poly l := by
    have hsum : m = 2 ^ d + l := by omega
    conv_lhs => rw [hsum]
    exact poly_two_pow_add d l hl_lt
  have hL_ne : poly l ≠ 0 := poly_ne_zero_of_pos hl_pos
  have hL_deg : (poly l).natDegree = Nat.log 2 l := poly_natDegree_eq_log l hl_pos
  have hL_lt : (poly l).natDegree < d := by
    rw [hL_deg]; exact Nat.log_lt_of_lt_pow (by omega) hl_lt
  obtain ⟨hP_ne, hP_deg⟩ := deg_X_pow_add_M_pow_odd_clean hL_ne hL_lt hu
  rw [← hm_poly] at hP_ne hP_deg
  obtain ⟨W, hW⟩ := hdvd
  have hdu_pos : 0 < (d - 1) * u := Nat.mul_pos (by omega) (by omega)
  have hRHS_deg : (X ^ ((d - 1) * u) + 1 : R).natDegree = (d - 1) * u := by
    have hlt : (1 : R).natDegree < (X ^ ((d - 1) * u) : R).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hRHS_ne : (X ^ ((d - 1) * u) + 1 : R) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hRHS_deg; omega
  have hW_ne : W ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hW; exact hRHS_ne hW
  have hW_deg : W.natDegree + u ≤ d := by
    have hdeg := congrArg Polynomial.natDegree hW
    rw [hRHS_deg, Polynomial.natDegree_mul hP_ne hW_ne, hP_deg] at hdeg
    have h1 : d * (u - 1) + d = d * u := by
      calc d * (u - 1) + d = d * (u - 1) + d * 1 := by ring
        _ = d * (u - 1 + 1) := by rw [← Nat.mul_add]
        _ = d * u := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : (d - 1) * u + u = d * u := by
      calc (d - 1) * u + u = (d - 1) * u + 1 * u := by ring
        _ = (d - 1 + 1) * u := by rw [← Nat.add_mul]
        _ = d * u := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hM0 : (poly m).coeff 0 = 1 := by rw [coeff_zero, bit_one hm]
  have hW0 : W.coeff 0 = 1 := by
    have h0 := congrArg (fun p : R => p.coeff 0) hW
    have hXdu0 : (X ^ (d * u) : R).coeff 0 = 0 := by
      rw [coeff_X_pow, ite_eq_right (by positivity)]
    have hXd1u0 : (X ^ ((d - 1) * u) : R).coeff 0 = 0 := by
      rw [coeff_X_pow, ite_eq_right (by omega)]
    have hMu0 : ((poly m) ^ u).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hM0, one_pow]
    rw [coeff_add, hXd1u0, Polynomial.coeff_one_zero, zero_add, Polynomial.mul_coeff_zero,
      coeff_add, hMu0, hXdu0, add_zero, one_mul] at h0
    exact h0.symm
  have heq : (poly m) ^ u * W = X ^ (d * u) * W + X ^ ((d - 1) * u) + 1 := by
    calc
      (poly m) ^ u * W
          = ((poly m) ^ u + X ^ (d * u)) * W + X ^ (d * u) * W := by
            calc (poly m) ^ u * W = (poly m) ^ u * W + (X ^ (d * u) * W + X ^ (d * u) * W) := by
                  rw [char_two_add_self, add_zero]
              _ = _ := by ring
      _ = (X ^ ((d - 1) * u) + 1) + X ^ (d * u) * W := by rw [← hW]
      _ = X ^ (d * u) * W + X ^ ((d - 1) * u) + 1 := by ring
  have hder := congrArg Polynomial.derivative heq
  have hLHS_der : Polynomial.derivative ((poly m) ^ u * W) =
      (poly m) ^ (u - 1) * (Polynomial.derivative (poly m) * W + poly m * Polynomial.derivative W) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, bit_one hu, map_one, one_mul]
    have hpow : (poly m) ^ u = (poly m) ^ (u - 1) * poly m := by
      conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have hMu1_dvd_rhs : (poly m) ^ (u - 1) ∣
      Polynomial.derivative (X ^ (d * u) * W + X ^ ((d - 1) * u) + 1) := by
    rw [← hder, hLHS_der]
    exact dvd_mul_right _ _
  have hRHS_der : Polynomial.derivative (X ^ (d * u) * W + X ^ ((d - 1) * u) + 1) =
      C ((d * u : ℕ) : ZMod 2) * X ^ (d * u - 1) * W + X ^ (d * u) * Polynomial.derivative W +
        C (((d - 1) * u : ℕ) : ZMod 2) * X ^ ((d - 1) * u - 1) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, add_zero]
  rw [hRHS_der] at hMu1_dvd_rhs
  have hMu1_deg : ((poly m) ^ (u - 1)).natDegree = d * (u - 1) := by
    rw [Polynomial.natDegree_pow, hd_eq, Nat.mul_comm]
  have hcop : IsCoprime (poly m) X := isCoprime_of_coeff_zero_eq_one hM0
  rcases Nat.mod_two_eq_zero_or_one d with hd_ev | hd_odd
  · have hdu_zero : ((d * u : ℕ) : ZMod 2) = 0 := by
      apply bit_zero; rw [Nat.mul_mod, hd_ev, zero_mul]; rfl
    have hd1u_one : (((d - 1) * u : ℕ) : ZMod 2) = 1 := by
      apply bit_one; rw [Nat.mul_mod, show (d - 1) % 2 = 1 by omega, hu]
    rw [hdu_zero, hd1u_one, map_zero, map_one, zero_mul, zero_mul, zero_add, one_mul] at hMu1_dvd_rhs
    have hfactor : X ^ (d * u) * Polynomial.derivative W + X ^ ((d - 1) * u - 1) =
        X ^ ((d - 1) * u - 1) * (X ^ (u + 1) * Polynomial.derivative W + 1) := by
      have hexp : d * u = ((d - 1) * u - 1) + (u + 1) := by
        have h2 : (d - 1) * u + u = d * u := by
          calc (d - 1) * u + u = (d - 1) * u + 1 * u := by ring
            _ = (d - 1 + 1) * u := by rw [← Nat.add_mul]
            _ = d * u := by rw [Nat.sub_add_cancel (by omega)]
        omega
      rw [mul_add, mul_one, ← mul_assoc, ← pow_add, ← hexp]
    rw [hfactor] at hMu1_dvd_rhs
    have hcop_pow : IsCoprime ((poly m) ^ (u - 1)) (X ^ ((d - 1) * u - 1)) :=
      (hcop.pow_left).pow_right
    have hdvd_small : (poly m) ^ (u - 1) ∣ X ^ (u + 1) * Polynomial.derivative W + 1 :=
      hcop_pow.dvd_of_dvd_mul_left hMu1_dvd_rhs
    have hsmall_ne : X ^ (u + 1) * Polynomial.derivative W + 1 ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : R => p.coeff 0) h0
      rw [coeff_add, Polynomial.mul_coeff_zero, coeff_X_pow, ite_eq_right (by omega),
        zero_mul, zero_add, Polynomial.coeff_one_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hsmall_deg : (X ^ (u + 1) * Polynomial.derivative W + 1).natDegree ≤ d := by
      by_cases hWd0 : Polynomial.derivative W = 0
      · rw [hWd0, mul_zero, zero_add, Polynomial.natDegree_one]; omega
      · have hWdeg_pos : 1 ≤ W.natDegree := by
          by_contra h0
          have hW0' : W.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hW0', Polynomial.derivative_C] at hWd0
          exact hWd0 rfl
        have h1 := Polynomial.natDegree_add_le (X ^ (u + 1) * Polynomial.derivative W) (1 : R)
        have h2 := Polynomial.natDegree_mul_le (p := (X ^ (u + 1) : R)) (q := Polynomial.derivative W)
        have h3 := Polynomial.natDegree_derivative_le W
        rw [Polynomial.natDegree_X_pow] at h2
        rw [Polynomial.natDegree_one] at h1
        omega
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_small hsmall_ne
    rw [hMu1_deg] at hdeg_le
    have : 2 * d ≤ d * (u - 1) := by
      calc 2 * d = d * 2 := by ring
        _ ≤ d * (u - 1) := Nat.mul_le_mul_left d (by omega)
    omega
  · have hdu_one : ((d * u : ℕ) : ZMod 2) = 1 := by
      apply bit_one; rw [Nat.mul_mod, hd_odd, hu]
    have hd1u_zero : (((d - 1) * u : ℕ) : ZMod 2) = 0 := by
      apply bit_zero; rw [Nat.mul_mod, show (d - 1) % 2 = 0 by omega, zero_mul]; rfl
    rw [hdu_one, hd1u_zero, map_one, map_zero, one_mul, zero_mul, add_zero] at hMu1_dvd_rhs
    have hfactor : X ^ (d * u - 1) * W + X ^ (d * u) * Polynomial.derivative W =
        X ^ (d * u - 1) * (W + X * Polynomial.derivative W) := by
      have hexp : d * u = (d * u - 1) + 1 := by
        have : 1 ≤ d * u := Nat.mul_pos (by omega) (by omega)
        omega
      rw [mul_add, ← mul_assoc, ← pow_succ, ← hexp]
    rw [hfactor] at hMu1_dvd_rhs
    have hcop_pow : IsCoprime ((poly m) ^ (u - 1)) (X ^ (d * u - 1)) :=
      (hcop.pow_left).pow_right
    have hdvd_small : (poly m) ^ (u - 1) ∣ W + X * Polynomial.derivative W :=
      hcop_pow.dvd_of_dvd_mul_left hMu1_dvd_rhs
    have hsmall_ne : W + X * Polynomial.derivative W ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : R => p.coeff 0) h0
      rw [coeff_add, hW0, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        zero_mul, add_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hsmall_deg : (W + X * Polynomial.derivative W).natDegree ≤ d := by
      have h1 := Polynomial.natDegree_add_le W (X * Polynomial.derivative W)
      have h2 : (X * Polynomial.derivative W).natDegree ≤ W.natDegree := by
        by_cases hWd0 : Polynomial.derivative W = 0
        · rw [hWd0, mul_zero, Polynomial.natDegree_zero]; omega
        · have hWdeg_pos : 1 ≤ W.natDegree := by
            by_contra h0
            have hW0' : W.natDegree = 0 := by omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero hW0', Polynomial.derivative_C] at hWd0
            exact hWd0 rfl
          have hmul := Polynomial.natDegree_mul_le (p := (X : R)) (q := Polynomial.derivative W)
          have hder_le := Polynomial.natDegree_derivative_le W
          rw [Polynomial.natDegree_X] at hmul
          omega
      omega
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_small hsmall_ne
    rw [hMu1_deg] at hdeg_le
    have : 2 * d ≤ d * (u - 1) := by
      calc 2 * d = d * 2 := by ring
        _ ≤ d * (u - 1) := Nat.mul_le_mul_left d (by omega)
    omega

private lemma one_cycle_structure {m n p : ℕ} (hm : m % 2 = 1) (hm5 : 5 ≤ m) (hp : 0 < p)
    (hcyc : (CLG m)^[p] n = n)
    (hcard : ((Finset.range p).filter
      (fun i => (CLG m)^[i] n % 2 = 0 ∧ (CLG m)^[i + 1] n % 2 = 1)).card = 1) :
    ∃ y j : ℕ, ∃ W : R, 0 < y ∧
      Z m (poly y) = X ^ (2 ^ j) * W ∧
      ((poly m) ^ (2 ^ j) + X ^ (Nat.log 2 m * 2 ^ j)) * W =
        X ^ ((Nat.log 2 m - 1) * 2 ^ j) + 1 := by
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard
  have hr_mem : r ∈ (Finset.range p).filter
      (fun i => (CLG m)^[i] n % 2 = 0 ∧ (CLG m)^[i + 1] n % 2 = 1) := by
    rw [hr_eq]; exact Finset.mem_singleton_self r
  simp only [Finset.mem_filter, Finset.mem_range] at hr_mem
  obtain ⟨hr_lt, hr_ev, hr_odd⟩ := hr_mem
  let y := (CLG m)^[r + 1] n
  have hy_odd : y % 2 = 1 := hr_odd
  have hy_pos : 0 < y := by omega
  have hper_y : (CLG m)^[p] y = y := by
    dsimp only [y]
    rw [← Function.iterate_add_apply, add_comm p (r + 1), Function.iterate_add_apply, hcyc]
  have hcard_y : ((Finset.range p).filter
      (fun i => (CLG m)^[i] y % 2 = 0 ∧ (CLG m)^[i + 1] y % 2 = 1)).card = 1 := by
    simpa [y] using (rotate_minima_card hp hcyc (r + 1)).trans hcard
  have hlast_ev : (CLG m)^[p - 1] y % 2 = 0 := by
    have h1 : (CLG m)^[p - 1] y = (CLG m)^[r] n := by
      simp only [y, ← Function.iterate_add_apply]
      rw [show p - 1 + (r + 1) = r + p by omega, Function.iterate_add_apply, hcyc]
    rw [h1]; exact hr_ev
  have hlast_mem : p - 1 ∈ (Finset.range p).filter
      (fun i => (CLG m)^[i] y % 2 = 0 ∧ (CLG m)^[i + 1] y % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hlast_ev, ?_⟩
    rw [show p - 1 + 1 = p by omega, hper_y]
    exact hy_odd
  have hfilter_y : (Finset.range p).filter
      (fun i => (CLG m)^[i] y % 2 = 0 ∧ (CLG m)^[i + 1] y % 2 = 1) = {p - 1} := by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_y
    rw [hk] at hlast_mem ⊢
    have : p - 1 = k := Finset.mem_singleton.mp hlast_mem
    rw [this]
  have hex_ev : ∃ i, (CLG m)^[i] y % 2 = 0 := ⟨p - 1, hlast_ev⟩
  classical
  let a := Nat.find hex_ev
  have ha_ev : (CLG m)^[a] y % 2 = 0 := Nat.find_spec hex_ev
  have ha_le : a ≤ p - 1 := Nat.find_min' hex_ev hlast_ev
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this] at ha_ev; simp at ha_ev; omega
  have ha_odd : ∀ i, i < a → (CLG m)^[i] y % 2 = 1 := by
    intro i hi
    have hne : (CLG m)^[i] y % 2 ≠ 0 := Nat.find_min hex_ev hi
    omega
  have hrest_ev : ∀ t, a + t < p → (CLG m)^[a + t] y % 2 = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa using ha_ev
    | succ t ih =>
      intro hlt
      have hcur : (CLG m)^[a + t] y % 2 = 0 := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[a + t + 1] y) with he | ho
      · exact he
      · have hmem : a + t ∈ (Finset.range p).filter
            (fun i => (CLG m)^[i] y % 2 = 0 ∧ (CLG m)^[i + 1] y % 2 = 1) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hcur, ho⟩
        rw [hfilter_y, Finset.mem_singleton] at hmem
        omega
  have hodd_y : oddCnt m y p = a := by
    unfold oddCnt
    have hfil : (Finset.range p).filter (fun i => (CLG m)^[i] y % 2 = 1) = Finset.range a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hip, hi1⟩
        by_contra hge
        have hev := hrest_ev (i - a) (by omega)
        rw [show a + (i - a) = i by omega] at hev
        omega
      · intro hia
        exact ⟨by omega, ha_odd i hia⟩
    rw [hfil, Finset.card_range]
  set d := Nat.log 2 m with hd_def
  have hd_eq : (poly m).natDegree = d := poly_natDegree_eq_log m (by omega)
  have hd_ge2 : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
  have hp_eq : p = d * a := by
    have h := (CLG_iter_deg hm hm5 y hy_pos p).2
    rw [hper_y, hd_eq, hodd_y] at h
    omega
  have hb_eq : p - a = (d - 1) * a := by rw [hp_eq, Nat.sub_mul, one_mul]
  let z := (CLG m)^[a] y
  have hZ_eq : X ^ a * Z m (poly z) = (poly m) ^ a * Z m (poly y) :=
    iter_odd_Z hm y a ha_odd
  have hze : ∀ i, i < (d - 1) * a → (CLG m)^[i] z % 2 = 0 := by
    intro i hi
    simp only [z, ← Function.iterate_add_apply, add_comm i a]
    exact hrest_ev i (by omega)
  have hpoly_z : poly z = X ^ ((d - 1) * a) * poly y := by
    have he := iter_even_poly z ((d - 1) * a) hze
    have hz_back : (CLG m)^[(d - 1) * a] z = y := by
      simp only [z, ← Function.iterate_add_apply, ← hb_eq, show p - a + a = p by omega, hper_y]
    rw [hz_back] at he
    exact he.symm
  have hadd_exp : a + (d - 1) * a = d * a := by
    calc a + (d - 1) * a = 1 * a + (d - 1) * a := by ring
      _ = (1 + (d - 1)) * a := by rw [← Nat.add_mul]
      _ = d * a := by rw [show 1 + (d - 1) = d by omega]
  have hmain : ((poly m) ^ a + X ^ (d * a)) * Z m (poly y) = X ^ a * (X ^ ((d - 1) * a) + 1) := by
    have hZa : X ^ a * Z m (poly z) =
        X ^ (d * a) * Z m (poly y) + X ^ (d * a) + X ^ a := by
      rw [hpoly_z]
      unfold Z
      have hda : (X ^ a : R) * X ^ ((d - 1) * a) = X ^ (d * a) := by
        rw [← pow_add, hadd_exp]
      calc
        X ^ a * ((poly m + X) * (X ^ ((d - 1) * a) * poly y) + 1)
            = (X ^ a * X ^ ((d - 1) * a)) * ((poly m + X) * poly y) + X ^ a := by ring
        _ = X ^ (d * a) * ((poly m + X) * poly y) + (X ^ (d * a) + X ^ (d * a)) + X ^ a := by
            rw [hda, char_two_add_self, add_zero]
        _ = X ^ (d * a) * ((poly m + X) * poly y + 1) + X ^ (d * a) + X ^ a := by ring
    rw [hZa] at hZ_eq
    have hsum := congrArg
      (fun q : R => q + (X ^ (d * a) * Z m (poly y) + X ^ (d * a) + X ^ a)) hZ_eq
    have hda' : (X ^ (d * a) : R) + X ^ a = X ^ a * (X ^ ((d - 1) * a) + 1) := by
      rw [mul_add, mul_one, ← pow_add, hadd_exp]
    calc
      ((poly m) ^ a + X ^ (d * a)) * Z m (poly y)
          = ((poly m) ^ a * Z m (poly y) + X ^ (d * a) * Z m (poly y)) +
            ((X ^ (d * a) + X ^ a) + (X ^ (d * a) + X ^ a)) := by
            rw [char_two_add_self, add_zero]; ring
      _ = ((poly m) ^ a * Z m (poly y) + (X ^ (d * a) * Z m (poly y) + X ^ (d * a) + X ^ a)) +
            (X ^ (d * a) + X ^ a) := by ring
      _ = ((X ^ (d * a) * Z m (poly y) + X ^ (d * a) + X ^ a) +
            (X ^ (d * a) * Z m (poly y) + X ^ (d * a) + X ^ a)) + (X ^ (d * a) + X ^ a) := by
            rw [← hsum]
      _ = X ^ (d * a) + X ^ a := by rw [char_two_add_self, zero_add]
      _ = X ^ a * (X ^ ((d - 1) * a) + 1) := hda'
  have hM0 : (poly m).coeff 0 = 1 := by rw [coeff_zero, bit_one hm]
  have hcop : IsCoprime (X ^ a) ((poly m) ^ a) :=
    ((isCoprime_of_coeff_zero_eq_one hM0).symm.pow_left).pow_right
  have hXa_dvd : X ^ a ∣ Z m (poly y) :=
    hcop.dvd_of_dvd_mul_left ⟨Z m (poly z), hZ_eq.symm⟩
  obtain ⟨W, hW⟩ := hXa_dvd
  have hdiv : ((poly m) ^ a + X ^ (d * a)) * W = X ^ ((d - 1) * a) + 1 := by
    apply mul_left_cancel₀ (pow_ne_zero a (Polynomial.X_ne_zero (R := ZMod 2)))
    calc
      X ^ a * (((poly m) ^ a + X ^ (d * a)) * W)
          = ((poly m) ^ a + X ^ (d * a)) * (X ^ a * W) := by ring
      _ = ((poly m) ^ a + X ^ (d * a)) * Z m (poly y) := by rw [← hW]
      _ = X ^ a * (X ^ ((d - 1) * a) + 1) := hmain
  obtain ⟨j, u, hju, hu_odd⟩ := factor_two_pow a ha_pos
  have hpow_dvd : ((poly m) ^ u + X ^ (d * u)) ^ (2 ^ j) ∣ (X ^ ((d - 1) * u) + 1) ^ (2 ^ j) := by
    refine ⟨W, ?_⟩
    rw [add_pow_two_pow, add_pow_two_pow, one_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have e1 : u * 2 ^ j = a := by rw [hju, mul_comm]
    have e2 : d * u * 2 ^ j = d * a := by rw [hju]; ring
    have e3 : (d - 1) * u * 2 ^ j = (d - 1) * a := by rw [hju]; ring
    rw [e1, e2, e3]
    exact hdiv.symm
  have hdvd_u : (poly m) ^ u + X ^ (d * u) ∣ X ^ ((d - 1) * u) + 1 :=
    dvd_of_pow_dvd_pow (by positivity : 0 < 2 ^ j) hpow_dvd
  have hu_eq : u = 1 := odd_u_eq_one_of_dvd hm hm5 hu_odd hdvd_u
  have ha_eq : a = 2 ^ j := by rw [hju, hu_eq, mul_one]
  refine ⟨y, j, W, hy_pos, ?_, ?_⟩
  · rw [← ha_eq]; exact hW
  · rw [← ha_eq]; exact hdiv

private lemma odd_walk_Z {m q a : ℕ} (hm : m % 2 = 1) (P : R)
    (hZ0 : Z m (poly q) = X ^ a * P) :
    ∀ k ≤ a, (∀ i < k, (CLG m)^[i] q % 2 = 1) ∧
      Z m (poly ((CLG m)^[k] q)) = X ^ (a - k) * (poly m) ^ k * P
  | 0, _ => ⟨fun _ hi => by omega, by simpa using hZ0⟩
  | k + 1, hk => by
    obtain ⟨hodd_prev, hZk⟩ := odd_walk_Z hm P hZ0 k (by omega)
    have hM0 : (poly m).coeff 0 = 1 := by rw [coeff_zero, bit_one hm]
    have hk_odd : (CLG m)^[k] q % 2 = 1 := by
      have h0 := congrArg (fun p : R => p.coeff 0) hZk
      have hX0 : (X ^ (a - k) : R).coeff 0 = 0 := by
        rw [coeff_X_pow, ite_eq_right (by omega)]
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hX0, zero_mul, zero_mul] at h0
      unfold Z at h0
      rw [coeff_add, Polynomial.mul_coeff_zero, coeff_add, hM0, Polynomial.coeff_X_zero, add_zero,
        one_mul, coeff_zero, Polynomial.coeff_one_zero] at h0
      rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[k] q) with he | ho
      · rw [bit_zero he, zero_add] at h0; exact absurd h0 one_ne_zero
      · exact ho
    have hstep := step_Z_odd' hm hk_odd
    have hZk1 : Z m (poly ((CLG m)^[k + 1] q)) = X ^ (a - (k + 1)) * (poly m) ^ (k + 1) * P := by
      rw [Function.iterate_succ_apply']
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      rw [hstep, hZk]
      have hexp : a - k = (a - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ, pow_succ]
      ring
    refine ⟨?_, hZk1⟩
    intro i hi
    by_cases hik : i < k
    · exact hodd_prev i hik
    · have : i = k := by omega
      rw [this]; exact hk_odd

private lemma even_walk_poly {m z b : ℕ} (Q : R) (h0 : poly z = X ^ b * Q) :
    ∀ t ≤ b, (∀ i < t, (CLG m)^[i] z % 2 = 0) ∧
      poly ((CLG m)^[t] z) = X ^ (b - t) * Q
  | 0, _ => ⟨fun _ hi => by omega, by simpa using h0⟩
  | t + 1, ht => by
    obtain ⟨hev_prev, hzt⟩ := even_walk_poly Q h0 t (by omega)
    have ht_ev : (CLG m)^[t] z % 2 = 0 := by
      have hc := congrArg (fun p : R => p.coeff 0) hzt
      have hX0 : (X ^ (b - t) : R).coeff 0 = 0 := by
        rw [coeff_X_pow, ite_eq_right (by omega)]
      rw [coeff_zero, Polynomial.mul_coeff_zero, hX0, zero_mul] at hc
      exact parity_eq (b := 0) (by simpa using hc)
    have hstep : X * poly (CLG m ((CLG m)^[t] z)) = poly ((CLG m)^[t] z) := step_even ht_ev
    have hzt1 : poly ((CLG m)^[t + 1] z) = X ^ (b - (t + 1)) * Q := by
      rw [Function.iterate_succ_apply']
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
      rw [hstep, hzt]
      have hexp : b - t = (b - (t + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    refine ⟨?_, hzt1⟩
    intro i hi
    by_cases hit : i < t
    · exact hev_prev i hit
    · have : i = t := by omega
      rw [this]; exact ht_ev

end Collatz.P.S0504Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux Collatz.P.S0504Aux in
theorem Collatz.P.S0504 : Collatz.S.S0504 := by
  intro m hm hm5
  set d := Nat.log 2 m with hd_def
  set l := m - 2 ^ d with hl_def
  have hd_eq : (poly m).natDegree = d := poly_natDegree_eq_log m (by omega)
  have hd_ge2 : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ m)
  have h2d_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hl_pos : 0 < l := by
    have h2d_even : 2 ^ d % 2 = 0 := by
      have : d = (d - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    omega
  have hl_lt : l < 2 ^ d := by rw [pow_succ'] at hm_lt; omega
  have hm_poly : poly m = X ^ d + poly l := by
    have hsum : m = 2 ^ d + l := by omega
    conv_lhs => rw [hsum]
    exact poly_two_pow_add d l hl_lt
  have hL_ne : poly l ≠ 0 := poly_ne_zero_of_pos hl_pos
  have hMX_deg : (poly m + X).natDegree = d := by
    have hlt : (X : R).natDegree < (poly m).natDegree := by
      rw [Polynomial.natDegree_X, hd_eq]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hd_eq]
  have hMX_ne : (poly m + X : R) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hMX_deg; omega
  constructor
  · -- Forward direction: 1-cycle → (T, q)
    rintro ⟨n, p, _hn, hp, hcyc, hcard⟩
    obtain ⟨y, j, W, _hy_pos, hZy, hdiv⟩ := one_cycle_structure hm hm5 hp hcyc hcard
    have hLpow : (poly m) ^ (2 ^ j) + X ^ (d * 2 ^ j) = (poly l) ^ (2 ^ j) := by
      rw [hm_poly, add_pow_two_pow, ← pow_mul]
      calc
        X ^ (d * 2 ^ j) + (poly l) ^ (2 ^ j) + X ^ (d * 2 ^ j)
            = (X ^ (d * 2 ^ j) + X ^ (d * 2 ^ j)) + (poly l) ^ (2 ^ j) := by ring
        _ = (poly l) ^ (2 ^ j) := by rw [char_two_add_self, zero_add]
    have hRpow : X ^ ((d - 1) * 2 ^ j) + 1 = (X ^ (d - 1) + 1 : R) ^ (2 ^ j) := by
      rw [add_pow_two_pow, one_pow, ← pow_mul]
    rw [hLpow, hRpow] at hdiv
    have hL_dvd : poly l ∣ X ^ (d - 1) + 1 :=
      dvd_of_pow_dvd_pow (by positivity : 0 < 2 ^ j) ⟨W, hdiv.symm⟩
    obtain ⟨T_poly, hT_poly⟩ := hL_dvd
    obtain ⟨T, hT_eq⟩ := poly_surj T_poly
    rw [← hT_eq] at hT_poly
    have hT_nat : clMulG l T = 2 ^ (d - 1) ^^^ 1 := by
      apply poly_inj
      rw [poly_mul, ← hT_poly, poly_xor, poly_two_pow, poly_one]
    have hW_eq : W = (poly T) ^ (2 ^ j) := by
      apply mul_left_cancel₀ (pow_ne_zero (2 ^ j) hL_ne)
      rw [hdiv, hT_poly, mul_pow]
    have hMX_dvd_j : (poly m + X) ∣ (X * poly T + 1) ^ (2 ^ j) := by
      refine ⟨poly y, ?_⟩
      rw [add_pow_two_pow, one_pow, mul_pow, ← hW_eq, ← hZy]
      unfold Z
      calc
        (poly m + X) * poly y + 1 + 1 = (poly m + X) * poly y + (1 + 1) := by ring
        _ = (poly m + X) * poly y := by rw [char_two_add_self, add_zero]
    have hMX_dvd_d : (poly m + X) ∣ (X * poly T + 1) ^ d :=
      dvd_pow_natDegree_of_dvd_pow d (poly m + X) (X * poly T + 1) hMX_ne hMX_deg (2 ^ j) hMX_dvd_j
    have hd_le_pow : d ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hMX_dvd_2d : (poly m + X) ∣ (X * poly T + 1) ^ (2 ^ d) :=
      dvd_trans hMX_dvd_d (pow_dvd_pow _ hd_le_pow)
    obtain ⟨Q_poly, hQ_poly⟩ := hMX_dvd_2d
    obtain ⟨q, hq_eq⟩ := poly_surj Q_poly
    rw [← hq_eq] at hQ_poly
    refine ⟨T, hT_nat, q, ?_⟩
    apply poly_inj
    rw [poly_mul, poly_xor, poly_two, ← hQ_poly, poly_iter_sq, poly_xor, poly_double, poly_one]
  · -- Backward direction: (T, q) → 1-cycle at n = q, p = d * 2^d
    rintro ⟨T, hT_nat, q, hq_nat⟩
    have hT_poly : poly l * poly T = X ^ (d - 1) + 1 := by
      have h := congrArg poly hT_nat
      rwa [poly_mul, poly_xor, poly_two_pow, poly_one] at h
    have hq_poly : (poly m + X) * poly q = (X * poly T + 1) ^ (2 ^ d) := by
      have h := congrArg poly hq_nat
      rwa [poly_mul, poly_xor, poly_two, poly_iter_sq, poly_xor, poly_double, poly_one] at h
    set a := 2 ^ d with ha_def
    set b := (d - 1) * a with hb_def
    set p := d * a with hp_def
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := Nat.mul_pos (by omega) ha_pos
    have hp_pos : 0 < p := Nat.mul_pos (by omega) ha_pos
    have hp_split : a + b = p := by
      calc a + b = 1 * a + (d - 1) * a := by ring
        _ = (1 + (d - 1)) * a := by rw [← Nat.add_mul]
        _ = d * a := by rw [show 1 + (d - 1) = d by omega]
    -- q is positive (in fact odd)
    have hM0 : (poly m).coeff 0 = 1 := by rw [coeff_zero, bit_one hm]
    have hq_odd : q % 2 = 1 := by
      have h0 := congrArg (fun r : R => r.coeff 0) hq_poly
      have hR0 : ((X * poly T + 1) ^ a).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
          Polynomial.eval_one, zero_add, one_pow]
      rw [Polynomial.mul_coeff_zero, coeff_add, hM0, Polynomial.coeff_X_zero, add_zero, one_mul,
        coeff_zero, hR0] at h0
      exact parity_eq (b := 1) (by simpa using h0)
    have hq_pos : 0 < q := by omega
    -- Z m (poly q) = X^a * (poly T)^a
    have hZq : Z m (poly q) = X ^ a * (poly T) ^ a := by
      unfold Z
      rw [hq_poly, add_pow_two_pow, one_pow, mul_pow]
      calc
        X ^ a * (poly T) ^ a + 1 + 1 = X ^ a * (poly T) ^ a + (1 + 1) := by ring
        _ = X ^ a * (poly T) ^ a := by rw [char_two_add_self, add_zero]
    -- Walk a odd steps
    obtain ⟨hodd_walk, hZa⟩ := odd_walk_Z hm ((poly T) ^ a) hZq a le_rfl
    rw [Nat.sub_self, pow_zero, one_mul] at hZa
    -- Compute poly ((CLG m)^[a] q) = X^b * poly q
    have hya_poly : poly ((CLG m)^[a] q) = X ^ b * poly q := by
      have hZ_eq : Z m (poly ((CLG m)^[a] q)) = Z m (X ^ b * poly q) := by
        rw [hZa]
        have hMa : (poly m) ^ a = X ^ p + (poly l) ^ a := by
          rw [hm_poly, add_pow_two_pow, ← pow_mul]
        have hLTa : (poly l) ^ a * (poly T) ^ a = X ^ b + 1 := by
          rw [← mul_pow, hT_poly, add_pow_two_pow, one_pow, ← pow_mul]
        have hXp : (X ^ p : R) = X ^ b * X ^ a := by
          rw [← pow_add, add_comm, hp_split]
        unfold Z
        calc
          (poly m) ^ a * (poly T) ^ a
              = (X ^ p + (poly l) ^ a) * (poly T) ^ a := by rw [hMa]
          _ = X ^ p * (poly T) ^ a + (poly l) ^ a * (poly T) ^ a := by ring
          _ = X ^ b * (X ^ a * (poly T) ^ a) + (X ^ b + 1) := by rw [hXp, hLTa]; ring
          _ = X ^ b * (X ^ a * (poly T) ^ a + 1) + 1 := by ring
          _ = X ^ b * ((X * poly T + 1) ^ a) + 1 := by
                rw [add_pow_two_pow, one_pow, mul_pow]
          _ = (poly m + X) * (X ^ b * poly q) + 1 := by rw [← hq_poly]; ring
      unfold Z at hZ_eq
      have hmul_eq : (poly m + X) * poly ((CLG m)^[a] q) = (poly m + X) * (X ^ b * poly q) :=
        add_right_cancel hZ_eq
      exact mul_left_cancel₀ hMX_ne hmul_eq
    -- Walk b even steps back to q
    obtain ⟨hev_walk, hzb⟩ := even_walk_poly (m := m) (poly q) hya_poly b le_rfl
    rw [Nat.sub_self, pow_zero, one_mul] at hzb
    have hcyc : (CLG m)^[p] q = q := by
      apply poly_inj
      rw [← hp_split, add_comm, Function.iterate_add_apply]
      exact hzb
    -- Filter of even-to-odd transitions is {p - 1}
    have hfil : (Finset.range p).filter
        (fun i => (CLG m)^[i] q % 2 = 0 ∧ (CLG m)^[i + 1] q % 2 = 1) = {p - 1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hip, hev, hodd⟩
        by_contra hne
        by_cases hia : i < a
        · have := hodd_walk i hia; omega
        · have hi1 : i + 1 < p := by omega
          have hev1 : (CLG m)^[i + 1] q % 2 = 0 := by
            have := hev_walk (i + 1 - a) (by omega)
            rw [← Function.iterate_add_apply, show i + 1 - a + a = i + 1 by omega] at this
            exact this
          omega
      · intro hi
        subst hi
        refine ⟨by omega, ?_, ?_⟩
        · have := hev_walk (p - 1 - a) (by omega)
          rw [← Function.iterate_add_apply, show p - 1 - a + a = p - 1 by omega] at this
          exact this
        · rw [show p - 1 + 1 = p by omega, hcyc]
          exact hq_odd
    exact ⟨q, p, hq_pos, hp_pos, hcyc, by rw [hfil, Finset.card_singleton]⟩
