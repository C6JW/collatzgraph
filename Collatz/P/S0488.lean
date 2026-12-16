import Collatz.S.S0488
import Collatz.P.S0125

namespace Collatz.P.S0488Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux

private lemma coeff_eq_zero_iff_testBit_false (a k : ℕ) :
    (poly a).coeff k = 0 ↔ a.testBit k = false := by
  induction k generalizing a with
  | zero =>
    rw [S0125Aux.coeff_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [bit_zero h, h]
    · simp [bit_one h, h]
  | succ k ih =>
    rw [expand a, coeff_add, coeff_C, ite_eq_right (Nat.succ_ne_zero k), zero_add,
      coeff_X_mul, Nat.testBit_succ]
    exact ih (a / 2)

private lemma coeff_sq_odd (p : R) (j : ℕ) : (p ^ 2).coeff (2 * j + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_pow_char (p := 2), coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [monomial_pow, coeff_monomial]
    simp [show n * 2 ≠ 2 * j + 1 by omega]

private lemma coeff_mul_sq_eq_of_lt {M F : R} (hM0 : M.coeff 0 = 1) {j : ℕ}
    (hprev : ∀ t < j, F.coeff (2 * t + 1) = 0) :
    (M ^ 2 * F).coeff (2 * j + 1) = F.coeff (2 * j + 1) := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0, 2 * j + 1)]
  · have hM20 : (M ^ 2).coeff 0 = 1 := by
      rw [pow_two, mul_coeff_zero, hM0, mul_one]
    rw [hM20, one_mul]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.mod_two_eq_zero_or_one x.1 with he | ho
    · have hx1_pos : 0 < x.1 := by
        by_contra h0
        have : x.1 = 0 := by omega
        apply hne
        ext <;> omega
      have ht : x.2 = 2 * (j - x.1 / 2) + 1 ∧ j - x.1 / 2 < j := by omega
      rw [ht.1, hprev _ ht.2, mul_zero]
    · have hx1_odd : x.1 = 2 * (x.1 / 2) + 1 := by omega
      rw [hx1_odd, coeff_sq_odd, zero_mul]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]
    omega

private lemma coeff_mul_sq_odd_iff {M F : R} (hM0 : M.coeff 0 = 1) (k : ℕ) :
    (∀ j < k, (M ^ 2 * F).coeff (2 * j + 1) = 0) ↔ (∀ j < k, F.coeff (2 * j + 1) = 0) := by
  constructor
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hprev : ∀ t < j, F.coeff (2 * t + 1) = 0 := fun t ht => ih t ht (lt_trans ht hj)
      rw [← coeff_mul_sq_eq_of_lt hM0 hprev]
      exact h j hj
  · intro h j hj
    rw [coeff_mul_sq_eq_of_lt hM0 (fun t ht => h t (lt_trans ht hj))]
    exact h j hj

private lemma first_pair_iff {m n : ℕ} (hm : m % 2 = 1) :
    n % 2 = CLG m n % 2 ↔ ((poly m + X) * poly n).coeff 1 = 0 := by
  have hm0 : (poly m).coeff 0 = 1 := by rw [S0125Aux.coeff_zero, bit_one hm]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hF : (poly m + X) * poly n = X * ((poly m + X) * poly (CLG m n)) := by
      rw [← step_even (m := m) hn]; ring
    rw [hF, coeff_X_mul, mul_coeff_zero, coeff_add, hm0, coeff_X_zero, add_zero, one_mul,
      S0125Aux.coeff_zero, hn]
    rcases Nat.mod_two_eq_zero_or_one (CLG m n) with h1 | h1
    · simp [h1, bit_zero h1]
    · simp [h1, bit_one h1]
  · have hstep : poly m * poly n = X * poly (CLG m n) + 1 := by
      have h := step_odd hm hn
      have h2 := congrArg (· + (1 : R)) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using h2.symm
    have hF : (poly m + X) * poly n = 1 + X * (poly (CLG m n) + poly n) := by
      calc (poly m + X) * poly n = poly m * poly n + X * poly n := by ring
        _ = (X * poly (CLG m n) + 1) + X * poly n := by rw [hstep]
        _ = 1 + X * (poly (CLG m n) + poly n) := by ring
    rw [hF, coeff_add, coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add,
      coeff_X_mul, coeff_add, S0125Aux.coeff_zero, S0125Aux.coeff_zero, bit_one hn, hn]
    rcases Nat.mod_two_eq_zero_or_one (CLG m n) with h1 | h1
    · simp [h1, bit_zero h1]
    · simp [h1, bit_one h1, CharTwo.add_self_eq_zero]

private lemma odd_two_step_eq {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1)
    (hn1 : CLG m n % 2 = 1) :
    X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) =
      (poly m) ^ 2 * ((poly m + X) * poly n) + (poly m + X) ^ 2 := by
  change X ^ 2 * ((poly m + X) * poly (CLG m (CLG m n))) = _
  have h1 := step_odd hm hn
  have h2 := step_odd hm hn1
  calc X ^ 2 * ((poly m + X) * poly (CLG m (CLG m n)))
      = X * (poly m + X) * (X * poly (CLG m (CLG m n))) := by ring
    _ = X * (poly m + X) * (poly m * poly (CLG m n) + 1) := by rw [h2]
    _ = (poly m + X) * (poly m * (X * poly (CLG m n)) + X) := by ring
    _ = (poly m + X) * (poly m * (poly m * poly n + 1) + X) := by rw [h1]
    _ = (poly m) ^ 2 * ((poly m + X) * poly n) + (poly m + X) ^ 2 := by ring

private lemma main_iff (m : ℕ) (hm : m % 2 = 1) :
    ∀ i n : ℕ,
      (∀ j : ℕ, j < i → (CLG m)^[2 * j] n % 2 = (CLG m)^[2 * j + 1] n % 2) ↔
        ∀ j : ℕ, j < i → ((poly m + X) * poly n).coeff (2 * j + 1) = 0 := by
  intro i
  induction i with
  | zero =>
    intro n
    simp
  | succ i ih =>
    intro n
    have hsplit_lhs :
        (∀ j : ℕ, j < i + 1 → (CLG m)^[2 * j] n % 2 = (CLG m)^[2 * j + 1] n % 2) ↔
          (n % 2 = CLG m n % 2 ∧
            ∀ r : ℕ, r < i →
              (CLG m)^[2 * r] ((CLG m)^[2] n) % 2 =
                (CLG m)^[2 * r + 1] ((CLG m)^[2] n) % 2) := by
      constructor
      · intro h
        refine ⟨h 0 (Nat.zero_lt_succ i), fun r hr => ?_⟩
        have h' := h (r + 1) (Nat.succ_lt_succ hr)
        simpa [← Function.iterate_add_apply, show 2 * (r + 1) = 2 * r + 2 by omega,
          show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using h'
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ r =>
          have h' := hrest r (Nat.lt_of_succ_lt_succ hj)
          simpa [← Function.iterate_add_apply, show 2 * (r + 1) = 2 * r + 2 by omega,
            show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using h'
    rw [hsplit_lhs, ih ((CLG m)^[2] n)]
    have hfirst := first_pair_iff (m := m) (n := n) hm
    have hm0 : (poly m).coeff 0 = 1 := by rw [S0125Aux.coeff_zero, bit_one hm]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      have hc1 : ((poly m + X) * poly n).coeff 1 = 0 := hfirst.mp h0
      cases j with
      | zero => exact hc1
      | succ r =>
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn
        · have hn1 : CLG m n % 2 = 0 := by omega
          have hF : (poly m + X) * poly n = X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) := by
            change (poly m + X) * poly n = X ^ 2 * ((poly m + X) * poly (CLG m (CLG m n)))
            rw [← step_even (m := m) hn, ← step_even (m := m) hn1]; ring
          rw [hF, show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
            show X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) =
              ((poly m + X) * poly ((CLG m)^[2] n)) * X ^ 2 by ring,
            coeff_mul_X_pow]
          exact hrest r (Nat.lt_of_succ_lt_succ hj)
        · have hn1 : CLG m n % 2 = 1 := by omega
          have hmul : ∀ t < i + 1, ((poly m) ^ 2 * ((poly m + X) * poly n)).coeff (2 * t + 1) = 0 := by
            intro t ht
            cases t with
            | zero =>
              rw [coeff_mul_sq_eq_of_lt hm0 (fun _ h => absurd h (Nat.not_lt_zero _))]
              exact hc1
            | succ s =>
              have heq := odd_two_step_eq hm hn hn1
              have hcoeff := congrArg (fun p : R => p.coeff (2 * (s + 1) + 1)) heq
              rw [coeff_add, coeff_sq_odd, add_zero,
                show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega,
                show X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) =
                  ((poly m + X) * poly ((CLG m)^[2] n)) * X ^ 2 by ring,
                coeff_mul_X_pow] at hcoeff
              rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, ← hcoeff]
              exact hrest s (Nat.lt_of_succ_lt_succ ht)
          exact (coeff_mul_sq_odd_iff hm0 (i + 1)).mp hmul (r + 1) hj
    · intro h
      have hc1 : ((poly m + X) * poly n).coeff 1 = 0 := h 0 (Nat.zero_lt_succ i)
      have h0 : n % 2 = CLG m n % 2 := hfirst.mpr hc1
      refine ⟨h0, fun r hr => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have hn1 : CLG m n % 2 = 0 := by omega
        have hF : (poly m + X) * poly n = X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) := by
          change (poly m + X) * poly n = X ^ 2 * ((poly m + X) * poly (CLG m (CLG m n)))
          rw [← step_even (m := m) hn, ← step_even (m := m) hn1]; ring
        have h' := h (r + 1) (Nat.succ_lt_succ hr)
        rw [hF, show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
          show X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) =
            ((poly m + X) * poly ((CLG m)^[2] n)) * X ^ 2 by ring,
          coeff_mul_X_pow] at h'
        exact h'
      · have hn1 : CLG m n % 2 = 1 := by omega
        have hmul := (coeff_mul_sq_odd_iff hm0 (i + 1)).mpr h (r + 1) (Nat.succ_lt_succ hr)
        have heq := odd_two_step_eq hm hn hn1
        have hcoeff := congrArg (fun p : R => p.coeff (2 * (r + 1) + 1)) heq
        rw [coeff_add, coeff_sq_odd, add_zero,
          show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
          show X ^ 2 * ((poly m + X) * poly ((CLG m)^[2] n)) =
            ((poly m + X) * poly ((CLG m)^[2] n)) * X ^ 2 by ring,
          coeff_mul_X_pow] at hcoeff
        rw [hcoeff, ← show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega]
        exact hmul

end Collatz.P.S0488Aux

open Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0488Aux in
theorem Collatz.P.S0488 : Collatz.S.S0488 := by
  intro m n i hm
  rw [main_iff m hm i n]
  constructor <;> intro h j hj
  · rw [← coeff_eq_zero_iff_testBit_false, poly_mul, poly_xor, poly_two]
    exact h j hj
  · have h' := h j hj
    rw [← coeff_eq_zero_iff_testBit_false, poly_mul, poly_xor, poly_two] at h'
    exact h'
