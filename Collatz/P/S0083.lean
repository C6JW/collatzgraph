import Collatz.S.S0083
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas

open Collatz.D.CarryLessFamily Polynomial

namespace Collatz.P.S0083Aux

private theorem testBit_add_disjoint : ∀ i a b : ℕ,
    (∀ j, ¬ (a.testBit j = true ∧ b.testBit j = true)) →
    (a + b).testBit i = (a.testBit i || b.testBit i)
  | 0, a, b, h => by
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp_all [Nat.add_mod]
  | i + 1, a, b, h => by
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    apply testBit_add_disjoint i (a / 2) (b / 2)
    intro j
    have hj := h (j + 1)
    rwa [Nat.testBit_succ, Nat.testBit_succ] at hj

private theorem sum_two_pow_testBit (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, 2 ^ j).testBit i = decide (i ∈ s) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rw [testBit_add_disjoint]
    · rw [Nat.testBit_two_pow, ih]
      by_cases hia : a = i
      · subst hia; simp
      · simp [hia, Ne.symm hia]
    · intro j ⟨h1, h2⟩
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h1
      rw [ih, decide_eq_true_eq] at h2
      exact ha (h1 ▸ h2)

/-- Encode a polynomial over `ZMod 2` as a natural number via its binary digits. -/
noncomputable def toNat (f : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ f.support, 2 ^ i

private theorem zmod2_ne_zero_iff (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by
  have h : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with rfl | rfl <;> decide

private theorem toNat_testBit (f : Polynomial (ZMod 2)) (i : ℕ) :
    (toNat f).testBit i = decide (f.coeff i = 1) := by
  unfold toNat
  rw [sum_two_pow_testBit]
  simp only [Polynomial.mem_support_iff, zmod2_ne_zero_iff]

private theorem toNat_add (f g : Polynomial (ZMod 2)) :
    toNat (f + g) = toNat f ^^^ toNat g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, toNat_testBit, toNat_testBit, toNat_testBit, Polynomial.coeff_add]
  generalize f.coeff i = x
  generalize g.coeff i = y
  fin_cases x <;> fin_cases y <;> rfl

private theorem toNat_one : toNat 1 = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [toNat_testBit]
  cases i with
  | zero => simp
  | succ i => simp [Nat.testBit_succ, Polynomial.coeff_one]

private theorem toNat_X_mul (f : Polynomial (ZMod 2)) :
    toNat (X * f) = 2 * toNat f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [toNat_testBit]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega : 0 < 2), toNat_testBit,
      Polynomial.coeff_X_mul]

private theorem toNat_X_sq_mul (f : Polynomial (ZMod 2)) :
    toNat (X ^ 2 * f) = 4 * toNat f := by
  rw [sq, mul_assoc, toNat_X_mul, toNat_X_mul]; ring

private theorem toNat_mod_two (f : Polynomial (ZMod 2)) :
    toNat f % 2 = 1 ↔ f.coeff 0 = 1 := by
  have h := toNat_testBit f 0
  simp only [Nat.testBit_zero, decide_eq_decide] at h
  exact h

private theorem CL5_even_step (f : Polynomial (ZMod 2)) :
    CL5 (toNat (X * f)) = toNat f := by
  rw [toNat_X_mul]
  unfold CL5
  rw [if_pos (by omega)]
  omega

private theorem CL5_even_iter (f : Polynomial (ZMod 2)) : ∀ k,
    CL5^[k] (toNat (X ^ k * f)) = toNat f
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, CL5_even_step]
    exact CL5_even_iter f k

private theorem CL5_odd_step {f g : Polynomial (ZMod 2)}
    (hodd : f.coeff 0 = 1) (hrel : (1 + X ^ 2) * f + 1 = X * g) :
    CL5 (toNat f) = toNat g := by
  have hm : toNat f % 2 = 1 := (toNat_mod_two f).mpr hodd
  unfold CL5
  rw [if_neg (by omega)]
  have h1 : toNat ((1 + X ^ 2) * f + 1) = toNat f ^^^ (4 * toNat f) ^^^ 1 := by
    have hexp : (1 + X ^ 2) * f + 1 = f + X ^ 2 * f + 1 := by ring
    rw [hexp, toNat_add, toNat_add, toNat_X_sq_mul, toNat_one]
  rw [← h1, hrel, toNat_X_mul]
  omega

/-- Orbit polynomials starting from `f 0 = (1 + X + X^2)^(2 * 2^k - 1)`. -/
noncomputable def orbit (k : ℕ) : ℕ → Polynomial (ZMod 2)
  | 0 => (1 + X + X ^ 2) ^ (2 * 2 ^ k - 1)
  | j + 1 => Polynomial.divX ((1 + X ^ 2) * orbit k j + 1)

private theorem base_mul_orbit_zero (k : ℕ) :
    (1 + X + X ^ 2) * orbit k 0 = 1 + (1 + X ^ (2 * 2 ^ k)) * X ^ (2 * 2 ^ k) := by
  unfold orbit
  have hpos : 1 ≤ 2 * 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have hsub : 2 * 2 ^ k - 1 + 1 = 2 * 2 ^ k := by omega
  rw [← pow_succ', hsub]
  have heq : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  rw [heq, add_pow_char_pow (R := Polynomial (ZMod 2)) (p := 2),
    add_pow_char_pow (R := Polynomial (ZMod 2)) (p := 2), one_pow, ← pow_mul]
  rw [two_mul, pow_add]
  ring

private theorem orbit_inv (k : ℕ) : ∀ j, j ≤ 2 * 2 ^ k →
    (1 + X + X ^ 2) * orbit k j =
      1 + (1 + X ^ 2) ^ j * (1 + X ^ (2 * 2 ^ k)) * X ^ (2 * 2 ^ k - j)
  | 0, _ => by
    simpa using base_mul_orbit_zero k
  | j + 1, hj => by
    have ih := orbit_inv k j (by omega)
    have hcoeff0 : (orbit k j).coeff 0 = 1 := by
      have h0 := congrArg (fun p => p.coeff 0) ih
      have hpos : 0 ≠ 2 * 2 ^ k - j := by omega
      simp [Polynomial.coeff_mul_X_pow', hpos] at h0
      exact h0
    have hconst0 : ((1 + X ^ 2) * orbit k j + 1).coeff 0 = 0 := by
      simp [Polynomial.mul_coeff_zero, hcoeff0]
      decide
    have hdiv : X * orbit k (j + 1) = (1 + X ^ 2) * orbit k j + 1 := by
      change X * Polynomial.divX ((1 + X ^ 2) * orbit k j + 1) = _
      have h := Polynomial.X_mul_divX_add ((1 + X ^ 2) * orbit k j + 1)
      rw [hconst0, map_zero, add_zero] at h
      exact h
    have hX : X * ((1 + X + X ^ 2) * orbit k (j + 1)) =
        X * (1 + (1 + X ^ 2) ^ (j + 1) * (1 + X ^ (2 * 2 ^ k)) * X ^ (2 * 2 ^ k - (j + 1))) := by
      have hsub : 2 * 2 ^ k - j = (2 * 2 ^ k - (j + 1)) + 1 := by omega
      have h2 : (1 + X ^ 2 : Polynomial (ZMod 2)) + (1 + X + X ^ 2) = X := by
        have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := CharTwo.add_self_eq_zero 1
        have hxx : (X ^ 2 : Polynomial (ZMod 2)) + X ^ 2 = 0 := CharTwo.add_self_eq_zero (X ^ 2)
        calc (1 + X ^ 2) + (1 + X + X ^ 2)
            = (1 + 1) + X + (X ^ 2 + X ^ 2) := by ring
          _ = X := by rw [h11, hxx, zero_add, add_zero]
      calc X * ((1 + X + X ^ 2) * orbit k (j + 1))
          = (1 + X + X ^ 2) * (X * orbit k (j + 1)) := by ring
        _ = (1 + X + X ^ 2) * ((1 + X ^ 2) * orbit k j + 1) := by rw [hdiv]
        _ = (1 + X ^ 2) * ((1 + X + X ^ 2) * orbit k j) + (1 + X + X ^ 2) := by ring
        _ = (1 + X ^ 2) * (1 + (1 + X ^ 2) ^ j * (1 + X ^ (2 * 2 ^ k)) * X ^ (2 * 2 ^ k - j)) +
              (1 + X + X ^ 2) := by rw [ih]
        _ = ((1 + X ^ 2) + (1 + X + X ^ 2)) +
              (1 + X ^ 2) ^ (j + 1) * (1 + X ^ (2 * 2 ^ k)) *
                (X ^ (2 * 2 ^ k - (j + 1)) * X) := by
            rw [hsub, pow_succ, pow_succ]; ring
        _ = X * (1 + (1 + X ^ 2) ^ (j + 1) * (1 + X ^ (2 * 2 ^ k)) *
              X ^ (2 * 2 ^ k - (j + 1))) := by
            rw [h2]; ring
    exact mul_left_cancel₀ Polynomial.X_ne_zero hX

private theorem orbit_iter_CL5 (k : ℕ) : ∀ j, j ≤ 2 * 2 ^ k →
    CL5^[j] (toNat (orbit k 0)) = toNat (orbit k j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', orbit_iter_CL5 k j (by omega)]
    have ih := orbit_inv k j (by omega)
    have hcoeff0 : (orbit k j).coeff 0 = 1 := by
      have h0 := congrArg (fun p => p.coeff 0) ih
      have hpos : 0 ≠ 2 * 2 ^ k - j := by omega
      simp [Polynomial.coeff_mul_X_pow', hpos] at h0
      exact h0
    have hconst0 : ((1 + X ^ 2) * orbit k j + 1).coeff 0 = 0 := by
      simp [Polynomial.mul_coeff_zero, hcoeff0]
      decide
    have hdiv : (1 + X ^ 2) * orbit k j + 1 = X * orbit k (j + 1) := by
      change _ = X * Polynomial.divX ((1 + X ^ 2) * orbit k j + 1)
      have h := Polynomial.X_mul_divX_add ((1 + X ^ 2) * orbit k j + 1)
      rw [hconst0, map_zero, add_zero] at h
      exact h.symm
    exact CL5_odd_step hcoeff0 hdiv

private theorem orbit_end (k : ℕ) :
    orbit k (2 * 2 ^ k) = X ^ (2 * 2 ^ k) * orbit k 0 := by
  have h1 := orbit_inv k (2 * 2 ^ k) le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at h1
  have hpow : (1 + X ^ 2 : Polynomial (ZMod 2)) ^ (2 * 2 ^ k) =
      1 + X ^ (2 * (2 * 2 ^ k)) := by
    have heq : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    rw [heq, add_pow_char_pow (R := Polynomial (ZMod 2)) (p := 2), one_pow, ← pow_mul]
  have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have h2 : (1 + X + X ^ 2) * orbit k (2 * 2 ^ k) =
      (1 + X + X ^ 2) * (X ^ (2 * 2 ^ k) * orbit k 0) := by
    rw [h1, hpow]
    calc 1 + (1 + X ^ (2 * (2 * 2 ^ k))) * (1 + X ^ (2 * 2 ^ k))
        = (1 + 1) + X ^ (2 * 2 ^ k) * (1 + (1 + X ^ (2 * 2 ^ k)) * X ^ (2 * 2 ^ k)) := by
          rw [two_mul, pow_add]; ring
      _ = X ^ (2 * 2 ^ k) * (1 + (1 + X ^ (2 * 2 ^ k)) * X ^ (2 * 2 ^ k)) := by
          rw [h11, zero_add]
      _ = X ^ (2 * 2 ^ k) * ((1 + X + X ^ 2) * orbit k 0) := by
          rw [base_mul_orbit_zero]
      _ = (1 + X + X ^ 2) * (X ^ (2 * 2 ^ k) * orbit k 0) := by ring
  have hne : (1 + X + X ^ 2 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  exact mul_left_cancel₀ hne h2

private theorem toNat_orbit_zero_ge (k : ℕ) : 2 ^ k ≤ toNat (orbit k 0) := by
  have hmonic : (1 + X + X ^ 2 : Polynomial (ZMod 2)).Monic := by
    have : (1 + X + X ^ 2 : Polynomial (ZMod 2)) = X ^ 2 + (X + 1) := by ring
    rw [this]
    exact (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
  have hdeg : (1 + X + X ^ 2 : Polynomial (ZMod 2)).natDegree = 2 := by
    have : (1 + X + X ^ 2 : Polynomial (ZMod 2)) = X ^ 2 + (X + 1) := by ring
    rw [this]; compute_degree!
  have hmonic_pow : (orbit k 0).Monic := hmonic.pow (2 * 2 ^ k - 1)
  have hdeg_pow : (orbit k 0).natDegree = 2 * (2 * 2 ^ k - 1) := by
    unfold orbit
    rw [hmonic.natDegree_pow, hdeg]; ring
  have hmem : (orbit k 0).natDegree ∈ (orbit k 0).support := by
    rw [Polynomial.mem_support_iff, ← Polynomial.leadingCoeff, hmonic_pow.leadingCoeff]
    decide
  have hle : 2 ^ (orbit k 0).natDegree ≤ toNat (orbit k 0) :=
    Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hmem
  rw [hdeg_pow] at hle
  have hk : k ≤ 2 * (2 * 2 ^ k - 1) := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  exact (Nat.pow_le_pow_right (by omega) hk).trans hle

end Collatz.P.S0083Aux

open Collatz.P.S0083Aux in
theorem Collatz.P.S0083 : Collatz.S.S0083 := by
  intro B
  let k := B + 1
  refine ⟨toNat (orbit k 0), ?_, 4 * 2 ^ k, by positivity, ?_⟩
  · have h1 : B < 2 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    exact lt_of_lt_of_le h1 (toNat_orbit_zero_ge k)
  · have hadd : 4 * 2 ^ k = 2 * 2 ^ k + 2 * 2 ^ k := by ring
    rw [hadd, Function.iterate_add_apply, orbit_iter_CL5 k (2 * 2 ^ k) le_rfl,
      orbit_end k, CL5_even_iter]
