import Collatz.S.S0499
import Collatz.P.S0125

namespace Collatz.P.S0499Aux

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

private lemma poly_twentyseven : poly 27 = M * (X ^ 2 + 1) := by
  rw [show (27 : ℕ) = clMulG 7 5 by decide, poly_mul, poly_seven, poly_five]

private lemma poly_273 : poly 273 = M ^ 4 := by
  have h : (273 : ℕ) = clMulG (clMulG 7 7) (clMulG 7 7) := by decide
  rw [h, poly_mul, poly_mul, poly_seven]
  ring

private lemma char_two_add_self (p : R) : p + p = 0 := by
  have h : (2 : R) = 0 := by
    change ((2 : ℕ) : R) = 0
    rw [← map_natCast C 2]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  calc
    p + p = (2 : R) * p := by ring
    _ = 0 := by rw [h, zero_mul]

private lemma M_pow_four : M ^ 4 = X ^ 8 + X ^ 4 + 1 := by
  unfold M
  have h2 : (X ^ 2 + X + 1 : R) ^ 2 = X ^ 4 + X ^ 2 + 1 := by
    calc
      (X ^ 2 + X + 1 : R) ^ 2 = (X ^ 4 + X ^ 2 + 1) + (X ^ 3 + X ^ 3) + (X ^ 2 + X ^ 2) + (X + X) := by ring
      _ = X ^ 4 + X ^ 2 + 1 := by
        rw [char_two_add_self, char_two_add_self, char_two_add_self]; ring
  calc
    (X ^ 2 + X + 1 : R) ^ 4 = ((X ^ 2 + X + 1 : R) ^ 2) ^ 2 := by ring
    _ = (X ^ 4 + X ^ 2 + 1 : R) ^ 2 := by rw [h2]
    _ = (X ^ 8 + X ^ 4 + 1) + (X ^ 6 + X ^ 6) + (X ^ 4 + X ^ 4) + (X ^ 2 + X ^ 2) := by ring
    _ = X ^ 8 + X ^ 4 + 1 := by
      rw [char_two_add_self, char_two_add_self, char_two_add_self]; ring

private lemma M_natDegree : M.natDegree = 2 := by
  unfold M
  have h1 : (X ^ 2 : R).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have h2 : (X + 1 : R).natDegree < (X ^ 2 : R).natDegree := by
    rw [h1]
    calc
      (X + 1 : R).natDegree ≤ max (X : R).natDegree (1 : R).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ = 1 := by simp
      _ < 2 := by decide
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma M_ne_zero : M ≠ 0 := by
  intro h
  have := M_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  omega

private lemma poly_lt_four_deg_lt_two {c : ℕ} (hc : c < 4) : (poly c).natDegree < 2 := by
  interval_cases c
  · simp [poly_zero]
  · simp [poly_one]
  · simp [poly_two]
  · rw [expand 3, show 3 / 2 = 1 by decide, poly_one]
    have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
    rw [h3, map_one]
    calc
      (1 + X * 1 : R).natDegree ≤ max (1 : R).natDegree (X * 1 : R).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ < 2 := by simp

private lemma not_M_dvd_of_pos_lt_four {c : ℕ} (hc0 : 0 < c) (hc4 : c < 4) : ¬ M ∣ poly c := by
  rintro ⟨q, hq⟩
  have hcne : poly c ≠ 0 := by
    intro h0
    have := poly_inj (h0.trans poly_zero.symm)
    omega
  have hqne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hcne hq
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul M_ne_zero hqne, M_natDegree] at hdeg
  have hlt := poly_lt_four_deg_lt_two hc4
  omega

private lemma not_M_dvd_step_odd {x : ℕ} (hx : x % 2 = 1) : ¬ M ∣ poly (CLG 7 x) := by
  rintro ⟨q, hq⟩
  have hstep := step_odd (m := 7) (by decide) hx
  rw [poly_seven, hq] at hstep
  have h1 : M ∣ (1 : R) := by
    refine ⟨X * q + poly x, ?_⟩
    calc
      (1 : R) = (M * poly x + 1) + M * poly x := by
        rw [add_comm (M * poly x) 1, add_assoc, char_two_add_self, add_zero]
      _ = X * (M * q) + M * poly x := by rw [← hstep]
      _ = M * (X * q + poly x) := by ring
  rw [← poly_one] at h1
  exact not_M_dvd_of_pos_lt_four (by decide) (by decide) h1

private lemma not_M_dvd_step {x : ℕ} (hx : ¬ M ∣ poly x) : ¬ M ∣ poly (CLG 7 x) := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · rintro ⟨q, hq⟩
    have hstep := step_even (m := 7) he
    rw [hq] at hstep
    exact hx ⟨X * q, by rw [← hstep]; ring⟩
  · exact not_M_dvd_step_odd ho

private lemma not_M_dvd_iter {x : ℕ} (hx : x % 2 = 1) :
    ∀ k : ℕ, 0 < k → ¬ M ∣ poly ((CLG 7)^[k] x)
  | 0, hk => by omega
  | 1, _ => by simpa using not_M_dvd_step_odd hx
  | k + 2, _ => by
    rw [Function.iterate_succ_apply']
    exact not_M_dvd_step (not_M_dvd_iter hx (k + 1) (by omega))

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

private lemma superpose :
    ∀ (k : ℕ) (n b : ℕ) (H : R),
      poly n = X ^ k * H + poly b →
      poly ((CLG 7)^[k] n) = M ^ (oddCount (CLG 7) b k) * H + poly ((CLG 7)^[k] b)
  | 0, n, b, H, h => by simpa [oddCount] using h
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
      have ih := superpose k (CLG 7 n) (CLG 7 b) H hstep
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ_start, hb,
        zero_add]
      exact ih
    · have hn : n % 2 = 1 := by omega
      have hstep : poly (CLG 7 n) = X ^ k * (M * H) + poly (CLG 7 b) := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
        rw [step_odd (m := 7) (by decide) hn, poly_seven, h, mul_add X,
          step_odd (m := 7) (by decide) hb, poly_seven, pow_succ']
        ring
      have ih := superpose k (CLG 7 n) (CLG 7 b) (M * H) hstep
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ_start, hb,
        ih, add_comm 1, pow_succ]
      ring

private def stretch4 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + 16 * stretch4 ((n + 1) / 2)

private lemma stretch4_zero : stretch4 0 = 0 := by simp [stretch4]

private lemma stretch4_expand (q : ℕ) : stretch4 q = q % 2 + 16 * stretch4 (q / 2) := by
  cases q with
  | zero => simp [stretch4]
  | succ q => rw [stretch4]

private lemma stretch4_one : stretch4 1 = 1 := by
  rw [stretch4_expand 1]; simp [stretch4_zero]

private lemma stretch4_two : stretch4 2 = 16 := by
  rw [stretch4_expand 2]; simp [stretch4_one]

private lemma stretch4_three : stretch4 3 = 17 := by
  rw [stretch4_expand 3]; simp [stretch4_one]

private lemma poly_16_mul (a : ℕ) : poly (16 * a) = X ^ 4 * poly a := by
  rw [show 16 * a = 2 * (2 * (2 * (2 * a))) by omega,
    poly_double, poly_double, poly_double, poly_double]
  ring

private lemma poly_stretch4_expand (q : ℕ) :
    poly (stretch4 q) = C ((q : ℕ) : ZMod 2) + X ^ 4 * poly (stretch4 (q / 2)) := by
  rw [stretch4_expand q]
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · have hcast : ((q : ℕ) : ZMod 2) = 0 := by rw [← cast_bit, hq]; decide
    rw [hq, zero_add, hcast, map_zero, zero_add, poly_16_mul]
  · have hcast : ((q : ℕ) : ZMod 2) = 1 := by rw [← cast_bit, hq]; decide
    rw [hq, hcast, map_one, expand (1 + 16 * stretch4 (q / 2)),
      show (1 + 16 * stretch4 (q / 2)) / 2 = 8 * stretch4 (q / 2) by omega]
    have hc1 : (((1 + 16 * stretch4 (q / 2) : ℕ) : ZMod 2)) = 1 := by
      rw [← cast_bit, show (1 + 16 * stretch4 (q / 2)) % 2 = 1 by omega]; decide
    rw [hc1, map_one, show 8 * stretch4 (q / 2) = 2 * (2 * (2 * stretch4 (q / 2))) by omega,
      poly_double, poly_double, poly_double]
    ring

private lemma poly_stretch4_mul2 (q : ℕ) :
    poly (stretch4 (2 * q)) = X ^ 4 * poly (stretch4 q) := by
  rw [poly_stretch4_expand (2 * q), show (2 * q) / 2 = q by omega]
  have hcast : (((2 * q : ℕ) : ZMod 2)) = 0 := by
    rw [← cast_bit, Nat.mul_mod_right]; decide
  rw [hcast, map_zero, zero_add]

private lemma poly_stretch4_xor : ∀ a b : ℕ,
    poly (stretch4 (a ^^^ b)) = poly (stretch4 a) + poly (stretch4 b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha; simp [stretch4_zero, poly_zero]
    · rw [poly_stretch4_expand (a ^^^ b), poly_stretch4_expand a, poly_stretch4_expand b]
      have hdiv : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [Nat.testBit_div_two]
      have hbit : (((a ^^^ b : ℕ) : ZMod 2)) = (a : ZMod 2) + (b : ZMod 2) := by
        have h := congrArg (fun p : R => p.coeff 0) (poly_xor a b)
        simpa [S0125Aux.coeff_zero] using h
      rw [hdiv, ih (a / 2) (by omega) (b / 2), hbit, map_add]
      ring

private lemma poly_stretch4_mul7 (q : ℕ) :
    poly (stretch4 (clMulG 7 q)) = M ^ 4 * poly (stretch4 q) := by
  have h7 : clMulG 7 q = q ^^^ (2 * q) ^^^ (2 * (2 * q)) := by
    apply poly_inj
    rw [poly_mul, poly_seven, poly_xor, poly_xor, poly_double, poly_double, poly_double]
    unfold M
    ring
  rw [h7, poly_stretch4_xor, poly_stretch4_xor, poly_stretch4_mul2, poly_stretch4_mul2,
    poly_stretch4_mul2, M_pow_four]
  ring

private lemma exists_stretch4_of_bits :
    ∀ A : ℕ, (∀ i : ℕ, A.testBit i = true → i % 4 = 0) → ∃ q : ℕ, stretch4 q = A := by
  intro A
  induction A using Nat.strong_induction_on with
  | ind A ih =>
    intro hbits
    by_cases hA : A = 0
    · exact ⟨0, by simp [hA, stretch4_zero]⟩
    · have hdiv_bits : ∀ i : ℕ, (A / 16).testBit i = true → i % 4 = 0 := by
        intro i hi
        have h1 : A.testBit (4 + i) = true := by
          rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
          exact hi
        have := hbits (4 + i) h1
        omega
      obtain ⟨q', hq'⟩ := ih (A / 16) (by omega) hdiv_bits
      refine ⟨A % 2 + 2 * q', ?_⟩
      rw [stretch4_expand]
      have hmod2 : (A % 2 + 2 * q') % 2 = A % 2 := by omega
      have hdiv2 : (A % 2 + 2 * q') / 2 = q' := by omega
      rw [hmod2, hdiv2, hq']
      have hmod16 : A % 16 = A % 2 := by
        have hb1 : A.testBit 1 = false := by
          cases h : A.testBit 1 with
          | false => rfl
          | true => have := hbits 1 h; omega
        have hb2 : A.testBit 2 = false := by
          cases h : A.testBit 2 with
          | false => rfl
          | true => have := hbits 2 h; omega
        have hb3 : A.testBit 3 = false := by
          cases h : A.testBit 3 with
          | false => rfl
          | true => have := hbits 3 h; omega
        have h1 : (A / 2) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hb1; simp at hb1; omega
        have h2 : (A / 4) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hb2; simp at hb2; omega
        have h3 : (A / 8) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hb3; simp at hb3; omega
        omega
      omega

private def Phi (q : ℕ) : ℕ := clMulG 7 q / 4

private lemma poly_div4_expand (x : ℕ) : poly x = X ^ 2 * poly (x / 4) + poly (x % 4) := by
  have hx : x = 4 * (x / 4) + x % 4 := by omega
  have h1 := expand x
  have h2 := expand (x / 2)
  have h3 := expand (x % 4)
  have h4 := expand ((x % 4) / 2)
  have hdiv2 : (x / 2) / 2 = x / 4 := by omega
  have hmod1 : x % 2 = (x % 4) % 2 := by omega
  have hmod2 : (x / 2) % 2 = ((x % 4) / 2) % 2 := by omega
  have hdiv4 : ((x % 4) / 2) / 2 = 0 := by omega
  have hc1 : ((x : ℕ) : ZMod 2) = ((x % 4 : ℕ) : ZMod 2) := by
    rw [← cast_bit, hmod1, cast_bit]
  have hc2 : (((x / 2 : ℕ) : ZMod 2)) = ((((x % 4) / 2 : ℕ) : ZMod 2)) := by
    rw [← cast_bit, hmod2, cast_bit]
  rw [h1, h2, hdiv2, hc1, hc2, h3, h4, hdiv4, poly_zero]
  ring

private lemma Phi_injective : Function.Injective Phi := by
  intro a b hab
  unfold Phi at hab
  have h1 := poly_div4_expand (clMulG 7 a)
  have h2 := poly_div4_expand (clMulG 7 b)
  rw [hab] at h1
  have hdiff : M * (poly a + poly b) = poly (clMulG 7 a % 4) + poly (clMulG 7 b % 4) := by
    calc
      M * (poly a + poly b) = poly (clMulG 7 a) + poly (clMulG 7 b) := by
        rw [poly_mul, poly_mul, poly_seven]; ring
      _ = (X ^ 2 * poly (clMulG 7 b / 4) + X ^ 2 * poly (clMulG 7 b / 4)) +
          (poly (clMulG 7 a % 4) + poly (clMulG 7 b % 4)) := by rw [h1, h2]; ring
      _ = poly (clMulG 7 a % 4) + poly (clMulG 7 b % 4) := by
        rw [char_two_add_self, zero_add]
  have hba : poly a + poly b = 0 := by
    by_contra hne
    have hdeg := congrArg Polynomial.natDegree hdiff
    rw [Polynomial.natDegree_mul M_ne_zero hne, M_natDegree] at hdeg
    have hlt : (poly (clMulG 7 a % 4) + poly (clMulG 7 b % 4)).natDegree < 2 := by
      calc
        (poly (clMulG 7 a % 4) + poly (clMulG 7 b % 4)).natDegree
            ≤ max (poly (clMulG 7 a % 4)).natDegree (poly (clMulG 7 b % 4)).natDegree :=
          Polynomial.natDegree_add_le _ _
        _ < 2 := max_lt (poly_lt_four_deg_lt_two (Nat.mod_lt _ (by decide)))
            (poly_lt_four_deg_lt_two (Nat.mod_lt _ (by decide)))
    omega
  apply poly_inj
  calc
    poly a = poly a + (poly b + poly b) := by rw [char_two_add_self, add_zero]
    _ = (poly a + poly b) + poly b := by ring
    _ = poly b := by rw [hba, zero_add]

private lemma Phi_lt_pow {D q : ℕ} (hq : q < 2 ^ D) : Phi q < 2 ^ D := by
  unfold Phi
  have h7 : clMulG 7 q = q ^^^ (2 * q) ^^^ (4 * q) := by
    apply poly_inj
    rw [poly_mul, poly_seven, poly_xor, poly_xor, poly_double,
      show 4 * q = 2 * (2 * q) by omega, poly_double, poly_double]
    unfold M
    ring
  have h1 : q < 2 ^ (D + 2) := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2 * q < 2 ^ (D + 2) := by
    have : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
    omega
  have h3 : 4 * q < 2 ^ (D + 2) := by
    have : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
    omega
  have hlt : clMulG 7 q < 2 ^ (D + 2) := by
    rw [h7]
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3
  have : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
  omega

private lemma Phi_iter_lt_pow {D q : ℕ} (hq : q < 2 ^ D) : ∀ k : ℕ, Phi^[k] q < 2 ^ D
  | 0 => hq
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Phi_lt_pow (Phi_iter_lt_pow hq k)

private lemma Phi_periodic (q : ℕ) : ∃ p : ℕ, 0 < p ∧ Phi^[p] q = q := by
  let D := q + 1
  have hq : q < 2 ^ D := lt_trans (Nat.lt_succ_self q) (Nat.lt_two_pow_self)
  let f : Fin (2 ^ D + 1) → Fin (2 ^ D) := fun k => ⟨Phi^[k.1] q, Phi_iter_lt_pow hq k.1⟩
  have hcard : Fintype.card (Fin (2 ^ D)) < Fintype.card (Fin (2 ^ D + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : Phi^[i.1] q = Phi^[j.1] q := congrArg Fin.val heq
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j.1 - i.1, by omega, ?_⟩
    have hsum : i.1 + (j.1 - i.1) = j.1 := by omega
    rw [← hsum, Function.iterate_add_apply] at hval
    exact (Phi_injective.iterate i.1) hval.symm
  · refine ⟨i.1 - j.1, by omega, ?_⟩
    have hsum : j.1 + (i.1 - j.1) = i.1 := by omega
    rw [← hsum, Function.iterate_add_apply] at hval
    exact (Phi_injective.iterate j.1) hval

private def div7 (q : ℕ) : Prop := ∃ b : ℕ, clMulG 7 b = q

private noncomputable def state (q : ℕ) : ℕ :=
  by
    classical
    exact if div7 q then clMulG 27 (stretch4 q) ^^^ 20 else clMulG 5 (stretch4 q) ^^^ 7

private lemma Phi_mod4 (q : ℕ) :
    Phi q = clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4) := by
  have h1 := poly_div4_expand (clMulG 7 q)
  have h2 : poly (clMulG 7 q) = X ^ 2 * poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)) +
      poly (clMulG 7 (q % 4) % 4) := by
    rw [poly_mul, poly_seven, poly_div4_expand q, mul_add, poly_xor, poly_mul, poly_seven]
    have hrem := poly_div4_expand (clMulG 7 (q % 4))
    rw [poly_mul, poly_seven] at hrem
    rw [hrem]
    ring
  have hdiff : X ^ 2 * (poly (Phi q) + poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4))) =
      poly (clMulG 7 q % 4) + poly (clMulG 7 (q % 4) % 4) := by
    unfold Phi
    calc
      X ^ 2 * (poly (clMulG 7 q / 4) + poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)))
          = (X ^ 2 * poly (clMulG 7 q / 4) + poly (clMulG 7 q % 4)) +
            (X ^ 2 * poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)) +
              poly (clMulG 7 (q % 4) % 4)) +
            (poly (clMulG 7 q % 4) + poly (clMulG 7 (q % 4) % 4)) := by
            have hA : poly (clMulG 7 q % 4) + poly (clMulG 7 q % 4) = 0 := char_two_add_self _
            have hB : poly (clMulG 7 (q % 4) % 4) + poly (clMulG 7 (q % 4) % 4) = 0 :=
              char_two_add_self _
            calc
              X ^ 2 * (poly (clMulG 7 q / 4) + poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)))
                  = X ^ 2 * (poly (clMulG 7 q / 4) + poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4))) +
                    (poly (clMulG 7 q % 4) + poly (clMulG 7 q % 4)) +
                    (poly (clMulG 7 (q % 4) % 4) + poly (clMulG 7 (q % 4) % 4)) := by
                rw [hA, hB, add_zero, add_zero]
              _ = _ := by ring
      _ = (poly (clMulG 7 q) + poly (clMulG 7 q)) +
          (poly (clMulG 7 q % 4) + poly (clMulG 7 (q % 4) % 4)) := by rw [← h1, ← h2]
      _ = poly (clMulG 7 q % 4) + poly (clMulG 7 (q % 4) % 4) := by
          rw [char_two_add_self, zero_add]
  have hzero : poly (Phi q) + poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)) = 0 := by
    by_contra hne
    have hdeg := congrArg Polynomial.natDegree hdiff
    have hX2 : (X ^ 2 : R) ≠ 0 := pow_ne_zero 2 (Polynomial.X_ne_zero (R := ZMod 2))
    rw [Polynomial.natDegree_mul hX2 hne, Polynomial.natDegree_X_pow] at hdeg
    have hlt : (poly (clMulG 7 q % 4) + poly (clMulG 7 (q % 4) % 4)).natDegree < 2 := by
      calc
        (poly (clMulG 7 q % 4) + poly (clMulG 7 (q % 4) % 4)).natDegree
            ≤ max (poly (clMulG 7 q % 4)).natDegree (poly (clMulG 7 (q % 4) % 4)).natDegree :=
          Polynomial.natDegree_add_le _ _
        _ < 2 := max_lt (poly_lt_four_deg_lt_two (Nat.mod_lt _ (by decide)))
            (poly_lt_four_deg_lt_two (Nat.mod_lt _ (by decide)))
    omega
  apply poly_inj
  calc
    poly (Phi q) = (poly (Phi q) + poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4))) +
        poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)) := by
      rw [add_assoc, char_two_add_self, add_zero]
    _ = poly (clMulG 7 (q / 4) ^^^ (clMulG 7 (q % 4) / 4)) := by rw [hzero, zero_add]

private lemma div7_Phi_iff (q : ℕ) : div7 (Phi q) ↔ q % 4 = 0 := by
  rw [Phi_mod4]
  constructor
  · rintro ⟨b, hb⟩
    by_contra hne
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by decide)
    have hc_pos : 0 < clMulG 7 (q % 4) / 4 := by
      have : q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hc_lt4 : clMulG 7 (q % 4) / 4 < 4 := by
      have : q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hM : M ∣ poly (clMulG 7 (q % 4) / 4) := by
      refine ⟨poly b + poly (q / 4), ?_⟩
      have hpoly := congrArg poly hb
      rw [poly_mul, poly_seven, poly_xor, poly_mul, poly_seven] at hpoly
      calc
        poly (clMulG 7 (q % 4) / 4)
            = (M * poly (q / 4) + M * poly (q / 4)) + poly (clMulG 7 (q % 4) / 4) := by
          rw [char_two_add_self, zero_add]
        _ = M * poly (q / 4) + (M * poly (q / 4) + poly (clMulG 7 (q % 4) / 4)) := by ring
        _ = M * poly (q / 4) + M * poly b := by rw [← hpoly]
        _ = M * (poly b + poly (q / 4)) := by ring
    exact not_M_dvd_of_pos_lt_four hc_pos hc_lt4 hM
  · intro h0
    rw [h0]
    refine ⟨q / 4, ?_⟩
    have : clMulG 7 0 / 4 = 0 := by decide
    rw [this, Nat.xor_zero]

private lemma stretch4_mod4 (q : ℕ) :
    poly (stretch4 q) = X ^ 8 * poly (stretch4 (q / 4)) + poly (stretch4 (q % 4)) := by
  have h1 := poly_stretch4_expand q
  have h2 := poly_stretch4_expand (q / 2)
  have h3 := poly_stretch4_expand (q % 4)
  have h4 := poly_stretch4_expand ((q % 4) / 2)
  have hdiv2 : (q / 2) / 2 = q / 4 := by omega
  have hmod1 : q % 2 = (q % 4) % 2 := by omega
  have hmod2 : (q / 2) % 2 = ((q % 4) / 2) % 2 := by omega
  have hdiv4 : ((q % 4) / 2) / 2 = 0 := by omega
  have hc1 : ((q : ℕ) : ZMod 2) = ((q % 4 : ℕ) : ZMod 2) := by
    rw [← cast_bit, hmod1, cast_bit]
  have hc2 : (((q / 2 : ℕ) : ZMod 2)) = ((((q % 4) / 2 : ℕ) : ZMod 2)) := by
    rw [← cast_bit, hmod2, cast_bit]
  rw [h1, h2, hdiv2, hc1, hc2, h3, h4, hdiv4, stretch4_zero, poly_zero]
  ring

private lemma base_7_8 : (CLG 7)^[8] 7 = 20 ∧ oddCount (CLG 7) 7 8 = 5 := by decide
private lemma base_2_8 : (CLG 7)^[8] 2 = 2 ∧ oddCount (CLG 7) 2 8 = 4 := by decide
private lemma base_87_8 : (CLG 7)^[8] 87 = 82 ∧ oddCount (CLG 7) 87 8 = 4 := by decide
private lemma base_82_8 : (CLG 7)^[8] 82 = 87 ∧ oddCount (CLG 7) 82 8 = 4 := by decide
private lemma base_20_8 : (CLG 7)^[8] 20 = 20 ∧ oddCount (CLG 7) 20 8 = 4 := by decide
private lemma base_15_8 : (CLG 7)^[8] 15 = 2 ∧ oddCount (CLG 7) 15 8 = 3 := by decide
private lemma base_420_8 : (CLG 7)^[8] 420 = 82 ∧ oddCount (CLG 7) 420 8 = 3 := by decide
private lemma base_447_8 : (CLG 7)^[8] 447 = 87 ∧ oddCount (CLG 7) 447 8 = 3 := by decide

private lemma state_step8 (q : ℕ) : (CLG 7)^[8] (state q) = state (Phi q) := by
  classical
  have hdiv_phi := div7_Phi_iff q
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  by_cases hq : div7 q
  · have hst_q : state q = clMulG 27 (stretch4 q) ^^^ 20 := by simp [state, hq]
    rcases hmod with h0 | h1 | h2 | h3
    · have hphi_div : div7 (Phi q) := hdiv_phi.2 h0
      have hst_p : state (Phi q) = clMulG 27 (stretch4 (Phi q)) ^^^ 20 := by simp [state, hphi_div]
      have hpoly_q : poly (state q) = X ^ 8 * (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 20 := by
        rw [hst_q, poly_xor, poly_mul, poly_twentyseven, stretch4_mod4 q, h0, stretch4_zero, poly_zero]
        ring
      have hsup := superpose 8 (state q) 20 (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_20_8.1, base_20_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_twentyseven, Phi_mod4, h0,
        show clMulG 7 0 / 4 = 0 by decide, Nat.xor_zero, poly_stretch4_mul7]
      ring
    · have hphi_ndiv : ¬ div7 (Phi q) := by rw [hdiv_phi]; omega
      have hst_p : state (Phi q) = clMulG 5 (stretch4 (Phi q)) ^^^ 7 := by simp [state, hphi_ndiv]
      have hpoly_q : poly (state q) = X ^ 8 * (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 15 := by
        rw [hst_q, poly_xor, poly_mul, poly_twentyseven, stretch4_mod4 q, h1,
          show (15 : ℕ) = clMulG 27 (stretch4 1) ^^^ 20 by rw [stretch4_one]; decide, poly_xor, poly_mul, poly_twentyseven]
        ring
      have hsup := superpose 8 (state q) 15 (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_15_8.1, base_15_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_five, Phi_mod4, h1,
        show clMulG 7 1 / 4 = 1 by decide, poly_stretch4_xor, poly_stretch4_mul7,
        show poly 2 = poly (clMulG 5 (stretch4 1) ^^^ 7) by rw [stretch4_one]; rfl, poly_xor, poly_mul, poly_five]
      ring
    · have hphi_ndiv : ¬ div7 (Phi q) := by rw [hdiv_phi]; omega
      have hst_p : state (Phi q) = clMulG 5 (stretch4 (Phi q)) ^^^ 7 := by simp [state, hphi_ndiv]
      have hpoly_q : poly (state q) = X ^ 8 * (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 420 := by
        rw [hst_q, poly_xor, poly_mul, poly_twentyseven, stretch4_mod4 q, h2,
          show (420 : ℕ) = clMulG 27 (stretch4 2) ^^^ 20 by rw [stretch4_two]; decide, poly_xor, poly_mul, poly_twentyseven]
        ring
      have hsup := superpose 8 (state q) 420 (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_420_8.1, base_420_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_five, Phi_mod4, h2,
        show clMulG 7 2 / 4 = 3 by decide, poly_stretch4_xor, poly_stretch4_mul7,
        show (82 : ℕ) = clMulG 5 (stretch4 3) ^^^ 7 by rw [stretch4_three]; decide, poly_xor, poly_mul, poly_five]
      ring
    · have hphi_ndiv : ¬ div7 (Phi q) := by rw [hdiv_phi]; omega
      have hst_p : state (Phi q) = clMulG 5 (stretch4 (Phi q)) ^^^ 7 := by simp [state, hphi_ndiv]
      have hpoly_q : poly (state q) = X ^ 8 * (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 447 := by
        rw [hst_q, poly_xor, poly_mul, poly_twentyseven, stretch4_mod4 q, h3,
          show (447 : ℕ) = clMulG 27 (stretch4 3) ^^^ 20 by rw [stretch4_three]; decide, poly_xor, poly_mul, poly_twentyseven]
        ring
      have hsup := superpose 8 (state q) 447 (M * (X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_447_8.1, base_447_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_five, Phi_mod4, h3,
        show clMulG 7 3 / 4 = 2 by decide, poly_stretch4_xor, poly_stretch4_mul7,
        show (87 : ℕ) = clMulG 5 (stretch4 2) ^^^ 7 by rw [stretch4_two]; decide, poly_xor, poly_mul, poly_five]
      ring
  · have hst_q : state q = clMulG 5 (stretch4 q) ^^^ 7 := by simp [state, hq]
    rcases hmod with h0 | h1 | h2 | h3
    · have hphi_div : div7 (Phi q) := hdiv_phi.2 h0
      have hst_p : state (Phi q) = clMulG 27 (stretch4 (Phi q)) ^^^ 20 := by simp [state, hphi_div]
      have hpoly_q : poly (state q) = X ^ 8 * ((X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 7 := by
        rw [hst_q, poly_xor, poly_mul, poly_five, stretch4_mod4 q, h0, stretch4_zero, poly_zero]
        ring
      have hsup := superpose 8 (state q) 7 ((X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_7_8.1, base_7_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_twentyseven, Phi_mod4, h0,
        show clMulG 7 0 / 4 = 0 by decide, Nat.xor_zero, poly_stretch4_mul7]
      ring
    · have hphi_ndiv : ¬ div7 (Phi q) := by rw [hdiv_phi]; omega
      have hst_p : state (Phi q) = clMulG 5 (stretch4 (Phi q)) ^^^ 7 := by simp [state, hphi_ndiv]
      have hpoly_q : poly (state q) = X ^ 8 * ((X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 2 := by
        rw [hst_q, poly_xor, poly_mul, poly_five, stretch4_mod4 q, h1,
          show poly 2 = poly (clMulG 5 (stretch4 1) ^^^ 7) by rw [stretch4_one]; rfl, poly_xor, poly_mul, poly_five]
        ring
      have hsup := superpose 8 (state q) 2 ((X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_2_8.1, base_2_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_five, Phi_mod4, h1,
        show clMulG 7 1 / 4 = 1 by decide, poly_stretch4_xor, poly_stretch4_mul7,
        show poly 2 = poly (clMulG 5 (stretch4 1) ^^^ 7) by rw [stretch4_one]; rfl, poly_xor, poly_mul, poly_five]
      ring
    · have hphi_ndiv : ¬ div7 (Phi q) := by rw [hdiv_phi]; omega
      have hst_p : state (Phi q) = clMulG 5 (stretch4 (Phi q)) ^^^ 7 := by simp [state, hphi_ndiv]
      have hpoly_q : poly (state q) = X ^ 8 * ((X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 87 := by
        rw [hst_q, poly_xor, poly_mul, poly_five, stretch4_mod4 q, h2,
          show (87 : ℕ) = clMulG 5 (stretch4 2) ^^^ 7 by rw [stretch4_two]; decide, poly_xor, poly_mul, poly_five]
        ring
      have hsup := superpose 8 (state q) 87 ((X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_87_8.1, base_87_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_five, Phi_mod4, h2,
        show clMulG 7 2 / 4 = 3 by decide, poly_stretch4_xor, poly_stretch4_mul7,
        show (82 : ℕ) = clMulG 5 (stretch4 3) ^^^ 7 by rw [stretch4_three]; decide, poly_xor, poly_mul, poly_five]
      ring
    · have hphi_ndiv : ¬ div7 (Phi q) := by rw [hdiv_phi]; omega
      have hst_p : state (Phi q) = clMulG 5 (stretch4 (Phi q)) ^^^ 7 := by simp [state, hphi_ndiv]
      have hpoly_q : poly (state q) = X ^ 8 * ((X ^ 2 + 1) * poly (stretch4 (q / 4))) + poly 82 := by
        rw [hst_q, poly_xor, poly_mul, poly_five, stretch4_mod4 q, h3,
          show (82 : ℕ) = clMulG 5 (stretch4 3) ^^^ 7 by rw [stretch4_three]; decide, poly_xor, poly_mul, poly_five]
        ring
      have hsup := superpose 8 (state q) 82 ((X ^ 2 + 1) * poly (stretch4 (q / 4))) hpoly_q
      rw [base_82_8.1, base_82_8.2] at hsup
      apply poly_inj
      rw [hsup, hst_p, poly_xor, poly_mul, poly_five, Phi_mod4, h3,
        show clMulG 7 3 / 4 = 2 by decide, poly_stretch4_xor, poly_stretch4_mul7,
        show (87 : ℕ) = clMulG 5 (stretch4 2) ^^^ 7 by rw [stretch4_two]; decide, poly_xor, poly_mul, poly_five]
      ring

private lemma state_step8_iter (q : ℕ) :
    ∀ k : ℕ, (CLG 7)^[8 * k] (state q) = state (Phi^[k] q)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, state_step8_iter q k,
      state_step8, Function.iterate_succ_apply']

end Collatz.P.S0499Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0499Aux in
theorem Collatz.P.S0499 : Collatz.S.S0499 := by
  intro A _hA hbits
  constructor
  · rintro ⟨p, hp, hper⟩ B hB
    have hM_A : M ∣ poly A := by
      rw [← hB, poly_mul, poly_273]
      exact ⟨M ^ 3 * poly B, by ring⟩
    have hM_n : M ∣ poly (clMulG 5 A ^^^ 7) := by
      rcases hM_A with ⟨r, hr⟩
      refine ⟨(X ^ 2 + 1) * r + 1, ?_⟩
      rw [poly_xor, poly_mul, poly_five, poly_seven, hr]
      ring
    have hodd : (clMulG 5 A ^^^ 7) % 2 = 1 := by
      have hA0 : A.testBit 0 = false := by
        cases h : A.testBit 0 with
        | false => rfl
        | true => have := (hbits 0 h).2; omega
      have hAmod : A % 2 = 0 := by
        simp [Nat.testBit_zero] at hA0
        omega
      have hcoeff0 : (poly (clMulG 5 A ^^^ 7)).coeff 0 = 1 := by
        rw [poly_xor, poly_mul, poly_five, poly_seven, Polynomial.coeff_add,
          Polynomial.mul_coeff_zero, S0125Aux.coeff_zero, ← cast_bit, hAmod]
        unfold M
        simp
      have : (clMulG 5 A ^^^ 7) % 2 = 7 % 2 := by
        apply parity_eq
        rw [← S0125Aux.coeff_zero, hcoeff0]
        decide
      omega
    have hndvd := not_M_dvd_iter hodd p hp
    rw [hper] at hndvd
    exact hndvd hM_n
  · intro hndiv
    obtain ⟨q, hq⟩ := exists_stretch4_of_bits A (fun i hi => (hbits i hi).1)
    have hndiv7 : ¬ div7 q := by
      rintro ⟨b, hb⟩
      apply hndiv (stretch4 b)
      apply poly_inj
      rw [poly_mul, poly_273, ← poly_stretch4_mul7, hb, hq]
    have hst : state q = clMulG 5 A ^^^ 7 := by
      classical
      simp [state, hndiv7, hq]
    obtain ⟨p, hp, hper⟩ := Phi_periodic q
    refine ⟨8 * p, by omega, ?_⟩
    rw [← hst, state_step8_iter, hper]
