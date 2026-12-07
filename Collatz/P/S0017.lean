import Collatz.S.S0017
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain

namespace Collatz.P.S0017Aux

open Collatz.D.CarryLessFamily

abbrev F2 := ZMod 2
abbrev Poly := Polynomial F2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem char2_add_self (p : Poly) : p + p = 0 := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  generalize p.coeff i = c
  fin_cases c <;> decide

theorem add_cancel_left (p q : Poly) : p + (p + q) = q := by
  rw [← add_assoc, char2_add_self, zero_add]

theorem add_eq_iff (p q r : Poly) : p + q = r ↔ p = r + q := by
  constructor
  · intro h
    rw [← h, add_assoc, char2_add_self, add_zero]
  · intro h
    rw [h, add_assoc, char2_add_self, add_zero]

theorem frob (a b : Poly) : ∀ m : ℕ, (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := frob a b m
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    set u := a ^ (2 ^ m)
    set v := b ^ (2 ^ m)
    have hsq : (u + v) ^ 2 = (u ^ 2 + v ^ 2) + (u * v + u * v) := by ring
    rw [hsq, char2_add_self, add_zero]

noncomputable def P : Poly := Polynomial.X ^ 2 + Polynomial.X + 1

theorem P_coeff_zero : P.coeff 0 = 1 := by
  simp [P]

theorem P_ne_zero : P ≠ 0 := by
  intro h
  have := congrArg (fun q : Poly => q.coeff 0) h
  simp [P] at this

theorem Xp1_ne_zero : (Polynomial.X + 1 : Poly) ≠ 0 := by
  intro h
  have := congrArg (fun q : Poly => q.coeff 0) h
  simp at this

theorem X3p1_ne_zero : (Polynomial.X ^ 3 + 1 : Poly) ≠ 0 := by
  intro h
  have := congrArg (fun q : Poly => q.coeff 0) h
  simp at this

theorem mul_P_coeff_zero (f : Poly) : (P * f).coeff 0 = f.coeff 0 := by
  rw [Polynomial.mul_coeff_zero, P_coeff_zero, one_mul]

theorem P_mul_Xp1 : (Polynomial.X + 1) * P = Polynomial.X ^ 3 + 1 := by
  have h : (Polynomial.X + 1) * P =
      (Polynomial.X ^ 3 + 1) + (Polynomial.X ^ 2 + Polynomial.X ^ 2) +
        (Polynomial.X + Polynomial.X) := by
    simp [P]; ring
  rw [h, char2_add_self, char2_add_self, add_zero, add_zero]

theorem Xp1_sq : (Polynomial.X + 1 : Poly) ^ 2 = Polynomial.X ^ 2 + 1 := by
  have h : (Polynomial.X + 1 : Poly) ^ 2 =
      (Polynomial.X ^ 2 + 1) + (Polynomial.X + Polynomial.X) := by ring
  rw [h, char2_add_self, add_zero]

theorem cube_add_one (a : Poly) : (a + 1) ^ 3 = a ^ 3 + a ^ 2 + a + 1 := by
  have h : (a + 1) ^ 3 = (a ^ 3 + a ^ 2 + a + 1) + (a ^ 2 + a ^ 2) + (a + a) := by ring
  rw [h, char2_add_self, char2_add_self, add_zero, add_zero]

theorem diff_cubes (a : Poly) : (a + 1) * (a ^ 2 + a + 1) = a ^ 3 + 1 := by
  have h : (a + 1) * (a ^ 2 + a + 1) =
      (a ^ 3 + 1) + (a ^ 2 + a ^ 2) + (a + a) := by ring
  rw [h, char2_add_self, char2_add_self, add_zero, add_zero]

noncomputable def toPoly (n : ℕ) : Poly :=
  if n = 0 then 0
  else Polynomial.C ((n % 2 : ℕ) : F2) + Polynomial.X * toPoly (n / 2)
termination_by n
decreasing_by omega

theorem toPoly_zero : toPoly 0 = 0 := by
  unfold toPoly; simp

theorem toPoly_one : toPoly 1 = 1 := by
  conv_lhs => unfold toPoly
  simp [toPoly_zero]

theorem toPoly_coeff (n : ℕ) : ∀ i : ℕ, (toPoly n).coeff i = if n.testBit i then 1 else 0 := by
  intro i
  induction i generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [toPoly_zero]
    · conv_lhs => unfold toPoly
      rw [if_neg hn]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        add_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ i ih =>
    by_cases hn : n = 0
    · subst hn; simp [toPoly_zero]
    · conv_lhs => unfold toPoly
      rw [if_neg hn]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih (n / 2), Nat.testBit_div_two]

theorem toPoly_injective {m n : ℕ} (h : toPoly m = toPoly n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun q : Poly => q.coeff i) h
  rw [toPoly_coeff, toPoly_coeff] at hi
  cases hm : m.testBit i <;> cases hn : n.testBit i <;> simp [hm, hn] at hi ⊢

theorem toPoly_xor (m n : ℕ) : toPoly (m ^^^ n) = toPoly m + toPoly n := by
  ext i
  rw [Polynomial.coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff, Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> decide

theorem toPoly_two_mul (n : ℕ) : toPoly (2 * n) = Polynomial.X * toPoly n := by
  by_cases hn : n = 0
  · subst hn; simp [toPoly_zero]
  · conv_lhs => unfold toPoly
    have h2n : 2 * n ≠ 0 := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : 2 * n / 2 = n := by omega
    rw [if_neg h2n, hmod, hdiv]
    simp

theorem toPoly_four_mul (n : ℕ) : toPoly (4 * n) = Polynomial.X ^ 2 * toPoly n := by
  rw [show 4 * n = 2 * (2 * n) by ring, toPoly_two_mul, toPoly_two_mul]
  ring

theorem odd_of_coeff_zero {n : ℕ} (h : (toPoly n).coeff 0 = 1) : n % 2 = 1 := by
  rw [toPoly_coeff, Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · simp [hm] at h
  · exact hm

theorem even_of_coeff_zero {n : ℕ} (h : (toPoly n).coeff 0 = 0) : n % 2 = 0 := by
  rw [toPoly_coeff, Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · exact hm
  · simp [hm] at h

theorem toPoly_CL5_even {n : ℕ} (h : n % 2 = 0) :
    Polynomial.X * toPoly (CL5 n) = toPoly n := by
  have hCL : CL5 n = n / 2 := by unfold CL5; rw [if_pos h]
  rw [hCL, ← toPoly_two_mul, show 2 * (n / 2) = n by omega]

theorem toPoly_CL5_odd {n : ℕ} (h : n % 2 = 1) :
    Polynomial.X * toPoly (CL5 n) = (Polynomial.X ^ 2 + 1) * toPoly n + 1 := by
  have hCL : CL5 n = (n ^^^ (4 * n) ^^^ 1) / 2 := by
    unfold CL5; rw [if_neg (by omega)]
  have hev : (n ^^^ (4 * n) ^^^ 1) % 2 = 0 := by
    have hb : (n ^^^ (4 * n) ^^^ 1).testBit 0 = false := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h4 : (4 * n) % 2 = 0 := by omega
      simp [h, h4]
    rw [Nat.testBit_zero] at hb
    simp only [decide_eq_false_iff_not] at hb
    omega
  rw [hCL, ← toPoly_two_mul, show 2 * ((n ^^^ (4 * n) ^^^ 1) / 2) = n ^^^ (4 * n) ^^^ 1 by omega,
    toPoly_xor, toPoly_xor, toPoly_four_mul, toPoly_one]
  ring

theorem toPoly_add_two_pow : ∀ d a : ℕ, a < 2 ^ d →
    toPoly (a + 2 ^ d) = toPoly a + Polynomial.X ^ d
  | 0, a, ha => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp [toPoly_zero, toPoly_one]
  | d + 1, a, ha => by
    have hne : a + 2 ^ (d + 1) ≠ 0 := by positivity
    have hmod : (a + 2 ^ (d + 1)) % 2 = a % 2 := by
      rw [pow_succ]; omega
    have hdiv : (a + 2 ^ (d + 1)) / 2 = a / 2 + 2 ^ d := by
      rw [pow_succ]; omega
    have hlt : a / 2 < 2 ^ d := by
      rw [pow_succ] at ha; omega
    conv_lhs => unfold toPoly
    rw [if_neg hne, hmod, hdiv, toPoly_add_two_pow d (a / 2) hlt]
    have ha_eq : Polynomial.C ((a % 2 : ℕ) : F2) + Polynomial.X * toPoly (a / 2) = toPoly a := by
      by_cases ha0 : a = 0
      · subst ha0; simp [toPoly_zero]
      · conv_rhs => unfold toPoly
        rw [if_neg ha0]
    calc Polynomial.C ((a % 2 : ℕ) : F2) + Polynomial.X * (toPoly (a / 2) + Polynomial.X ^ d)
        = (Polynomial.C ((a % 2 : ℕ) : F2) + Polynomial.X * toPoly (a / 2)) +
            Polynomial.X ^ (d + 1) := by rw [pow_succ]; ring
      _ = toPoly a + Polynomial.X ^ (d + 1) := by rw [ha_eq]

def gSum : ℕ → ℕ
  | 0 => 1
  | k + 1 => gSum k + 2 ^ (3 * (k + 1))

theorem gSum_lt (k : ℕ) : gSum k < 2 ^ (3 * k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [gSum]
    have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
    have h2 : 3 * (k + 1) + 3 = (3 * k + 3) + 3 := by omega
    rw [h2, h1, pow_add 2 (3 * k + 3) 3]
    have : 2 ^ 3 = 8 := by decide
    rw [this]
    omega

theorem gSum_ge (k : ℕ) : 2 ^ (3 * k) ≤ gSum k := by
  cases k with
  | zero => simp [gSum]
  | succ k => simp only [gSum]; omega

theorem toPoly_gSum_mul (k : ℕ) :
    (Polynomial.X ^ 3 + 1) * toPoly (gSum k) = Polynomial.X ^ (3 * k + 3) + 1 := by
  induction k with
  | zero => simp [gSum, toPoly_one]
  | succ k ih =>
    simp only [gSum]
    have hlt : gSum k < 2 ^ (3 * (k + 1)) := by
      simpa [show 3 * (k + 1) = 3 * k + 3 by omega] using gSum_lt k
    rw [toPoly_add_two_pow _ _ hlt, mul_add, ih]
    have he1 : (Polynomial.X : Poly) ^ (3 * k + 3) + 1 +
        ((Polynomial.X : Poly) ^ 3 + 1) * (Polynomial.X : Poly) ^ (3 * (k + 1)) =
        ((Polynomial.X : Poly) ^ (3 * (k + 1) + 3) + 1) +
          ((Polynomial.X : Poly) ^ (3 * k + 3) + (Polynomial.X : Poly) ^ (3 * k + 3)) := by
      have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
      have h2 : 3 * (k + 1) + 3 = 3 + (3 * k + 3) := by omega
      rw [h2, h1, pow_add]
      ring
    rw [he1, char2_add_self, add_zero]

def g (m : ℕ) : ℕ := gSum (2 ^ m)

theorem phase1 (m : ℕ) :
    P * toPoly (CL5^[2] (g m)) =
      Polynomial.X ^ (3 * 2 ^ m + 1) * (Polynomial.X + 1) + 1 := by
  set N := 2 ^ m
  have hg : (Polynomial.X ^ 3 + 1) * toPoly (g m) = Polynomial.X ^ (3 * N + 3) + 1 :=
    toPoly_gSum_mul N
  have hcoeff0 : (toPoly (g m)).coeff 0 = 1 := by
    have h0 := congrArg (fun q : Poly => q.coeff 0) hg
    rw [Polynomial.mul_coeff_zero] at h0
    simp at h0
    exact h0
  have hodd : g m % 2 = 1 := odd_of_coeff_zero hcoeff0
  have hstep1 := toPoly_CL5_odd hodd
  have hmul1 : Polynomial.X * ((Polynomial.X ^ 3 + 1) * toPoly (CL5 (g m))) =
      Polynomial.X * (Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1)) := by
    have hL : Polynomial.X * ((Polynomial.X ^ 3 + 1) * toPoly (CL5 (g m))) =
        (Polynomial.X ^ 2 + 1) * ((Polynomial.X ^ 3 + 1) * toPoly (g m)) +
          (Polynomial.X ^ 3 + 1) := by
      calc Polynomial.X * ((Polynomial.X ^ 3 + 1) * toPoly (CL5 (g m)))
          = (Polynomial.X ^ 3 + 1) * (Polynomial.X * toPoly (CL5 (g m))) := by ring
        _ = (Polynomial.X ^ 3 + 1) * ((Polynomial.X ^ 2 + 1) * toPoly (g m) + 1) := by rw [hstep1]
        _ = (Polynomial.X ^ 2 + 1) * ((Polynomial.X ^ 3 + 1) * toPoly (g m)) +
              (Polynomial.X ^ 3 + 1) := by ring
    rw [hL, hg]
    have hR : ((Polynomial.X : Poly) ^ 2 + 1) * (Polynomial.X ^ (3 * N + 3) + 1) +
        (Polynomial.X ^ 3 + 1) +
        (Polynomial.X ^ (3 * N + 4) + Polynomial.X ^ (3 * N + 4)) =
        Polynomial.X * (Polynomial.X * (Polynomial.X + 1) *
          (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1)) + (1 + 1) := by
      have hp1 : 3 * N + 4 = (3 * N + 1) + 3 := by omega
      have hp2 : 3 * N + 3 = (3 * N + 1) + 2 := by omega
      rw [hp1, hp2, pow_add, pow_add]
      ring
    calc ((Polynomial.X : Poly) ^ 2 + 1) * (Polynomial.X ^ (3 * N + 3) + 1) +
            (Polynomial.X ^ 3 + 1)
        = ((Polynomial.X : Poly) ^ 2 + 1) * (Polynomial.X ^ (3 * N + 3) + 1) +
            (Polynomial.X ^ 3 + 1) +
            (Polynomial.X ^ (3 * N + 4) + Polynomial.X ^ (3 * N + 4)) := by
            rw [char2_add_self, add_zero]
      _ = Polynomial.X * (Polynomial.X * (Polynomial.X + 1) *
            (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1)) + (1 + 1) := hR
      _ = Polynomial.X * (Polynomial.X * (Polynomial.X + 1) *
            (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1)) := by
            rw [char2_add_self, add_zero]
  have hcancel1 : (Polynomial.X ^ 3 + 1) * toPoly (CL5 (g m)) =
      Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1) :=
    mul_left_cancel₀ Polynomial.X_ne_zero hmul1
  have hP1 : P * toPoly (CL5 (g m)) =
      Polynomial.X * (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1) := by
    apply mul_left_cancel₀ Xp1_ne_zero
    calc (Polynomial.X + 1) * (P * toPoly (CL5 (g m)))
        = ((Polynomial.X + 1) * P) * toPoly (CL5 (g m)) := by ring
      _ = (Polynomial.X ^ 3 + 1) * toPoly (CL5 (g m)) := by rw [P_mul_Xp1]
      _ = Polynomial.X * (Polynomial.X + 1) *
            (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1) := hcancel1
      _ = (Polynomial.X + 1) *
            (Polynomial.X * (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1)) := by ring
  have hev : CL5 (g m) % 2 = 0 := by
    apply even_of_coeff_zero
    rw [← mul_P_coeff_zero, hP1]
    simp
  have hstep2 := toPoly_CL5_even hev
  change P * toPoly (CL5 (CL5 (g m))) = _
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  calc Polynomial.X * (P * toPoly (CL5 (CL5 (g m))))
      = P * (Polynomial.X * toPoly (CL5 (CL5 (g m)))) := by ring
    _ = P * toPoly (CL5 (g m)) := by rw [hstep2]
    _ = Polynomial.X * (Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1) := hP1

theorem phase2 (N h : ℕ)
    (hh : P * toPoly h = Polynomial.X ^ (3 * N + 1) * (Polynomial.X + 1) + 1) :
    ∀ r, r ≤ 3 * N →
      P * toPoly (CL5^[r] h) =
        Polynomial.X ^ (3 * N + 1 - r) * (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) ^ r + 1 := by
  intro r
  induction r with
  | zero =>
    intro _
    simpa using hh
  | succ r ih =>
    intro hr
    have hr_prev := ih (by omega)
    set u := CL5^[r] h
    have hpos : 1 ≤ 3 * N + 1 - r := by omega
    obtain ⟨d, hd⟩ : ∃ d, 3 * N + 1 - r = d + 1 := ⟨3 * N - r, by omega⟩
    have hd_eq : d = 3 * N + 1 - (r + 1) := by omega
    rw [hd] at hr_prev
    have hodd : u % 2 = 1 := by
      apply odd_of_coeff_zero
      rw [← mul_P_coeff_zero, hr_prev]
      simp [pow_succ]
    have hstep := toPoly_CL5_odd hodd
    have hiter : CL5^[r + 1] h = CL5 u := Function.iterate_succ_apply' CL5 r h
    rw [hiter]
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    calc Polynomial.X * (P * toPoly (CL5 u))
        = P * (Polynomial.X * toPoly (CL5 u)) := by ring
      _ = P * ((Polynomial.X ^ 2 + 1) * toPoly u + 1) := by rw [hstep]
      _ = (Polynomial.X ^ 2 + 1) * (P * toPoly u) + P := by ring
      _ = (Polynomial.X ^ 2 + 1) *
            (Polynomial.X ^ (d + 1) * (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) ^ r + 1) + P := by
            rw [hr_prev]
      _ = Polynomial.X *
            (Polynomial.X ^ d * (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) ^ (r + 1) + 1) +
            ((Polynomial.X ^ 2 + Polynomial.X ^ 2) + (1 + 1)) := by
            simp only [P, pow_succ]; ring
      _ = Polynomial.X *
            (Polynomial.X ^ (3 * N + 1 - (r + 1)) * (Polynomial.X + 1) *
              (Polynomial.X ^ 2 + 1) ^ (r + 1) + 1) := by
            rw [char2_add_self, char2_add_self, add_zero, add_zero, hd_eq]

theorem phase3 (N q : ℕ)
    (hq : P * (toPoly q + 1) =
      Polynomial.X ^ (2 * N + 1) * (Polynomial.X + 1) *
        (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1)) :
    ∀ k, k ≤ N →
      P * (toPoly (CL5^[2 * k] q) + 1) =
        Polynomial.X ^ (2 * N + 1 - 2 * k) * (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) ^ k *
          (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hq
  | succ k ih =>
    intro hk
    have hk_prev := ih (by omega)
    set u := CL5^[2 * k] q
    obtain ⟨d, hd⟩ : ∃ d, 2 * N + 1 - 2 * k = d + 2 := ⟨2 * N + 1 - 2 * (k + 1), by omega⟩
    have hd_eq : d = 2 * N + 1 - 2 * (k + 1) := by omega
    rw [hd] at hk_prev
    set R : Poly := (Polynomial.X : Poly) ^ d * (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) ^ k *
        (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1)
    have hu_eq : P * (toPoly u + 1) = Polynomial.X ^ 2 * R := by
      rw [hk_prev]; simp only [R, pow_add]; ring
    have hodd : u % 2 = 1 := by
      apply odd_of_coeff_zero
      have h0 : (toPoly u + 1).coeff 0 = 0 := by
        rw [← mul_P_coeff_zero, hu_eq]
        simp [pow_two]
      rw [Polynomial.coeff_add, Polynomial.coeff_one_zero] at h0
      generalize (toPoly u).coeff 0 = c at h0 ⊢
      fin_cases c
      · exact absurd h0 (by decide)
      · rfl
    have hstep1 := toPoly_CL5_odd hodd
    have hP1 : P * toPoly (CL5 u) = Polynomial.X * ((Polynomial.X ^ 2 + 1) * R + P) := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      have h1 : (Polynomial.X ^ 2 + 1) * toPoly u + 1 =
          (Polynomial.X ^ 2 + 1) * (toPoly u + 1) + Polynomial.X ^ 2 := by
        have haux : (Polynomial.X ^ 2 + 1) * (toPoly u + 1) + Polynomial.X ^ 2 =
            (Polynomial.X ^ 2 + 1) * toPoly u + 1 + (Polynomial.X ^ 2 + Polynomial.X ^ 2) := by
          ring
        rw [haux, char2_add_self, add_zero]
      calc Polynomial.X * (P * toPoly (CL5 u))
          = P * (Polynomial.X * toPoly (CL5 u)) := by ring
        _ = P * ((Polynomial.X ^ 2 + 1) * (toPoly u + 1) + Polynomial.X ^ 2) := by
              rw [hstep1, h1]
        _ = (Polynomial.X ^ 2 + 1) * (P * (toPoly u + 1)) + Polynomial.X ^ 2 * P := by ring
        _ = (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 * R) + Polynomial.X ^ 2 * P := by
              rw [hu_eq]
        _ = Polynomial.X * (Polynomial.X * ((Polynomial.X ^ 2 + 1) * R + P)) := by ring
    have hev : CL5 u % 2 = 0 := by
      apply even_of_coeff_zero
      rw [← mul_P_coeff_zero, hP1]
      simp
    have hstep2 := toPoly_CL5_even hev
    have hP2 : P * toPoly (CL5 (CL5 u)) = (Polynomial.X ^ 2 + 1) * R + P := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc Polynomial.X * (P * toPoly (CL5 (CL5 u)))
          = P * (Polynomial.X * toPoly (CL5 (CL5 u))) := by ring
        _ = P * toPoly (CL5 u) := by rw [hstep2]
        _ = Polynomial.X * ((Polynomial.X ^ 2 + 1) * R + P) := hP1
    have hiter : CL5^[2 * (k + 1)] q = CL5 (CL5 u) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    rw [hiter]
    calc P * (toPoly (CL5 (CL5 u)) + 1)
        = P * toPoly (CL5 (CL5 u)) + P := by ring
      _ = (Polynomial.X ^ 2 + 1) * R + (P + P) := by rw [hP2, add_assoc]
      _ = (Polynomial.X ^ 2 + 1) * R := by rw [char2_add_self, add_zero]
      _ = Polynomial.X ^ (2 * N + 1 - 2 * (k + 1)) * (Polynomial.X + 1) *
            (Polynomial.X ^ 2 + 1) ^ (k + 1) *
            (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) := by
            simp only [R, pow_succ, hd_eq]; ring

theorem g_step (m : ℕ) (hm : 1 ≤ m) : CL5^[5 * 2 ^ m] (g m) = g (m + 1) := by
  set N := 2 ^ m
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  set h := CL5^[2] (g m)
  have hh := phase1 m
  set q := CL5^[3 * N] h
  have hq0 := phase2 N h hh (3 * N) le_rfl
  have hq : P * (toPoly q + 1) =
      Polynomial.X ^ (2 * N + 1) * (Polynomial.X + 1) *
        (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) := by
    have hfrob : (Polynomial.X ^ 2 + 1 : Poly) ^ (3 * N) =
        Polynomial.X ^ (6 * N) + Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1 := by
      calc (Polynomial.X ^ 2 + 1 : Poly) ^ (3 * N)
          = ((Polynomial.X ^ 2 + 1 : Poly) ^ N) ^ 3 := by rw [← pow_mul, mul_comm]
        _ = ((Polynomial.X ^ 2) ^ N + (1 : Poly) ^ N) ^ 3 := by rw [frob]
        _ = (Polynomial.X ^ (2 * N) + 1) ^ 3 := by rw [← pow_mul, one_pow]
        _ = (Polynomial.X ^ (2 * N)) ^ 3 + (Polynomial.X ^ (2 * N)) ^ 2 +
              Polynomial.X ^ (2 * N) + 1 := cube_add_one _
        _ = Polynomial.X ^ (6 * N) + Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1 := by
              rw [← pow_mul, ← pow_mul]
              congr 3 <;> ring
    have hsub : 3 * N + 1 - 3 * N = 1 := by omega
    rw [hsub, pow_one, hfrob] at hq0
    have hsum : P * (toPoly q + 1) = P * toPoly q + P := by ring
    rw [hsum, hq0]
    have hcalc : Polynomial.X * (Polynomial.X + 1) *
        (Polynomial.X ^ (6 * N) + Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) + 1 + P =
        Polynomial.X ^ (2 * N + 1) * (Polynomial.X + 1) *
          (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) +
          ((Polynomial.X ^ 2 + Polynomial.X ^ 2) + (Polynomial.X + Polynomial.X) + (1 + 1)) := by
      have h6 : 6 * N = (2 * N) + (4 * N) := by omega
      have h4 : 4 * N = (2 * N) + (2 * N) := by omega
      have h21 : 2 * N + 1 = 1 + 2 * N := by omega
      simp only [P]
      rw [h6, h21, pow_add Polynomial.X (2 * N) (4 * N), pow_add Polynomial.X 1 (2 * N), pow_one]
      rw [h4, pow_add Polynomial.X (2 * N) (2 * N)]
      ring
    rw [hcalc, char2_add_self (Polynomial.X ^ 2), char2_add_self Polynomial.X,
      char2_add_self 1, add_zero, add_zero, add_zero]
  have hfin := phase3 N q hq (N - 1) (by omega)
  have hsteps_eq : 5 * N = 2 * (N - 1) + (3 * N + 2) := by omega
  have hiter_eq : CL5^[5 * N] (g m) = CL5^[2 * (N - 1)] q := by
    rw [hsteps_eq, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [hiter_eq]
  apply toPoly_injective
  apply mul_left_cancel₀ X3p1_ne_zero
  have h3_eq : 2 * N + 1 - 2 * (N - 1) = 3 := by omega
  rw [h3_eq] at hfin
  have hmulXp1 : (Polynomial.X ^ 3 + 1) * (toPoly (CL5^[2 * (N - 1)] q) + 1) =
      Polynomial.X ^ (6 * N + 3) + Polynomial.X ^ 3 := by
    calc (Polynomial.X ^ 3 + 1) * (toPoly (CL5^[2 * (N - 1)] q) + 1)
        = (Polynomial.X + 1) * (P * (toPoly (CL5^[2 * (N - 1)] q) + 1)) := by
            rw [← mul_assoc, P_mul_Xp1]
      _ = (Polynomial.X + 1) * (Polynomial.X ^ 3 * (Polynomial.X + 1) *
            (Polynomial.X ^ 2 + 1) ^ (N - 1) *
            (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1)) := by rw [hfin]
      _ = Polynomial.X ^ 3 * ((Polynomial.X + 1) ^ 2 * (Polynomial.X ^ 2 + 1) ^ (N - 1)) *
            (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) := by ring
      _ = Polynomial.X ^ 3 * ((Polynomial.X ^ 2 + 1) ^ N) *
            (Polynomial.X ^ (4 * N) + Polynomial.X ^ (2 * N) + 1) := by
            rw [Xp1_sq, ← pow_succ', show N - 1 + 1 = N by omega]
      _ = Polynomial.X ^ 3 * (Polynomial.X ^ (2 * N) + 1) *
            ((Polynomial.X ^ (2 * N)) ^ 2 + Polynomial.X ^ (2 * N) + 1) := by
            rw [frob, ← pow_mul, one_pow, ← pow_mul, show 2 * N * 2 = 4 * N by omega]
      _ = Polynomial.X ^ 3 * ((Polynomial.X ^ (2 * N)) ^ 3 + 1) := by
            rw [mul_assoc, diff_cubes]
      _ = Polynomial.X ^ (6 * N + 3) + Polynomial.X ^ 3 := by
            rw [← pow_mul, mul_add, mul_one, ← pow_add]
            congr 1; ring
  have hg_next : (Polynomial.X ^ 3 + 1) * toPoly (g (m + 1)) = Polynomial.X ^ (6 * N + 3) + 1 := by
    unfold g
    have hpow : 3 * 2 ^ (m + 1) + 3 = 6 * N + 3 := by
      dsimp only [N]; rw [pow_succ]; ring
    rw [toPoly_gSum_mul, hpow]
  rw [hg_next]
  have hlin : (Polynomial.X ^ 3 + 1) * toPoly (CL5^[2 * (N - 1)] q) =
      (Polynomial.X ^ 3 + 1) * (toPoly (CL5^[2 * (N - 1)] q) + 1) + (Polynomial.X ^ 3 + 1) := by
    have haux : (Polynomial.X ^ 3 + 1) * (toPoly (CL5^[2 * (N - 1)] q) + 1) + (Polynomial.X ^ 3 + 1) =
        (Polynomial.X ^ 3 + 1) * toPoly (CL5^[2 * (N - 1)] q) +
          ((Polynomial.X ^ 3 + 1) + (Polynomial.X ^ 3 + 1)) := by ring
    rw [haux, char2_add_self, add_zero]
  rw [hlin, hmulXp1]
  have hfin2 : (Polynomial.X : Poly) ^ (6 * N + 3) + Polynomial.X ^ 3 + (Polynomial.X ^ 3 + 1) =
      Polynomial.X ^ (6 * N + 3) + 1 + (Polynomial.X ^ 3 + Polynomial.X ^ 3) := by ring
  rw [hfin2, char2_add_self (Polynomial.X ^ 3), add_zero]

theorem reaches_g : ∀ m : ℕ, 1 ≤ m → ∃ k, CL5^[k] 9 = g m := by
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  induction d with
  | zero =>
    refine ⟨5, ?_⟩
    decide
  | succ d ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    refine ⟨5 * 2 ^ (d + 1) + k, ?_⟩
    rw [Function.iterate_add_apply, hk]
    exact g_step (d + 1) (by omega)

end Collatz.P.S0017Aux

open Collatz.D.CarryLessFamily Collatz.P.S0017Aux in
theorem Collatz.P.S0017 : Collatz.S.S0017 := by
  intro B
  obtain ⟨k, hk⟩ := reaches_g (B + 1) (by omega)
  refine ⟨k, ?_⟩
  rw [hk]
  have hge : 2 ^ (3 * 2 ^ (B + 1)) ≤ g (B + 1) := gSum_ge (2 ^ (B + 1))
  have h1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (B + 1) < 2 ^ (3 * 2 ^ (B + 1)) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega
