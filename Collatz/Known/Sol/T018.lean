import Collatz.Known.Tasks.T018
import Collatz.Known.Sol3
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! T018 (Eliahou bound). Lattice argument with the consecutive convergents
`301994/190537` (upper, error `e1 > 0`) and `16785921/10590737` (lower, `e2 < 0`) of `log₂ 3`,
`301994·10590737 − 16785921·190537 = 1`. Writing `(p, a) = u·(301994,190537) + v·(16785921,10590737)`
with integers `u, v`, a cycle needs `0 < u e1 + v e2 ≤ a κ`; all sign cases except `u, v ≥ 1`
are contradictory, and `u, v ≥ 1` gives `p ≥ 17087915`. -/

namespace Collatz.Loop

open Real

/-- Pure lattice step. -/
theorem lattice_bound (p a : ℕ) (l2 l3 κ : ℝ) (hκ : 0 ≤ κ)
    (hL0 : 0 < (p : ℝ) * l2 - a * l3) (hL1 : (p : ℝ) * l2 - a * l3 ≤ a * κ)
    (he1 : (190537 : ℝ) * κ < 301994 * l2 - 190537 * l3)
    (he2 : (16785921 : ℝ) * l2 - 10590737 * l3 < 0) : 17087915 ≤ p := by
  set u : ℤ := (p : ℤ) * 10590737 - (a : ℤ) * 16785921 with hu
  set v : ℤ := (a : ℤ) * 301994 - (p : ℤ) * 190537 with hv
  have hpZ : (p : ℤ) = u * 301994 + v * 16785921 := by rw [hu, hv]; ring
  have haZ : (a : ℤ) = u * 190537 + v * 10590737 := by rw [hu, hv]; ring
  have hpR : (p : ℝ) = (u : ℝ) * 301994 + (v : ℝ) * 16785921 := by exact_mod_cast hpZ
  have haR : (a : ℝ) = (u : ℝ) * 190537 + (v : ℝ) * 10590737 := by exact_mod_cast haZ
  set e1 : ℝ := 301994 * l2 - 190537 * l3 with he1def
  set e2 : ℝ := 16785921 * l2 - 10590737 * l3 with he2def
  have hL : (p : ℝ) * l2 - a * l3 = (u : ℝ) * e1 + (v : ℝ) * e2 := by
    rw [hpR, haR, he1def, he2def]; ring
  have hκa : (a : ℝ) * κ = (u : ℝ) * 190537 * κ + (v : ℝ) * 10590737 * κ := by
    rw [haR]; ring
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have he1pos : 0 < e1 := lt_of_le_of_lt (by positivity) he1
  rcases le_or_gt u 0 with hu0 | hu0
  · rcases le_or_gt v 0 with hv0 | hv0
    · have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu0
      have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
      have : (a : ℝ) = 0 := by linarith
      rw [this] at hL1 hL0; linarith
    · have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu0
      have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv0
      nlinarith [mul_nonneg (neg_nonneg.2 hu') he1pos.le,
        mul_nonneg (sub_nonneg.2 hv') (neg_nonneg.2 he2.le)]
  · rcases le_or_gt v 0 with hv0 | hv0
    · have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu0
      have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
      nlinarith [mul_nonneg (sub_nonneg.2 hu') (sub_nonneg.2 he1.le),
        mul_nonneg (neg_nonneg.2 hv') (neg_nonneg.2 he2.le), mul_nonneg (neg_nonneg.2 hv') hκ]
    · have : (1 : ℤ) ≤ u := hu0
      have : (1 : ℤ) ≤ v := hv0
      omega

/-- Logarithmic form of the two cycle inequalities. -/
theorem log_facts (p K B : ℕ) (h3 : 3 ^ K < 2 ^ p) (h5 : (B + 1) ^ K * 2 ^ p ≤ (3 * B + 4) ^ K) :
    0 < (p : ℝ) * log 2 - K * log 3 ∧
      (p : ℝ) * log 2 - K * log 3 ≤ K * (log (3 * B + 4) - log (3 * B + 3)) := by
  constructor
  · have h : (3 : ℝ) ^ K < (2 : ℝ) ^ p := by exact_mod_cast h3
    have := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  · have h : ((B : ℝ) + 1) ^ K * (2 : ℝ) ^ p ≤ (3 * (B : ℝ) + 4) ^ K := by exact_mod_cast h5
    have := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at this
    have e : log (3 * (B : ℝ) + 3) = log 3 + log ((B : ℝ) + 1) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    rw [e]
    linarith

theorem kappa_nonneg (B : ℕ) : 0 ≤ log (3 * (B : ℝ) + 4) - log (3 * B + 3) := by
  have := Real.log_le_log (by positivity) (by linarith : 3 * (B : ℝ) + 3 ≤ 3 * B + 4)
  linarith

/-- `A κ < log X − log Y` from an integer inequality. -/
theorem e1_bound (X Y A B : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (h : Y * (3 * B + 3) + A * X < X * (3 * B + 3)) :
    (A : ℝ) * (log (3 * B + 4) - log (3 * B + 3)) < log X - log Y := by
  have hD : (0 : ℝ) < 3 * B + 3 := by positivity
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hR : (Y : ℝ) * (3 * B + 3) + A * X < X * (3 * B + 3) := by exact_mod_cast h
  -- κ ≤ 1/(3B+3)
  have hκ : log (3 * (B : ℝ) + 4) - log (3 * B + 3) ≤ 1 / (3 * B + 3) := by
    rw [← Real.log_div (by positivity) hD.ne']
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (3 * B + 4) / (3 * B + 3))
    have e : (3 * (B : ℝ) + 4) / (3 * B + 3) - 1 = 1 / (3 * B + 3) := by
      rw [div_sub_one hD.ne']; congr 1; ring
    linarith
  have hA : (A : ℝ) * (log (3 * B + 4) - log (3 * B + 3)) ≤ A / (3 * B + 3) := by
    have := mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg A : (0 : ℝ) ≤ A)
    rw [mul_one_div] at this; exact this
  have hmid : (A : ℝ) / (3 * B + 3) < 1 - Y / X := by
    have : (A : ℝ) / (3 * B + 3) + Y / X < 1 := by
      rw [div_add_div _ _ hD.ne' hX'.ne', div_lt_one (by positivity)]
      linarith
    linarith
  have hlog : 1 - (Y : ℝ) / X ≤ log X - log Y := by
    rw [← Real.log_div hX'.ne' hY'.ne']
    have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < X / Y)
    rwa [inv_div] at this
  linarith

theorem e1_pow (m k A B : ℕ) (h : 3 ^ k * (3 * B + 3) + A * 2 ^ m < 2 ^ m * (3 * B + 3)) :
    (A : ℝ) * (log (3 * B + 4) - log (3 * B + 3)) < m * log 2 - k * log 3 := by
  have := e1_bound (2 ^ m) (3 ^ k) A B (by positivity) (by positivity) h
  rwa [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
    Nat.cast_ofNat] at this

theorem e2_pow (m n k : ℕ) (h : 2 ^ m * 2 ^ n < 3 ^ k) :
    ((m : ℝ) + n) * log 2 - k * log 3 < 0 := by
  have h' : (2 : ℝ) ^ m * 2 ^ n < 3 ^ k := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at this
  linarith

/-- `2^301994 > 3^190537` by a margin beating `190537 / (3·2^40+3)`. -/
theorem t018_c1 : 3 ^ 190537 * (3 * 2 ^ 40 + 3) + 190537 * 2 ^ 301994 <
    2 ^ 301994 * (3 * 2 ^ 40 + 3) := by
  decide +kernel

/-- `2^16785921 < 3^10590737` (exponent split for the kernel's GMP `pow`). -/
theorem t018_c2 : 2 ^ 8000000 * 2 ^ 8785921 < 3 ^ 10590737 := by
  decide +kernel

theorem T018_proved : T018_statement := by
  intro hV x p hx hp hcyc
  by_contra hne
  push_neg at hne
  obtain ⟨hx2, hp'⟩ := hne
  have hB : ∀ i, 2 ^ 40 < T^[i] x :=
    LIB_08 (2 ^ 40) x p hV hx hp hcyc (by omega) (by omega)
  have hlow := pow_oddCount_mul_le x p
  have hup := mul_pow_oddCount_le (2 ^ 40) x hB p
  rw [hcyc] at hlow hup
  generalize oddCount T x p = K at hlow hup
  have h1 : 3 ^ K ≤ 2 ^ p := Nat.le_of_mul_le_mul_right hlow hx
  have h2 : 3 ^ K ≠ 2 ^ p := by
    intro h
    have ho : Odd (3 ^ K) := Odd.pow (by decide)
    have he : Even (2 ^ p) := Nat.even_pow.mpr ⟨even_two, hp.ne'⟩
    rw [h] at ho
    exact (Nat.not_even_iff_odd.mpr ho) he
  have h3 : 3 ^ K < 2 ^ p := lt_of_le_of_ne h1 h2
  have h5 : (2 ^ 40 + 1) ^ K * 2 ^ p ≤ (3 * 2 ^ 40 + 4) ^ K := by
    have h : (2 ^ 40 + 1) ^ K * 2 ^ p * x ≤ (3 * 2 ^ 40 + 4) ^ K * x := by
      rw [mul_assoc]; exact hup
    exact Nat.le_of_mul_le_mul_right h hx
  obtain ⟨hL0, hL1⟩ := log_facts p K (2 ^ 40) h3 h5
  have he1 := e1_pow 301994 190537 190537 (2 ^ 40) t018_c1
  have he2 := e2_pow 8000000 8785921 10590737 t018_c2
  have hκ := kappa_nonneg (2 ^ 40)
  have := lattice_bound p K (log 2) (log 3) _ hκ hL0 hL1
    (by convert he1 using 2) (by convert he2 using 1; norm_num)
  omega

end Collatz.Loop
