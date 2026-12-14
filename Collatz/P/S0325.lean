import Collatz.S.S0325
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Data.Rat.Lemmas

open Collatz

namespace Collatz.P.S0325Aux

private lemma even_orbit_of_oddCount_zero {n j : ℕ} (h : oddCount T n j = 0) :
    2 ^ j * T^[j] n = n := by
  induction j with
  | zero => simp
  | succ k ih =>
    simp only [oddCount] at h
    have h1 : oddCount T n k = 0 := by omega
    have h2 : T^[k] n % 2 = 0 := by omega
    have hstep : 2 * T^[k + 1] n = T^[k] n := by
      rw [Function.iterate_succ_apply']
      simp only [T, h2, ↓reduceIte]
      omega
    have hk := ih h1
    calc 2 ^ (k + 1) * T^[k + 1] n
        = 2 ^ k * (2 * T^[k + 1] n) := by ring
      _ = 2 ^ k * T^[k] n := by rw [hstep]
      _ = n := hk

open GenContFract in
private theorem next_convergent_error {v : ℝ} {i : ℕ}
    (h : v ≠ v.convergent i) :
    v.convergent i ≠ v.convergent (i + 1) ∧
      |v - (v.convergent (i + 1) : ℝ)| ≤ |v - (v.convergent i : ℝ)| := by
  let g := GenContFract.of v
  have hn : ¬g.TerminatedAt i := by
    intro ht
    have hc := of_correctness_of_terminatedAt ht
    exact h (hc.trans (Real.convs_eq_convergent v i))
  have den_eq (j : ℕ) : g.dens j = (g.contsAux (j + 1)).b := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  have Bpos (j : ℕ) : 0 < g.dens j := by
    have hm : Monotone g.dens := monotone_nat_of_le_succ fun _ => of_den_mono
    have h0 : g.dens 0 = 1 := by norm_num [den_eq, g, contsAux]
    linarith [hm (Nat.zero_le j)]
  have det := (SimpContFract.of v).determinant hn
  change g.nums i * g.dens (i + 1) - g.dens i * g.nums (i + 1) = _ at det
  constructor
  · intro he
    have hc : g.convs i = g.convs (i + 1) := by
      rw [show g.convs i = (v.convergent i : ℝ) from Real.convs_eq_convergent v i,
        show g.convs (i + 1) = (v.convergent (i + 1) : ℝ) from
          Real.convs_eq_convergent v (i + 1), he]
    rw [conv_eq_num_div_den, conv_eq_num_div_den] at hc
    have hz := (div_eq_div_iff (Bpos i).ne' (Bpos (i + 1)).ne').mp hc
    have : (-1 : ℝ) ^ (i + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_comm (g.dens i), ← hz, sub_self] at det
    exact this det.symm
  by_cases hnext : g.TerminatedAt (i + 1)
  · have hz := of_correctness_of_terminatedAt hnext
    rw [Real.convs_eq_convergent] at hz
    rw [sub_eq_zero.mpr hz, abs_zero]
    exact abs_nonneg _
  have recurrence {j : ℕ} {p : Pair ℝ} (hp : g.s.get? j = some p) :
      g.dens (j + 1) = (g.contsAux j).b + p.b * g.dens j := by
    simp only [den_eq]
    rw [contsAux_recurrence hp rfl rfl]
    simp [of_partNum_eq_one (partNum_eq_s_a hp), add_comm]
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 hnext
  obtain ⟨u', hu', hu'b⟩ :=
    IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hp
  obtain ⟨u, hu, huz, huf⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hu'
  have ufpos : 0 < u.fr :=
    (IntFractPair.nth_stream_fr_nonneg hu).lt_of_ne' huz
  have hinv : u.fr⁻¹ < p.b + 1 := by
    rw [← hu'b, ← huf]
    exact Int.lt_floor_add_one _
  have hp'one : 1 ≤ p'.b := of_one_le_get?_partDen (partDen_eq_s_b hp')
  have hrec : g.dens i + g.dens (i + 1) ≤ g.dens (i + 2) := by
    rw [show i + 2 = (i + 1) + 1 by omega, recurrence hp', ← den_eq]
    nlinarith [Bpos (i + 1), mul_nonneg (sub_nonneg.mpr hp'one) (Bpos (i + 1)).le]
  have he := sub_convs_eq hu
  change v - g.convs i = if u.fr = 0 then 0 else
    (-1) ^ i / (g.dens i * (u.fr⁻¹ * g.dens i + (g.contsAux i).b)) at he
  rw [ite_eq_right huz] at he
  have hden : 0 < g.dens i * (u.fr⁻¹ * g.dens i + (g.contsAux i).b) :=
    mul_pos (Bpos i) (add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr ufpos) (Bpos i))
      zero_le_of_contsAux_b)
  have hlower : 1 / (g.dens i * (g.dens i + g.dens (i + 1))) ≤ |v - g.convs i| := by
    rw [he, abs_div, abs_neg_one_pow, abs_of_pos hden]
    apply one_div_le_one_div_of_le hden
    apply mul_le_mul_of_nonneg_left _ (Bpos i).le
    rw [recurrence hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hinv.le) (Bpos i).le]
  rw [← Real.convs_eq_convergent, ← Real.convs_eq_convergent]
  refine (abs_sub_convs_le hnext).trans (le_trans ?_ hlower)
  apply one_div_le_one_div_of_le (mul_pos (Bpos i) (add_pos (Bpos i) (Bpos (i + 1))))
  have hmono : g.dens i ≤ g.dens (i + 1) := of_den_mono
  exact mul_le_mul hmono hrec (add_pos (Bpos i) (Bpos (i + 1))).le (Bpos (i + 1)).le

private theorem rational_separation {p q : ℚ} (hpq : p ≠ q) :
    1 / ((p.den : ℝ) * q.den) ≤ |(p : ℝ) - (q : ℝ)| := by
  let r := p - q
  have hr : r ≠ 0 := sub_ne_zero.mpr hpq
  have hnr : r.num ≠ 0 := by
    intro h
    apply hr
    rw [← Rat.num_div_den r, h]
    simp
  have hnle : (1 : ℝ) ≤ |(r.num : ℝ)| := by
    have hz : (0 : ℤ) < |r.num| := abs_pos.mpr hnr
    exact_mod_cast (show (1 : ℤ) ≤ |r.num| by omega)
  have hden := Nat.le_of_dvd (Nat.mul_pos p.pos q.pos) (Rat.sub_den_dvd p q)
  have hdenR : (r.den : ℝ) ≤ (p.den : ℝ) * q.den := by exact_mod_cast hden
  calc
    1 / ((p.den : ℝ) * q.den) ≤ 1 / (r.den : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast r.pos) hdenR
    _ ≤ |(r.num : ℝ)| / (r.den : ℝ) :=
      div_le_div_of_nonneg_right hnle (by positivity)
    _ = |(p : ℝ) - (q : ℝ)| := by
      rw [← Rat.cast_sub]
      change _ = |(r : ℝ)|
      conv_rhs => rw [← Rat.num_div_den r]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
        abs_of_nonneg (show (0 : ℝ) ≤ (r.den : ℝ) by positivity)]

end Collatz.P.S0325Aux

open Collatz.P.S0325Aux in
theorem Collatz.P.S0325 : Collatz.S.S0325 := by
  intro h322 n j y hn hcross hndip hy_floor hy_lb
  set q := oddCount T n j
  set m := ((Finset.range j).filter
    (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  have hj : 0 < j := by
    by_contra! hj0
    have hjz : j = 0 := by omega
    subst hjz
    simp [q, oddCount] at hcross
  have hq : 0 < q := by
    by_contra! hq0
    have hqz : q = 0 := by omega
    have hev := even_orbit_of_oddCount_zero hqz
    have hpow2 : 1 < 2 ^ j := one_lt_pow₀ (by decide) hj.ne'
    have hlt : n < 2 ^ j * T^[j] n := by nlinarith
    omega
  have hy : 0 < y := by
    have : 1 ≤ 3 * q * (m + 1) := by nlinarith
    omega
  have hraw := h322 n j y hn hy hy_floor
  change 2 ^ j * T^[j] n * y ^ (m + 1) ≤ 3 ^ q * n * (y + 1) ^ (m + 1) at hraw
  have hpow : 2 ^ j * y ^ (m + 1) ≤ 3 ^ q * (y + 1) ^ (m + 1) := by
    have h1 : n * (2 ^ j * y ^ (m + 1)) ≤ n * (3 ^ q * (y + 1) ^ (m + 1)) := by
      calc n * (2 ^ j * y ^ (m + 1))
          ≤ T^[j] n * (2 ^ j * y ^ (m + 1)) := Nat.mul_le_mul_right _ hndip
        _ = 2 ^ j * T^[j] n * y ^ (m + 1) := by ring
        _ ≤ 3 ^ q * n * (y + 1) ^ (m + 1) := hraw
        _ = n * (3 ^ q * (y + 1) ^ (m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hn
  -- Cast to ℝ and take logarithms
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hscale : (2 : ℝ) ^ j ≤ (3 : ℝ) ^ q * (1 + 1 / (y : ℝ)) ^ (m + 1) := by
    have hpowR : (2 : ℝ) ^ j * (y : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ q * ((y : ℝ) + 1) ^ (m + 1) := by
      exact_mod_cast hpow
    apply le_of_mul_le_mul_right _ (pow_pos hyR (m + 1))
    rw [mul_assoc, ← mul_pow, show (1 + 1 / (y : ℝ)) * y = (y : ℝ) + 1 by field_simp [hyR.ne']]
    exact hpowR
  have hlogs := Real.strictMonoOn_log.monotoneOn
    (show (2 : ℝ) ^ j ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (3 : ℝ) ^ q * (1 + 1 / (y : ℝ)) ^ (m + 1) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    hscale
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlogs
  have hcrossR : (3 : ℝ) ^ q < (2 : ℝ) ^ j := by exact_mod_cast hcross
  have hstrict := Real.strictMonoOn_log
    (show (3 : ℝ) ^ q ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (2 : ℝ) ^ j ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hcrossR
  rw [Real.log_pow, Real.log_pow] at hstrict
  have hlog1p : Real.log (1 + 1 / (y : ℝ)) ≤ 1 / (y : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (y : ℝ) by positivity)
    linarith
  have hdiff_num : (j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 ≤ ((m : ℝ) + 1) / (y : ℝ) := by
    have hm1 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hm1] at hlogs
    have hmul : ((m : ℝ) + 1) * Real.log (1 + 1 / (y : ℝ)) ≤ ((m : ℝ) + 1) * (1 / (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog1p hmR.le
    linarith [show ((m : ℝ) + 1) * (1 / (y : ℝ)) = ((m : ℝ) + 1) / (y : ℝ) by ring]
  let r : ℚ := (j : ℚ) / (q : ℚ)
  let v : ℝ := Real.log 3 / Real.log 2
  have hv_lt : v < (r : ℝ) := by
    simp only [v, r, Rat.cast_div, Rat.cast_natCast]
    exact (div_lt_div_iff₀ hlog2_pos hqR).mpr (by simpa [mul_comm] using hstrict)
  have herr_le : |v - (r : ℝ)| ≤ ((m : ℝ) + 1) / ((q : ℝ) * (y : ℝ) * Real.log 2) := by
    rw [abs_of_neg (sub_neg.mpr hv_lt)]
    simp only [v, r, Rat.cast_div, Rat.cast_natCast]
    have h1 : -((Real.log 3 / Real.log 2) - (j : ℝ) / (q : ℝ)) =
        ((j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) / ((q : ℝ) * Real.log 2) := by
      field_simp [hqR.ne', hlog2_pos.ne']; ring
    rw [h1]
    have h2 : ((j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) / ((q : ℝ) * Real.log 2) ≤
        (((m : ℝ) + 1) / (y : ℝ)) / ((q : ℝ) * Real.log 2) :=
      div_le_div_of_nonneg_right hdiff_num (mul_pos hqR hlog2_pos).le
    calc ((j : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) / ((q : ℝ) * Real.log 2)
        ≤ (((m : ℝ) + 1) / (y : ℝ)) / ((q : ℝ) * Real.log 2) := h2
      _ = ((m : ℝ) + 1) / ((q : ℝ) * (y : ℝ) * Real.log 2) := by ring
  -- Legendre condition: |v - r| < 1 / (2 * r.den^2)
  have hy_lbR : 3 * (q : ℝ) * ((m : ℝ) + 1) ≤ (y : ℝ) := by exact_mod_cast hy_lb
  have herr_lt : |v - (r : ℝ)| < 1 / (2 * (q : ℝ) ^ 2) := by
    refine herr_le.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hkey : 2 * (q : ℝ) * ((m : ℝ) + 1) < (y : ℝ) * Real.log 2 := by
      have h1 : 2 * (q : ℝ) * ((m : ℝ) + 1) = (2 / 3 : ℝ) * (3 * (q : ℝ) * ((m : ℝ) + 1)) := by ring
      have h2 : (2 / 3 : ℝ) * (3 * (q : ℝ) * ((m : ℝ) + 1)) < Real.log 2 * (3 * (q : ℝ) * ((m : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hlog2_gt (by positivity)
      have h3 : Real.log 2 * (3 * (q : ℝ) * ((m : ℝ) + 1)) ≤ Real.log 2 * (y : ℝ) :=
        mul_le_mul_of_nonneg_left hy_lbR hlog2_pos.le
      linarith
    nlinarith
  have hdvd : (r.den : ℤ) ∣ (q : ℤ) := by
    simpa [r, Rat.divInt_eq_div] using Rat.den_dvd (j : ℤ) (q : ℤ)
  have hden_le : r.den ≤ q := Nat.le_of_dvd hq (by exact_mod_cast hdvd)
  have hden_leR : (r.den : ℝ) ≤ (q : ℝ) := by exact_mod_cast hden_le
  have hdenR : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hleg : |v - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    refine herr_lt.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    have hsq : (r.den : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by gcongr
    linarith
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent hleg
  refine ⟨i, hi, ?_⟩
  -- Next convergent denominator bound
  have hneq : v ≠ (v.convergent i : ℝ) := by
    rw [← hi]
    exact hv_lt.ne
  obtain ⟨hdistinct, hnext⟩ := next_convergent_error hneq
  have hsep := rational_separation hdistinct
  have htriangle := abs_sub_le (v.convergent i : ℝ) v (v.convergent (i + 1) : ℝ)
  rw [abs_sub_comm (v.convergent i : ℝ) v, ← hi] at htriangle
  rw [← hi] at hsep hnext
  have hqnext_pos : (0 : ℝ) < ((v.convergent (i + 1)).den : ℝ) := by
    exact_mod_cast (v.convergent (i + 1)).pos
  have h1 : 1 / ((r.den : ℝ) * ((v.convergent (i + 1)).den : ℝ)) ≤
      2 * (((m : ℝ) + 1) / ((q : ℝ) * (y : ℝ) * Real.log 2)) := by
    linarith
  have h2 : (q : ℝ) * (y : ℝ) * Real.log 2 ≤
      2 * ((m : ℝ) + 1) * ((r.den : ℝ) * ((v.convergent (i + 1)).den : ℝ)) := by
    have h1' : 1 / ((r.den : ℝ) * ((v.convergent (i + 1)).den : ℝ)) ≤
        (2 * ((m : ℝ) + 1)) / ((q : ℝ) * (y : ℝ) * Real.log 2) := by
      simpa [mul_div_assoc] using h1
    have hmul := (div_le_div_iff₀ (mul_pos hdenR hqnext_pos) (by positivity)).mp h1'
    linarith
  have h3 : (q : ℝ) * (y : ℝ) * Real.log 2 ≤
      2 * ((m : ℝ) + 1) * ((q : ℝ) * ((v.convergent (i + 1)).den : ℝ)) := by
    refine h2.trans ?_
    have : (r.den : ℝ) * ((v.convergent (i + 1)).den : ℝ) ≤
        (q : ℝ) * ((v.convergent (i + 1)).den : ℝ) :=
      mul_le_mul_of_nonneg_right hden_leR hqnext_pos.le
    nlinarith
  have h4 : (y : ℝ) * Real.log 2 ≤ 2 * ((m : ℝ) + 1) * ((v.convergent (i + 1)).den : ℝ) := by
    nlinarith
  have h5 : (y : ℝ) ≤ 3 * ((m : ℝ) + 1) * ((v.convergent (i + 1)).den : ℝ) := by
    nlinarith
  exact_mod_cast h5
