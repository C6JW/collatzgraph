import Collatz.S.S0323
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Data.Rat.Lemmas

open Collatz

namespace Collatz.P.S0323Aux

private def rises (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card

private theorem rises_zero (n : ℕ) : rises n 0 = 0 := by
  unfold rises
  rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]

private theorem rises_succ (n k : ℕ) :
    rises n (k + 1) =
      rises n k + if T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 then 1 else 0 := by
  unfold rises
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hmem
    have := (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    omega
  · omega

private theorem two_mul_T_even {x : ℕ} (hx : x % 2 = 0) : 2 * T x = x := by
  simp [T, hx]
  omega

private theorem two_mul_T_odd {x : ℕ} (hx : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  have hne : x % 2 ≠ 0 := by omega
  simp [T, hne]
  omega

private theorem pow_two_mul_of_oddCount_zero {n : ℕ} :
    ∀ k : ℕ, oddCount T n k = 0 → 2 ^ k * T^[k] n = n
  | 0, _ => by simp
  | k + 1, hk => by
    rw [oddCount] at hk
    have hq : oddCount T n k = 0 := by omega
    have hev : T^[k] n % 2 = 0 := by omega
    have ih := pow_two_mul_of_oddCount_zero k hq
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, two_mul_T_even hev, ih]

private theorem oddCount_pos {n j : ℕ} (hn : 0 < n)
    (hc : 3 ^ oddCount T n j < 2 ^ j) (hret : n ≤ T^[j] n) :
    0 < oddCount T n j := by
  by_contra h
  have hq : oddCount T n j = 0 := by omega
  have heq := pow_two_mul_of_oddCount_zero j hq
  have hle : 2 ^ j * n ≤ 1 * n := by
    calc
      2 ^ j * n ≤ 2 ^ j * T^[j] n := Nat.mul_le_mul_left _ hret
      _ = n := heq
      _ = 1 * n := (one_mul n).symm
  have h2j : 2 ^ j ≤ 1 := Nat.le_of_mul_le_mul_right hle hn
  rw [hq, pow_zero] at hc
  omega

private def stateA (n j k : ℕ) : ℕ :=
  if k < j ∧ T^[k] n % 2 = 1 then T^[k] n + 1 else T^[k] n

private def expE (n k : ℕ) : ℕ :=
  rises n k + if n % 2 = 1 then 1 else 0

private theorem run_charge_inv {n j y : ℕ} (hj : 0 < j)
    (hy : ∀ i, i < j → T^[i] n % 2 = 1 → y ≤ T^[i] n) :
    ∀ k, k ≤ j →
      2 ^ k * stateA n j k * y ^ expE n k ≤
        3 ^ oddCount T n k * n * (y + 1) ^ expE n k
  | 0, _ => by
    unfold stateA expE
    rw [rises_zero, zero_add]
    simp only [pow_zero, one_mul, oddCount]
    by_cases h0 : n % 2 = 1
    · have hyn : y ≤ n := by simpa using hy 0 hj (by simpa using h0)
      have hA0 : (if 0 < j ∧ T^[0] n % 2 = 1 then T^[0] n + 1 else T^[0] n) = n + 1 := by
        split_ifs with h
        · simp
        · exfalso; apply h; exact ⟨hj, by simpa using h0⟩
      rw [hA0, ite_eq_left h0, pow_one, pow_one]
      nlinarith
    · have hA0 : (if 0 < j ∧ T^[0] n % 2 = 1 then T^[0] n + 1 else T^[0] n) = n := by
        split_ifs with h
        · exfalso; exact h0 (by simpa using h.2)
        · simp
      rw [hA0, ite_eq_right h0, pow_zero, pow_zero, mul_one]
  | k + 1, hk => by
    have hkj : k < j := by omega
    have ih := run_charge_inv hj hy k (by omega)
    have hstep : T^[k + 1] n = T (T^[k] n) := Function.iterate_succ_apply' T k n
    have hmod := Nat.mod_two_eq_zero_or_one (T^[k] n)
    rcases hmod with hev | hodd
    · have hA_k : stateA n j k = T^[k] n := by
        unfold stateA; rw [ite_eq_right (by omega)]
      have h2next : 2 * T^[k + 1] n = T^[k] n := by
        rw [hstep]; exact two_mul_T_even hev
      have hq_succ : oddCount T n (k + 1) = oddCount T n k := by
        rw [oddCount, hev, add_zero]
      rw [hq_succ]
      by_cases hnext : k + 1 < j ∧ T^[k + 1] n % 2 = 1
      · have hA_next : stateA n j (k + 1) = T^[k + 1] n + 1 := by
          unfold stateA; rw [ite_eq_left hnext]
        have hE_succ : expE n (k + 1) = expE n k + 1 := by
          unfold expE; rw [rises_succ, ite_eq_left ⟨hev, hnext.2⟩]; omega
        have hy_next : y ≤ T^[k + 1] n := hy (k + 1) hnext.1 hnext.2
        have hmul : (T^[k + 1] n + 1) * y ≤ T^[k + 1] n * (y + 1) := by nlinarith
        rw [hA_next, hE_succ, pow_succ 2 k, pow_succ y, pow_succ (y + 1)]
        have h1 : 2 ^ k * 2 * (T^[k + 1] n + 1) * (y ^ expE n k * y) =
            2 ^ k * (2 * ((T^[k + 1] n + 1) * y)) * y ^ expE n k := by ring
        have h2 : 2 ^ k * (2 * (T^[k + 1] n * (y + 1))) * y ^ expE n k =
            (2 ^ k * stateA n j k * y ^ expE n k) * (y + 1) := by
          rw [hA_k, ← h2next]; ring
        rw [h1]
        calc
          2 ^ k * (2 * ((T^[k + 1] n + 1) * y)) * y ^ expE n k
              ≤ 2 ^ k * (2 * (T^[k + 1] n * (y + 1))) * y ^ expE n k := by gcongr
          _ = (2 ^ k * stateA n j k * y ^ expE n k) * (y + 1) := h2
          _ ≤ (3 ^ oddCount T n k * n * (y + 1) ^ expE n k) * (y + 1) := by gcongr
          _ = 3 ^ oddCount T n k * n * ((y + 1) ^ expE n k * (y + 1)) := by ring
      · have hA_next : stateA n j (k + 1) = T^[k + 1] n := by
          unfold stateA; rw [ite_eq_right hnext]
        rw [hA_next, pow_succ 2 k]
        have h2A : 2 ^ k * 2 * T^[k + 1] n = 2 ^ k * stateA n j k := by
          rw [hA_k, mul_assoc, h2next]
        rw [h2A]
        by_cases hr : T^[k + 1] n % 2 = 1
        · have hE_succ : expE n (k + 1) = expE n k + 1 := by
            unfold expE; rw [rises_succ, ite_eq_left ⟨hev, hr⟩]; omega
          rw [hE_succ, pow_succ y, pow_succ (y + 1)]
          calc
            2 ^ k * stateA n j k * (y ^ expE n k * y)
                = (2 ^ k * stateA n j k * y ^ expE n k) * y := by ring
            _ ≤ (3 ^ oddCount T n k * n * (y + 1) ^ expE n k) * (y + 1) :=
                Nat.mul_le_mul ih (Nat.le_succ y)
            _ = 3 ^ oddCount T n k * n * ((y + 1) ^ expE n k * (y + 1)) := by ring
        · have hE_succ : expE n (k + 1) = expE n k := by
            unfold expE; rw [rises_succ, ite_eq_right (by tauto)]; omega
          rw [hE_succ]
          exact ih
    · have hA_k : stateA n j k = T^[k] n + 1 := by
        unfold stateA; rw [ite_eq_left ⟨hkj, hodd⟩]
      have h2next : 2 * T^[k + 1] n = 3 * T^[k] n + 1 := by
        rw [hstep]; exact two_mul_T_odd hodd
      have hq_succ : oddCount T n (k + 1) = oddCount T n k + 1 := by
        rw [oddCount, hodd]
      have hE_succ : expE n (k + 1) = expE n k := by
        unfold expE; rw [rises_succ, ite_eq_right (by omega)]; omega
      have h2A : 2 * stateA n j (k + 1) ≤ 3 * stateA n j k := by
        rw [hA_k]
        unfold stateA
        split_ifs <;> omega
      rw [hq_succ, hE_succ, pow_succ 2 k, pow_succ 3]
      calc
        2 ^ k * 2 * stateA n j (k + 1) * y ^ expE n k
            = 2 ^ k * (2 * stateA n j (k + 1)) * y ^ expE n k := by ring
        _ ≤ 2 ^ k * (3 * stateA n j k) * y ^ expE n k := by gcongr
        _ = 3 * (2 ^ k * stateA n j k * y ^ expE n k) := by ring
        _ ≤ 3 * (3 ^ oddCount T n k * n * (y + 1) ^ expE n k) := by gcongr
        _ = 3 ^ oddCount T n k * 3 * n * (y + 1) ^ expE n k := by ring

private theorem run_charge_ineq {n j y : ℕ} (hj : 0 < j)
    (hy : ∀ i, i < j → T^[i] n % 2 = 1 → y ≤ T^[i] n) :
    2 ^ j * T^[j] n * y ^ (rises n j + 1) ≤
      3 ^ oddCount T n j * n * (y + 1) ^ (rises n j + 1) := by
  have hinv := run_charge_inv hj hy j le_rfl
  have hAj : stateA n j j = T^[j] n := by unfold stateA; rw [ite_eq_right (by omega)]
  rw [hAj] at hinv
  by_cases h0 : n % 2 = 1
  · have hE : expE n j = rises n j + 1 := by unfold expE; rw [ite_eq_left h0]
    rwa [hE] at hinv
  · have hE : expE n j = rises n j := by unfold expE; rw [ite_eq_right h0, add_zero]
    rw [hE] at hinv
    rw [pow_succ y, pow_succ (y + 1)]
    calc
      2 ^ j * T^[j] n * (y ^ rises n j * y)
          = (2 ^ j * T^[j] n * y ^ rises n j) * y := by ring
      _ ≤ (3 ^ oddCount T n j * n * (y + 1) ^ rises n j) * (y + 1) :=
          Nat.mul_le_mul hinv (Nat.le_succ y)
      _ = 3 ^ oddCount T n j * n * ((y + 1) ^ rises n j * (y + 1)) := by ring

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

end Collatz.P.S0323Aux

open Collatz.P.S0323Aux in
theorem Collatz.P.S0323 : Collatz.S.S0323 := by
  intro n j y hn hc hret hy hym
  let q := oddCount T n j
  let m := rises n j
  change 3 ^ q < 2 ^ j at hc
  change 3 * q * (m + 1) ≤ y at hym
  have hq : 0 < q := oddCount_pos hn hc hret
  have hj : 0 < j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    subst hjz
    simp [q, oddCount] at hq
  have hy_pos : 0 < y := by
    have : 1 ≤ m + 1 := Nat.succ_pos m
    nlinarith
  have hcharge := run_charge_ineq hj hy
  change 2 ^ j * T^[j] n * y ^ (m + 1) ≤ 3 ^ q * n * (y + 1) ^ (m + 1) at hcharge
  have hpow_nat : 2 ^ j * y ^ (m + 1) ≤ 3 ^ q * (y + 1) ^ (m + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      2 ^ j * y ^ (m + 1) * n = 2 ^ j * n * y ^ (m + 1) := by ring
      _ ≤ 2 ^ j * T^[j] n * y ^ (m + 1) := by gcongr
      _ ≤ 3 ^ q * n * (y + 1) ^ (m + 1) := hcharge
      _ = 3 ^ q * (y + 1) ^ (m + 1) * n := by ring
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy_pos
  have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hscale : (2 : ℝ) ^ j ≤ (3 : ℝ) ^ q * (1 + 1 / (y : ℝ)) ^ (m + 1) := by
    have hpowR : (2 : ℝ) ^ j * (y : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ q * ((y : ℝ) + 1) ^ (m + 1) := by
      exact_mod_cast hpow_nat
    apply le_of_mul_le_mul_right _ (pow_pos hyR (m + 1))
    rw [mul_assoc, ← mul_pow, show (1 + 1 / (y : ℝ)) * y = (y : ℝ) + 1 by field_simp [hyR.ne']]
    exact hpowR
  have hlogs := Real.strictMonoOn_log.monotoneOn
    (show (2 : ℝ) ^ j ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (3 : ℝ) ^ q * (1 + 1 / (y : ℝ)) ^ (m + 1) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    hscale
  have hstrict := Real.strictMonoOn_log
    (show (3 : ℝ) ^ q ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (2 : ℝ) ^ j ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (by exact_mod_cast hc : (3 : ℝ) ^ q < (2 : ℝ) ^ j)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlogs
  rw [Real.log_pow, Real.log_pow] at hstrict
  let r : ℚ := (j : ℚ) / (q : ℚ)
  let v : ℝ := Real.log 3 / Real.log 2
  have hlt_v : v < (r : ℝ) := by
    simp only [r, v, Rat.cast_div, Rat.cast_natCast]
    exact (div_lt_div_iff₀ hlog2_pos hqR).mpr (by simpa [mul_comm] using hstrict)
  have hlog1 : Real.log (1 + 1 / (y : ℝ)) ≤ 1 / (y : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (y : ℝ) by positivity)
    linarith
  have herr : |v - (r : ℝ)| < 3 * ((m + 1 : ℕ) : ℝ) / (2 * (q : ℝ) * (y : ℝ)) := by
    rw [abs_of_neg (sub_neg.mpr hlt_v)]
    have hdiff : (r : ℝ) - v ≤ ((m + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (y : ℝ)) / ((q : ℝ) * Real.log 2) := by
      simp only [r, v, Rat.cast_div, Rat.cast_natCast]
      rw [div_sub_div _ _ hqR.ne' hlog2_pos.ne']
      apply div_le_div_of_nonneg_right _ (mul_pos hqR hlog2_pos).le
      push_cast at hlogs ⊢
      linarith
    have hstep1 : ((m + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (y : ℝ)) / ((q : ℝ) * Real.log 2) ≤
        ((m + 1 : ℕ) : ℝ) / ((q : ℝ) * (y : ℝ) * Real.log 2) := by
      have hnum : ((m + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (y : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) * (1 / (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog1 hm1R.le
      calc
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (y : ℝ)) / ((q : ℝ) * Real.log 2)
            ≤ ((m + 1 : ℕ) : ℝ) * (1 / (y : ℝ)) / ((q : ℝ) * Real.log 2) :=
              div_le_div_of_nonneg_right hnum (mul_pos hqR hlog2_pos).le
        _ = ((m + 1 : ℕ) : ℝ) / ((q : ℝ) * (y : ℝ) * Real.log 2) := by
            field_simp [hqR.ne', hyR.ne', hlog2_pos.ne']
    have hstep2 : ((m + 1 : ℕ) : ℝ) / ((q : ℝ) * (y : ℝ) * Real.log 2) <
        3 * ((m + 1 : ℕ) : ℝ) / (2 * (q : ℝ) * (y : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * (q : ℝ) * (y : ℝ) := by positivity
      nlinarith
    calc
      -(v - (r : ℝ)) = (r : ℝ) - v := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (y : ℝ)) / ((q : ℝ) * Real.log 2) := hdiff
      _ ≤ ((m + 1 : ℕ) : ℝ) / ((q : ℝ) * (y : ℝ) * Real.log 2) := hstep1
      _ < 3 * ((m + 1 : ℕ) : ℝ) / (2 * (q : ℝ) * (y : ℝ)) := hstep2
  have hdvd : (r.den : ℤ) ∣ (q : ℤ) := by
    simpa [r, Rat.divInt_eq_div] using Rat.den_dvd (j : ℤ) (q : ℤ)
  have hdr : r.den ≤ q := Nat.le_of_dvd hq (by exact_mod_cast hdvd)
  have hdrR : (r.den : ℝ) ≤ q := by exact_mod_cast hdr
  have hdenR : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hymR : 3 * (q : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast hym
  have hleg_le : 3 * ((m + 1 : ℕ) : ℝ) / (2 * (q : ℝ) * (y : ℝ)) ≤ 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (r.den : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by gcongr
    nlinarith [mul_nonneg hm1R.le (sub_nonneg.mpr hsq)]
  have hleg : |v - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := herr.trans_le hleg_le
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent hleg
  refine ⟨i, hi, ?_⟩
  have hneq : v ≠ (v.convergent i : ℝ) := by
    rw [← hi]
    exact hlt_v.ne
  obtain ⟨hdistinct, hnext⟩ := next_convergent_error hneq
  have hsep := rational_separation hdistinct
  have htriangle := abs_sub_le (v.convergent i : ℝ) v (v.convergent (i + 1) : ℝ)
  rw [abs_sub_comm (v.convergent i : ℝ) v, ← hi] at htriangle
  rw [← hi] at hsep hnext
  have hqnext_pos : (0 : ℝ) < (v.convergent (i + 1)).den := by
    exact_mod_cast (v.convergent (i + 1)).pos
  have hinv : 1 / ((r.den : ℝ) * (v.convergent (i + 1)).den) <
      3 * ((m + 1 : ℕ) : ℝ) / ((q : ℝ) * (y : ℝ)) := by
    have h2 : 2 * (3 * ((m + 1 : ℕ) : ℝ) / (2 * (q : ℝ) * (y : ℝ))) =
        3 * ((m + 1 : ℕ) : ℝ) / ((q : ℝ) * (y : ℝ)) := by ring
    linarith
  have hcross : (q : ℝ) * (y : ℝ) <
      3 * ((m + 1 : ℕ) : ℝ) * (r.den : ℝ) * (v.convergent (i + 1)).den := by
    have := (div_lt_div_iff₀ (mul_pos hdenR hqnext_pos) (mul_pos hqR hyR)).mp hinv
    linarith
  have hfinalR : (y : ℝ) < 3 * ((m + 1 : ℕ) : ℝ) * (v.convergent (i + 1)).den := by
    have hmul : (q : ℝ) * (y : ℝ) < (q : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) * (v.convergent (i + 1)).den) := by
      calc
        (q : ℝ) * (y : ℝ) < 3 * ((m + 1 : ℕ) : ℝ) * (r.den : ℝ) * (v.convergent (i + 1)).den := hcross
        _ ≤ 3 * ((m + 1 : ℕ) : ℝ) * (q : ℝ) * (v.convergent (i + 1)).den := by gcongr
        _ = (q : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) * (v.convergent (i + 1)).den) := by ring
    exact lt_of_mul_lt_mul_left hmul hqR.le
  exact_mod_cast hfinalR.le
