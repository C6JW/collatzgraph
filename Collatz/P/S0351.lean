import Collatz.S.S0351
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.P.S0351Aux

open BigOperators Finset Real

/-! ### Basic Um3 identities -/

lemma um3_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < Collatz.D.Um3^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : Collatz.D.Um3^[k] m % 2 = 0
    · simp only [Collatz.D.Um3, h, ↓reduceIte]; omega
    · simp only [Collatz.D.Um3, h, ↓reduceIte]; omega

lemma um3_identity (m N : ℕ) (hm : 0 < m) :
    (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount Collatz.D.Um3 m t) +
      (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N =
      4 * (m : ℝ) - 1 := by
  induction N with
  | zero => simp [oddCount]
  | succ N ih =>
    set x := Collatz.D.Um3^[N] m with hx_def
    have hxpos : 0 < x := um3_pos hm N
    have hodd : oddCount Collatz.D.Um3 m (N + 1) = oddCount Collatz.D.Um3 m N + x % 2 := by
      simp only [oddCount, hx_def]
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', hodd]
    have h3ne : (3 : ℝ) ^ oddCount Collatz.D.Um3 m N ≠ 0 := by positivity
    have hstep :
        (2 : ℝ) ^ N / (3 : ℝ) ^ oddCount Collatz.D.Um3 m N +
          (2 : ℝ) ^ (N + 1) * (4 * (Collatz.D.Um3 x : ℝ) - 1) /
            (3 : ℝ) ^ (oddCount Collatz.D.Um3 m N + x % 2) =
        (2 : ℝ) ^ N * (4 * (x : ℝ) - 1) / (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
      by_cases hpar : x % 2 = 0
      · rw [hpar, add_zero]
        have hU : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) = (x : ℝ) := by
          have : 2 * Collatz.D.Um3 x = x := by simp only [Collatz.D.Um3, hpar, ↓reduceIte]; omega
          exact_mod_cast this
        rw [pow_succ]
        field_simp [h3ne]
        linarith
      · have h1 : x % 2 = 1 := by omega
        rw [h1]
        have hU : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) = 3 * (x : ℝ) - 1 := by
          have hnat : 2 * Collatz.D.Um3 x + 1 = 3 * x := by
            simp only [Collatz.D.Um3, hpar, ↓reduceIte]; omega
          have hreal : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) + 1 = 3 * (x : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [pow_succ, pow_succ]
        field_simp [h3ne]
        linarith
    linarith

lemma um3_diff_eq (m N : ℕ) (hm : 0 < m) :
    |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount Collatz.D.Um3 m t) -
      (4 * (m : ℝ) - 1)| =
      (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
  have hid := um3_identity m N hm
  have hpos_val : (1 : ℝ) ≤ (Collatz.D.Um3^[N] m : ℝ) := by exact_mod_cast um3_pos hm N
  have hterm_nonneg :
      (0 : ℝ) ≤ (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
    have h4 : (0 : ℝ) < 4 * (Collatz.D.Um3^[N] m : ℝ) - 1 := by linarith
    positivity
  have hsub :
      (∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount Collatz.D.Um3 m t) -
        (4 * (m : ℝ) - 1) =
      -((2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N) := by linarith
  rw [hsub, abs_neg, abs_of_nonneg hterm_nonneg]

/-! ### Affine identity and parity-shift for Um3 -/

def corrUm3 (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Collatz.D.Um3^[k] n % 2 = 1 then 3 * corrUm3 n k + 2 ^ k else corrUm3 n k

lemma um3_affine (n k : ℕ) :
    2 ^ k * Collatz.D.Um3^[k] n + corrUm3 n k = 3 ^ oddCount Collatz.D.Um3 n k * n := by
  induction k with
  | zero => simp [oddCount, corrUm3]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (Collatz.D.Um3^[k] n) with h | h
    · have hU : 2 * Collatz.D.Um3 (Collatz.D.Um3^[k] n) = Collatz.D.Um3^[k] n := by
        simp only [Collatz.D.Um3, h, ↓reduceIte]; omega
      simp only [oddCount, corrUm3, h, ite_eq_right (show ¬ (0 = 1) by omega), Nat.add_zero]
      calc 2 ^ (k + 1) * Collatz.D.Um3 (Collatz.D.Um3^[k] n) + corrUm3 n k
          = 2 ^ k * (2 * Collatz.D.Um3 (Collatz.D.Um3^[k] n)) + corrUm3 n k := by ring
        _ = 2 ^ k * Collatz.D.Um3^[k] n + corrUm3 n k := by rw [hU]
        _ = 3 ^ oddCount Collatz.D.Um3 n k * n := ih
    · have hpos : 0 < Collatz.D.Um3^[k] n := by omega
      have hU : 2 * Collatz.D.Um3 (Collatz.D.Um3^[k] n) + 1 = 3 * Collatz.D.Um3^[k] n := by
        simp only [Collatz.D.Um3, h, ite_eq_right (show ¬ (1 = 0) by omega)]; omega
      simp only [oddCount, corrUm3, h, ite_true]
      calc 2 ^ (k + 1) * Collatz.D.Um3 (Collatz.D.Um3^[k] n) + (3 * corrUm3 n k + 2 ^ k)
          = 2 ^ k * (2 * Collatz.D.Um3 (Collatz.D.Um3^[k] n) + 1) + 3 * corrUm3 n k := by ring
        _ = 2 ^ k * (3 * Collatz.D.Um3^[k] n) + 3 * corrUm3 n k := by rw [hU]
        _ = 3 * (2 ^ k * Collatz.D.Um3^[k] n + corrUm3 n k) := by ring
        _ = 3 * (3 ^ oddCount Collatz.D.Um3 n k * n) := by rw [ih]
        _ = 3 ^ (oddCount Collatz.D.Um3 n k + 1) * n := by rw [pow_succ']; ring

lemma corrUm3_pos_of_oddCount_pos {n k : ℕ} (h : 0 < oddCount Collatz.D.Um3 n k) :
    0 < corrUm3 n k := by
  induction k with
  | zero => simp [oddCount] at h
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one (Collatz.D.Um3^[k] n) with h2 | h2
    · simp only [oddCount, h2, Nat.add_zero] at h
      simp only [corrUm3, h2, ite_eq_right (show ¬ (0 = 1) by omega)]
      exact ih h
    · simp only [corrUm3, h2, ite_true]
      positivity

lemma corrUm3_eq_zero_of_oddCount_eq_zero {n k : ℕ} (h : oddCount Collatz.D.Um3 n k = 0) :
    corrUm3 n k = 0 := by
  induction k with
  | zero => simp [corrUm3]
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one (Collatz.D.Um3^[k] n) with h2 | h2
    · simp only [oddCount, h2, Nat.add_zero] at h
      simp only [corrUm3, h2, ite_eq_right (show ¬ (0 = 1) by omega)]
      exact ih h
    · simp only [oddCount, h2] at h
      omega

lemma um3_iter_add_pow (r k a : ℕ) :
    Collatz.D.Um3^[k] (r + 2 ^ k * a) =
      Collatz.D.Um3^[k] r + 3 ^ oddCount Collatz.D.Um3 r k * a := by
  induction k generalizing a with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hpow : r + 2 ^ (k + 1) * a = r + 2 ^ k * (2 * a) := by rw [pow_succ']; ring
    rw [hpow, ih (2 * a)]
    set x := Collatz.D.Um3^[k] r
    set b := oddCount Collatz.D.Um3 r k
    have hmod : (x + 3 ^ b * (2 * a)) % 2 = x % 2 := by
      rw [show x + 3 ^ b * (2 * a) = x + 2 * (3 ^ b * a) by ring, Nat.add_mul_mod_self_left]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hy : (x + 3 ^ b * (2 * a)) % 2 = 0 := by rw [hmod, hx]
      simp only [Collatz.D.Um3, hx, hy, ↓reduceIte, oddCount]
      rw [hx, Nat.add_zero, show x + 3 ^ b * (2 * a) = x + 2 * (3 ^ b * a) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
    · have hy : (x + 3 ^ b * (2 * a)) % 2 = 1 := by rw [hmod, hx]
      have hx1 : 1 ≤ x := by omega
      simp only [Collatz.D.Um3, hx, hy, ite_eq_right (show ¬ (1 = 0) by omega), oddCount]
      rw [hx]
      have h3x : 1 ≤ 3 * x := by omega
      have h3y : 1 ≤ 3 * (x + 3 ^ b * (2 * a)) := by omega
      have hsub : 3 * (x + 3 ^ b * (2 * a)) - 1 = (3 * x - 1) + 2 * (3 ^ (b + 1) * a) := by
        zify [h3x, h3y]; rw [pow_succ']; ring
      rw [hsub, Nat.add_mul_div_left _ _ (by norm_num)]

lemma oddCount_um3_congr {n m : ℕ} :
    ∀ k, (∀ i, i < k → Collatz.D.Um3^[i] n % 2 = Collatz.D.Um3^[i] m % 2) →
      oddCount Collatz.D.Um3 n k = oddCount Collatz.D.Um3 m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show oddCount Collatz.D.Um3 n k + Collatz.D.Um3^[k] n % 2 =
      oddCount Collatz.D.Um3 m k + Collatz.D.Um3^[k] m % 2
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

lemma oddCount_um3_top (r k : ℕ) :
    oddCount Collatz.D.Um3 (2 ^ k + r) (k + 1) =
      oddCount Collatz.D.Um3 r k + (Collatz.D.Um3^[k] r % 2 + 1) % 2 := by
  show oddCount Collatz.D.Um3 (2 ^ k + r) k + Collatz.D.Um3^[k] (2 ^ k + r) % 2 = _
  have hcongr : oddCount Collatz.D.Um3 (2 ^ k + r) k = oddCount Collatz.D.Um3 r k := by
    apply oddCount_um3_congr
    intro i hi
    have hdecomp : 2 ^ k + r = r + 2 ^ i * 2 ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le, Nat.add_comm]
    rw [hdecomp, um3_iter_add_pow]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨c, hc⟩
    rw [hc, show Collatz.D.Um3^[i] r + 3 ^ oddCount Collatz.D.Um3 r i * (2 * c) =
      Collatz.D.Um3^[i] r + 2 * (3 ^ oddCount Collatz.D.Um3 r i * c) by ring,
      Nat.add_mul_mod_self_left]
  rw [hcongr]
  congr 1
  have h1 : 2 ^ k + r = r + 2 ^ k * 1 := by ring
  rw [h1, um3_iter_add_pow, mul_one]
  have h3odd : 3 ^ oddCount Collatz.D.Um3 r k % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [Nat.add_mod, h3odd]

lemma weighted_sum_um3 (w : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.range (2 ^ k), w ^ oddCount Collatz.D.Um3 r k = (1 + w) ^ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, pow_succ, ← ih,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have h0 : oddCount Collatz.D.Um3 r (k + 1) =
        oddCount Collatz.D.Um3 r k + Collatz.D.Um3^[k] r % 2 := rfl
    have h1 : oddCount Collatz.D.Um3 (2 ^ k + r) (k + 1) =
        oddCount Collatz.D.Um3 r k + (Collatz.D.Um3^[k] r % 2 + 1) % 2 := oddCount_um3_top r k
    rw [h0, h1]
    rcases Nat.mod_two_eq_zero_or_one (Collatz.D.Um3^[k] r) with h | h <;> rw [h] <;> simp <;> ring

/-! ### Forward direction: bounded orbit implies convergence to 4m - 1 -/

lemma oddCount_add (f : ℕ → ℕ) (m i t : ℕ) :
    oddCount f m (i + t) = oddCount f m i + oddCount f (f^[i] m) t := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [← Nat.add_assoc]
    show oddCount f m (i + t) + f^[i + t] m % 2 =
      oddCount f m i + (oddCount f (f^[i] m) t + f^[t] (f^[i] m) % 2)
    rw [ih, Nat.add_comm i t, Function.iterate_add_apply]
    ring

lemma oddCount_mono (f : ℕ → ℕ) (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    oddCount f m a ≤ oddCount f m b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [oddCount_add]
  omega

lemma oddCount_cycle_mul {x p : ℕ} (hcyc : Collatz.D.Um3^[p] x = x) (q : ℕ) :
    oddCount Collatz.D.Um3 x (q * p) = q * oddCount Collatz.D.Um3 x p := by
  induction q with
  | zero => simp [oddCount]
  | succ q ih =>
    rw [Nat.succ_mul, oddCount_add]
    have hq : Collatz.D.Um3^[q * p] x = x := by
      clear ih
      induction q with
      | zero => simp
      | succ q ihq => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ihq, hcyc]
    rw [hq, ih]; ring

lemma bounded_impl_conv {m : ℕ} (hm : 0 < m)
    (hb : ∃ B : ℕ, ∀ j : ℕ, Collatz.D.Um3^[j] m ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount Collatz.D.Um3 m t) -
        (4 * (m : ℝ) - 1)| < ε := by
  obtain ⟨B, hB⟩ := hb
  have hmaps : ∀ j ∈ Finset.range (B + 2), Collatz.D.Um3^[j] m ∈ Finset.range (B + 1) := by
    intro j _; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hB j)
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by
    simp
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hij' : ∃ a b, a < b ∧ Collatz.D.Um3^[a] m = Collatz.D.Um3^[b] m := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hij'
  let p := j - i
  have hp : 0 < p := by omega
  let x := Collatz.D.Um3^[i] m
  have hx : 0 < x := um3_pos hm i
  have hcyc : Collatz.D.Um3^[p] x = x := by
    dsimp [x, p]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, heq]
  set a := oddCount Collatz.D.Um3 x p
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha' : oddCount Collatz.D.Um3 x p = 0 := by omega
    have hcorr := corrUm3_eq_zero_of_oddCount_eq_zero ha'
    have haff := um3_affine x p
    rw [hcyc, ha', hcorr, pow_zero, one_mul, Nat.add_zero] at haff
    have h2p : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
    nlinarith
  have h2lt3 : 2 ^ p < 3 ^ a := by
    have hcorr : 0 < corrUm3 x p := corrUm3_pos_of_oddCount_pos ha_pos
    have haff := um3_affine x p
    rw [hcyc] at haff
    change 2 ^ p * x + corrUm3 x p = 3 ^ a * x at haff
    have hmul : 2 ^ p * x < 3 ^ a * x := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  let r : ℝ := (2 : ℝ) ^ p / (3 : ℝ) ^ a
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast h2lt3
  let C : ℝ := 4 * (B : ℝ) * (2 : ℝ) ^ (i + p) + 1
  have hC : 0 < C := by positivity
  intro ε hε
  obtain ⟨Q, hQ⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hr1
  refine ⟨i + Q * p, fun N hN => ?_⟩
  rw [um3_diff_eq m N hm]
  let q := (N - i) / p
  let rem := (N - i) % p
  have hN_eq : N = i + q * p + rem := by
    have hdiv := Nat.div_add_mod (N - i) p
    have hqp : q * p = p * ((N - i) / p) := Nat.mul_comm _ _
    omega
  have hrem_lt : rem < p := Nat.mod_lt (N - i) hp
  have hq_ge : Q ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hb_ge : q * a ≤ oddCount Collatz.D.Um3 m N := by
    rw [hN_eq, Nat.add_assoc, oddCount_add]
    calc q * a = oddCount Collatz.D.Um3 x (q * p) := (oddCount_cycle_mul hcyc q).symm
      _ ≤ oddCount Collatz.D.Um3 x (q * p + rem) := oddCount_mono _ _ (Nat.le_add_right _ _)
      _ ≤ oddCount Collatz.D.Um3 m i + oddCount Collatz.D.Um3 x (q * p + rem) := Nat.le_add_left _ _
  have h2_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (i + p) * ((2 : ℝ) ^ p) ^ q := by
    rw [hN_eq, show i + q * p + rem = (i + rem) + p * q by ring, pow_add, pow_mul]
    gcongr
    linarith
  have h3_ge : ((3 : ℝ) ^ a) ^ q ≤ (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
    rw [← pow_mul, mul_comm a q]
    exact pow_le_pow_right₀ (by norm_num) hb_ge
  have hU_le : 4 * (Collatz.D.Um3^[N] m : ℝ) - 1 ≤ 4 * (B : ℝ) := by
    have : (Collatz.D.Um3^[N] m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB N
    linarith
  have hU_nonneg : 0 ≤ 4 * (Collatz.D.Um3^[N] m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Collatz.D.Um3^[N] m : ℝ) := by exact_mod_cast um3_pos hm N
    linarith
  calc (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) / (3 : ℝ) ^ oddCount Collatz.D.Um3 m N
      ≤ ((2 : ℝ) ^ (i + p) * ((2 : ℝ) ^ p) ^ q) * (4 * (B : ℝ)) / ((3 : ℝ) ^ a) ^ q := by
        gcongr
    _ = 4 * (B : ℝ) * (2 : ℝ) ^ (i + p) * r ^ q := by
        rw [div_pow]; ring
    _ ≤ C * r ^ q := by
        gcongr
        dsimp [C]; linarith
    _ ≤ C * r ^ Q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hq_ge) hC.le
    _ < C * (ε / C) := by gcongr
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-! ### Backward direction: unbounded orbit cannot converge to 4m - 1 -/

abbrev SimplePathUm3 (n N : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < N → Collatz.D.Um3^[i] n ≠ Collatz.D.Um3^[j] n

lemma low_odd_endpoint_um3 {x m : ℕ} (hx : x < 32 ^ m)
    (ha : oddCount Collatz.D.Um3 x (5 * m) ≤ 3 * m) :
    Collatz.D.Um3^[5 * m] x < 2 * 27 ^ m := by
  have h2 : (2 : ℕ) ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
  have h3 : (3 : ℕ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
  have hmain := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  rw [h3] at hmain
  have hscaled : 32 ^ m * Collatz.D.Um3^[5 * m] x < 32 ^ m * (2 * 27 ^ m) := calc
    32 ^ m * Collatz.D.Um3^[5 * m] x
        ≤ 2 ^ (5 * m) * Collatz.D.Um3^[5 * m] x + corrUm3 x (5 * m) := by
          rw [h2]; exact Nat.le_add_right _ _
    _ = 3 ^ oddCount Collatz.D.Um3 x (5 * m) * x := um3_affine x (5 * m)
    _ ≤ 27 ^ m * x := Nat.mul_le_mul_right x hmain
    _ < 27 ^ m * 32 ^ m := Nat.mul_lt_mul_of_pos_left hx (by positivity)
    _ ≤ 32 ^ m * (2 * 27 ^ m) := by linarith [show 0 < 27 ^ m * 32 ^ m by positivity]
  exact Nat.lt_of_mul_lt_mul_left hscaled

lemma high_odd_count_um3 (s : Finset ℕ) (m : ℕ)
    (h : ∀ x ∈ s, x < 32 ^ m ∧ 3 * m < oddCount Collatz.D.Um3 x (5 * m)) :
    (s.card : ℝ) ≤ 30 ^ m := by
  have hsub : s ⊆ Finset.range (2 ^ (5 * m)) := by
    intro x hx
    rw [Finset.mem_range, pow_mul, show (2 : ℕ) ^ 5 = 32 by decide]
    exact (h x hx).1
  have hscaled : (s.card : ℝ) * (3 / 2) ^ (3 * m) ≤ 30 ^ m * (3 / 2) ^ (3 * m) := calc
    _ = ∑ _x ∈ s, (3 / 2 : ℝ) ^ (3 * m) := by simp
    _ ≤ ∑ x ∈ s, (3 / 2 : ℝ) ^ oddCount Collatz.D.Um3 x (5 * m) := by
      exact Finset.sum_le_sum fun x hx => pow_le_pow_right₀ (by norm_num) (h x hx).2.le
    _ ≤ ∑ x ∈ Finset.range (2 ^ (5 * m)), (3 / 2 : ℝ) ^ oddCount Collatz.D.Um3 x (5 * m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 + 3 / 2 : ℝ) ^ (5 * m) := weighted_sum_um3 _ _
    _ ≤ (30 * (3 / 2 : ℝ) ^ 3) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [mul_pow, pow_mul]
  exact le_of_mul_le_mul_right hscaled (by positivity)

lemma visit_count_um3 {n : ℕ} (hinj : Function.Injective (fun j => Collatz.D.Um3^[j] n))
    (s : Finset ℕ) (m : ℕ) (h : ∀ j ∈ s, Collatz.D.Um3^[j] n < 32 ^ m) :
    (s.card : ℝ) ≤ 3 * 30 ^ m := by
  let p := fun j : ℕ => oddCount Collatz.D.Um3 (Collatz.D.Um3^[j] n) (5 * m) ≤ 3 * m
  have hlo : (s.filter p).card ≤ 2 * 27 ^ m := by
    rw [← Finset.card_range (2 * 27 ^ m)]
    apply Finset.card_le_card_of_injOn (fun j => Collatz.D.Um3^[j + 5 * m] n)
    · intro j hj
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      rw [Finset.mem_coe, Finset.mem_range]
      change Collatz.D.Um3^[j + 5 * m] n < 2 * 27 ^ m
      rw [Nat.add_comm j, Function.iterate_add_apply]
      exact low_odd_endpoint_um3 (h j hj'.1) hj'.2
    · intro i _ j _ hij
      exact Nat.add_right_cancel (hinj hij)
  have hhi : ((s.filter fun j => ¬ p j).card : ℝ) ≤ 30 ^ m := by
    rw [← Finset.card_image_of_injective _ hinj]
    apply high_odd_count_um3
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
    exact ⟨h j hjs, Nat.lt_of_not_ge hj'⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := s) p
  have hsplit : ((s.filter p).card : ℝ) + ((s.filter fun j => ¬ p j).card : ℝ) = s.card :=
    by exact_mod_cast hadd
  have hlo' : ((s.filter p).card : ℝ) ≤ 2 * 27 ^ m := by exact_mod_cast hlo
  have hpow : (27 : ℝ) ^ m ≤ 30 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith

lemma shells_um3 {n m : ℕ} (hinj : Function.Injective (fun j => Collatz.D.Um3^[j] n))
    (floor_bound : ∀ t, 32 ^ m ≤ Collatz.D.Um3^[t] n) (d : ℕ) (s : Finset ℕ)
    (upper : ∀ t ∈ s, Collatz.D.Um3^[t] n < 32 ^ (m + d)) :
    (∑ t ∈ s, (1 : ℝ) / (Collatz.D.Um3^[t] n : ℝ)) ≤
      1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (m + d)) := by
  induction d generalizing s with
  | zero =>
    have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
      (upper t ht).not_ge (floor_bound t)
    simp [empty]
  | succ d ih =>
    let k := m + d
    let p := fun j : ℕ => Collatz.D.Um3^[j] n < 32 ^ k
    have low := ih (s.filter p) fun j hj => (Finset.mem_filter.mp hj).2
    have high : (∑ j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / (Collatz.D.Um3^[j] n : ℝ)) ≤
        90 * (30 / 32 : ℝ) ^ k := calc
      _ ≤ ∑ _j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / 32 ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : 32 ^ k ≤ Collatz.D.Um3^[j] n := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj')
      _ = ((s.filter fun j => ¬ p j).card : ℝ) * (1 / 32 ^ k) := by simp
      _ ≤ (3 * 30 ^ (k + 1)) * (1 / 32 ^ k) := by
        gcongr
        apply visit_count_um3 hinj
        exact fun j hj => upper j (Finset.mem_filter.mp hj).1
      _ = _ := by rw [pow_succ, div_pow]; ring
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    change _ ≤ 1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (k + 1))
    rw [pow_succ]
    change _ ≤ 1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ k) at low
    linarith

lemma um3_harmonic_bound {n m : ℕ} (hinj : Function.Injective (fun j => Collatz.D.Um3^[j] n))
    (floor_bound : ∀ t, 32 ^ m ≤ Collatz.D.Um3^[t] n) (K : ℕ) :
    ∑ t ∈ Finset.range K, (1 : ℝ) / (Collatz.D.Um3^[t] n : ℝ) ≤ 1440 * (15 / 16 : ℝ) ^ m := by
  let d := ∑ t ∈ Finset.range K, Collatz.D.Um3^[t] n
  have upper (t) (ht : t ∈ Finset.range K) : Collatz.D.Um3^[t] n < 32 ^ (m + d) := calc
    _ ≤ d := Finset.single_le_sum (f := fun j => Collatz.D.Um3^[j] n) (fun _ _ => Nat.zero_le _) ht
    _ < 2 ^ d := Nat.lt_two_pow_self
    _ ≤ 32 ^ d := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := shells_um3 hinj floor_bound d (Finset.range K) upper
  rw [show (30 / 32 : ℝ) = 15 / 16 by norm_num] at h
  linarith [show 0 ≤ (15 / 16 : ℝ) ^ (m + d) by positivity]

lemma um3_bounded_of_repeat (m i j : ℕ) (hij : i < j)
    (heq : Collatz.D.Um3^[i] m = Collatz.D.Um3^[j] m) :
    ∃ B : ℕ, ∀ t : ℕ, Collatz.D.Um3^[t] m ≤ B := by
  let B := ∑ k ∈ Finset.range j, Collatz.D.Um3^[k] m
  refine ⟨B, fun t => ?_⟩
  have hsmall : ∀ k < j, Collatz.D.Um3^[k] m ≤ B := fun k hk =>
    Finset.single_le_sum (f := fun r => Collatz.D.Um3^[r] m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  by_cases ht : t < j
  · exact hsmall t ht
  · have hge : i ≤ t := by omega
    let p := j - i
    have hp : 0 < p := by omega
    have hcyc0 : ∀ q, Collatz.D.Um3^[i + q * p] m = Collatz.D.Um3^[i] m := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, show i + (q * p + p) = p + (i + q * p) by ring,
          Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show p + i = j by omega, ← heq]
    have hcyc : ∀ q r, Collatz.D.Um3^[i + q * p + r] m = Collatz.D.Um3^[i + r] m := by
      intro q r
      rw [show i + q * p + r = r + (i + q * p) by ring, Function.iterate_add_apply,
        hcyc0 q, ← Function.iterate_add_apply, show r + i = i + r by ring]
    have hdiv := Nat.div_add_mod (t - i) p
    have hrem : (t - i) % p < p := Nat.mod_lt (t - i) hp
    have hmul : ((t - i) / p) * p = p * ((t - i) / p) := Nat.mul_comm _ _
    have ht_eq : t = i + ((t - i) / p) * p + (t - i) % p := by omega
    rw [ht_eq, hcyc]
    exact hsmall (i + (t - i) % p) (by omega)

lemma prod_one_sub_ge (K : ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) :
    1 - ∑ k ∈ Finset.range K, u k ≤ ∏ k ∈ Finset.range K, (1 - u k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hK := hu K
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range K, u k :=
      Finset.sum_nonneg fun k _ => (hu k).1
    nlinarith [hK.1, hK.2, ih, hsum_nonneg]

noncomputable def R_um3 (m N : ℕ) : ℝ :=
  (2 : ℝ) ^ N * (Collatz.D.Um3^[N] m : ℝ) / (3 : ℝ) ^ oddCount Collatz.D.Um3 m N

lemma R_um3_succ {m : ℕ} (hm : 0 < m) (N : ℕ) :
    R_um3 m (N + 1) =
      R_um3 m N * (1 - if Collatz.D.Um3^[N] m % 2 = 1 then
        1 / (3 * (Collatz.D.Um3^[N] m : ℝ)) else 0) := by
  dsimp [R_um3]
  set x := Collatz.D.Um3^[N] m with hx_def
  have hxpos : 0 < x := um3_pos hm N
  have hxne : (x : ℝ) ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ oddCount Collatz.D.Um3 m N ≠ 0 := by positivity
  have hodd : oddCount Collatz.D.Um3 m (N + 1) = oddCount Collatz.D.Um3 m N + x % 2 := by
    simp only [oddCount, hx_def]
  rw [← Function.iterate_succ_apply Collatz.D.Um3 N m, Function.iterate_succ_apply', hodd]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hU : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) = (x : ℝ) := by
      have : 2 * Collatz.D.Um3 x = x := by simp only [Collatz.D.Um3, h, ↓reduceIte]; omega
      exact_mod_cast this
    simp only [h, ite_eq_right (show ¬ (0 = 1) by omega), add_zero, sub_zero, mul_one]
    rw [pow_succ]
    field_simp [h3ne]
    linarith
  · have hU : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) = 3 * (x : ℝ) - 1 := by
      have hnat : 2 * Collatz.D.Um3 x + 1 = 3 * x := by
        simp only [Collatz.D.Um3, h, ite_eq_right (show ¬ (1 = 0) by omega)]; omega
      have hreal : (2 : ℝ) * (Collatz.D.Um3 x : ℝ) + 1 = 3 * (x : ℝ) := by exact_mod_cast hnat
      linarith
    simp only [h, ite_true]
    rw [pow_succ, pow_succ]
    field_simp [h3ne, hxne]
    linarith

lemma R_um3_add {m : ℕ} (hm : 0 < m) (N₀ K : ℕ) :
    R_um3 m (N₀ + K) =
      R_um3 m N₀ * ∏ k ∈ Finset.range K,
        (1 - if Collatz.D.Um3^[N₀ + k] m % 2 = 1 then
          1 / (3 * (Collatz.D.Um3^[N₀ + k] m : ℝ)) else 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, R_um3_succ hm (N₀ + K), ih, Finset.prod_range_succ, mul_assoc]

lemma conv_impl_bounded {m : ℕ} (hm : 0 < m)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ oddCount Collatz.D.Um3 m t) -
        (4 * (m : ℝ) - 1)| < ε) :
    ∃ B : ℕ, ∀ j : ℕ, Collatz.D.Um3^[j] m ≤ B := by
  by_contra hunb
  have hinj : Function.Injective (fun j => Collatz.D.Um3^[j] m) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hunb (um3_bounded_of_repeat m i j h hij)).elim
    · exact h
    · exact (hunb (um3_bounded_of_repeat m j i h hij.symm)).elim
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2880 by norm_num)
    (show (15 / 16 : ℝ) < 1 by norm_num)
  have hM_bound : 1440 * (15 / 16 : ℝ) ^ M ≤ 1 / 2 := by linarith
  classical
  let f : Fin (32 ^ M) → ℕ := fun y =>
    if h : ∃ t, Collatz.D.Um3^[t] m = y.1 then Classical.choose h else 0
  let N₀ := Finset.univ.sup f + 1
  have hfloor : ∀ k, 32 ^ M ≤ Collatz.D.Um3^[N₀ + k] m := by
    intro k
    by_contra hlt
    have hlt' : Collatz.D.Um3^[N₀ + k] m < 32 ^ M := by omega
    let y : Fin (32 ^ M) := ⟨Collatz.D.Um3^[N₀ + k] m, hlt'⟩
    have hex : ∃ t, Collatz.D.Um3^[t] m = y.1 := ⟨N₀ + k, rfl⟩
    have hspec : Collatz.D.Um3^[f y] m = Collatz.D.Um3^[N₀ + k] m := by
      dsimp [f]
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have heq_idx : f y = N₀ + k := hinj hspec
    have hle : f y ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ y)
    omega
  let n := Collatz.D.Um3^[N₀] m
  have hinj_n : Function.Injective (fun k => Collatz.D.Um3^[k] n) := by
    intro i j hij
    have hij' : Collatz.D.Um3^[N₀ + i] m = Collatz.D.Um3^[N₀ + j] m := by
      simpa [n, Nat.add_comm N₀, Function.iterate_add_apply] using hij
    exact Nat.add_left_cancel (hinj hij')
  have hfloor_n : ∀ k, 32 ^ M ≤ Collatz.D.Um3^[k] n := by
    intro k
    simpa [n, Nat.add_comm N₀, Function.iterate_add_apply] using hfloor k
  have hR0 : 0 < R_um3 m N₀ := by
    dsimp [R_um3]
    have : 0 < Collatz.D.Um3^[N₀] m := um3_pos hm N₀
    positivity
  let ε : ℝ := (5 / 6 : ℝ) * R_um3 m N₀
  have hε : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := hconv ε hε
  let N := N₀ + N₁
  have hN_ge : N₁ ≤ N := Nat.le_add_left N₁ N₀
  have hlt := hN₁ N hN_ge
  rw [um3_diff_eq m N hm] at hlt
  have h_lower_diff : 3 * R_um3 m N ≤
      (2 : ℝ) ^ N * (4 * (Collatz.D.Um3^[N] m : ℝ) - 1) /
        (3 : ℝ) ^ oddCount Collatz.D.Um3 m N := by
    dsimp [R_um3]
    have hx1 : (1 : ℝ) ≤ (Collatz.D.Um3^[N] m : ℝ) := by exact_mod_cast um3_pos hm N
    have h4 : 3 * (Collatz.D.Um3^[N] m : ℝ) ≤ 4 * (Collatz.D.Um3^[N] m : ℝ) - 1 := by linarith
    rw [mul_div_assoc', mul_left_comm (3 : ℝ)]
    gcongr
  let u : ℕ → ℝ := fun k =>
    if Collatz.D.Um3^[N₀ + k] m % 2 = 1 then 1 / (3 * (Collatz.D.Um3^[N₀ + k] m : ℝ)) else 0
  have hu_bounds : ∀ k, 0 ≤ u k ∧ u k ≤ 1 := by
    intro k
    dsimp [u]
    split_ifs
    · have hk1 : (1 : ℝ) ≤ (Collatz.D.Um3^[N₀ + k] m : ℝ) := by
        exact_mod_cast um3_pos hm (N₀ + k)
      constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith
    · exact ⟨le_refl 0, by norm_num⟩
  have hsum_u : ∑ k ∈ Finset.range N₁, u k ≤ 1 / 6 := by
    calc ∑ k ∈ Finset.range N₁, u k
        ≤ ∑ k ∈ Finset.range N₁, (1 / 3 : ℝ) * ((1 : ℝ) / (Collatz.D.Um3^[k] n : ℝ)) := by
          apply Finset.sum_le_sum
          intro k _
          have hk_eq : Collatz.D.Um3^[k] n = Collatz.D.Um3^[N₀ + k] m := by
            simp [n, Nat.add_comm N₀, Function.iterate_add_apply]
          rw [hk_eq]
          dsimp [u]
          split_ifs
          · ring_nf; rfl
          · positivity
      _ = (1 / 3 : ℝ) * ∑ k ∈ Finset.range N₁, (1 : ℝ) / (Collatz.D.Um3^[k] n : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 3 : ℝ) * (1440 * (15 / 16 : ℝ) ^ M) := by
          gcongr
          exact um3_harmonic_bound hinj_n hfloor_n N₁
      _ ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) := by gcongr
      _ = 1 / 6 := by norm_num
  have hR_N : ε ≤ R_um3 m N := by
    dsimp [N]
    rw [R_um3_add hm N₀ N₁]
    have hprod := prod_one_sub_ge N₁ u hu_bounds
    have h56 : (5 / 6 : ℝ) ≤ ∏ k ∈ Finset.range N₁, (1 - u k) := by linarith
    have heq_prod :
        ∏ k ∈ Finset.range N₁, (1 - u k) =
          ∏ k ∈ Finset.range N₁, (1 - if Collatz.D.Um3^[N₀ + k] m % 2 = 1 then
            1 / (3 * (Collatz.D.Um3^[N₀ + k] m : ℝ)) else 0) := rfl
    rw [← heq_prod]
    dsimp [ε]
    nlinarith [hR0]
  linarith

end Collatz.P.S0351Aux

open Collatz.P.S0351Aux in
theorem Collatz.P.S0351 : Collatz.S.S0351 := by
  intro m hm
  exact ⟨bounded_impl_conv hm, conv_impl_bounded hm⟩
