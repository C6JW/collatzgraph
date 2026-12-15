import Collatz.S.S0382
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Collatz.P.S0382Aux

open Collatz Collatz.D BigOperators

private theorem two_T3d_even {d y : ℕ} (h : y % 2 = 0) : 2 * T3d d y = y := by
  unfold T3d; simp [h]; omega

private theorem two_T3d_odd {d y : ℕ} (hd : d % 2 = 1) (h : y % 2 = 1) :
    2 * T3d d y = 3 * y + d := by
  unfold T3d; simp [h]; omega

private theorem T3d_pos {d y : ℕ} (hd : d % 2 = 1) (hy : 0 < y) : 0 < T3d d y := by
  rcases Nat.mod_two_eq_zero_or_one y with he | ho
  · have := two_T3d_even (d := d) he; omega
  · have := two_T3d_odd hd ho; omega

private theorem iter_T3d_pos {d x : ℕ} (hd : d % 2 = 1) (hx : 0 < x) (k : ℕ) :
    0 < (T3d d)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T3d_pos hd ih

private def corr3d (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (T3d d)^[k] n % 2 = 1 then 3 * corr3d d n k + d * 2 ^ k else corr3d d n k

private theorem T3d_affine {d : ℕ} (hd : d % 2 = 1) (n : ℕ) : ∀ k : ℕ,
    2 ^ k * (T3d d)^[k] n = 3 ^ oddCount (T3d d) n k * n + corr3d d n k := by
  intro k
  induction k with
  | zero => simp [oddCount, corr3d]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one ((T3d d)^[k] n) with h | h
    · have hT := two_T3d_even (d := d) h
      simp only [oddCount, corr3d, h, show (0 : ℕ) ≠ 1 by decide, ite_false, Nat.add_zero]
      calc 2 ^ (k + 1) * T3d d ((T3d d)^[k] n)
          = 2 ^ k * (2 * T3d d ((T3d d)^[k] n)) := by ring
        _ = 2 ^ k * (T3d d)^[k] n := by rw [hT]
        _ = _ := ih
    · have hT := two_T3d_odd hd h
      simp only [oddCount, corr3d, h, ite_true]
      calc 2 ^ (k + 1) * T3d d ((T3d d)^[k] n)
          = 2 ^ k * (2 * T3d d ((T3d d)^[k] n)) := by ring
        _ = 3 * (2 ^ k * (T3d d)^[k] n) + d * 2 ^ k := by rw [hT]; ring
        _ = _ := by rw [ih]; ring

private theorem corr3d_bound (d n k : ℕ) : corr3d d n k + d * 2 ^ k ≤ d * 3 ^ k := by
  induction k with
  | zero => simp [corr3d]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    simp only [corr3d]
    split
    · linarith
    · have h23 : d * 2 ^ k ≤ d * 3 ^ k := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by decide) k)
      calc corr3d d n k + d * (2 ^ k * 2)
          = (corr3d d n k + d * 2 ^ k) + d * 2 ^ k := by ring
        _ ≤ d * 3 ^ k + d * 3 ^ k := Nat.add_le_add ih h23
        _ ≤ d * (3 ^ k * 3) := by ring_nf; omega

private theorem low_odd_endpoint {d x m : ℕ} (hd : d % 2 = 1) (hx : x < 32 ^ m)
    (ha : oddCount (T3d d) x (5 * m) ≤ 3 * m) :
    (T3d d)^[5 * m] x < (d + 1) * 27 ^ m := by
  have h₂ : (2 : ℕ) ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
  have h₃ : (3 : ℕ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
  have hmain := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  rw [h₃] at hmain
  have herr : corr3d d x (5 * m) ≤ d * (32 ^ m * 27 ^ m) := calc
    corr3d d x (5 * m) ≤ d * 3 ^ (5 * m) := by
      have := corr3d_bound d x (5 * m); omega
    _ = d * 243 ^ m := by rw [pow_mul]; norm_num
    _ ≤ d * (32 * 27) ^ m := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by decide) _)
    _ = d * (32 ^ m * 27 ^ m) := by rw [mul_pow]
  have hscaled : 32 ^ m * (T3d d)^[5 * m] x < 32 ^ m * ((d + 1) * 27 ^ m) := calc
    32 ^ m * (T3d d)^[5 * m] x
        = 3 ^ oddCount (T3d d) x (5 * m) * x + corr3d d x (5 * m) := by
          rw [← h₂, T3d_affine hd]
    _ ≤ 27 ^ m * x + corr3d d x (5 * m) := by gcongr
    _ < 27 ^ m * 32 ^ m + d * (32 ^ m * 27 ^ m) :=
      add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by positivity)) herr
    _ = 32 ^ m * ((d + 1) * 27 ^ m) := by ring
  exact Nat.lt_of_mul_lt_mul_left hscaled

private theorem T3d_shift {d : ℕ} (hd : d % 2 = 1) : ∀ k r b : ℕ,
    (T3d d)^[k] (r + 2 ^ k * b) = (T3d d)^[k] r + 3 ^ oddCount (T3d d) r k * b ∧
    oddCount (T3d d) (r + 2 ^ k * b) k = oddCount (T3d d) r k := by
  intro k
  induction k with
  | zero =>
    intro r b
    simp [oddCount]
  | succ k ih =>
    intro r b
    have hsplit : r + 2 ^ (k + 1) * b = r + 2 ^ k * (2 * b) := by ring
    rw [hsplit]
    obtain ⟨hval, hcnt⟩ := ih r (2 * b)
    have hpar : (T3d d)^[k] (r + 2 ^ k * (2 * b)) % 2 = (T3d d)^[k] r % 2 := by
      rw [hval, show 3 ^ oddCount (T3d d) r k * (2 * b) = 2 * (3 ^ oddCount (T3d d) r k * b) by ring]
      omega
    have hcnt' : oddCount (T3d d) (r + 2 ^ k * (2 * b)) (k + 1) = oddCount (T3d d) r (k + 1) := by
      show oddCount (T3d d) (r + 2 ^ k * (2 * b)) k + (T3d d)^[k] (r + 2 ^ k * (2 * b)) % 2 =
        oddCount (T3d d) r k + (T3d d)^[k] r % 2
      rw [hcnt, hpar]
    refine ⟨?_, hcnt'⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one ((T3d d)^[k] r) with he | ho
    · have he' : (T3d d)^[k] (r + 2 ^ k * (2 * b)) % 2 = 0 := by omega
      have h1 := two_T3d_even (d := d) he
      have h2 := two_T3d_even (d := d) he'
      have hcnt1 : oddCount (T3d d) r (k + 1) = oddCount (T3d d) r k := by
        show oddCount (T3d d) r k + (T3d d)^[k] r % 2 = oddCount (T3d d) r k
        omega
      rw [hcnt1]
      linarith
    · have ho' : (T3d d)^[k] (r + 2 ^ k * (2 * b)) % 2 = 1 := by omega
      have h1 := two_T3d_odd hd ho
      have h2 := two_T3d_odd hd ho'
      have hcnt1 : oddCount (T3d d) r (k + 1) = oddCount (T3d d) r k + 1 := by
        show oddCount (T3d d) r k + (T3d d)^[k] r % 2 = oddCount (T3d d) r k + 1
        omega
      rw [hcnt1, pow_succ]
      linarith

private theorem weighted_sum_T3d {d : ℕ} (hd : d % 2 = 1) (w : ℝ) : ∀ k : ℕ,
    ∑ r ∈ Finset.range (2 ^ k), w ^ oddCount (T3d d) r k = (1 + w) ^ k := by
  intro k
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, pow_succ, ← ih,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨hval, hcnt⟩ := T3d_shift hd k r 1
    rw [Nat.mul_one, Nat.add_comm r] at hval hcnt
    have h3odd : 3 ^ oddCount (T3d d) r k % 2 = 1 := by
      have : Odd ((3 : ℕ) ^ oddCount (T3d d) r k) := Odd.pow (by decide)
      exact Nat.odd_iff.mp this
    have h0 : oddCount (T3d d) r (k + 1) = oddCount (T3d d) r k + (T3d d)^[k] r % 2 := rfl
    have h1 : oddCount (T3d d) (2 ^ k + r) (k + 1) =
        oddCount (T3d d) r k + ((T3d d)^[k] r % 2 + 1) % 2 := by
      show oddCount (T3d d) (2 ^ k + r) k + (T3d d)^[k] (2 ^ k + r) % 2 = _
      rw [hcnt, hval]
      omega
    rw [h0, h1]
    rcases Nat.mod_two_eq_zero_or_one ((T3d d)^[k] r) with h | h <;> rw [h] <;> simp <;> ring

private theorem high_odd_count {d : ℕ} (hd : d % 2 = 1) (s : Finset ℕ) (m : ℕ)
    (h : ∀ x ∈ s, x < 32 ^ m ∧ 3 * m < oddCount (T3d d) x (5 * m)) :
    (s.card : ℝ) ≤ 30 ^ m := by
  have hsub : s ⊆ Finset.range (2 ^ (5 * m)) := by
    intro x hx
    rw [Finset.mem_range, pow_mul, show (2 : ℕ) ^ 5 = 32 by decide]
    exact (h x hx).1
  have hscaled : (s.card : ℝ) * (3 / 2) ^ (3 * m) ≤ 30 ^ m * (3 / 2) ^ (3 * m) := calc
    _ = ∑ x ∈ s, (3 / 2 : ℝ) ^ (3 * m) := by simp
    _ ≤ ∑ x ∈ s, (3 / 2 : ℝ) ^ oddCount (T3d d) x (5 * m) := by
      exact Finset.sum_le_sum fun x hx => pow_le_pow_right₀ (by norm_num) (h x hx).2.le
    _ ≤ ∑ x ∈ Finset.range (2 ^ (5 * m)), (3 / 2 : ℝ) ^ oddCount (T3d d) x (5 * m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 + 3 / 2 : ℝ) ^ (5 * m) := weighted_sum_T3d hd _ _
    _ ≤ (30 * (3 / 2 : ℝ) ^ 3) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [mul_pow, pow_mul]
  exact le_of_mul_le_mul_right hscaled (by positivity)

private theorem five_mul_le_thirty_pow {m : ℕ} (hm : 1 ≤ m) : 5 * m ≤ 30 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · decide
    · have h1 := ih hpos
      rw [Nat.pow_succ]
      omega

private theorem visit_count {d n k : ℕ} (hd : d % 2 = 1)
    (hdist : ∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] n ≠ (T3d d)^[j] n)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < k) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j ∈ s, (T3d d)^[j] n < 32 ^ m) :
    (s.card : ℝ) ≤ ((d : ℝ) + 3) * 30 ^ m := by
  have hinj_le : ∀ i j, i ≤ k → j ≤ k → (T3d d)^[i] n = (T3d d)^[j] n → i = j := by
    intro i j hi hj hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hdist i j hlt hj hij).elim
    · exact heq
    · exact (hdist j i hgt hi hij.symm).elim
  let p := fun j : ℕ => oddCount (T3d d) ((T3d d)^[j] n) (5 * m) ≤ 3 * m
  let q := fun j : ℕ => j + 5 * m ≤ k
  let slo := (s.filter p).filter q
  let stail := (s.filter p).filter (fun j => ¬ q j)
  let shi := s.filter (fun j => ¬ p j)
  have hlo : slo.card ≤ (d + 1) * 27 ^ m := by
    rw [← Finset.card_range ((d + 1) * 27 ^ m)]
    apply Finset.card_le_card_of_injOn (fun j => (T3d d)^[j + 5 * m] n)
    · intro j hj
      have hj1 := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hj2 := Finset.mem_filter.mp hj1.1
      rw [Finset.mem_coe, Finset.mem_range]
      change (T3d d)^[j + 5 * m] n < (d + 1) * 27 ^ m
      rw [Nat.add_comm j, Function.iterate_add_apply]
      exact low_odd_endpoint hd (h j hj2.1) hj2.2
    · intro i hi j hj hij
      have hiq : i + 5 * m ≤ k := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hjq : j + 5 * m ≤ k := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      exact Nat.add_right_cancel (hinj_le (i + 5 * m) (j + 5 * m) hiq hjq hij)
  have htail : stail.card ≤ 5 * m := by
    rw [← Finset.card_range (5 * m)]
    apply Finset.card_le_card_of_injOn (fun j => k - 1 - j)
    · intro j hj
      have hj1 := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hjk : j < k := hs j (Finset.mem_filter.mp hj1.1).1
      have hnotq : ¬ (j + 5 * m ≤ k) := hj1.2
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp
      omega
    · intro i hi j hj hij
      have hik : i < k :=
        hs i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).1
      have hjk : j < k :=
        hs j (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
      dsimp at hij
      omega
  have hhi : (shi.card : ℝ) ≤ 30 ^ m := by
    have hinj_shi : Set.InjOn (fun j => (T3d d)^[j] n) shi := by
      intro i hi j hj hij
      have hik : i < k := hs i (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
      have hjk : j < k := hs j (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
      exact hinj_le i j (Nat.le_of_lt hik) (Nat.le_of_lt hjk) hij
    rw [← Finset.card_image_of_injOn hinj_shi]
    apply high_odd_count hd
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
    exact ⟨h j hjs, Nat.lt_of_not_ge hj'⟩
  have h1 : slo.card + stail.card = (s.filter p).card :=
    Finset.card_filter_add_card_filter_not (s := s.filter p) q
  have h2 : (s.filter p).card + shi.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) p
  have hsplit : (slo.card : ℝ) + (stail.card : ℝ) + (shi.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast (by omega : slo.card + stail.card + shi.card = s.card)
  have hlo' : (slo.card : ℝ) ≤ ((d : ℝ) + 1) * 27 ^ m := by exact_mod_cast hlo
  have htail' : (stail.card : ℝ) ≤ 30 ^ m := by
    exact_mod_cast (htail.trans (five_mul_le_thirty_pow hm))
  have hpow : (27 : ℝ) ^ m ≤ 30 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  have hlo'' : (slo.card : ℝ) ≤ ((d : ℝ) + 1) * 30 ^ m :=
    hlo'.trans (mul_le_mul_of_nonneg_left hpow hd_nn)
  linarith

private theorem reciprocal_cutoff {d n k : ℕ} (hd : d % 2 = 1) (hn : 0 < n)
    (hdist : ∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] n ≠ (T3d d)^[j] n) (m : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j < k) (h : ∀ j ∈ s, (T3d d)^[j] n < 32 ^ m) :
    (∑ j ∈ s, (1 : ℝ) / ((T3d d)^[j] n : ℕ)) ≤ 480 * ((d : ℝ) + 3) * (1 - (30 / 32 : ℝ) ^ m) := by
  induction m generalizing s with
  | zero =>
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have hlt := h j hj
        have hpos := iter_T3d_pos hd hn j
        simp only [pow_zero] at hlt
        omega
      simp [he]
  | succ m ih =>
      let p := fun j : ℕ => (T3d d)^[j] n < 32 ^ m
      have hlo := ih (s.filter p) (fun j hj => hs j (Finset.mem_filter.mp hj).1)
        (fun j hj => (Finset.mem_filter.mp hj).2)
      have hhi : (∑ j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / ((T3d d)^[j] n : ℕ)) ≤
          30 * ((d : ℝ) + 3) * (30 / 32 : ℝ) ^ m := calc
        _ ≤ ∑ _j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / 32 ^ m := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : 32 ^ m ≤ (T3d d)^[j] n := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj')
        _ = ((s.filter fun j => ¬ p j).card : ℝ) * (1 / 32 ^ m) := by simp
        _ ≤ (((d : ℝ) + 3) * 30 ^ (m + 1)) * (1 / 32 ^ m) := by
          gcongr
          apply visit_count hd hdist _ (fun j hj => hs j (Finset.mem_filter.mp hj).1) (by omega)
          exact fun j hj => h j (Finset.mem_filter.mp hj).1
        _ = _ := by rw [pow_succ, div_pow]; ring
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      rw [pow_succ]
      linarith

private theorem reciprocal_bound {d n k : ℕ} (hd : d % 2 = 1) (hn : 0 < n)
    (hdist : ∀ i j : ℕ, i < j → j ≤ k → (T3d d)^[i] n ≠ (T3d d)^[j] n) :
    (∑ j ∈ Finset.range k, (1 : ℝ) / ((T3d d)^[j] n : ℕ)) ≤ 480 * ((d : ℝ) + 3) := by
  let s := Finset.range k
  let m := ∑ j ∈ s, (T3d d)^[j] n
  have hm : ∀ j ∈ s, (T3d d)^[j] n < 32 ^ m := by
    intro j hj
    calc (T3d d)^[j] n ≤ m :=
          Finset.single_le_sum (f := fun i => (T3d d)^[i] n) (fun _ _ => Nat.zero_le _) hj
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 32 ^ m := Nat.pow_le_pow_left (by decide) _
  have hrec := reciprocal_cutoff hd hn hdist m s (fun j hj => Finset.mem_range.mp hj) hm
  have hnn : (0 : ℝ) ≤ 480 * ((d : ℝ) + 3) * (30 / 32 : ℝ) ^ m := by positivity
  linarith

private noncomputable def coefficientLog (d n k : ℕ) : ℝ :=
  (oddCount (T3d d) n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2

private theorem orbit_log_bound {d n : ℕ} (hd : d % 2 = 1) (hn : 0 < n) (k : ℕ) :
    Real.log ((T3d d)^[k] n : ℕ) ≤ Real.log n + coefficientLog d n k +
      (d : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((T3d d)^[j] n : ℕ) := by
  induction k with
  | zero => simp [coefficientLog, oddCount]
  | succ k ih =>
      let x := (T3d d)^[k] n
      have hx : 0 < (x : ℝ) := by exact_mod_cast iter_T3d_pos hd hn k
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have hstep : (T3d d x : ℝ) = (x : ℝ) / 2 := by
          apply (eq_div_iff (by norm_num)).2
          have h := two_T3d_even (d := d) he
          rw [Nat.mul_comm] at h
          exact_mod_cast h
        change Real.log (T3d d x : ℕ) ≤ _
        rw [hstep, Real.log_div hx.ne' (by norm_num)]
        have hcount : oddCount (T3d d) n (k + 1) = oddCount (T3d d) n k := by
          simp only [oddCount, ← show x = (T3d d)^[k] n from rfl, he, Nat.add_zero]
        have hrec : coefficientLog d n (k + 1) = coefficientLog d n k - Real.log 2 := by
          simp only [coefficientLog, hcount, Nat.cast_succ]; ring
        rw [hrec]
        have hnonneg : 0 ≤ (d : ℝ) * ((1 : ℝ) / x) := by positivity
        change Real.log (x : ℝ) ≤ _ at ih
        change _ ≤ _ + (d : ℝ) * (_ + 1 / (x : ℝ))
        linarith
      · have hstep : (T3d d x : ℝ) = (3 * (x : ℝ) + (d : ℝ)) / 2 := by
          apply (eq_div_iff (by norm_num)).2
          have h := two_T3d_odd hd ho
          rw [Nat.mul_comm] at h
          exact_mod_cast h
        change Real.log (T3d d x : ℕ) ≤ _
        rw [hstep, Real.log_div (by positivity) (by norm_num)]
        have hfactor : 3 * (x : ℝ) + (d : ℝ) = 3 * (x : ℝ) * (1 + (d : ℝ) / (3 * x)) := by
          field_simp
        have hlog : Real.log (1 + (d : ℝ) / (3 * (x : ℝ))) ≤ (d : ℝ) * (1 / (x : ℝ)) := by
          have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + (d : ℝ) / (3 * (x : ℝ)) by positivity)
          have hle : (d : ℝ) / (3 * x) ≤ (d : ℝ) * (1 / x) := by
            rw [div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ hdpos.le
            exact inv_anti₀ hx (by linarith)
          linarith
        rw [hfactor, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hx.ne']
        have hcount : oddCount (T3d d) n (k + 1) = oddCount (T3d d) n k + 1 := by
          simp only [oddCount, ← show x = (T3d d)^[k] n from rfl, ho]
        have hrec : coefficientLog d n (k + 1) =
            coefficientLog d n k + Real.log 3 - Real.log 2 := by
          simp only [coefficientLog, hcount, Nat.cast_succ]; ring
        rw [hrec]
        change Real.log (x : ℝ) ≤ _ at ih
        change _ ≤ _ + (d : ℝ) * (_ + 1 / (x : ℝ))
        linarith

end Collatz.P.S0382Aux

open Collatz Collatz.D Collatz.P.S0382Aux in
theorem Collatz.P.S0382 : Collatz.S.S0382 := by
  intro d hd _hd3
  obtain ⟨C, hC⟩ := exists_nat_gt (Real.exp (480 * (d : ℝ) * ((d : ℝ) + 3)))
  have hCpos : (0 : ℝ) < C := (Real.exp_pos _).trans hC
  have hClog : 480 * (d : ℝ) * ((d : ℝ) + 3) < Real.log C :=
    (Real.lt_log_iff_exp_lt hCpos).2 hC
  refine ⟨C, fun n k hn hdist => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < ((T3d d)^[k] n : ℕ) := by exact_mod_cast iter_T3d_pos hd hn k
  have horb := orbit_log_bound hd hn k
  have hrec := reciprocal_bound hd hn hdist
  have hd_nn : (0 : ℝ) ≤ d := by positivity
  have hdrec : (d : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((T3d d)^[j] n : ℕ) ≤
      480 * (d : ℝ) * ((d : ℝ) + 3) := by
    calc (d : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((T3d d)^[j] n : ℕ)
        ≤ (d : ℝ) * (480 * ((d : ℝ) + 3)) := mul_le_mul_of_nonneg_left hrec hd_nn
      _ = 480 * (d : ℝ) * ((d : ℝ) + 3) := by ring
  dsimp [coefficientLog] at horb
  suffices H : (2 : ℝ) ^ k * ((T3d d)^[k] n : ℕ) ≤ (C : ℝ) * (n : ℝ) * 3 ^ oddCount (T3d d) n k by
    exact_mod_cast H
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hx.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hCpos.ne' hnR.ne', Real.log_pow, Real.log_pow]
  linarith
