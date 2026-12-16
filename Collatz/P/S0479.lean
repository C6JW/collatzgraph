import Collatz.S.S0479
import Collatz.P.S0223

namespace Collatz.P

open Real Finset

private def s0479_Bounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ j, T^[j] n ≤ B

private lemma s0479_T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T; split_ifs <;> omega

private lemma s0479_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact s0479_T_pos ih

private lemma s0479_bounded_of_repeat (n i j : ℕ) (hij : i < j) (heq : T^[i] n = T^[j] n) :
    s0479_Bounded n := by
  set p := j - i
  have hp : 0 < p := by omega
  have hcyc : ∀ k, T^[i + k] n = T^[i + k % p] n := by
    intro k
    have hstep : ∀ q r, T^[i + (q * p + r)] n = T^[i + r] n := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have h1 : i + ((q + 1) * p + r) = (q * p + r) + j := by rw [add_mul, one_mul]; omega
        have h2 : i + (q * p + r) = (q * p + r) + i := by omega
        rw [h1, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, ← h2]
        exact ih r
    have hdiv := hstep (k / p) (k % p)
    have hk : k / p * p + k % p = k := by
      rw [mul_comm]; exact Nat.div_add_mod k p
    rwa [hk] at hdiv
  refine ⟨(range (i + p)).sup (fun t => T^[t] n), fun t => ?_⟩
  by_cases ht : t < i
  · exact le_sup (f := fun t => T^[t] n) (mem_range.mpr (by omega))
  · have hmod := hcyc (t - i)
    have ht' : i + (t - i) = t := by omega
    rw [ht'] at hmod
    rw [hmod]
    have hlt := Nat.mod_lt (t - i) hp
    exact le_sup (f := fun t => T^[t] n) (mem_range.mpr (by omega))

private lemma s0479_distinct {n : ℕ} (hu : ¬s0479_Bounded n) :
    Function.Injective (fun i => T^[i] n) := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (hu (s0479_bounded_of_repeat n i j h e)).elim
  · exact h
  · exact (hu (s0479_bounded_of_repeat n j i h e.symm)).elim

private lemma s0479_eventually_ge {n : ℕ} (hu : ¬s0479_Bounded n) (M : ℕ) :
    ∃ K : ℕ, ∀ k, K ≤ k → M ≤ T^[k] n := by
  classical
  let f : Fin M → ℕ := fun y =>
    if h : ∃ t, T^[t] n = y.1 then Classical.choose h else 0
  refine ⟨univ.sup f + 1, fun k hk => ?_⟩
  by_contra hlt
  have hlt' : T^[k] n < M := lt_of_not_ge hlt
  let y : Fin M := ⟨T^[k] n, hlt'⟩
  have hex : ∃ t, T^[t] n = y.1 := ⟨k, rfl⟩
  have hspec : T^[f y] n = T^[k] n := by
    dsimp [f]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have heq : f y = k := s0479_distinct hu hspec
  have hle : f y ≤ univ.sup f := le_sup (mem_univ y)
  omega

private lemma s0479_remains {n : ℕ} (hu : ¬s0479_Bounded n) (t : ℕ) :
    ¬s0479_Bounded (T^[t] n) := by
  rintro ⟨B, hB⟩
  obtain ⟨m, w⟩ := s0479_eventually_ge hu (B + 1)
  have v := hB m
  rw [← Function.iterate_add_apply] at v
  exact (w (m + t) (by omega)).not_gt (Nat.lt_succ_of_le v)

private lemma s0479_oddCount_add (n i j : ℕ) :
    oddCount T n (i + j) = oddCount T n i + oddCount T (T^[i] n) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, add_assoc]
    congr 2
    rw [Nat.add_comm i j, Function.iterate_add_apply]

private noncomputable def s0479_fee (x : ℕ) : ℝ := if x % 2 = 1 then 1 / (x : ℝ) else 0

private noncomputable def s0479_H (n t : ℕ) : ℝ := ∑ i ∈ range t, s0479_fee (T^[i] n)

private lemma s0479_log_residue {n : ℕ} (hn : 0 < n) (t : ℕ) :
    log ((2 : ℝ) ^ t * (T^[t] n : ℝ)) - log ((n : ℝ) * (3 : ℝ) ^ oddCount T n t) ≤
      s0479_H n t / 3 := by
  induction t with
  | zero => simp [oddCount, s0479_H]
  | succ t ih =>
    unfold s0479_H at ih ⊢
    rw [sum_range_succ, add_div, Function.iterate_succ_apply', oddCount]
    set x := T^[t] n
    have hx : 0 < x := s0479_iter_pos hn t
    have hxR : (0 : ℝ) < (x : ℝ) := by positivity
    rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
    · have hfee : s0479_fee x = 0 := by unfold s0479_fee; simp [hpar]
      rw [hpar, add_zero, hfee, zero_div, add_zero]
      have hT : (2 : ℝ) * (T x : ℝ) = (x : ℝ) := by
        have : 2 * T x = x := by simp only [T, hpar, ↓reduceIte]; omega
        exact_mod_cast this
      have heq : (2 : ℝ) ^ (t + 1) * (T x : ℝ) = (2 : ℝ) ^ t * (x : ℝ) := by
        rw [pow_succ, mul_assoc, hT]
      rw [heq]
      exact ih
    · have hfee : s0479_fee x = 1 / (x : ℝ) := by unfold s0479_fee; simp [hpar]
      rw [hpar, hfee]
      have hT : (2 : ℝ) * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
        have : 2 * T x = 3 * x + 1 := by
          simp only [T, show x % 2 ≠ 0 by omega, ↓reduceIte]; omega
        exact_mod_cast this
      have hmul : (2 : ℝ) ^ (t + 1) * (T x : ℝ) =
          ((2 : ℝ) ^ t * (x : ℝ)) * (3 * (1 + 1 / (3 * (x : ℝ)))) := by
        rw [pow_succ]
        have : 3 * (1 + 1 / (3 * (x : ℝ))) = (3 * (x : ℝ) + 1) / (x : ℝ) := by
          field_simp [hxR.ne']
        rw [this]
        field_simp [hxR.ne']
        linarith
      have hlog1 : log ((2 : ℝ) ^ (t + 1) * (T x : ℝ)) =
          log ((2 : ℝ) ^ t * (x : ℝ)) + log 3 + log (1 + 1 / (3 * (x : ℝ))) := by
        rw [hmul, log_mul (by positivity) (by positivity),
            log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity), add_assoc]
      have hlog2 : log ((n : ℝ) * (3 : ℝ) ^ (oddCount T n t + 1)) =
          log ((n : ℝ) * (3 : ℝ) ^ oddCount T n t) + log 3 := by
        rw [pow_succ, ← mul_assoc, log_mul (by positivity) (by norm_num)]
      have hstep : log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (x : ℝ) / 3 := by
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) by positivity)
        have heq : 1 + 1 / (3 * (x : ℝ)) - 1 = 1 / (x : ℝ) / 3 := by ring
        linarith
      linarith

private lemma s0479_H_le_86 {n : ℕ} (hn : 0 < n) (hu : ¬s0479_Bounded n) (t : ℕ) :
    s0479_H n t ≤ 86 := by
  have hsimple : Collatz.P.S0223Aux.SimplePath n t :=
    fun _ _ hij _ e => hij.ne (s0479_distinct hu e)
  have hfloor : ∀ i, i < t → 32 ^ 0 ≤ T^[i] n := fun i _ => s0479_iter_pos hn i
  have h86 := Collatz.P.S0223Aux.improved hsimple hfloor
  simp only [pow_zero, mul_one] at h86
  refine le_trans ?_ h86
  apply sum_le_sum
  intro i _
  unfold s0479_fee
  split_ifs
  · exact le_rfl
  · positivity

private def s0479_good (x : ℕ) : Prop := ∀ k, 2 ^ k ≤ 3 ^ oddCount T x k
private def s0479_miss (n X : ℕ) : Prop :=
  ∀ i, X ≤ T^[i] n → 2 * T^[i] n < 3 * X → ¬s0479_good (T^[i] n)
private def s0479_clean (X : ℕ) : Prop :=
  ∀ m, X ≤ m → 2 * m < 3 * X → ∃ k, 3 ^ oddCount T m k < 2 ^ k
private def s0479_small (y j : ℕ) : Prop := 2 * 3 ^ oddCount T y j ≤ 3 * 2 ^ j

private lemma s0479_absent {X : ℕ} (h : s0479_clean X) (n : ℕ) : s0479_miss n X := by
  intro i a b g
  obtain ⟨k, v⟩ := h _ a b
  exact v.not_ge (g k)

private lemma s0479_miss_tail {n X : ℕ} (h : s0479_miss n X) (t : ℕ) :
    s0479_miss (T^[t] n) X := by
  intro i
  rw [← Function.iterate_add_apply]
  exact h _

private lemma s0479_last {P : ℕ → Prop} {i : ℕ} (p : P i) (q : ∃ B, ∀ k, B ≤ k → ¬P k) :
    ∃ j, i ≤ j ∧ P j ∧ ∀ k, j < k → ¬P k := by
  classical
  obtain ⟨B, hB⟩ := q
  have v : i < B := lt_of_not_ge (fun l => hB i l p)
  let s := (range B).filter P
  have w : i ∈ s := mem_filter.mpr ⟨mem_range.mpr v, p⟩
  have h : s.Nonempty := ⟨i, w⟩
  refine ⟨s.max' h, le_max' s i w, (mem_filter.mp (max'_mem s h)).2, ?_⟩
  intro k hk a
  have u : k < B := lt_of_not_ge (fun l => hB k l a)
  exact hk.not_ge (le_max' s k (mem_filter.mpr ⟨mem_range.mpr u, a⟩))

private lemma s0479_exit {n X : ℕ} (hu : ¬s0479_Bounded n) (h : n < X) :
    ∃ i, T^[i] n < X ∧ ∀ j, 0 < j → X ≤ T^[j] (T^[i] n) := by
  obtain ⟨K, e⟩ := s0479_eventually_ge hu X
  obtain ⟨i, _, v, w⟩ := s0479_last (P := fun i => T^[i] n < X) (i := 0) h
    ⟨K, fun k hk => (e _ hk).not_gt⟩
  refine ⟨i, v, fun j hj => ?_⟩
  rw [← Function.iterate_add_apply]
  exact le_of_not_gt (w _ (by omega))

private noncomputable def s0479_K0 : ℕ := Nat.ceil (2 * Real.exp (86 / 3))

private lemma s0479_K0_pos : 0 < s0479_K0 := by
  have : (0 : ℝ) < 2 * Real.exp (86 / 3) := by positivity
  exact Nat.ceil_pos.mpr this

private lemma s0479_height {n t : ℕ} (hn : 0 < n) (hu : ¬s0479_Bounded n)
    (p : s0479_small n t) : T^[t] n ≤ s0479_K0 * n := by
  have hres := s0479_log_residue hn t
  have h86 := s0479_H_le_86 hn hu t
  have hlog : log ((2 : ℝ) ^ t * (T^[t] n : ℝ)) ≤
      log ((n : ℝ) * (3 : ℝ) ^ oddCount T n t) + 86 / 3 := by linarith
  have hexp : (2 : ℝ) ^ t * (T^[t] n : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ oddCount T n t * Real.exp (86 / 3) := by
    have h1 := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by have := s0479_iter_pos hn t; positivity),
        Real.exp_add, Real.exp_log (by positivity)] at h1
    exact h1
  have hp : (3 : ℝ) ^ oddCount T n t ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ t := by
    have : (2 : ℝ) * (3 : ℝ) ^ oddCount T n t ≤ 3 * (2 : ℝ) ^ t := by exact_mod_cast p
    linarith
  have hK : 2 * Real.exp (86 / 3) ≤ (s0479_K0 : ℝ) := Nat.le_ceil _
  have hleR : (T^[t] n : ℝ) ≤ (s0479_K0 : ℝ) * (n : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h1 : (2 : ℝ) ^ t * (T^[t] n : ℝ) ≤
        (n : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ t) * Real.exp (86 / 3) := by
      exact le_trans hexp (by gcongr)
    have h2 : (2 : ℝ) ^ t * (T^[t] n : ℝ) ≤ (2 : ℝ) ^ t * ((s0479_K0 : ℝ) * (n : ℝ)) := by
      have h3 : (3 / 2 : ℝ) * Real.exp (86 / 3) ≤ (s0479_K0 : ℝ) := by
        have := Real.exp_pos (86 / 3); linarith
      have h4 : (n : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ t) * Real.exp (86 / 3) =
          (2 : ℝ) ^ t * (((3 / 2 : ℝ) * Real.exp (86 / 3)) * (n : ℝ)) := by ring
      rw [h4] at h1
      exact le_trans h1 (by gcongr)
    exact le_of_mul_le_mul_left h2 h2pos
  exact_mod_cast hleR

private lemma s0479_gate {n : ℕ} (hn : 0 < n) (hu : ¬s0479_Bounded n) :
    ∃ k, 0 < k ∧ s0479_small n k ∧ s0479_good (T^[k] n) := by
  have w : s0479_small n 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> norm_num [s0479_small, oddCount, h]
  obtain ⟨K, e⟩ := s0479_eventually_ge hu (s0479_K0 * n + 1)
  obtain ⟨k, hk, p, q⟩ := s0479_last w
    ⟨K, fun j hj r => (e j hj).not_gt (Nat.lt_succ_of_le (s0479_height hn hu r))⟩
  refine ⟨k, hk, p, ?_⟩
  intro j
  by_contra! b
  have a : 0 < j := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z, oddCount] at b
  apply q (k + j) (by omega)
  unfold s0479_small at *
  rw [s0479_oddCount_add, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul p b.le

private lemma s0479_interval {n t B : ℕ} (hn : 0 < n) (p : s0479_small n t)
    (v : 3 * B ≤ 2 * T^[t] n) (h : n ≤ B) :
    log (B : ℝ) - log (n : ℝ) ≤ s0479_H n t / 3 := by
  have xp : (0 : ℝ) < (T^[t] n : ℝ) := by exact_mod_cast s0479_iter_pos hn t
  have bp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hn.trans_le h
  have np : (0 : ℝ) < (n : ℝ) := by positivity
  have a : (2 : ℝ) * 3 ^ oddCount T n t ≤ 3 * 2 ^ t := by unfold s0479_small at p; exact_mod_cast p
  have b : (3 : ℝ) * (B : ℝ) ≤ 2 * (T^[t] n : ℝ) := by exact_mod_cast v
  have u := log_le_log (by positivity) a
  have r := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, log_pow] at u
  rw [log_mul (by norm_num) bp.ne', log_mul (by norm_num) xp.ne'] at r
  have hres := s0479_log_residue hn t
  rw [log_mul (by positivity) xp.ne', log_mul np.ne' (by positivity),
      log_pow, log_pow] at hres
  linarith

private noncomputable def s0479_toll (X : ℕ) : ℝ := log (X : ℝ) - log ((X - 1 : ℕ) : ℝ)

private lemma s0479_toll_ge {X : ℕ} (h : 1 < X) : 1 / (X : ℝ) ≤ s0479_toll X := by
  have a : (0 : ℝ) < (X : ℝ) := by positivity
  have b : (0 : ℝ) < ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have u := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at u
  have e : ((X - 1 : ℕ) : ℝ) / (X : ℝ) + 1 / (X : ℝ) = 1 := by
    rw [← add_div, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_self a.ne']
  unfold s0479_toll
  linarith

private lemma s0479_toll_sum {y B : ℕ} (h : y ≤ B) :
    ∑ X ∈ Ico (y + 1) (B + 1), s0479_toll X = log (B : ℝ) - log (y : ℝ) := by
  rw [← sum_Ico_add' s0479_toll y B 1]
  simpa [s0479_toll] using sum_Ico_sub (fun x : ℕ => log (x : ℝ)) h

private noncomputable def s0479_W (x : ℕ) : ℝ :=
  (x : ℝ) ^ (1 - Collatz.P.S0223Aux.Critical.entropy)

private noncomputable def s0479_term (x : ℕ) : ℝ :=
  (x : ℝ) ^ (-Collatz.P.S0223Aux.Critical.entropy)

private noncomputable def s0479_work (y k : ℕ) : ℝ :=
  ∑ j ∈ range k, s0479_W (T^[j] y) * s0479_fee (T^[j] y)

private lemma s0479_W_mono {x y : ℕ} (h : x ≤ y) : s0479_W x ≤ s0479_W y :=
  rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast h)
    (sub_nonneg.mpr Collatz.P.S0223Aux.Critical.entropy_lt_one.le)

private lemma s0479_W_scale (c x : ℕ) (hc : 1 ≤ c) :
    s0479_W (c * x) ≤ (c : ℝ) * s0479_W x := by
  unfold s0479_W
  rw [Nat.cast_mul, mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg x)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  simpa using rpow_le_rpow_of_exponent_le hc1
    (show 1 - Collatz.P.S0223Aux.Critical.entropy ≤ 1 by
      linarith [Collatz.P.S0223Aux.Critical.entropy_pos])

private lemma s0479_work_add (n j k : ℕ) :
    s0479_work n (j + k) = s0479_work n j + s0479_work (T^[j] n) k := by
  unfold s0479_work
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_comm j, Function.iterate_add_apply]

private lemma s0479_work_nonneg (n t : ℕ) : 0 ≤ s0479_work n t := by
  apply sum_nonneg
  intro i _
  unfold s0479_W s0479_fee
  split_ifs <;> positivity

private lemma s0479_work_le {n : ℕ} (m : ∀ i, n ≤ T^[i] n) (t : ℕ) :
    s0479_W n * s0479_H n t ≤ s0479_work n t := by
  unfold s0479_H s0479_work
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right (s0479_W_mono (m i))
  unfold s0479_fee
  split_ifs <;> positivity

private lemma s0479_group {n t : ℕ} {s : Finset ℕ} (hn : 0 < n) (hu : ¬s0479_Bounded n)
    (m : ∀ i, n ≤ T^[i] n) (p : s0479_small n t)
    (a : ∀ X ∈ s, n < X ∧ 3 * X ≤ 2 * T^[t] n) :
    ∑ X ∈ s, s0479_W X * s0479_toll X ≤ (s0479_K0 : ℝ) / 3 * s0479_work n t := by
  rcases s.eq_empty_or_nonempty with e | e
  · rw [e, sum_empty]
    exact mul_nonneg (by positivity) (s0479_work_nonneg n t)
  let B := s.max' e
  have b := a B (max'_mem s e)
  have v : B ≤ s0479_K0 * n := by
    have := s0479_height hn hu p
    omega
  have sub : s ⊆ Ico (n + 1) (B + 1) := fun X hx =>
    mem_Ico.mpr ⟨(a X hx).1, Nat.lt_succ_of_le (le_max' s X hx)⟩
  have d : 0 ≤ (s0479_K0 : ℝ) * s0479_W n := by unfold s0479_W; positivity
  have pos (X) (hx : X ∈ Ico (n + 1) (B + 1)) : 0 ≤ s0479_toll X :=
    (show 0 ≤ 1 / (X : ℝ) by positivity).trans (s0479_toll_ge (by have := (mem_Ico.mp hx).1; omega))
  calc
    ∑ X ∈ s, s0479_W X * s0479_toll X
        ≤ ∑ X ∈ s, (s0479_K0 : ℝ) * s0479_W n * s0479_toll X := by
          apply sum_le_sum
          intro X hx
          exact mul_le_mul_of_nonneg_right
            ((s0479_W_mono ((le_max' s _ hx).trans v)).trans (s0479_W_scale s0479_K0 n s0479_K0_pos))
            (pos X (sub hx))
    _ ≤ ∑ X ∈ Ico (n + 1) (B + 1), (s0479_K0 : ℝ) * s0479_W n * s0479_toll X :=
          sum_le_sum_of_subset_of_nonneg sub (fun X hx _ => mul_nonneg d (pos X hx))
    _ = (s0479_K0 : ℝ) * s0479_W n * (log (B : ℝ) - log (n : ℝ)) := by
          rw [← mul_sum, s0479_toll_sum b.1.le]
    _ ≤ (s0479_K0 : ℝ) * s0479_W n * (s0479_H n t / 3) :=
          mul_le_mul_of_nonneg_left (s0479_interval hn p b.2 b.1.le) d
    _ = (s0479_K0 : ℝ) / 3 * (s0479_W n * s0479_H n t) := by ring
    _ ≤ (s0479_K0 : ℝ) / 3 * s0479_work n t :=
          mul_le_mul_of_nonneg_left (s0479_work_le m t) (by positivity)

private lemma s0479_transfer {n : ℕ} {s : Finset ℕ} (hn : 0 < n) (hu : ¬s0479_Bounded n)
    (a : ∀ X ∈ s, n < X ∧ s0479_miss n X) :
    ∃ N, ∑ X ∈ s, s0479_W X * s0479_toll X ≤ (s0479_K0 : ℝ) / 3 * s0479_work n N := by
  classical
  induction s using Finset.strongInductionOn generalizing n with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | e
    · exact ⟨0, by simp [e, s0479_work]⟩
    let A := s.min' e
    have ha : A ∈ s := min'_mem s e
    obtain ⟨i, hi, f⟩ := s0479_exit hu (a A ha).1
    let y := T^[i] n
    have hy : 0 < y := s0479_iter_pos hn i
    have uy := s0479_remains hu i
    obtain ⟨k, hk, p, g⟩ := s0479_gate hy uy
    let z := T^[k] y
    have az : A ≤ z := f k hk
    let q := fun X => X ≤ z
    let b := s.filter (fun X => ¬q X)
    have sub : b ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨A, ha, fun w => (mem_filter.mp w).2 az⟩
    have u (X) (hx : X ∈ b) : z < X ∧ s0479_miss z X := by
      obtain ⟨w, v⟩ := mem_filter.mp hx
      exact ⟨lt_of_not_ge v, s0479_miss_tail (s0479_miss_tail (a X w).2 i) k⟩
    obtain ⟨N, v⟩ := ih b sub (s0479_iter_pos hy k) (s0479_remains uy k) u
    have m (j : ℕ) : y ≤ T^[j] y := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      exact hi.le.trans (f j h)
    have c (X) (hx : X ∈ s.filter q) : y < X ∧ 3 * X ≤ 2 * T^[k] y := by
      obtain ⟨w, v⟩ := mem_filter.mp hx
      refine ⟨hi.trans_le (min'_le s X w), le_of_not_gt ?_⟩
      intro u
      exact s0479_miss_tail (a X w).2 i k v u g
    have w := s0479_group hy uy m p c
    refine ⟨i + (k + N), ?_⟩
    rw [← sum_filter_add_sum_filter_not s q, s0479_work_add, s0479_work_add, mul_add, mul_add]
    exact le_trans (add_le_add w v)
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (s0479_work_nonneg n i)))

private lemma s0479_term_eq {x : ℕ} (hx : 0 < x) :
    s0479_term x = s0479_W x * (1 / (x : ℝ)) := by
  have a : (0 : ℝ) < (x : ℝ) := by positivity
  unfold s0479_term s0479_W
  rw [mul_one_div, ← rpow_sub_one a.ne',
      show 1 - Collatz.P.S0223Aux.Critical.entropy - 1 =
        -Collatz.P.S0223Aux.Critical.entropy by ring]

private lemma s0479_exceptional :
    ∃ C₀ : ℝ, ∀ n : ℕ, 0 < n → ¬s0479_Bounded n →
      ∀ s : Finset ℕ, (∀ X ∈ s, n < X ∧ s0479_miss n X) →
        ∑ X ∈ s, s0479_term X ≤ C₀ := by
  obtain ⟨Ccrit, hcrit⟩ := Collatz.P.S0223Aux.Critical.critical 0 (by norm_num)
  refine ⟨(s0479_K0 : ℝ) / 3 * Ccrit, ?_⟩
  intro n hn hu s a
  obtain ⟨N, v⟩ := s0479_transfer hn hu a
  have hsimple : Collatz.P.S0223Aux.SimplePath n N :=
    fun _ _ hij _ e => hij.ne (s0479_distinct hu e)
  have hwork : s0479_work n N ≤ Ccrit := by
    have hcr := hcrit n N hsimple (fun i _ => s0479_iter_pos hn i)
    refine le_trans ?_ hcr
    unfold s0479_work
    apply sum_le_sum
    intro i _
    have hpos := s0479_iter_pos hn i
    have hterm : s0479_W (T^[i] n) * s0479_fee (T^[i] n) ≤ s0479_term (T^[i] n) := by
      rw [s0479_term_eq hpos]
      apply mul_le_mul_of_nonneg_left _ (by unfold s0479_W; positivity)
      unfold s0479_fee
      split_ifs
      · exact le_rfl
      · positivity
    simpa [s0479_term] using hterm
  refine le_trans ?_ (v.trans (mul_le_mul_of_nonneg_left hwork (by positivity)))
  apply sum_le_sum
  intro X hx
  have p := hn.trans (a X hx).1
  rw [s0479_term_eq p]
  exact mul_le_mul_of_nonneg_left (s0479_toll_ge (by have := (a X hx).1; omega))
    (by unfold s0479_W; positivity)

private lemma s0479_p_ge : (147 : ℝ) / 233 ≤ Collatz.P.S0223Aux.Critical.p := by
  have hpow : (3 : ℝ) ^ (147 : ℕ) ≤ (2 : ℝ) ^ (233 : ℕ) := by norm_num
  have hlog : logb 2 ((3 : ℝ) ^ (147 : ℕ)) ≤ logb 2 ((2 : ℝ) ^ (233 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hdelta : Collatz.P.S0223Aux.Critical.delta ≤ (233 : ℝ) / 147 := by
    unfold Collatz.P.S0223Aux.Critical.delta
    linarith
  have hdpos : 0 < Collatz.P.S0223Aux.Critical.delta := by
    linarith [Collatz.P.S0223Aux.Critical.dd.1]
  unfold Collatz.P.S0223Aux.Critical.p
  rw [show (147 : ℝ) / 233 = ((233 : ℝ) / 147)⁻¹ by norm_num]
  exact inv_anti₀ hdpos hdelta

private lemma s0479_logb_68_25_le : logb 2 ((68 : ℝ) / 25) ≤ (192 : ℝ) / 133 := by
  have hpow : ((68 : ℝ) / 25) ^ (133 : ℕ) ≤ (2 : ℝ) ^ (192 : ℕ) := by norm_num
  have hlog : logb 2 (((68 : ℝ) / 25) ^ (133 : ℕ)) ≤ logb 2 ((2 : ℝ) ^ (192 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

private lemma s0479_logb_43_25_ge : (169 : ℝ) / 216 ≤ logb 2 ((43 : ℝ) / 25) := by
  have hpow : (2 : ℝ) ^ (169 : ℕ) ≤ ((43 : ℝ) / 25) ^ (216 : ℕ) := by norm_num
  have hlog : logb 2 ((2 : ℝ) ^ (169 : ℕ)) ≤ logb 2 (((43 : ℝ) / 25) ^ (216 : ℕ)) :=
    logb_le_logb_of_le (by norm_num) (by positivity) hpow
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

private lemma s0479_entropy_le : Collatz.P.S0223Aux.Critical.entropy ≤ (19 : ℝ) / 20 := by
  set p := Collatz.P.S0223Aux.Critical.p
  set q := Collatz.P.S0223Aux.Critical.q
  have hp : 0 < p := Collatz.P.S0223Aux.Critical.pp
  have hq : 0 < q := Collatz.P.S0223Aux.Critical.qp
  have hpq : p + q = 1 := Collatz.P.S0223Aux.Critical.pq
  set a : ℝ := 43 / 68
  set b : ℝ := 25 / 68
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a + b = 1 := by norm_num [a, b]
  have h1 : p * Real.log (a / p) ≤ a - p := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hp)) hp.le
    rwa [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at t
  have h2 : q * Real.log (b / q) ≤ b - q := by
    have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hq)) hq.le
    rwa [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at t
  rw [Real.log_div ha.ne' hp.ne'] at h1
  rw [Real.log_div hb.ne' hq.ne'] at h2
  have hgibbs_log : -(p * Real.log p + q * Real.log q) ≤ -(p * Real.log a + q * Real.log b) := by
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgibbs : Collatz.P.S0223Aux.Critical.entropy ≤ -(p * logb 2 a + q * logb 2 b) := by
    unfold Collatz.P.S0223Aux.Critical.entropy logb
    change -(p * (Real.log p / Real.log 2) + q * (Real.log q / Real.log 2)) ≤
      -(p * (Real.log a / Real.log 2) + q * (Real.log b / Real.log 2))
    have hlhs : -(p * (Real.log p / Real.log 2) + q * (Real.log q / Real.log 2)) =
        -(p * Real.log p + q * Real.log q) / Real.log 2 := by ring
    have hrhs : -(p * (Real.log a / Real.log 2) + q * (Real.log b / Real.log 2)) =
        -(p * Real.log a + q * Real.log b) / Real.log 2 := by ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hgibbs_log hlog2.le
  have hrewrite : -(p * logb 2 a + q * logb 2 b) =
      logb 2 ((68 : ℝ) / 25) - p * logb 2 ((43 : ℝ) / 25) := by
    have hq_eq : q = 1 - p := by linarith
    have ha_div : a / b = (43 : ℝ) / 25 := by norm_num [a, b]
    have hb_inv : b⁻¹ = (68 : ℝ) / 25 := by norm_num [b]
    have hlog_div : logb 2 ((43 : ℝ) / 25) = logb 2 a - logb 2 b := by
      rw [← ha_div, logb_div ha.ne' hb.ne']
    have hlog_inv : logb 2 ((68 : ℝ) / 25) = -logb 2 b := by
      rw [← hb_inv, logb_inv]
    rw [hq_eq, hlog_div, hlog_inv]
    ring
  have hp_ge : (147 : ℝ) / 233 ≤ p := s0479_p_ge
  have h68 : logb 2 ((68 : ℝ) / 25) ≤ (192 : ℝ) / 133 := s0479_logb_68_25_le
  have h43 : (169 : ℝ) / 216 ≤ logb 2 ((43 : ℝ) / 25) := s0479_logb_43_25_ge
  have hmul : (147 : ℝ) / 233 * ((169 : ℝ) / 216) ≤ p * logb 2 ((43 : ℝ) / 25) :=
    mul_le_mul hp_ge h43 (by norm_num) hp.le
  linarith

private lemma s0479_term_lower {x : ℕ} (hx : 0 < x) :
    log ((x + 1 : ℕ) : ℝ) - log (x : ℝ) ≤ s0479_term x := by
  have a : (0 : ℝ) < (x : ℝ) := by positivity
  have u := log_le_sub_one_of_pos (show (0 : ℝ) < ((x + 1 : ℕ) : ℝ) / (x : ℝ) by positivity)
  rw [log_div (by positivity) a.ne'] at u
  have e : ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 = 1 / (x : ℝ) := by
    push_cast; field_simp; ring
  rw [e] at u
  have w : 1 ≤ s0479_W x :=
    one_le_rpow (by exact_mod_cast (show 1 ≤ x from hx))
      (sub_nonneg.mpr Collatz.P.S0223Aux.Critical.entropy_lt_one.le)
  rw [s0479_term_eq hx]
  exact u.trans (le_mul_of_one_le_left (by positivity) w)

private lemma s0479_term_neighbor {x y : ℕ} (hx : 0 < x) (h : x ≤ y) (u : y ≤ 2 * x) :
    s0479_term x / 2 ≤ s0479_term y := by
  have yp := hx.trans_le h
  rw [s0479_term_eq hx, s0479_term_eq yp, mul_one_div, mul_one_div, div_div, mul_comm (x : ℝ)]
  apply div_le_div₀ (by unfold s0479_W; positivity) (s0479_W_mono h) (by positivity)
  exact_mod_cast u

theorem S0479 : Collatz.S.S0479 := by
  obtain ⟨C₀, hC₀⟩ := s0479_exceptional
  set C₁ : ℝ := max C₀ 1
  have hC₁_ge : C₀ ≤ C₁ := le_max_left _ _
  have hC₁_one : 1 ≤ C₁ := le_max_right _ _
  set C : ℝ := (Real.exp (C₁ + 1) + 1) * (2 * C₁ + 2)
  have hexp_ge : 1 ≤ Real.exp (C₁ + 1) := one_le_exp (by linarith)
  have hC_ge : 2 * C₁ + 2 ≤ C := by
    dsimp [C]
    nlinarith
  refine ⟨C, ?_⟩
  intro Y n hn hnY hwin
  change s0479_Bounded n
  by_contra hu
  have hY_pos : 0 < Y := lt_trans hn hnY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hY_rpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hpow_ge_one : (1 : ℝ) ≤ (Y : ℝ) ^ ((19 : ℝ) / 20) :=
    one_le_rpow hY1 (by norm_num)
  have hclean_of_le : ∀ X : ℕ, Y ≤ X →
      (X : ℝ) ≤ (Y : ℝ) + C * (Y : ℝ) ^ ((19 : ℝ) / 20) →
      s0479_clean X := by
    intro X hYX hXle m hXm h2m
    have hYm : Y ≤ m := le_trans hYX hXm
    have h2mR : 2 * (m : ℝ) < 3 * (X : ℝ) := by exact_mod_cast h2m
    exact hwin m hYm (by linarith)
  by_cases hbig : (2 * C₁ + 2) * (Y : ℝ) ^ ((19 : ℝ) / 20) ≤ (Y : ℝ)
  · set m : ℕ := Nat.ceil ((2 * C₁ + 1) * (Y : ℝ) ^ ((19 : ℝ) / 20))
    have hm_ge : (2 * C₁ + 1) * (Y : ℝ) ^ ((19 : ℝ) / 20) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < (2 * C₁ + 1) * (Y : ℝ) ^ ((19 : ℝ) / 20) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm_le_real : (m : ℝ) ≤ (2 * C₁ + 2) * (Y : ℝ) ^ ((19 : ℝ) / 20) := by
      nlinarith
    have hm_le_Y : m ≤ Y := by exact_mod_cast le_trans hm_le_real hbig
    have hm_le_C : (m : ℝ) ≤ C * (Y : ℝ) ^ ((19 : ℝ) / 20) := by
      have : (2 * C₁ + 2) * (Y : ℝ) ^ ((19 : ℝ) / 20) ≤ C * (Y : ℝ) ^ ((19 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)
      linarith
    set s : Finset ℕ := Ico Y (Y + m)
    have hs_miss : ∀ X ∈ s, n < X ∧ s0479_miss n X := by
      intro X hX
      obtain ⟨hYX, hXlt⟩ := mem_Ico.mp hX
      refine ⟨lt_of_lt_of_le hnY hYX, ?_⟩
      apply s0479_absent
      apply hclean_of_le X hYX
      have hXleR : (X : ℝ) ≤ (Y : ℝ) + (m : ℝ) := by exact_mod_cast hXlt.le
      linarith
    have hupper := hC₀ n hn hu s hs_miss
    have htermY : (Y : ℝ) ^ (-(19 : ℝ) / 20) ≤ s0479_term Y := by
      have hexp : -(19 : ℝ) / 20 ≤ -Collatz.P.S0223Aux.Critical.entropy := by
        linarith [s0479_entropy_le]
      exact rpow_le_rpow_of_exponent_le hY1 hexp
    have hlower : C₁ + 1 / 2 ≤ ∑ X ∈ s, s0479_term X := by
      calc
        C₁ + 1 / 2 = ((2 * C₁ + 1) * (Y : ℝ) ^ ((19 : ℝ) / 20)) *
            ((Y : ℝ) ^ (-(19 : ℝ) / 20) / 2) := by
          have hmul : (Y : ℝ) ^ ((19 : ℝ) / 20) * (Y : ℝ) ^ (-(19 : ℝ) / 20) = 1 := by
            rw [← rpow_add hY_rpos]
            norm_num
          calc
            C₁ + 1 / 2 = (2 * C₁ + 1) / 2 * 1 := by ring
            _ = (2 * C₁ + 1) / 2 * ((Y : ℝ) ^ ((19 : ℝ) / 20) * (Y : ℝ) ^ (-(19 : ℝ) / 20)) := by
              rw [hmul]
            _ = ((2 * C₁ + 1) * (Y : ℝ) ^ ((19 : ℝ) / 20)) *
                  ((Y : ℝ) ^ (-(19 : ℝ) / 20) / 2) := by ring
        _ ≤ (m : ℝ) * ((Y : ℝ) ^ (-(19 : ℝ) / 20) / 2) := by
          exact mul_le_mul_of_nonneg_right hm_ge (by positivity)
        _ ≤ (m : ℝ) * (s0479_term Y / 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
        _ = ∑ _X ∈ s, (s0479_term Y / 2) := by
          rw [sum_const, nsmul_eq_mul, show s.card = m by simp [s]]
        _ ≤ ∑ X ∈ s, s0479_term X := by
          apply sum_le_sum
          intro X hX
          obtain ⟨hYX, hXlt⟩ := mem_Ico.mp hX
          exact s0479_term_neighbor hY_pos hYX (by omega)
    linarith
  · have hsmall : (Y : ℝ) < (2 * C₁ + 2) * (Y : ℝ) ^ ((19 : ℝ) / 20) := lt_of_not_ge hbig
    set K : ℕ := Nat.ceil (Real.exp (C₁ + 1) * (Y : ℝ))
    have hK_ge : Real.exp (C₁ + 1) * (Y : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < Real.exp (C₁ + 1) * (Y : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hYK : Y ≤ K := by
      have h1 : (Y : ℝ) ≤ Real.exp (C₁ + 1) * (Y : ℝ) := by nlinarith
      exact_mod_cast le_trans h1 hK_ge
    have hK_le_C : (K : ℝ) ≤ C * (Y : ℝ) ^ ((19 : ℝ) / 20) := by
      have h1 : (K : ℝ) ≤ (Real.exp (C₁ + 1) + 1) * (Y : ℝ) := by linarith
      have h2 : (Real.exp (C₁ + 1) + 1) * (Y : ℝ) ≤
          (Real.exp (C₁ + 1) + 1) * ((2 * C₁ + 2) * (Y : ℝ) ^ ((19 : ℝ) / 20)) :=
        mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      dsimp [C]
      linarith
    set s : Finset ℕ := Ico Y K
    have hs_miss : ∀ X ∈ s, n < X ∧ s0479_miss n X := by
      intro X hX
      obtain ⟨hYX, hXlt⟩ := mem_Ico.mp hX
      refine ⟨lt_of_lt_of_le hnY hYX, ?_⟩
      apply s0479_absent
      apply hclean_of_le X hYX
      have hXleR : (X : ℝ) ≤ (K : ℝ) := by exact_mod_cast hXlt.le
      linarith
    have hupper := hC₀ n hn hu s hs_miss
    have hlower : C₁ + 1 ≤ ∑ X ∈ s, s0479_term X := by
      have hlog : C₁ + 1 ≤ Real.log (K : ℝ) - Real.log (Y : ℝ) := by
        have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
        have hdiv : Real.exp (C₁ + 1) ≤ (K : ℝ) / (Y : ℝ) :=
          (le_div_iff₀ hY_rpos).mpr hK_ge
        have hl := Real.log_le_log (Real.exp_pos _) hdiv
        rw [Real.log_exp, Real.log_div hK_pos.ne' hY_rpos.ne'] at hl
        exact hl
      have htel : ∑ X ∈ s, (Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ)) =
          Real.log (K : ℝ) - Real.log (Y : ℝ) := by
        simpa [s] using sum_Ico_sub (fun x : ℕ => Real.log (x : ℝ)) hYK
      calc
        C₁ + 1 ≤ Real.log (K : ℝ) - Real.log (Y : ℝ) := hlog
        _ = ∑ X ∈ s, (Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ)) := htel.symm
        _ ≤ ∑ X ∈ s, s0479_term X := by
          apply sum_le_sum
          intro X hX
          have hXpos : 0 < X := lt_of_lt_of_le hY_pos (mem_Ico.mp hX).1
          exact s0479_term_lower hXpos
    linarith

end Collatz.P
