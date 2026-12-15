import Collatz.S.S0387

namespace Collatz.P.S0387Aux

open BigOperators Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs with h <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma T_iter_one_le_two (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · right; rw [h]; decide
    · left; rw [h]; decide

private lemma T_iter_periodic_tail {n a d : ℕ} (heq : T^[a] n = T^[a + d] n) :
    ∀ t : ℕ, T^[a + t] n = T^[a + t % d] n := by
  have hmul : ∀ q : ℕ, T^[a + d * q] n = T^[a] n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : a + d * (q + 1) = d + (a + d * q) := by ring
      rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, add_comm, ← heq]
  intro t
  have h1 : a + t = (t % d) + (a + d * (t / d)) := by
    have := Nat.div_add_mod t d
    omega
  rw [h1, Function.iterate_add_apply, hmul (t / d), ← Function.iterate_add_apply, add_comm]

private lemma distinct_of_unbounded {n : ℕ} (hunb : ∀ B : ℕ, ∃ j, B < T^[j] n) :
    ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n := by
  intro i j hij heq
  have hd : 0 < j - i := by omega
  have heq' : T^[i] n = T^[i + (j - i)] n := by
    rw [Nat.add_sub_cancel' (le_of_lt hij)]; exact heq
  set B := (Finset.range j).sup (fun t => T^[t] n)
  obtain ⟨k, hk⟩ := hunb B
  by_cases hkj : k < j
  · have hle : T^[k] n ≤ B := Finset.le_sup (f := fun t => T^[t] n) (Finset.mem_range.mpr hkj)
    omega
  · have hk_eq : T^[k] n = T^[i + (k - i) % (j - i)] n := by
      have h1 : k = i + (k - i) := by omega
      conv_lhs => rw [h1]
      exact T_iter_periodic_tail heq' (k - i)
    have hidx : i + (k - i) % (j - i) < j := by
      have := Nat.mod_lt (k - i) hd
      omega
    have hle : T^[i + (k - i) % (j - i)] n ≤ B :=
      Finset.le_sup (f := fun t => T^[t] n) (Finset.mem_range.mpr hidx)
    rw [← hk_eq] at hle
    omega

private lemma gt_one_of_unbounded {n : ℕ} (hn : 0 < n) (hunb : ∀ B : ℕ, ∃ j, B < T^[j] n) :
    ∀ i : ℕ, 1 < T^[i] n := by
  intro i
  by_contra hle
  have hpos : 0 < T^[i] n := T_iter_pos hn i
  have heq1 : T^[i] n = 1 := by omega
  set B := max 2 ((Finset.range i).sup (fun t => T^[t] n))
  obtain ⟨k, hk⟩ := hunb B
  by_cases hki : k < i
  · have hle1 : T^[k] n ≤ (Finset.range i).sup (fun t => T^[t] n) :=
      Finset.le_sup (f := fun t => T^[t] n) (Finset.mem_range.mpr hki)
    have hleB : T^[k] n ≤ B := le_trans hle1 (le_max_right _ _)
    omega
  · have hk_eq : T^[k] n = T^[k - i] 1 := by
      have h1 : k = (k - i) + i := by omega
      conv_lhs => rw [h1]
      rw [Function.iterate_add_apply, heq1]
    have hle2 : T^[k] n ≤ 2 := by
      rw [hk_eq]
      rcases T_iter_one_le_two (k - i) with h | h <;> omega
    have hleB : T^[k] n ≤ B := le_trans hle2 (le_max_left _ _)
    omega

private lemma sum_mono_nonneg (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.range a, f t ≤ ∑ t ∈ Finset.range b, f t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro t _ _
  exact hf t

private lemma sum_lower_linear (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (M : ℕ) (δ : ℝ)
    (hge : ∀ t, M ≤ t → δ ≤ f t) :
    ∀ K : ℕ, (K : ℝ) * δ ≤ ∑ t ∈ Finset.range (M + K), f t
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact Finset.sum_nonneg (fun t _ => hf t)
  | K + 1 => by
    have ih := sum_lower_linear f hf M δ hge K
    rw [← add_assoc, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hterm : δ ≤ f (M + K) := hge (M + K) (Nat.le_add_right M K)
    linarith

end Collatz.P.S0387Aux

open BigOperators Collatz Collatz.P.S0387Aux

theorem Collatz.P.S0387 : Collatz.S.S0387 := by
  intro h376 h240 h130 n hn
  constructor
  · intro hunb N
    obtain ⟨C, hC⟩ := (h130 n hn).mp hunb
    have hdist := distinct_of_unbounded hunb
    have hgt1 := gt_one_of_unbounded hn hunb
    set f : ℕ → ℝ := fun t => (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T n t)
    have hf_nonneg : ∀ t, 0 ≤ f t := fun t => by dsimp [f]; positivity
    have hupper : ∀ M : ℕ, ∑ t ∈ Finset.range M, f t < 4 * (n : ℝ) - 1 + f M := by
      intro M
      have hid := h240 n M
      have hlin_nat := h376 n M hn (fun i j hij _ => hdist i j hij) (fun i _ => hgt1 i)
      have hlin : (2 : ℝ) ^ M * (T^[M] n : ℝ) < 2 * (n : ℝ) * (3 : ℝ) ^ (oddCount T n M) := by
        exact_mod_cast hlin_nat
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (oddCount T n M) := by positivity
      have hdiv : (2 : ℝ) ^ M * (T^[M] n : ℝ) / (3 : ℝ) ^ (oddCount T n M) < 2 * (n : ℝ) := by
        rw [div_lt_iff₀ h3pos]
        linarith
      have hrew : (2 : ℝ) ^ M * (4 * (T^[M] n : ℝ) + 1) / (3 : ℝ) ^ (oddCount T n M) =
          4 * ((2 : ℝ) ^ M * (T^[M] n : ℝ) / (3 : ℝ) ^ (oddCount T n M)) + f M := by
        dsimp [f]; ring
      change (∑ t ∈ Finset.range M, f t) + 4 * (n : ℝ) + 1 =
        (2 : ℝ) ^ M * (4 * (T^[M] n : ℝ) + 1) / (3 : ℝ) ^ (oddCount T n M) at hid
      linarith
    by_contra hnotlt
    push_neg at hnotlt
    set δ := f N
    have hδ_pos : 0 < δ := by dsimp [δ, f]; positivity
    have hS1 : 4 * (n : ℝ) - 1 + δ ≤ ∑ t ∈ Finset.range (N + 1), f t := by
      rw [Finset.sum_range_succ]
      linarith
    have hge_tail : ∀ M : ℕ, N + 1 ≤ M → δ ≤ f M := by
      intro M hM
      have hmono := sum_mono_nonneg f hf_nonneg hM
      have hup := hupper M
      linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (C / δ)
    have hKC : C < (K : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ_pos] at hK
    have hlin_low := sum_lower_linear f hf_nonneg (N + 1) δ hge_tail K
    have hbound := hC (N + 1 + K)
    change ∑ t ∈ Finset.range (N + 1 + K), f t ≤ C at hbound
    linarith
  · intro hlt
    exact (h130 n hn).mpr ⟨4 * (n : ℝ) - 1, fun N => le_of_lt (hlt N)⟩
