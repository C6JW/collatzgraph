import Collatz.S.S0435

namespace Collatz.P

open Collatz

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, 0 < T^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact T_pos (T_iter_pos hn k)

private lemma invariant_iter {A : ℕ → Prop} (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, A n ↔ A (T^[k] n)
  | 0 => Iff.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (invariant_iter hA hn k).trans (hA _ (T_iter_pos hn k))

private noncomputable def H (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / (n : ℝ)

private noncomputable def S (q r x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, if n % q = r then (1 : ℝ) / (n : ℝ) else 0

private lemma H_mono {x y : ℕ} (h : x ≤ y) : H x ≤ H y := by
  unfold H
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right h
  · intro n _ _; positivity

private lemma H_pow_two (N : ℕ) : (N : ℝ) / 2 ≤ H (2 ^ N) := by
  induction N with
  | zero =>
    unfold H
    simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (2 ^ (N + 1)) =
        Finset.Icc 1 (2 ^ N) ∪ Finset.Icc (2 ^ N + 1) (2 ^ (N + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ N)) (Finset.Icc (2 ^ N + 1) (2 ^ (N + 1))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    have hblock : (1 : ℝ) / 2 ≤
        ∑ n ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (n : ℝ) := by
      have hle : ∑ _n ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) ≤
          ∑ n ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hle_n : (n : ℝ) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
        exact one_div_le_one_div_of_le hn_pos hle_n
      have hcard : (Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1))).card = 2 ^ N := by
        rw [Nat.card_Icc]
        have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
        have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide)
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      have hpow : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * ((2 ^ N : ℕ) : ℝ) := by
        push_cast [pow_succ]
        ring
      have hpos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
      have heq : ((2 ^ N : ℕ) : ℝ) * (1 / ((2 ^ (N + 1) : ℕ) : ℝ)) = 1 / 2 := by
        rw [hpow]
        field_simp
      linarith
    have hsum : H (2 ^ (N + 1)) =
        H (2 ^ N) + ∑ n ∈ Finset.Icc (2 ^ N + 1 : ℕ) (2 ^ (N + 1)), (1 : ℝ) / (n : ℝ) := by
      unfold H
      rw [hsplit, Finset.sum_union hdisj]
    push_cast
    linarith

private lemma sum_S_eq_H {q : ℕ} (hq : 0 < q) (x : ℕ) :
    ∑ r ∈ Finset.range q, S q r x = H x := by
  unfold S H
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_ite_eq (Finset.range q) (n % q)]
  simp [Nat.mod_lt n hq]

private lemma S_zero_eq {q : ℕ} (hq : 0 < q) (x : ℕ) :
    S q 0 x = ∑ k ∈ Finset.Icc 1 (x / q), (1 : ℝ) / ((k * q : ℕ) : ℝ) := by
  unfold S
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n / q) (fun k => k * q) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
    have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hn.2
    obtain ⟨k, rfl⟩ := hdvd
    have hk : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0; omega
    rw [Nat.mul_div_cancel_left k hq]
    exact hk
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left k q⟩
    · have : 1 * 1 ≤ k * q := Nat.mul_le_mul hk.1 hq
      omega
    · calc k * q ≤ (x / q) * q := Nat.mul_le_mul_right q hk.2
        _ ≤ x := Nat.div_mul_le_self x q
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn.2)
  · intro k _
    exact Nat.mul_div_cancel k hq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn.2)]

private lemma S_ge_S_zero {q r : ℕ} (hq : 0 < q) (hr : r < q) (x : ℕ) :
    S q 0 x ≤ S q r x := by
  by_cases hr0 : r = 0
  · subst hr0; exact le_rfl
  · rw [S_zero_eq hq x]
    unfold S
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc 1 (x / q)).image (fun k => (k - 1) * q + r) ⊆
        (Finset.Icc 1 x).filter (fun n => n % q = r) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have h1 : (k - 1) * q + q = k * q := by
          have : k = (k - 1) + 1 := by omega
          calc (k - 1) * q + q = ((k - 1) + 1) * q := by ring
            _ = k * q := by rw [← this]
        have h2 : k * q ≤ x := by
          calc k * q ≤ (x / q) * q := Nat.mul_le_mul_right q hk.2
            _ ≤ x := Nat.div_mul_le_self x q
        omega
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    have hle1 : ∑ n ∈ (Finset.Icc 1 (x / q)).image (fun k => (k - 1) * q + r), (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = r), (1 : ℝ) / (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n _ _; positivity
    have hinj : Set.InjOn (fun k : ℕ => (k - 1) * q + r) (Finset.Icc 1 (x / q)) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have hmul : (a - 1) * q = (b - 1) * q := by omega
      have hsub_eq : a - 1 = b - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
      omega
    rw [Finset.sum_image hinj] at hle1
    refine le_trans ?_ hle1
    apply Finset.sum_le_sum
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hpos : (0 : ℝ) < (((k - 1) * q + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (k - 1) * q + r)
    have hle_nat : (k - 1) * q + r ≤ k * q := by
      have : k = (k - 1) + 1 := by omega
      have h1 : (k - 1) * q + q = k * q := by
        calc (k - 1) * q + q = ((k - 1) + 1) * q := by ring
          _ = k * q := by rw [← this]
      omega
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle_nat)

private lemma S_le_S_zero_add_one {q r : ℕ} (hq : 0 < q) (hr : r < q) (x : ℕ) :
    S q r x ≤ S q 0 x + 1 := by
  by_cases hr0 : r = 0
  · subst hr0; linarith
  · rw [S_zero_eq hq x]
    unfold S
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc 1 x).filter (fun n => n % q = r) ⊆
        (Finset.Icc 0 (x / q)).image (fun k => k * q + r) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      refine Finset.mem_image.mpr ⟨n / q, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        exact ⟨Nat.zero_le _, Nat.div_le_div_right hn.1.2⟩
      · have hdiv := Nat.div_add_mod n q
        rw [hn.2] at hdiv
        linarith
    have hle1 : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = r), (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ (Finset.Icc 0 (x / q)).image (fun k => k * q + r), (1 : ℝ) / (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n _ _; positivity
    have hinj : Set.InjOn (fun k : ℕ => k * q + r) (Finset.Icc 0 (x / q)) := by
      intro a _ b _ hab
      dsimp only at hab
      have hmul : a * q = b * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq hmul
    rw [Finset.sum_image hinj] at hle1
    have hsplit : Finset.Icc 0 (x / q) = insert 0 (Finset.Icc 1 (x / q)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      have : 0 ≤ x / q := Nat.zero_le _
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 (x / q) := by simp
    rw [hsplit, Finset.sum_insert hnotmem] at hle1
    have h0 : (1 : ℝ) / ((0 * q + r : ℕ) : ℝ) ≤ 1 := by
      simp only [zero_mul, zero_add]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      exact div_le_one_of_le₀ hr1 (by positivity)
    have hrest : ∑ k ∈ Finset.Icc 1 (x / q), (1 : ℝ) / ((k * q + r : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (x / q), (1 : ℝ) / ((k * q : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hpos : (0 : ℝ) < ((k * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega) hq
      have hle_nat : k * q ≤ k * q + r := Nat.le_add_right _ _
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle_nat)
    linarith

theorem S0435 : Collatz.S.S0435 := by
  classical
  intro hG A hA q r hq hr ε hε
  have hconst : ∀ n : ℕ, 0 < n → (A n ↔ A 1) := by
    intro n hn
    obtain ⟨k, hk⟩ := hG n hn
    rw [← hk]
    exact invariant_iter hA hn k
  by_cases h1 : A 1
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε)
    refine ⟨2 ^ N, fun x hx => ?_⟩
    have hsum1 : (∑ n ∈ Finset.Icc 1 x, if (A n ∧ n % q = r) then (1 : ℝ) / n else 0) = S q r x := by
      unfold S
      apply Finset.sum_congr rfl
      intro n hn
      have hAn : A n := (hconst n (Finset.mem_Icc.mp hn).1).mpr h1
      simp [hAn]
    have hsum2 : (∑ n ∈ Finset.Icc 1 x, if A n then (1 : ℝ) / n else 0) = H x := by
      unfold H
      apply Finset.sum_congr rfl
      intro n hn
      have hAn : A n := (hconst n (Finset.mem_Icc.mp hn).1).mpr h1
      simp [hAn]
    rw [hsum1, hsum2]
    have hS_lo : S q 0 x ≤ S q r x := S_ge_S_zero hq hr x
    have hS_hi : S q r x ≤ S q 0 x + 1 := S_le_S_zero_add_one hq hr x
    have hH_lo : (q : ℝ) * S q 0 x ≤ H x := by
      rw [← sum_S_eq_H hq x]
      calc (q : ℝ) * S q 0 x = ∑ _r' ∈ Finset.range q, S q 0 x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ r' ∈ Finset.range q, S q r' x := by
            apply Finset.sum_le_sum
            intro r' hr'
            exact S_ge_S_zero hq (Finset.mem_range.mp hr') x
    have hH_hi : H x ≤ (q : ℝ) * (S q 0 x + 1) := by
      rw [← sum_S_eq_H hq x]
      calc ∑ r' ∈ Finset.range q, S q r' x ≤ ∑ _r' ∈ Finset.range q, (S q 0 x + 1) := by
            apply Finset.sum_le_sum
            intro r' hr'
            exact S_le_S_zero_add_one hq (Finset.mem_range.mp hr') x
        _ = (q : ℝ) * (S q 0 x + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hHq_lo : S q 0 x ≤ (1 / (q : ℝ)) * H x := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_pos]
      linarith
    have hHq_hi : (1 / (q : ℝ)) * H x ≤ S q 0 x + 1 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hq_pos]
      linarith
    have habs : |S q r x - (1 / (q : ℝ)) * H x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hH_ge : 1 / ε ≤ H x := by
      have h2div : 2 / ε = 2 * (1 / ε) := by ring
      have h1' : 1 / ε ≤ (N : ℝ) / 2 := by linarith
      exact le_trans h1' (le_trans (H_pow_two N) (H_mono hx))
    have h1_le : 1 ≤ ε * H x := by
      have := mul_le_mul_of_nonneg_left hH_ge hε.le
      have hcancel : ε * (1 / ε) = 1 := by field_simp
      linarith
    exact le_trans habs h1_le
  · refine ⟨1, fun x _ => ?_⟩
    have hsum1 : (∑ n ∈ Finset.Icc 1 x, if (A n ∧ n % q = r) then (1 : ℝ) / n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hAn : ¬ A n := fun h => h1 ((hconst n (Finset.mem_Icc.mp hn).1).mp h)
      simp [hAn]
    have hsum2 : (∑ n ∈ Finset.Icc 1 x, if A n then (1 : ℝ) / n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hAn : ¬ A n := fun h => h1 ((hconst n (Finset.mem_Icc.mp hn).1).mp h)
      simp [hAn]
    rw [hsum1, hsum2, mul_zero, sub_zero, abs_zero]
    have hH_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    exact mul_nonneg hε.le hH_nonneg

end Collatz.P
