import Collatz.S.S0436

namespace Collatz.P

open scoped BigOperators
open Classical

private noncomputable def H (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / (n : ℝ)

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

private lemma dyadic_sum_le_one (k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) ≤ 1 := by
  have hle : ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) ≤
      ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hn.1)
  have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
    rw [Nat.card_Ico]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have heq : ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) = 1 := by field_simp
  linarith

private lemma fract_logb2_mem_Ico_iff {n k : ℕ} {a b : ℝ}
    (hk1 : 2 ^ k ≤ n) (hk2 : n < 2 ^ (k + 1)) :
    Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b ↔
      (2 : ℝ) ^ ((k : ℝ) + a) ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) + b) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (by omega : 0 < n)
  have hrpow : (2 : ℝ) ^ Real.logb 2 (n : ℝ) = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hle_k : (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2), hrpow, Real.rpow_natCast]
    exact_mod_cast hk1
  have hlt_k1 : Real.logb 2 (n : ℝ) < (k : ℝ) + 1 := by
    rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2), hrpow]
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl
    rw [hpow]
    exact_mod_cast hk2
  have hfloor : ⌊Real.logb 2 (n : ℝ)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hle_k, by exact_mod_cast hlt_k1⟩
  have hfract : Int.fract (Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) - (k : ℝ) := by
    unfold Int.fract
    rw [hfloor]
    simp
  rw [hfract, Set.mem_Ico]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · rw [← hrpow, Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
      linarith
    · rw [← hrpow, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
      linarith
  · rintro ⟨h1, h2⟩
    rw [← hrpow, Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at h1
    rw [← hrpow, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at h2
    constructor <;> linarith

private lemma density_bounds {A : ℕ → Prop} {d : ℝ}
    (hd : ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) - d * x| ≤ ε * x) :
    0 ≤ d ∧ d ≤ 1 := by
  classical
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨X, hX⟩ := hd ((-d) / 2) (by linarith)
    let x := max X 1
    have hx := hX x (le_max_left _ _)
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right X 1))
    have hc_nn : (0 : ℝ) ≤ (((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) := by positivity
    rw [abs_le] at hx
    nlinarith
  · by_contra hgt
    push Not at hgt
    obtain ⟨X, hX⟩ := hd ((d - 1) / 2) (by linarith)
    let x := max X 1
    have hx := hX x (le_max_left _ _)
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right X 1))
    have hc_le : (((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) ≤ (x : ℝ) := by
      have h1 : ((Finset.Icc 1 x).filter (fun n => A n)).card ≤ (Finset.Icc 1 x).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have h2 : x + 1 - 1 = x := by omega
      rw [h2] at h1
      exact_mod_cast h1
    rw [abs_le] at hx
    nlinarith

private lemma interval_count_bound {A : ℕ → Prop} {d δ : ℝ} {X : ℕ}
    (hX : ∀ x, X ≤ x → |(((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) - d * x| ≤ δ * x)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hδ : 0 < δ)
    {L R : ℝ} (hL_ge : (X : ℝ) + 2 ≤ L) (hLR : L ≤ R) :
    |(((Finset.Ico ⌈L⌉₊ ⌈R⌉₊).filter (fun n => A n)).card : ℝ) - d * (R - L)| ≤
      2 * δ * (R + 1) + 2 := by
  classical
  set a := ⌈L⌉₊
  set b := ⌈R⌉₊
  have ha_ge : L ≤ (a : ℝ) := Nat.le_ceil L
  have ha_lt : (a : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)
  have hb_ge : R ≤ (b : ℝ) := Nat.le_ceil R
  have hb_lt : (b : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R)
  have hab : a ≤ b := Nat.ceil_le.mpr (le_trans hLR hb_ge)
  have ha_pos : 1 ≤ a := by
    have : (1 : ℝ) < (a : ℝ) := by linarith
    exact_mod_cast this.le
  have ha1_ge_X : X ≤ a - 1 := by
    have : (X : ℝ) + 1 ≤ (a : ℝ) - 1 := by linarith
    have : (X : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub ha_pos]
      push_cast; linarith
    exact_mod_cast this
  have hb1_ge_X : X ≤ b - 1 := le_trans ha1_ge_X (Nat.sub_le_sub_right hab 1)
  have hsplit : Finset.Icc 1 (b - 1) = Finset.Icc 1 (a - 1) ∪ Finset.Ico a b := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2
    omega
  have hcard_eq :
      ((Finset.Icc 1 (b - 1)).filter (fun n => A n)).card =
      ((Finset.Icc 1 (a - 1)).filter (fun n => A n)).card +
      ((Finset.Ico a b).filter (fun n => A n)).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hdisj
  have hcard_R :
      (((Finset.Ico a b).filter (fun n => A n)).card : ℝ) =
      (((Finset.Icc 1 (b - 1)).filter (fun n => A n)).card : ℝ) -
      (((Finset.Icc 1 (a - 1)).filter (fun n => A n)).card : ℝ) := by
    have : (((Finset.Icc 1 (b - 1)).filter (fun n => A n)).card : ℝ) =
        (((Finset.Icc 1 (a - 1)).filter (fun n => A n)).card : ℝ) +
        (((Finset.Ico a b).filter (fun n => A n)).card : ℝ) := by exact_mod_cast hcard_eq
    linarith
  have hba : |(((Finset.Icc 1 (b - 1)).filter (fun n => A n)).card : ℝ) - d * ((b - 1 : ℕ) : ℝ)| ≤
      δ * ((b - 1 : ℕ) : ℝ) := hX (b - 1) hb1_ge_X
  have haa : |(((Finset.Icc 1 (a - 1)).filter (fun n => A n)).card : ℝ) - d * ((a - 1 : ℕ) : ℝ)| ≤
      δ * ((a - 1 : ℕ) : ℝ) := hX (a - 1) ha1_ge_X
  have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans ha_pos hab)]; simp
  have ha_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha_pos]; simp
  rw [hb_cast] at hba
  rw [ha_cast] at haa
  rw [abs_le] at hba haa ⊢
  constructor <;> nlinarith

private lemma exp_sub_one_le {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y - 1 ≤ y * (1 + 2 * y) := by
  have h1 : 1 - y ≤ Real.exp (-y) := by
    have := Real.add_one_le_exp (-y)
    linarith
  have hpos : 0 < 1 - y := by linarith
  have hmul : (1 - y) * Real.exp y ≤ 1 := by
    calc (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
      _ = Real.exp (-y + y) := (Real.exp_add (-y) y).symm
      _ = 1 := by simp
  have hpoly : 1 ≤ (1 - y) * (1 + y * (1 + 2 * y)) := by
    have : (1 - y) * (1 + y * (1 + 2 * y)) - 1 = y * y * (1 - 2 * y) := by ring
    nlinarith
  nlinarith

private lemma one_sub_exp_neg_ge {y : ℝ} (hy0 : 0 ≤ y) :
    y * (1 - y) ≤ 1 - Real.exp (-y) := by
  have h1 : 1 + y ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hmul : (1 + y) * Real.exp (-y) ≤ 1 := by
    calc (1 + y) * Real.exp (-y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y)).le
      _ = Real.exp (y + -y) := (Real.exp_add y (-y)).symm
      _ = 1 := by simp
  have hpoly : 1 ≤ (1 + y) * (1 - y * (1 - y)) := by
    have : (1 + y) * (1 - y * (1 - y)) - 1 = y * y * y := by ring
    nlinarith
  nlinarith

private lemma subinterval_bound {A : ℕ → Prop} {d δ η L0 L1 y : ℝ} {M X : ℕ}
    (hX : ∀ x, X ≤ x → |(((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) - d * x| ≤ δ * x)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hη : 0 < η) (hM_real_pos : (0 : ℝ) < (M : ℝ))
    (hδ_eq : δ = η / (24 * (M : ℝ)))
    (hL0_pos : 0 < L0) (hL0_ge_X : (X : ℝ) + 2 ≤ L0) (hL01 : L0 ≤ L1)
    (hL1_le : L1 + 1 ≤ 3 * L0) (hL0_ge_M : 12 * (M : ℝ) / η ≤ L0)
    (hy_pos : 0 < y) (hy_le_half : y ≤ 1 / 2) (hy_le_eta : y ≤ η / 6) (hy_le_1M : y ≤ 1 / (M : ℝ))
    (hratio : L1 = L0 * Real.exp y) :
    |(∑ n ∈ (Finset.Ico ⌈L0⌉₊ ⌈L1⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ)) - d * y| ≤
      η / (M : ℝ) := by
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hL1_pos : 0 < L1 := lt_of_lt_of_le hL0_pos hL01
  have hcnt := interval_count_bound hX hd0 hd1 hδ_pos hL0_ge_X hL01
  set Cj : ℝ := (((Finset.Ico ⌈L0⌉₊ ⌈L1⌉₊).filter (fun n => A n)).card : ℝ)
  set Sj : ℝ := ∑ n ∈ (Finset.Ico ⌈L0⌉₊ ⌈L1⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ)
  have hSj_le : Sj ≤ Cj / L0 := by
    calc Sj ≤ ∑ _n ∈ (Finset.Ico ⌈L0⌉₊ ⌈L1⌉₊).filter (fun n => A n), (1 : ℝ) / L0 := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn
          exact one_div_le_one_div_of_le hL0_pos (Nat.le_of_ceil_le hn.1.1)
      _ = Cj / L0 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hSj_ge : Cj / L1 ≤ Sj := by
    calc Cj / L1 =
          ∑ _n ∈ (Finset.Ico ⌈L0⌉₊ ⌈L1⌉₊).filter (fun n => A n), (1 : ℝ) / L1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ Sj := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hL0_pos (Nat.le_of_ceil_le hn.1.1)
          exact one_div_le_one_div_of_le hn_pos (Nat.lt_ceil.mp hn.1.2).le
  have herr : (2 * δ * (L1 + 1) + 2) / L0 ≤ η / (2 * (M : ℝ)) := by
    have h2 : 2 * δ * (L1 + 1) ≤ 6 * δ * L0 := by
      have := mul_le_mul_of_nonneg_left hL1_le (by positivity : 0 ≤ 2 * δ)
      linarith
    have h3 : 6 * δ = η / (4 * (M : ℝ)) := by
      rw [hδ_eq]; field_simp; ring
    have h4 : 2 / L0 ≤ η / (4 * (M : ℝ)) := by
      rw [div_le_div_iff₀ hL0_pos (by positivity)]
      have hM_mul : 12 * (M : ℝ) ≤ η * L0 := by
        have := mul_le_mul_of_nonneg_left hL0_ge_M hη.le
        have hc : η * (12 * (M : ℝ) / η) = 12 * (M : ℝ) := by field_simp
        linarith
      linarith
    rw [add_div]
    have h5 : 2 * δ * (L1 + 1) / L0 ≤ 6 * δ := by
      rw [div_le_iff₀ hL0_pos]; linarith
    have hhalf : η / (4 * (M : ℝ)) + η / (4 * (M : ℝ)) = η / (2 * (M : ℝ)) := by ring
    linarith
  have hdy : d * y ≤ 1 / (M : ℝ) := by
    calc d * y ≤ 1 * (1 / (M : ℝ)) := mul_le_mul hd1 hy_le_1M hy_pos.le zero_le_one
      _ = 1 / (M : ℝ) := one_mul _
  have hhalfM : η / (2 * (M : ℝ)) + η / (2 * (M : ℝ)) = η / (M : ℝ) := by ring
  have hupper : Sj - d * y ≤ η / (M : ℝ) := by
    rw [abs_le] at hcnt
    have hCj_le : Cj ≤ d * (L1 - L0) + (2 * δ * (L1 + 1) + 2) := by linarith
    have hdiv_le : Cj / L0 ≤ d * (Real.exp y - 1) + (2 * δ * (L1 + 1) + 2) / L0 := by
      have hmain : d * (L1 - L0) / L0 = d * (Real.exp y - 1) := by
        rw [hratio]; field_simp
      calc Cj / L0 ≤ (d * (L1 - L0) + (2 * δ * (L1 + 1) + 2)) / L0 :=
            div_le_div_of_nonneg_right hCj_le hL0_pos.le
        _ = d * (L1 - L0) / L0 + (2 * δ * (L1 + 1) + 2) / L0 := add_div _ _ _
        _ = d * (Real.exp y - 1) + (2 * δ * (L1 + 1) + 2) / L0 := by rw [hmain]
    have hexp_ub := exp_sub_one_le hy_pos.le hy_le_half
    have h2y2 : 2 * d * y * y ≤ η / (2 * (M : ℝ)) := by
      have hmul : 2 * (d * y) * y ≤ 2 * (1 / (M : ℝ)) * (η / 6) :=
        mul_le_mul (by linarith) hy_le_eta hy_pos.le (by positivity)
      have hsimp : 2 * (1 / (M : ℝ)) * (η / 6) = η / (3 * (M : ℝ)) := by ring
      have h32 : η / (3 * (M : ℝ)) ≤ η / (2 * (M : ℝ)) :=
        div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
      linarith
    have hd_exp : d * (Real.exp y - 1) ≤ d * y + 2 * d * y * y := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ub hd0
      have hring : d * (y * (1 + 2 * y)) = d * y + 2 * d * y * y := by ring
      linarith
    linarith
  have hlower : -(η / (M : ℝ)) ≤ Sj - d * y := by
    rw [abs_le] at hcnt
    have hCj_ge : d * (L1 - L0) - (2 * δ * (L1 + 1) + 2) ≤ Cj := by linarith
    have herr1 : (2 * δ * (L1 + 1) + 2) / L1 ≤ η / (2 * (M : ℝ)) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hL0_pos hL01) herr
    have hdiv_ge : d * (1 - Real.exp (-y)) - (2 * δ * (L1 + 1) + 2) / L1 ≤ Cj / L1 := by
      have hmain : d * (L1 - L0) / L1 = d * (1 - Real.exp (-y)) := by
        rw [hratio, Real.exp_neg]
        have hexp_pos : 0 < Real.exp y := Real.exp_pos y
        field_simp
      calc d * (1 - Real.exp (-y)) - (2 * δ * (L1 + 1) + 2) / L1
          = d * (L1 - L0) / L1 - (2 * δ * (L1 + 1) + 2) / L1 := by rw [hmain]
        _ = (d * (L1 - L0) - (2 * δ * (L1 + 1) + 2)) / L1 := (sub_div _ _ _).symm
        _ ≤ Cj / L1 := div_le_div_of_nonneg_right hCj_ge hL1_pos.le
    have hexp_lb := one_sub_exp_neg_ge hy_pos.le
    have hy2 : d * y * y ≤ η / (2 * (M : ℝ)) := by
      have hmul : (d * y) * y ≤ (1 / (M : ℝ)) * (η / 6) :=
        mul_le_mul hdy hy_le_eta hy_pos.le (by positivity)
      have hsimp : (1 / (M : ℝ)) * (η / 6) = η / (6 * (M : ℝ)) := by ring
      have h62 : η / (6 * (M : ℝ)) ≤ η / (2 * (M : ℝ)) :=
        div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
      linarith
    have hd_exp : d * y - d * y * y ≤ d * (1 - Real.exp (-y)) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_lb hd0
      have hring : d * (y * (1 - y)) = d * y - d * y * y := by ring
      linarith
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma block_approx {A : ℕ → Prop} {d : ℝ}
    (hd : ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) - d * x| ≤ ε * x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
      |(∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          if (A n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b) then (1 : ℝ) / n else 0)
        - d * (b - a) * Real.log 2| ≤ η := by
  classical
  obtain ⟨hd0, hd1⟩ := density_bounds hd
  by_cases heq_ab : a = b
  · subst heq_ab
    refine ⟨0, fun k _ => ?_⟩
    have hzero : (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        if (A n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a a) then (1 : ℝ) / n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      simp
    rw [hzero, sub_self, mul_zero, zero_mul, sub_zero, abs_zero]
    exact hη.le
  have hba_pos : 0 < b - a := by
    have : a < b := lt_of_le_of_ne hab heq_ab
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : Real.log 2 < 2 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact h2e
  -- Choose M : ℕ so that h = (b - a) / M satisfies y = h * log 2 ≤ min (1/2) (η / 6)
  obtain ⟨M0, hM0⟩ := exists_nat_ge (6 / η)
  let M : ℕ := max M0 2
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right M0 2)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right M0 2
  have hM_ge6 : 6 / η ≤ (M : ℝ) := le_trans hM0 (by exact_mod_cast le_max_left M0 2)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ := (b - a) / (M : ℝ)
  set y : ℝ := h * Real.log 2
  have hh_pos : 0 < h := div_pos hba_pos hM_real_pos
  have hy_pos : 0 < y := mul_pos hh_pos hlog2_pos
  have hy_le_half : y ≤ 1 / 2 := by
    have hba_le1 : b - a ≤ 1 := by linarith
    have hh_le : h ≤ 1 / 2 := by
      rw [div_le_iff₀ hM_real_pos]
      linarith
    nlinarith
  have hy_le_eta : y ≤ η / 6 := by
    have hba_le1 : b - a ≤ 1 := by linarith
    have hh_le : h ≤ η / 6 := by
      rw [div_le_iff₀ hM_real_pos]
      have h1 : 6 ≤ η * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left hM_ge6 hη.le
        have hc : η * (6 / η) = 6 := by field_simp
        linarith
      nlinarith
    nlinarith
  -- Choose δ = η / (24 * M)
  set δ : ℝ := η / (24 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨X, hX⟩ := hd δ hδ_pos
  -- Choose K0 so that 2^K0 ≥ max (X + 2) (12 * M / η)
  obtain ⟨K1, hK1⟩ := exists_nat_ge ((X : ℝ) + 2)
  obtain ⟨K2, hK2⟩ := exists_nat_ge (12 * (M : ℝ) / η)
  let K0 := max K1 K2 + 2
  refine ⟨K0, fun k hk => ?_⟩
  have h2k_ge : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast this
  have h2k_ge_X : (X : ℝ) + 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
    have hk1 : K1 ≤ k := by omega
    exact le_trans hK1 (le_trans (by exact_mod_cast hk1) h2k_ge)
  have h2k_ge_M : 12 * (M : ℝ) / η ≤ ((2 ^ k : ℕ) : ℝ) := by
    have hk2 : K2 ≤ k := by omega
    exact le_trans hK2 (le_trans (by exact_mod_cast hk2) h2k_ge)
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  -- Rewrite the block sum using fract_logb2_mem_Ico_iff
  have hsum_eq :
      (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        if (A n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b) then (1 : ℝ) / n else 0) =
      ∑ n ∈ (Finset.Ico ⌈(2 : ℝ) ^ ((k : ℝ) + a)⌉₊ ⌈(2 : ℝ) ^ ((k : ℝ) + b)⌉₊).filter (fun n => A n),
        (1 : ℝ) / (n : ℝ) := by
    rw [Finset.sum_filter]
    have hL_ge : ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + a) := by
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hR_le : (2 : ℝ) ^ ((k : ℝ) + b) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) + 1) := by
        rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        push_cast; rfl
      rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsub : Finset.Ico ⌈(2 : ℝ) ^ ((k : ℝ) + a)⌉₊ ⌈(2 : ℝ) ^ ((k : ℝ) + b)⌉₊ ⊆
        Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn ⊢
      constructor
      · have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := le_trans hL_ge (Nat.le_of_ceil_le hn.1)
        exact_mod_cast h1
      · have h2 : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) + b) := Nat.lt_ceil.mp hn.2
        have h3 : (n : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := lt_of_lt_of_le h2 hR_le
        exact_mod_cast h3
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro n hn
      have hn_dyad := hsub hn
      simp only [Finset.mem_Ico] at hn hn_dyad
      have hiff := fract_logb2_mem_Ico_iff (a := a) (b := b) hn_dyad.1 hn_dyad.2
      have hmem : (2 : ℝ) ^ ((k : ℝ) + a) ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) + b) :=
        ⟨Nat.le_of_ceil_le hn.1, Nat.lt_ceil.mp hn.2⟩
      have hfr : Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b := hiff.mpr hmem
      simp [hfr]
    · intro n hn hnot
      simp only [Finset.mem_Ico] at hn hnot
      have hiff := fract_logb2_mem_Ico_iff (a := a) (b := b) hn.1 hn.2
      have hnot_mem : ¬ ((2 : ℝ) ^ ((k : ℝ) + a) ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) + b)) := by
        rintro ⟨h1, h2⟩
        exact hnot ⟨Nat.ceil_le.mpr h1, Nat.lt_ceil.mpr h2⟩
      have hnot_fr : ¬ (Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b) := fun hf => hnot_mem (hiff.mp hf)
      simp [hnot_fr]
  rw [hsum_eq]
  -- Partition [⌈2^(k+a)⌉, ⌈2^(k+b)⌉) into M subintervals [⌈L_j⌉, ⌈L_{j+1}⌉)
  let L : ℕ → ℝ := fun j => (2 : ℝ) ^ ((k : ℝ) + a + (j : ℝ) * h)
  have hL_mono : ∀ j : ℕ, L j ≤ L (j + 1) := by
    intro j
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have hL_0 : L 0 = (2 : ℝ) ^ ((k : ℝ) + a) := by simp [L]
  have hL_M : L M = (2 : ℝ) ^ ((k : ℝ) + b) := by
    simp only [L, h]
    have hc : (M : ℝ) * ((b - a) / (M : ℝ)) = b - a := by field_simp
    rw [hc]
    congr 1; ring
  have hpart :
      ∑ n ∈ (Finset.Ico ⌈L 0⌉₊ ⌈L M⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ) =
      ∑ j ∈ Finset.range M,
        ∑ n ∈ (Finset.Ico ⌈L j⌉₊ ⌈L (j + 1)⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ) := by
    have haux : ∀ m : ℕ,
        ∑ n ∈ (Finset.Ico ⌈L 0⌉₊ ⌈L m⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ) =
        ∑ j ∈ Finset.range m,
          ∑ n ∈ (Finset.Ico ⌈L j⌉₊ ⌈L (j + 1)⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hle0m : ⌈L 0⌉₊ ≤ ⌈L m⌉₊ := by
          apply Nat.ceil_le.mpr
          have h0m : L 0 ≤ L m := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (0 : ℝ) ≤ (m : ℝ) * h := by positivity
            simp only [Nat.cast_zero, zero_mul, add_zero]
            linarith
          exact le_trans h0m (Nat.le_ceil _)
        have hlem1 : ⌈L m⌉₊ ≤ ⌈L (m + 1)⌉₊ :=
          Nat.ceil_le.mpr (le_trans (hL_mono m) (Nat.le_ceil _))
        have hu : Finset.Ico ⌈L 0⌉₊ ⌈L (m + 1)⌉₊ =
            Finset.Ico ⌈L 0⌉₊ ⌈L m⌉₊ ∪ Finset.Ico ⌈L m⌉₊ ⌈L (m + 1)⌉₊ := by
          ext n
          simp only [Finset.mem_Ico, Finset.mem_union]
          omega
        have hdj : Disjoint (Finset.Ico ⌈L 0⌉₊ ⌈L m⌉₊) (Finset.Ico ⌈L m⌉₊ ⌈L (m + 1)⌉₊) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Ico] at h1 h2
          omega
        rw [hu, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdj)]
    exact haux M
  rw [← hL_0, ← hL_M, hpart]
  -- Bound each subinterval j < M
  have hsub_bound : ∀ j ∈ Finset.range M,
      |((∑ n ∈ (Finset.Ico ⌈L j⌉₊ ⌈L (j + 1)⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ))
        - d * y)| ≤ η / (M : ℝ) := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hLj_pos : 0 < L j := Real.rpow_pos_of_pos (by norm_num) _
    have hLj1_pos : 0 < L (j + 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hLj_ge_2k : ((2 ^ k : ℕ) : ℝ) ≤ L j := by
      push_cast
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (0 : ℝ) ≤ (j : ℝ) * h := by positivity
      linarith
    have hLj1_le_2k1 : L (j + 1) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
      have hpow : 2 * ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one]
        push_cast; ring
      rw [hpow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
      have hmul : ((j + 1 : ℕ) : ℝ) * h ≤ b - a := by
        calc ((j + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hj1_le hh_pos.le
          _ = b - a := by field_simp
      linarith
    have hratio : L (j + 1) = L j * Real.exp y := by
      simp only [L]
      have hexp : Real.exp y = (2 : ℝ) ^ h := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hexp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hL1_le : L (j + 1) + 1 ≤ 3 * L j := by
      have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
      linarith
    have hy_le_1M : y ≤ 1 / (M : ℝ) := by
      have hba_le1 : b - a ≤ 1 := by linarith
      have hh1 : h ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right hba_le1 hM_real_pos.le
      calc y = h * Real.log 2 := rfl
        _ ≤ (1 / (M : ℝ)) * 1 := mul_le_mul hh1 hlog2_le hlog2_pos.le (by positivity)
        _ = 1 / (M : ℝ) := mul_one _
    exact subinterval_bound hX hd0 hd1 hη hM_real_pos rfl
      hLj_pos (le_trans h2k_ge_X hLj_ge_2k) (hL_mono j) hL1_le
      (le_trans h2k_ge_M hLj_ge_2k) hy_pos hy_le_half hy_le_eta hy_le_1M hratio
    -- Sum the M subinterval bounds
  have hM_dy : ∑ _j ∈ Finset.range M, d * y = d * (b - a) * Real.log 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [y, h]
    field_simp
  rw [← hM_dy, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range M,
        ((∑ n ∈ (Finset.Ico ⌈L j⌉₊ ⌈L (j + 1)⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ)) - d * y)|
      ≤ ∑ j ∈ Finset.range M,
        |(∑ n ∈ (Finset.Ico ⌈L j⌉₊ ⌈L (j + 1)⌉₊).filter (fun n => A n), (1 : ℝ) / (n : ℝ)) - d * y| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range M, η / (M : ℝ) := Finset.sum_le_sum hsub_bound
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem S0436 : Collatz.S.S0436 := by
  classical
  intro hnat A hA a b ha0 hab hb1 ε hε
  obtain ⟨d, hd⟩ := hnat A hA
  set η : ℝ := ε / 8
  have hη : 0 < η := by positivity
  obtain ⟨K1, hK1⟩ := block_approx hd ha0 hab hb1 hη
  obtain ⟨K2, hK2⟩ := block_approx hd (a := 0) (b := 1) le_rfl (by norm_num) le_rfl hη
  set K0 : ℕ := max K1 K2
  have hK1_le : K1 ≤ K0 := le_max_left _ _
  have hK2_le : K2 ≤ K0 := le_max_right _ _
  -- Prefix constant C0 = 2 * H (2^K0) + 2
  set C0 : ℝ := 2 * H (2 ^ K0) + 2
  have hC0_pos : 0 < C0 := by
    have : 0 ≤ H (2 ^ K0) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  obtain ⟨K3, hK3⟩ := exists_nat_ge (4 * C0 / ε)
  set Kmin : ℕ := max K0 K3 + 1
  refine ⟨2 ^ Kmin, fun x hx => ?_⟩
  -- Let K = Nat.log 2 x, so 2^K ≤ x < 2^(K+1) and K ≥ Kmin > K0
  set K : ℕ := Nat.log 2 x
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.one_le_pow Kmin 2 (by decide)) hx
  have hK_ge_min : Kmin ≤ K := by
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hx_pos.ne').mpr hx
  have hK0_le_K : K0 ≤ K := le_trans (le_trans (le_max_left K0 K3) (Nat.le_succ _)) hK_ge_min
  have h2K_le_x : 2 ^ K ≤ x := Nat.pow_log_le_self 2 hx_pos.ne'
  have hx_lt_2K1 : x < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  -- Decompose Icc 1 x = Ico 1 (2^K0) ∪ (⋃_{k ∈ Ico K0 K} Ico (2^k) (2^(k+1))) ∪ Icc (2^K) x
  have hdecomp : ∀ f : ℕ → ℝ,
      ∑ n ∈ Finset.Icc 1 x, f n =
      (∑ n ∈ Finset.Ico 1 (2 ^ K0), f n) +
      (∑ k ∈ Finset.Ico K0 K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n) +
      (∑ n ∈ Finset.Icc (2 ^ K) x, f n) := by
    intro f
    have hblocks : ∀ m : ℕ, K0 ≤ m →
        ∑ n ∈ Finset.Ico (2 ^ K0) (2 ^ m), f n =
        ∑ k ∈ Finset.Ico K0 m, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by
      intro m hm
      induction m with
      | zero =>
        have hK00 : K0 = 0 := by omega
        rw [hK00]; simp
      | succ m ih =>
        by_cases hkm : K0 ≤ m
        · have hu : Finset.Ico (2 ^ K0) (2 ^ (m + 1)) =
              Finset.Ico (2 ^ K0) (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_union]
            have h1 : 2 ^ K0 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hkm
            have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
            omega
          have hdj : Disjoint (Finset.Ico (2 ^ K0) (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
            rw [Finset.disjoint_left]; intro n h1 h2
            simp only [Finset.mem_Ico] at h1 h2; omega
          have hIco : Finset.Ico K0 (m + 1) = insert m (Finset.Ico K0 m) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotm : m ∉ Finset.Ico K0 m := by simp
          rw [hu, Finset.sum_union hdj, ih hkm, hIco, Finset.sum_insert hnotm, add_comm]
        · have hK0m : K0 = m + 1 := by omega
          rw [hK0m]; simp
    have hu1 : Finset.Icc 1 x = Finset.Ico 1 (2 ^ K) ∪ Finset.Icc (2 ^ K) x := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
      omega
    have hdj1 : Disjoint (Finset.Ico 1 (2 ^ K)) (Finset.Icc (2 ^ K) x) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Ico 1 (2 ^ K) = Finset.Ico 1 (2 ^ K0) ∪ Finset.Ico (2 ^ K0) (2 ^ K) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ K0 := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ K0 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK0_le_K
      omega
    have hdj2 : Disjoint (Finset.Ico 1 (2 ^ K0)) (Finset.Ico (2 ^ K0) (2 ^ K)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hu1, Finset.sum_union hdj1, hu2, Finset.sum_union hdj2, hblocks K hK0_le_K]
  set f1 : ℕ → ℝ := fun n =>
    if (A n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico a b) then (1 : ℝ) / n else 0
  set f2 : ℕ → ℝ := fun n => if A n then (1 : ℝ) / n else 0
  have hf_bound : ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n ∧ f n ≤ (1 : ℝ) / n) →
      |∑ n ∈ Finset.Ico 1 (2 ^ K0), f n| ≤ H (2 ^ K0) ∧
      |∑ n ∈ Finset.Icc (2 ^ K) x, f n| ≤ 1 := by
    intro f hf
    constructor
    · have hnn : 0 ≤ ∑ n ∈ Finset.Ico 1 (2 ^ K0), f n :=
        Finset.sum_nonneg (fun n _ => (hf n).1)
      rw [abs_of_nonneg hnn]
      calc ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K0), f n
          ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K0), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum (fun n _ => (hf n).2)
        _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ K0), (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn; simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
            · intro n _ _; positivity
    · have hnn : 0 ≤ ∑ n ∈ Finset.Icc (2 ^ K) x, f n :=
        Finset.sum_nonneg (fun n _ => (hf n).1)
      rw [abs_of_nonneg hnn]
      calc ∑ n ∈ Finset.Icc (2 ^ K : ℕ) x, f n
          ≤ ∑ n ∈ Finset.Icc (2 ^ K : ℕ) x, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum (fun n _ => (hf n).2)
        _ ≤ ∑ n ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn; simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
            · intro n _ _; positivity
        _ ≤ 1 := dyadic_sum_le_one K
  have hf1_b := hf_bound f1 (fun n => by
    simp only [f1]; split_ifs <;> constructor <;> first | exact le_rfl | positivity)
  have hf2_b := hf_bound f2 (fun n => by
    simp only [f2]; split_ifs <;> constructor <;> first | exact le_rfl | positivity)
  -- For each k ∈ Ico K0 K, bound |(∑ f1) - (b - a) * (∑ f2)| ≤ 2 * η
  have hblock_diff : ∀ k ∈ Finset.Ico K0 K,
      |(∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f1 n) -
        (b - a) * (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f2 n)| ≤ 2 * η := by
    intro k hk
    have hk_ge : K0 ≤ k := (Finset.mem_Ico.mp hk).1
    have hb1' := hK1 k (le_trans hK1_le hk_ge)
    have hb2' := hK2 k (le_trans hK2_le hk_ge)
    have hf2_eq :
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f2 n =
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          if (A n ∧ Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico (0 : ℝ) 1) then (1 : ℝ) / n else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      have hfr : Int.fract (Real.logb 2 (n : ℝ)) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      simp [f2, hfr]
    rw [← hf2_eq] at hb2'
    have hba0 : 0 ≤ b - a := by linarith
    have hba1 : b - a ≤ 1 := by linarith
    rw [abs_le] at hb1' hb2' ⊢
    constructor <;> nlinarith
  have hmid :
      |(∑ k ∈ Finset.Ico K0 K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f1 n) -
        (b - a) * (∑ k ∈ Finset.Ico K0 K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f2 n)| ≤
      (K : ℝ) * (2 * η) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Ico K0 K,
          ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f1 n) -
            (b - a) * (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f2 n))|
        ≤ ∑ k ∈ Finset.Ico K0 K,
          |(∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f1 n) -
            (b - a) * (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f2 n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico K0 K, (2 * η) := Finset.sum_le_sum hblock_diff
      _ = ((K - K0 : ℕ) : ℝ) * (2 * η) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 * η) := by
          have : ((K - K0 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K K0
          exact mul_le_mul_of_nonneg_right this (by positivity)
  -- Combine prefix, middle, tail
  have hmain_eq1 := hdecomp f1
  have hmain_eq2 := hdecomp f2
  have htotal :
      |(∑ n ∈ Finset.Icc 1 x, f1 n) - (b - a) * (∑ n ∈ Finset.Icc 1 x, f2 n)| ≤
      C0 + (K : ℝ) * (2 * η) := by
    rw [hmain_eq1, hmain_eq2]
    have hba0 : 0 ≤ b - a := by linarith
    have hba1 : b - a ≤ 1 := by linarith
    have hp1 := hf1_b.1
    have ht1 := hf1_b.2
    have hp2 := hf2_b.1
    have ht2 := hf2_b.2
    rw [abs_le] at hp1 ht1 hp2 ht2 hmid ⊢
    constructor <;> nlinarith
  -- Bound C0 + K * (2 * η) ≤ ε * H x
  have hC0_le : C0 ≤ (ε / 4) * (K : ℝ) := by
    have hK3_le_K : (K3 : ℝ) ≤ (K : ℝ) := by
      have : K3 ≤ K := le_trans (le_trans (le_max_right K0 K3) (Nat.le_succ _)) hK_ge_min
      exact_mod_cast this
    have h1 : 4 * C0 / ε ≤ (K : ℝ) := le_trans hK3 hK3_le_K
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    have hc : ε * (4 * C0 / ε) = 4 * C0 := by field_simp
    linarith
  have hHx_ge : (K : ℝ) / 2 ≤ H x := le_trans (H_pow_two K) (H_mono h2K_le_x)
  have hgoal : C0 + (K : ℝ) * (2 * η) ≤ ε * H x := by
    simp only [η]
    nlinarith
  exact le_trans htotal hgoal

end Collatz.P
