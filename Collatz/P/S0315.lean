import Collatz.S.S0315
import Collatz.P.S0158

/-!
# Equidistribution of T-invariant sets mod 2^k (S0315)

Unconditional proof of `Collatz.S.S0315`:
1. `k = 0`, `k = 1`, and the inductive reduction from even `r` to `r / 2` follow
   elementarily from `A (2 * m) ↔ A m` and `Collatz.P.S0158`.
2. For odd `r (mod 2^k0)` (`k0 ≥ 2`), fixing `N mod 2^k0` fixes the first
   `s = k0 - 1` Syracuse valuations `a_pre`, which shifts `offsetZMod` in
   `ZMod (3^(s + t))` by `3^t * 2^(-ps a_suf) * u(a_pre)`.
3. A twisted Syracuse character bound (via `S0019Aux.T4.b1` and `T4.R`) yields
   a prefix-conditioned oscillation bound extending `prop_1_14` / `t2_aD`,
   giving convergence of `logProb (win y) (A ∩ {n ≡ r mod 2^k0})` to `d / 2^(k0 - 1)`.
-/

namespace Collatz.P.S0315Aux

open Collatz
open Collatz.P.S0019Aux
open Collatz.P.S0158Aux
open Finset Real Filter
open scoped Classical Topology

noncomputable section

local macro:max "s19%" id:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `Collatz.P.S0019 (`Collatz.P.S0019Aux ++ id.getId))

/-! ## Section 1: Elementary parity & even-residue reduction -/

lemma harm_half_diff (A : ℕ → Prop) (x : ℕ) :
    |∑ n ∈ Icc 1 (x / 2), (if A n then (1 : ℝ) / n else 0)
        - ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)| ≤ 1 := by
  have hsub : Icc 1 (x / 2) ⊆ Icc 1 x := Icc_subset_Icc_right (Nat.div_le_self x 2)
  have hsplit : ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0) =
      ∑ n ∈ Icc 1 (x / 2), (if A n then (1 : ℝ) / n else 0) +
      ∑ n ∈ Icc (x / 2 + 1) x, (if A n then (1 : ℝ) / n else 0) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h1 : 1 ≤ x / 2 + 1 := by omega
      have h2 : x / 2 + 1 ≤ x + 1 := by omega
      have hI := sum_Ico_consecutive (fun n : ℕ => if A n then (1 : ℝ) / n else 0) h1 h2
      rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
          ← Ico_add_one_right_eq_Icc]
      exact hI.symm
  rw [hsplit, sub_add_cancel_left, abs_neg]
  have hnn : 0 ≤ ∑ n ∈ Icc (x / 2 + 1) x, (if A n then (1 : ℝ) / n else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> positivity
  rw [abs_of_nonneg hnn]
  have hle : ∑ n ∈ Icc (x / 2 + 1) x, (if A n then (1 : ℝ) / n else 0) ≤
      ∑ _n ∈ Icc (x / 2 + 1) x, ((x / 2 + 1 : ℕ) : ℝ)⁻¹ := by
    refine sum_le_sum fun n hn => ?_
    have hn1 : x / 2 + 1 ≤ n := (mem_Icc.mp hn).1
    split_ifs
    · rw [one_div]
      exact inv_anti₀ (by positivity) (Nat.cast_le.mpr hn1)
    · positivity
  refine hle.trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hcard : x + 1 - (x / 2 + 1) ≤ x / 2 + 1 := by omega
  calc
    ((x + 1 - (x / 2 + 1) : ℕ) : ℝ) * ((x / 2 + 1 : ℕ) : ℝ)⁻¹
        ≤ ((x / 2 + 1 : ℕ) : ℝ) * ((x / 2 + 1 : ℕ) : ℝ)⁻¹ := by
          gcongr
    _ = 1 := mul_inv_cancel₀ (by positivity)

lemma even_split (A : ℕ → Prop) (hA : ∀ n, 0 < n → (A n ↔ A (T n))) (k r x : ℕ) :
    ∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ (k + 1) = 2 * r) then (1 : ℝ) / n else 0) =
      (1 / 2 : ℝ) * ∑ m ∈ Icc 1 (x / 2), (if (A m ∧ m % 2 ^ k = r) then (1 : ℝ) / m else 0) := by
  rw [mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have hT : T (2 * m) = m := by simp [T]
      exact (hA (2 * m) (by omega)).mpr (by rw [hT]; exact hm.2.1)
    · rw [pow_succ', Nat.mul_mod_mul_left, hm.2.2]
  · intro m₁ _ m₂ _ h
    omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have h2 : n % 2 = 0 := by
      have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
      have hm2 := Nat.mod_mod_of_dvd n hd
      rw [hn.2.2] at hm2
      omega
    refine ⟨n / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
    · have hT : T n = n / 2 := by unfold T; simp [h2]
      have hAn := (hA n hn.1.1).mp hn.2.1
      rwa [hT] at hAn
    · have hn2 : n = 2 * (n / 2) := by omega
      have hmod := hn.2.2
      rw [hn2, pow_succ', Nat.mul_mod_mul_left] at hmod
      omega
  · intro m _
    push_cast
    ring

lemma S0315_k0 (A : ℕ → Prop) (r : ℕ) (hr : r < 2 ^ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 0 = r) then (1 : ℝ) / n else 0))
          - (1 / (2 : ℝ) ^ 0) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
        ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
  have hr0 : r = 0 := by omega
  subst hr0
  refine ⟨0, fun x _ => ?_⟩
  simp only [pow_zero, Nat.mod_one, and_true, div_one, one_mul, sub_self, abs_zero]
  exact mul_nonneg hε.le (sum_nonneg fun _ _ => by positivity)

lemma S0315_k1 (A : ℕ → Prop) (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    (r : ℕ) (hr : r < 2 ^ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 1 = r) then (1 : ℝ) / n else 0))
          - (1 / (2 : ℝ) ^ 1) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
        ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
  obtain ⟨X, hX⟩ := weight_grows (1 / ε)
  refine ⟨max X 1, fun x hx => ?_⟩
  have hxX : X ≤ x := (le_max_left X 1).trans hx
  have hsum : 1 ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
    have hg := (div_le_iff₀ hε).mp (hX x hxX)
    simpa only [wt, one_div, mul_comm] using hg
  have heven : |∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 1 = 0) then (1 : ℝ) / n else 0)
      - (1 / 2 : ℝ) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)| ≤ 1 / 2 := by
    have hsp := even_split A hA 0 0 x
    simp only [pow_zero, Nat.mod_one, and_true, mul_zero] at hsp
    rw [hsp, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [harm_half_diff A x]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp only [pow_one]
    exact heven.trans (by linarith)
  · have hpart : ∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 1 = 1) then (1 : ℝ) / n else 0) +
        ∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 1 = 0) then (1 : ℝ) / n else 0) =
        ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hAn : A n <;> by_cases hn2 : n % 2 = 0 <;> simp [hAn, hn2, show n % 2 = 1 ↔ ¬ n % 2 = 0 by omega]
    have heq : ∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 1 = 1) then (1 : ℝ) / n else 0)
        - (1 / (2 : ℝ) ^ 1) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0) =
        -(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ 1 = 0) then (1 : ℝ) / n else 0)
        - (1 / 2 : ℝ) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)) := by
      simp only [pow_one]
      linarith [hpart]
    rw [heq, abs_neg]
    exact heven.trans (by linarith)

lemma reduce_to_odd
    (hodd : ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
      ∀ k r : ℕ, 2 ≤ k → r < 2 ^ k → r % 2 = 1 → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
        |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0))
            - (1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
          ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n) :
    Collatz.S.S0315 := by
  intro A hA k
  induction k with
  | zero => exact S0315_k0 A
  | succ k ih =>
    intro r hr ε hε
    by_cases hk0 : k = 0
    · subst hk0; exact S0315_k1 A hA r hr ε hε
    · by_cases hr2 : r % 2 = 1
      · exact hodd A hA (k + 1) r (by omega) hr hr2 ε hε
      · have hr_even : r = 2 * (r / 2) := by omega
        obtain ⟨X₁, hX₁⟩ := ih (r / 2) (by rw [pow_succ'] at hr; omega) (ε / 2) (by positivity)
        obtain ⟨X₂, hX₂⟩ := weight_grows (1 / (ε / 2))
        refine ⟨max (2 * X₁) X₂, fun x hx => ?_⟩
        have hx1 : X₁ ≤ x / 2 := by have := le_max_left (2 * X₁) X₂; omega
        have hx2 : X₂ ≤ x := (le_max_right (2 * X₁) X₂).trans hx
        have h1 := hX₁ (x / 2) hx1
        have h2 : 1 ≤ (ε / 2) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
          have hg := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp (hX₂ x hx2)
          simpa only [wt, one_div, mul_comm] using hg
        have hmono : ∑ n ∈ Icc 1 (x / 2), (1 : ℝ) / n ≤ ∑ n ∈ Icc 1 x, (1 : ℝ) / n :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self x 2))
            (fun _ _ _ => by positivity)
        have hsp : ∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ (k + 1) = r) then (1 : ℝ) / n else 0) =
            (1 / 2 : ℝ) * ∑ m ∈ Icc 1 (x / 2), (if (A m ∧ m % 2 ^ k = r / 2) then (1 : ℝ) / m else 0) := by
          conv_lhs => rw [hr_even]
          exact even_split A hA k (r / 2) x
        rw [hsp]
        have hpow : (1 / (2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ k) := by
          rw [pow_succ']; ring
        rw [hpow]
        set S_half := ∑ m ∈ Icc 1 (x / 2), (if (A m ∧ m % 2 ^ k = r / 2) then (1 : ℝ) / m else 0)
        set A_half := ∑ m ∈ Icc 1 (x / 2), (if A m then (1 : ℝ) / m else 0)
        set A_full := ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)
        have hA_diff := harm_half_diff A x
        have heq : (1 / 2 : ℝ) * S_half - (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ k) * A_full =
            (1 / 2 : ℝ) * (S_half - (1 / (2 : ℝ) ^ k) * A_half) +
            (1 / (2 : ℝ) ^ (k + 1)) * (A_half - A_full) := by
          rw [hpow]; ring
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1))]
        have hbound1 : (1 / 2 : ℝ) * |S_half - (1 / (2 : ℝ) ^ k) * A_half| ≤
            (ε / 4) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
          calc
            (1 / 2 : ℝ) * |S_half - (1 / (2 : ℝ) ^ k) * A_half|
                ≤ (1 / 2 : ℝ) * ((ε / 2) * ∑ m ∈ Icc 1 (x / 2), (1 : ℝ) / m) := by gcongr
            _ ≤ (1 / 2 : ℝ) * ((ε / 2) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n) := by gcongr
            _ = (ε / 4) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by ring
        have hbound2 : (1 / (2 : ℝ) ^ (k + 1)) * |A_half - A_full| ≤
            (ε / 2) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
          have hp2 : (1 / (2 : ℝ) ^ (k + 1)) ≤ 1 := by
            rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          calc
            (1 / (2 : ℝ) ^ (k + 1)) * |A_half - A_full| ≤ 1 * 1 := mul_le_mul hp2 hA_diff (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
            _ ≤ (ε / 2) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := h2
        linarith


/-! ## Section 2: Twisted Syracuse character bound -/

section TwistChar

lemma wPascal_nn (b : ℕ) : 0 ≤ wPascal b := by
  unfold wPascal; split_ifs with hb
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (by positivity)

def tc_twist (n : ℕ) (X : ZMod (3 ^ n)) (b l m : ℕ) (Φ : ℕ → ℂ) : ℂ :=
  E_geom2C m (fun a =>
    ZMod.stdAddChar (-(X * ∑ r : Fin m, T4.zt n (b + r.1) (l + psum a (r.1 + 1)))) * Φ (l + psum a m))

lemma tc_twist_le (n : ℕ) (X : ZMod (3 ^ n)) (r : ℕ) (hr : r ≤ 1)
    (Φ : ℕ → ℂ) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ∀ (k j l : ℕ), ‖tc_twist n X (2 * j) l (2 * k + r) Φ‖ ≤ T4.R n X k j (l : ℤ)
  | 0, j, l => by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero, tc_twist, E_geom2C, T4.R, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
      exact hΦ l
    · simp only [tc_twist, E_geom2C, T4.R]
      have hn : ∀ a : ℕ, ‖(wG2 a : ℂ) * (ZMod.stdAddChar (-(X * ∑ i : Fin 1, T4.zt n (2 * j + i.1)
          (l + psum (Fin.cons a Fin.elim0) (i.1 + 1)))) *
          Φ (l + psum (Fin.cons a Fin.elim0) 1))‖ ≤ wG2 a := by
        intro a
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold wG2; split_ifs <;> positivity),
            T4.ns, one_mul]
        exact mul_le_of_le_one_right (by unfold wG2; split_ifs <;> positivity) (hΦ _)
      have hs : Summable (fun a : ℕ => ‖(wG2 a : ℂ) * (ZMod.stdAddChar (-(X * ∑ i : Fin 1, T4.zt n (2 * j + i.1)
          (l + psum (Fin.cons a Fin.elim0) (i.1 + 1)))) *
          Φ (l + psum (Fin.cons a Fin.elim0) (2 * 0 + 1)))‖) :=
        T4.bD.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => by simpa only [Nat.mul_zero, Nat.zero_add] using hn a)
      exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun a => by simpa only [Nat.mul_zero, Nat.zero_add] using hn a) T4.bD).trans_eq T4.bA)
  | k + 1, j, l => by
    set m := 2 * k + r
    have hm2 : 2 * (k + 1) + r = m + 2 := by omega
    rw [hm2]
    unfold tc_twist T4.R
    rw [E_geom2C]; simp only [E_geom2C]
    let s : ℕ → ℂ := fun a => ZMod.stdAddChar (-(X * T4.zt n (2 * j) (l + a)))
    let F : ℕ → ℕ → ℂ := fun c f =>
      s c * ZMod.stdAddChar (-(X * T4.zt n (2 * j + 1) (l + (c + f)))) *
        tc_twist n X (2 * (j + 1)) (l + (c + f)) m Φ
    have hF_eq : ∀ c f : ℕ,
        E_geom2C m (fun g =>
          ZMod.stdAddChar (-(X * ∑ i : Fin (m + 2), T4.zt n (2 * j + i.1)
            (l + psum (Fin.cons c (Fin.cons f g)) (i.1 + 1)))) *
          Φ (l + psum (Fin.cons c (Fin.cons f g)) (m + 2))) = F c f := by
      intro c f
      have ht : ∀ g : Fin m → ℕ,
          ZMod.stdAddChar (-(X * ∑ i : Fin (m + 2), T4.zt n (2 * j + i.1)
            (l + psum (Fin.cons c (Fin.cons f g)) (i.1 + 1)))) *
          Φ (l + psum (Fin.cons c (Fin.cons f g)) (m + 2)) =
          (s c * ZMod.stdAddChar (-(X * T4.zt n (2 * j + 1) (l + (c + f))))) *
          (ZMod.stdAddChar (-(X * ∑ i : Fin m, T4.zt n (2 * (j + 1) + i.1)
            (l + (c + f) + psum g (i.1 + 1)))) * Φ (l + (c + f) + psum g m)) := by
        intro g
        have h1 : psum (Fin.cons c (Fin.cons f g)) 1 = c := by simp [T4.bY, T4.bX]
        have h2 : psum (Fin.cons c (Fin.cons f g)) 2 = c + f := by simp [T4.bY, T4.bX]
        have hm_eq : l + psum (Fin.cons c (Fin.cons f g)) (m + 2) = l + (c + f) + psum g m := by
          rw [T4.bY, T4.bY]; ring
        have hsum : ∑ i : Fin (m + 2), T4.zt n (2 * j + i.1)
            (l + psum (Fin.cons c (Fin.cons f g)) (i.1 + 1)) =
            T4.zt n (2 * j) (l + c) + T4.zt n (2 * j + 1) (l + (c + f)) +
            ∑ i : Fin m, T4.zt n (2 * (j + 1) + i.1) (l + (c + f) + psum g (i.1 + 1)) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, h1, h2]
          rw [← add_assoc]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show 2 * j + (i.1 + 1 + 1) = 2 * (j + 1) + i.1 by omega,
              show psum (Fin.cons c (Fin.cons f g)) (i.1 + 1 + 1 + 1) = c + f + psum g (i.1 + 1) by
                rw [T4.bY, T4.bY]; ring,
              show l + (c + f + psum g (i.1 + 1)) = l + (c + f) + psum g (i.1 + 1) by omega]
        rw [hsum, mul_add, mul_add, neg_add, neg_add, AddChar.map_add_eq_mul,
            AddChar.map_add_eq_mul, hm_eq]
        dsimp only [s]
        ring
      simp_rw [ht, T4.bZ]; rfl
    simp_rw [hF_eq]
    let G : ℕ → ℝ := fun b =>
      (if b = 3 ∧ T4.W n X j ((l : ℤ) + 3) then Real.exp (-T4.dl) else 1) *
        T4.R n X k (j + 1) ((l : ℤ) + (b : ℤ))
    have hE : ∀ b, ‖tc_twist n X (2 * (j + 1)) (l + b) m Φ‖ ≤
        T4.R n X k (j + 1) ((l : ℤ) + (b : ℤ)) := fun b => by
      simpa only [Nat.cast_add] using tc_twist_le n X r hr Φ hΦ k (j + 1) (l + b)
    refine (T4.b0 (F := F) (G := G) ?_ ?_ ?_ ?_).trans_eq ?_
    · intro c f
      dsimp only [F, s]
      rw [norm_mul, norm_mul, T4.ns, T4.ns, one_mul, one_mul]
      exact (hE (c + f)).trans (T4.bU n X k (j + 1) _).2
    · intro b
      dsimp only [G]
      exact mul_nonneg (by split_ifs <;> positivity) (T4.bU n X k (j + 1) _).1
    · intro b
      dsimp only [G]
      have hU := T4.bU n X k (j + 1) ((l : ℤ) + (b : ℤ))
      refine mul_le_one₀ ?_ hU.1 hU.2
      split_ifs
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold T4.dl; positivity))
      · exact le_rfl
    · intro b hb
      have h4 : ∑ c ∈ Ico 1 b, ((2⁻¹ ^ b : ℝ) : ℂ) * F c (b - c) =
          (((2⁻¹ ^ b : ℝ) : ℂ) * ∑ c ∈ Ico 1 b, s c) *
            (ZMod.stdAddChar (-(X * T4.zt n (2 * j + 1) (l + b))) *
              tc_twist n X (2 * (j + 1)) (l + b) m Φ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [mem_Ico] at hc
        dsimp only [F]
        rw [show c + (b - c) = b by omega]
        ring
      rw [h4, norm_mul, norm_mul, norm_mul, T4.ns, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      by_cases hN : b = 3 ∧ T4.W n X j ((l : ℤ) + 3)
      · rcases hN with ⟨rfl, hw⟩
        rw [show Ico 1 3 = {1, 2} by ext x; simp; omega, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
        set h : ZMod (3 ^ n) := X * (3 : ZMod (3 ^ n)) ^ (2 * j) * T4.z2 n (1 - ((l : ℤ) + 3))
        have h0 : -(X * T4.zt n (2 * j) (l + 1)) = -(X * T4.zt n (2 * j) (l + 2)) + (-h) := by
          have h6 : T4.z2 n (1 - ((l : ℤ) + 3)) = ((2 : ZMod (3 ^ n))⁻¹) ^ (l + 2) := by
            rw [show 1 - ((l : ℤ) + 3) = -((l + 2 : ℕ) : ℤ) by push_cast; ring]
            simp only [T4.z2, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, T4.bH]
          have hi : ((2 : ZMod (3 ^ n))⁻¹) ^ (l + 1) = 2 * ((2 : ZMod (3 ^ n))⁻¹) ^ (l + 2) := by
            have h2i : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 := by
              simpa [T4.bH] using ZMod.mul_inv_of_unit (2 : ZMod (3 ^ n)) ⟨T4.u2 n, T4.bG n⟩
            calc
              ((2 : ZMod (3 ^ n))⁻¹) ^ (l + 1) = ((2 : ZMod (3 ^ n))⁻¹) ^ (l + 1) * (2 * 2⁻¹) := by rw [h2i, mul_one]
              _ = 2 * (((2 : ZMod (3 ^ n))⁻¹) ^ (l + 1) * 2⁻¹) := by ring
              _ = 2 * ((2 : ZMod (3 ^ n))⁻¹) ^ (l + 2) := by rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]; ring
          dsimp only [h, T4.zt]
          rw [h6, hi]
          ring
        have h5 : ‖s 1 + s 2‖ = ‖1 + ZMod.stdAddChar h‖ := by
          dsimp only [s]
          rw [h0, AddChar.map_add_eq_mul]
          have heq : ZMod.stdAddChar (-(X * T4.zt n (2 * j) (l + 2))) * ZMod.stdAddChar (-h) +
              ZMod.stdAddChar (-(X * T4.zt n (2 * j) (l + 2))) =
              ZMod.stdAddChar (-(X * T4.zt n (2 * j) (l + 2))) * ZMod.stdAddChar (-h) * (1 + ZMod.stdAddChar h) := by
            have hhh : ZMod.stdAddChar (-h) * ZMod.stdAddChar h = 1 := by
              rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
            rw [mul_add, mul_one, mul_assoc, hhh, mul_one]
          rw [heq, norm_mul, norm_mul, T4.ns, T4.ns, one_mul, one_mul]
        rw [h5]
        have hL := T4.bT h hw.2
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at hL
        have h3 : 2⁻¹ ^ 3 * ‖1 + ZMod.stdAddChar h‖ ≤ wPascal 3 * Real.exp (-T4.dl) := by
          have hw3 : wPascal 3 = 2⁻¹ ^ 2 := by unfold wPascal; norm_num
          rw [hw3]
          linarith
        dsimp only [G]
        rw [if_pos ⟨rfl, hw⟩, ← mul_assoc]
        exact mul_le_mul h3 (hE 3) (norm_nonneg _) (by unfold wPascal; positivity)
      · have h3 : ‖∑ c ∈ Ico 1 b, s c‖ ≤ ((b - 1 : ℕ) : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          simp only [s, T4.ns, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact le_rfl
        have hG : G b = T4.R n X k (j + 1) ((l : ℤ) + (b : ℤ)) := by
          dsimp only [G]; simp [hN]
        rw [hG]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (hE b) (norm_nonneg _)
          (by positivity)).trans_eq ?_
        unfold wPascal
        rw [if_neg (by omega : ¬ b < 2)]
        push_cast [show 1 ≤ b by omega]
        ring
    · congr 1; ext b; dsimp only [G]; rw [mul_assoc]

lemma R_step_le (n : ℕ) (X : ZMod (3 ^ n)) (k j : ℕ) (l : ℤ) :
    Real.exp (-T4.dl) * T4.R n X k j l ≤ T4.R n X (k + 1) j l := by
  induction k generalizing j l with
  | zero =>
    simp only [T4.R, mul_one]
    have h1 : ∀ b : ℕ, wPascal b * Real.exp (-T4.dl) ≤
        wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) := by
      intro b
      refine mul_le_mul_of_nonneg_left ?_ (wPascal_nn b)
      split_ifs
      · exact le_rfl
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold T4.dl; positivity))
    have hs1 : Summable (fun b : ℕ => wPascal b * Real.exp (-T4.dl)) := T4.bE.mul_right _
    have hs2 : Summable (fun b : ℕ =>
        wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1)) := by
      refine T4.bE.of_norm_bounded (fun b => ?_)
      rw [norm_mul, Real.norm_of_nonneg (wPascal_nn b),
          Real.norm_of_nonneg (by split_ifs <;> [exact (Real.exp_pos _).le; exact zero_le_one])]
      refine mul_le_of_le_one_right (wPascal_nn b) ?_
      split_ifs
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold T4.dl; positivity))
      · exact le_rfl
    calc
      Real.exp (-T4.dl) = (∑' b : ℕ, wPascal b) * Real.exp (-T4.dl) := by rw [T4.bB, one_mul]
      _ = ∑' b : ℕ, wPascal b * Real.exp (-T4.dl) := (tsum_mul_right).symm
      _ ≤ ∑' b : ℕ, wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) :=
          hs1.tsum_le_tsum h1 hs2
  | succ k ih =>
    simp only [T4.R]
    have h1 : ∀ b : ℕ, Real.exp (-T4.dl) *
        (wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
          T4.R n X k (j + 1) (l + (b : ℤ))) ≤
        wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
          T4.R n X (k + 1) (j + 1) (l + (b : ℤ)) := by
      intro b
      rw [show Real.exp (-T4.dl) * (wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
          T4.R n X k (j + 1) (l + (b : ℤ))) =
          (wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1)) *
          (Real.exp (-T4.dl) * T4.R n X k (j + 1) (l + (b : ℤ))) by ring]
      exact mul_le_mul_of_nonneg_left (ih (j + 1) (l + (b : ℤ)))
        (mul_nonneg (wPascal_nn b) (by split_ifs <;> positivity))
    have hsum : ∀ m : ℕ, Summable (fun b : ℕ =>
        wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
          T4.R n X m (j + 1) (l + (b : ℤ))) := fun m => by
      refine T4.bE.of_norm_bounded (fun b => ?_)
      have hU := T4.bU n X m (j + 1) (l + (b : ℤ))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (wPascal_nn b),
          Real.norm_of_nonneg (by split_ifs <;> [exact (Real.exp_pos _).le; exact zero_le_one]), Real.norm_of_nonneg hU.1]
      refine mul_le_of_le_one_right (mul_nonneg (wPascal_nn b)
        (by split_ifs <;> positivity)) hU.2 |>.trans ?_
      refine mul_le_of_le_one_right (wPascal_nn b) ?_
      split_ifs
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold T4.dl; positivity))
      · exact le_rfl
    calc
      Real.exp (-T4.dl) * ∑' b : ℕ, wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
          T4.R n X k (j + 1) (l + (b : ℤ))
          = ∑' b : ℕ, Real.exp (-T4.dl) * (wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
              T4.R n X k (j + 1) (l + (b : ℤ))) := (tsum_mul_left).symm
      _ ≤ ∑' b : ℕ, wPascal b * (if b = 3 ∧ T4.W n X j (l + 3) then Real.exp (-T4.dl) else 1) *
            T4.R n X (k + 1) (j + 1) (l + (b : ℤ)) :=
          ((hsum k).mul_left _).tsum_le_tsum h1 (hsum (k + 1))

lemma R_diff_le (n : ℕ) (X : ZMod (3 ^ n)) (k m : ℕ) (hk : k ≤ m) :
    T4.R n X k 0 0 ≤ Real.exp (T4.dl * ((m - k : ℕ) : ℝ)) * T4.R n X m 0 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := R_step_le n X (k + d) 0 0
    have h2 : T4.R n X (k + d) 0 0 ≤ Real.exp T4.dl * T4.R n X (k + d + 1) 0 0 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos T4.dl).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    calc
      T4.R n X k 0 0 ≤ Real.exp (T4.dl * (d : ℝ)) * T4.R n X (k + d) 0 0 := ih (Nat.le_add_right k d)
      _ ≤ Real.exp (T4.dl * (d : ℝ)) * (Real.exp T4.dl * T4.R n X (k + d + 1) 0 0) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (T4.dl * ((d + 1 : ℕ) : ℝ)) * T4.R n X (k + (d + 1)) 0 0 := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring

lemma R_half_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ X : ZMod (3 ^ n), ¬ (3 ∣ X.val) →
      T4.R n X (n / 2) 0 0 ≤ C * (n : ℝ) ^ (-A) := by
  set b := max A 1
  have hb1 : 1 ≤ b := le_max_right A 1
  have hbp : 0 < b := by positivity
  have hAb : A ≤ b := le_max_left A 1
  obtain ⟨g, hg3, hf, hQm⟩ := T4.ea hb1
  have hgp : 0 < g := by omega
  refine ⟨(3 * (g : ℝ)) ^ b * Real.exp 1, by positivity, fun n hn X hX => ?_⟩
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hng : n < 2 * g
  · have h1 : T4.R n X (n / 2) 0 0 ≤ 1 := (T4.bU n X (n / 2) 0 0).2
    have h2 : (1 : ℝ) ≤ (3 * (g : ℝ)) ^ b * (n : ℝ) ^ (-b) := by
      rw [Real.rpow_neg hnp.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hnp.le]
      exact Real.one_le_rpow ((one_le_div hnp).mpr (by exact_mod_cast (by omega : n ≤ 3 * g))) hbp.le
    have h3 : (3 * (g : ℝ)) ^ b * (n : ℝ) ^ (-b) ≤ (3 * (g : ℝ)) ^ b * Real.exp 1 * (n : ℝ) ^ (-A) := by
      have h4 : (n : ℝ) ^ (-b) ≤ (n : ℝ) ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      calc
        (3 * (g : ℝ)) ^ b * (n : ℝ) ^ (-b)
            ≤ (3 * (g : ℝ)) ^ b * Real.exp 1 * (n : ℝ) ^ (-b) := by
              have : (3 * (g : ℝ)) ^ b ≤ (3 * (g : ℝ)) ^ b * Real.exp 1 :=
                le_mul_of_one_le_right (by positivity) he1
              gcongr
        _ ≤ (3 * (g : ℝ)) ^ b * Real.exp 1 * (n : ℝ) ^ (-A) := by gcongr
    exact h1.trans (h2.trans h3)
  · push Not at hng
    set m := n / 2
    have hm_ge : g ≤ m := by omega
    have hm3 : 3 ≤ m := by omega
    have hmp : (0 : ℝ) < m := by positivity
    have hfc := hf m hm_ge
    have hdl_le : T4.dl ≤ 1 / 4 := by
      unfold T4.dl T4.ep
      have he_le : Real.exp (-30000) ≤ 1 / 2 := by
        calc
          Real.exp (-30000) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
          _ = 1 / 2 := by norm_num
      have he_nn : 0 ≤ Real.exp (-30000) := (Real.exp_pos _).le
      nlinarith
    have hc10 : 2 * b * Real.log (m : ℝ) / (m : ℝ) ≤ 1 / 10 := by linarith
    have hR := T4.dF (n := n) (X := X) hbp hm3 (j := 0) (j0 := 0) (k := m) (m0 := m)
      (by omega) (by omega) le_rfl (by omega) hc10 0
    simp only [Nat.sub_zero] at hR
    have hQm_le := hQm hX m le_rfl
    have hQm_nn : 0 ≤ T4.Qm n X b m := le_trans (by norm_num) (T4.dA n X hbp m)
    have h21 : 20 * (2 * b * Real.log (m : ℝ) / (m : ℝ)) ≤ 1 := by linarith
    have hR2 : T4.R n X m 0 0 ≤ (m : ℝ) ^ (-b) * T4.Qm n X b m * Real.exp 1 := by
      refine hR.trans ?_
      have hexp : Real.exp (2 * b * Real.log ↑m / ↑m * ((0 : ℕ) : ℝ) + 20 * (2 * b * Real.log ↑m / ↑m)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by simp only [Nat.cast_zero, mul_zero, zero_add]; linarith)
      gcongr
    have hm_pow : (m : ℝ) ^ (-b) ≤ (3 : ℝ) ^ b * (n : ℝ) ^ (-b) := by
      rw [Real.rpow_neg hmp.le, Real.rpow_neg hnp.le, ← one_div, ← one_div,
          mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        (n : ℝ) ^ b ≤ ((3 * m : ℕ) : ℝ) ^ b :=
          Real.rpow_le_rpow hnp.le (by exact_mod_cast (by omega : n ≤ 3 * m)) hbp.le
        _ = (3 : ℝ) ^ b * (m : ℝ) ^ b := by
          push_cast; exact Real.mul_rpow (by norm_num) hmp.le
    have hnb : (n : ℝ) ^ (-b) ≤ (n : ℝ) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    calc
      T4.R n X m 0 0 ≤ (m : ℝ) ^ (-b) * T4.Qm n X b m * Real.exp 1 := hR2
      _ ≤ ((3 : ℝ) ^ b * (n : ℝ) ^ (-b)) * (g : ℝ) ^ b * Real.exp 1 := by
          gcongr
      _ = (3 * (g : ℝ)) ^ b * Real.exp 1 * (n : ℝ) ^ (-b) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ (3 * (g : ℝ)) ^ b * Real.exp 1 * (n : ℝ) ^ (-A) := by gcongr

lemma twist_char_bound (A : ℝ) (hA : 0 < A) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d m_ext : ℕ), 1 ≤ d → m_ext ≤ s →
      ∀ (X : ZMod (3 ^ (d + m_ext))), ¬ (3 ∣ X.val) →
      ∀ Φ : ℕ → ℂ, (∀ l, ‖Φ l‖ ≤ 1) →
        ‖E_geom2C d (fun a => ZMod.stdAddChar (-(X * offsetRevZMod d (d + m_ext) a)) * Φ (psum a d))‖
          ≤ C * (d : ℝ) ^ (-A) := by
  obtain ⟨C0, hC0, hR0⟩ := R_half_bound A hA
  refine ⟨Real.exp (T4.dl * (s : ℝ)) * C0, by positivity, fun d m_ext hd hm_ext X hX Φ hΦ => ?_⟩
  have h1 : E_geom2C d (fun a => ZMod.stdAddChar (-(X * offsetRevZMod d (d + m_ext) a)) * Φ (psum a d)) =
      tc_twist (d + m_ext) X 0 0 d Φ := by
    unfold tc_twist
    refine congrArg (E_geom2C d) (funext fun a => ?_)
    have hsum : offsetRevZMod d (d + m_ext) a =
        ∑ r : Fin d, T4.zt (d + m_ext) (0 + r.1) (0 + psum a (r.1 + 1)) := by
      rw [offsetRevZMod]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [T4.zt, Nat.zero_add, T4.z2, zpow_neg]
    rw [hsum, Nat.zero_add]
  rw [h1]
  have hd_split : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
  have htc : ‖tc_twist (d + m_ext) X 0 0 d Φ‖ ≤ T4.R (d + m_ext) X (d / 2) 0 0 := by
    have := tc_twist_le (d + m_ext) X (d % 2) (by omega) Φ hΦ (d / 2) 0 0
    simpa only [Nat.mul_zero, Nat.cast_zero, ← hd_split] using this
  have hdiff : T4.R (d + m_ext) X (d / 2) 0 0 ≤
      Real.exp (T4.dl * (((d + m_ext) / 2 - d / 2 : ℕ) : ℝ)) * T4.R (d + m_ext) X ((d + m_ext) / 2) 0 0 :=
    R_diff_le (d + m_ext) X (d / 2) ((d + m_ext) / 2) (Nat.div_le_div_right (by omega))
  have hdiff2 : Real.exp (T4.dl * (((d + m_ext) / 2 - d / 2 : ℕ) : ℝ)) ≤ Real.exp (T4.dl * (s : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by unfold T4.dl; positivity))
    exact_mod_cast (by omega : (d + m_ext) / 2 - d / 2 ≤ s)
  have hn1 : 1 ≤ d + m_ext := by omega
  have hn_pow' : ((d + m_ext : ℕ) : ℝ) ^ (-A) ≤ (d : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hd) (by exact_mod_cast (by omega : d ≤ d + m_ext))
      (by linarith)
  calc
    ‖tc_twist (d + m_ext) X 0 0 d Φ‖ ≤ T4.R (d + m_ext) X (d / 2) 0 0 := htc
    _ ≤ Real.exp (T4.dl * (((d + m_ext) / 2 - d / 2 : ℕ) : ℝ)) * T4.R (d + m_ext) X ((d + m_ext) / 2) 0 0 := hdiff
    _ ≤ Real.exp (T4.dl * (s : ℝ)) * (C0 * ((d + m_ext : ℕ) : ℝ) ^ (-A)) :=
        mul_le_mul hdiff2 (hR0 (d + m_ext) hn1 X hX) (T4.bU (d + m_ext) X ((d + m_ext) / 2) 0 0).1 (Real.exp_pos _).le
    _ ≤ Real.exp (T4.dl * (s : ℝ)) * (C0 * (d : ℝ) ^ (-A)) := by gcongr
    _ = (Real.exp (T4.dl * (s : ℝ)) * C0) * (d : ℝ) ^ (-A) := by ring

end TwistChar

/-! ## Section 3: Prefix-conditioned Syracuse oscillation bound -/

section OscPre

lemma psum_append_full {s t : ℕ} (u : Fin s → ℕ) (v : Fin t → ℕ) :
    psum (Fin.append u v) (s + t) = psum u s + psum v t := by
  simp only [psum, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left, show i.1 < s from i.2, show i.1 < s + t by omega]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right, show j.1 < t from j.2, show s + j.1 < s + t by omega]

lemma psum_append_ge {k1 d : ℕ} (u : Fin k1 → ℕ) (v : Fin d → ℕ) {r : ℕ} (hr : r ≤ d) :
    psum (Fin.append u v) (k1 + r) = psum u k1 + psum v r := by
  simp only [psum, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left, show i.1 < k1 from i.2, show i.1 < k1 + r by omega]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right]

lemma ssum_append_lt {s t : ℕ} (u : Fin s → ℕ) (v : Fin t → ℕ) (i : Fin s) :
    ssum (Fin.append u v) i.1 (s + t) = ssum u i.1 s + psum v t := by
  simp only [ssum, psum, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_left, show j.1 < s from j.2, show j.1 < s + t by omega]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right, show j.1 < t from j.2, show i.1 ≤ s + j.1 by omega, show s + j.1 < s + t by omega]

lemma ssum_append_ge {s t : ℕ} (u : Fin s → ℕ) (v : Fin t → ℕ) (j : Fin t) :
    ssum (Fin.append u v) (s + j.1) (s + t) = ssum v j.1 t := by
  simp only [ssum, Fin.sum_univ_add]
  have h0 : ∑ i : Fin s, (if s + j.1 ≤ (Fin.castAdd t i).1 ∧ (Fin.castAdd t i).1 < s + t then Fin.append u v (Fin.castAdd t i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Fin.val_castAdd, show ¬(s + j.1 ≤ i.1) by omega]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Fin.append_right, show s + j.1 ≤ s + r.1 ↔ j.1 ≤ r.1 by omega,
    show s + r.1 < s + t ↔ r.1 < t by omega]

lemma oz_append (s t : ℕ) (u : Fin s → ℕ) (v : Fin t → ℕ) :
    offsetZMod (s + t) (s + t) (Fin.append u v) =
      offsetZMod t (s + t) v +
        (3 : ZMod (3 ^ (s + t))) ^ t * offsetZMod s (s + t) u *
          ((2 : ZMod (3 ^ (s + t)))⁻¹) ^ psum v t := by
  simp only [offsetZMod, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
  conv_lhs => rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ssum_append_ge u v j, show s + t - 1 - (s + j.1) = t - 1 - j.1 by omega]
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ssum_append_lt, pow_add, show s + t - 1 - i.1 = t + (s - 1 - i.1) by omega, pow_add]
    ring

lemma psum_append_cast {k1 d t : ℕ} (h : k1 + d = t) (u : Fin k1 → ℕ) (v : Fin d → ℕ) :
    psum (Fin.append u v ∘ Fin.cast h.symm) k1 = psum u k1 := by
  subst h; exact s19% t3_a u v le_rfl

lemma rv_cast {m n k : ℕ} (h : m = n) (a : Fin m → ℕ) :
    offsetRevZMod n k (a ∘ Fin.cast h.symm) = offsetRevZMod m k a := by
  subst h; rfl

lemma psum_cast {m n : ℕ} (h : m = n) (a : Fin m → ℕ) :
    psum (a ∘ Fin.cast h.symm) n = psum a m := by
  subst h; rfl

lemma rv_append (k1 d n : ℕ) (u : Fin k1 → ℕ) (v : Fin d → ℕ) :
    offsetRevZMod (k1 + d) n (Fin.append u v) =
      offsetRevZMod k1 n u +
        (3 : ZMod (3 ^ n)) ^ k1 * ((2 : ZMod (3 ^ n))⁻¹) ^ psum u k1 *
          offsetRevZMod d n v := by
  simp only [offsetRevZMod, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [s19% t3_a u v (show i.1 + 1 ≤ k1 by omega)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k1 + j.1 + 1 = k1 + (j.1 + 1) by omega, psum_append_ge u v (show j.1 + 1 ≤ d by omega),
      pow_add, pow_add]
    ring

def p_pre (s t : ℕ) (u : ZMod (3 ^ (s + t))) (X : ZMod (3 ^ (s + t))) : ℝ :=
  E_geom2 t (fun b => if offsetRevZMod t (s + t) b +
    (3 : ZMod (3 ^ (s + t))) ^ t * u * ((2 : ZMod (3 ^ (s + t)))⁻¹) ^ psum b t = X then 1 else 0)

lemma p_pre_nn (s t : ℕ) (u X : ZMod (3 ^ (s + t))) : 0 ≤ p_pre s t u X :=
  E_geom2_nonneg fun _ => by split_ifs <;> positivity

lemma p_pre_sum (s t : ℕ) (u : ZMod (3 ^ (s + t))) : ∑ X : ZMod (3 ^ (s + t)), p_pre s t u X = 1 := by
  unfold p_pre
  rw [← s19% t3_E univ _ fun _ _ => ⟨1, fun _ => by split_ifs <;> norm_num⟩]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, E_geom2_const]

lemma p_pre_pushforward {s t m : ℕ} (hm : m ≤ t) (u : ZMod (3 ^ (s + t))) (X : ZMod (3 ^ m)) :
    ∑ Y' ∈ univ.filter (fun Y' : ZMod (3 ^ (s + t)) =>
        ZMod.castHom (pow_dvd_pow 3 (by omega : m ≤ s + t)) (ZMod (3 ^ m)) Y' = X),
      p_pre s t u Y' = syracProb m X := by
  let φ := ZMod.castHom (pow_dvd_pow 3 (by omega : m ≤ s + t)) (ZMod (3 ^ m))
  unfold p_pre
  rw [← s19% t3_E _ _ fun _ _ => ⟨1, fun _ => by split_ifs <;> norm_num⟩]
  have h1 : (fun b : Fin t → ℕ =>
      ∑ Y' ∈ univ.filter (fun Y' : ZMod (3 ^ (s + t)) => φ Y' = X),
        if offsetRevZMod t (s + t) b + (3 : ZMod (3 ^ (s + t))) ^ t * u * ((2 : ZMod (3 ^ (s + t)))⁻¹) ^ psum b t = Y'
        then (1 : ℝ) else 0) =
      (fun b : Fin t → ℕ => if offsetRevZMod m m (fun i => b (Fin.castLE hm i)) = X then 1 else 0) := by
    funext b
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hφ : φ (offsetRevZMod t (s + t) b +
        (3 : ZMod (3 ^ (s + t))) ^ t * u * ((2 : ZMod (3 ^ (s + t)))⁻¹) ^ psum b t) =
        offsetRevZMod m m (fun i => b (Fin.castLE hm i)) := by
      rw [map_add, map_mul, map_mul, map_pow, map_ofNat φ 3]
      have h3t : (3 : ZMod (3 ^ m)) ^ t = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff (3 ^ t) (3 ^ m)).2 (pow_dvd_pow 3 hm)
      rw [h3t, zero_mul, zero_mul, add_zero]
      exact (s19% t3_g (by omega : m ≤ s + t) b).trans (s19% t3_t hm b)
    rw [hφ]
  rw [h1, s19% t3_H hm (fun w : Fin m → ℕ => if offsetRevZMod m m w = X then 1 else 0)]
  symm; unfold syracProb
  rw [← s19% t2_aI m _ ⟨1, fun _ => by split_ifs <;> norm_num⟩]

def osc_pre (s t : ℕ) (u : ZMod (3 ^ (s + t))) : ℝ :=
  ∑ X : ZMod (3 ^ (s + t)), |p_pre s t u X - ((3 : ℝ) ^ s)⁻¹ *
    syracProb t (ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left t s)) (ZMod (3 ^ t)) X)|

def osc_pre_c (s c t : ℕ) (hc : c ≤ t) (u : ZMod (3 ^ (s + t))) : ℝ :=
  ∑ X : ZMod (3 ^ (s + t)), |p_pre s t u X - ((3 : ℝ) ^ (s + t - c))⁻¹ *
    syracProb c (ZMod.castHom (pow_dvd_pow 3 (hc.trans (Nat.le_add_left t s))) (ZMod (3 ^ c)) X)|

lemma osc_pre_c_le {s c t : ℕ} (hc : c ≤ t) (u : ZMod (3 ^ (s + t))) :
    osc_pre_c s c t hc u ≤ osc_pre s t u + osc c t := by
  let φt := ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left t s)) (ZMod (3 ^ t))
  let φc := ZMod.castHom (pow_dvd_pow 3 (hc.trans (Nat.le_add_left t s))) (ZMod (3 ^ c))
  let φtc := ZMod.castHom (pow_dvd_pow 3 hc) (ZMod (3 ^ c))
  have hcomp : ∀ X : ZMod (3 ^ (s + t)), φtc (φt X) = φc X := fun X => by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  have hosc_ct : osc c t = ∑ Y : ZMod (3 ^ t), |syracProb t Y - ((3 : ℝ) ^ (t - c))⁻¹ * syracProb c (φtc Y)| := by
    simp only [osc, dite_eq_left hc]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [s19% t2_aO hc]
  have hfib : ∑ X : ZMod (3 ^ (s + t)),
      |((3 : ℝ) ^ s)⁻¹ * syracProb t (φt X) - ((3 : ℝ) ^ (s + t - c))⁻¹ * syracProb c (φc X)| =
      osc c t := by
    simp_rw [← hcomp]
    rw [hosc_ct, ← Finset.sum_fiberwise' univ φt
      (fun Y => |((3 : ℝ) ^ s)⁻¹ * syracProb t Y - ((3 : ℝ) ^ (s + t - c))⁻¹ * syracProb c (φtc Y)|)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hcard : (univ.filter (fun X : ZMod (3 ^ (s + t)) => φt X = Y)).card = 3 ^ s := by
      have := s19% t3_4 (Nat.le_add_left t s) Y
      simpa [show s + t - t = s by omega] using this
    have h3s : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => arg 1; rw [← abs_of_nonneg h3s.le]
    rw [← abs_mul, mul_sub]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ h3s.ne', one_mul,
      show (3 : ℝ) ^ (s + t - c) = (3 : ℝ) ^ s * (3 : ℝ) ^ (t - c) by
        rw [← pow_add, show s + (t - c) = s + t - c by omega],
      mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc
    osc_pre_c s c t hc u
        ≤ ∑ X : ZMod (3 ^ (s + t)),
            (|p_pre s t u X - ((3 : ℝ) ^ s)⁻¹ * syracProb t (φt X)| +
             |((3 : ℝ) ^ s)⁻¹ * syracProb t (φt X) - ((3 : ℝ) ^ (s + t - c))⁻¹ * syracProb c (φc X)|) := by
          refine Finset.sum_le_sum fun X _ => ?_
          rw [← hcomp X]
          simpa [sub_add_sub_cancel] using abs_add_le
            (p_pre s t u X - ((3 : ℝ) ^ s)⁻¹ * syracProb t (φt X))
            (((3 : ℝ) ^ s)⁻¹ * syracProb t (φt X) - ((3 : ℝ) ^ (s + t - c))⁻¹ * syracProb c (φtc (φt X)))
    _ = osc_pre s t u + osc c t := by rw [Finset.sum_add_distrib, hfib]; rfl

set_option maxHeartbeats 800000 in
theorem osc_pre_bound (A : ℝ) (hA : 0 < A) (s0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ), 1 ≤ t → ∀ u : ZMod (3 ^ (s0 + t)),
      osc_pre s0 t u ≤ C * (t : ℝ) ^ (-A) := by
  classical
  set C := max (100 : ℝ) (32 * (A + 4))
  have hC : 100 ≤ C := le_max_left _ _
  have hCA : 32 * (A + 4) ≤ C := le_max_right _ _
  have hP : 0 ≤ C := by linarith
  have h0 : C ≠ 0 := by linarith
  set B' := A + 3 + C ^ 2 / 2
  obtain ⟨E', hE', hF⟩ := twist_char_bound B' (by dsimp [B']; positivity) s0
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop one_pos).bound (by positivity : (0 : ℝ) < (1 / (20 * C)) ^ 2))
  set N := max (max 100 (20 * s0)) ⌈M0⌉₊
  set K := E' * (20 : ℝ) ^ B' * (3 : ℝ) ^ (s0 : ℝ)
  set D0 := 2 * K + 8
  have hKp : 0 < K := by dsimp [K]; positivity
  have hDp : 0 < D0 := by dsimp [D0]; positivity
  have hmain : ∀ (t : ℕ), N ≤ t → ∀ u : ZMod (3 ^ (s0 + t)), osc_pre s0 t u ≤ D0 * (t : ℝ) ^ (-A) := by
    intro t ht u0
    have hm0 : 100 ≤ t := ((le_max_left 100 (20 * s0)).trans (le_max_left _ _)).trans ht
    have hs0t : 20 * s0 ≤ t := ((le_max_right 100 (20 * s0)).trans (le_max_left _ _)).trans ht
    have hp : (0 : ℝ) < t := by positivity
    have hn1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (by omega)
    have h1l : 1 ≤ Real.log t := s19% t3_1 (by omega)
    have hl : 0 ≤ Real.log t := by linarith
    have hb := hM0 t ((Nat.le_ceil M0).trans (by exact_mod_cast (le_max_right _ _).trans ht))
    rw [rpow_one, norm_of_nonneg hl, norm_of_nonneg hp.le] at hb
    set L := C ^ 2 * Real.log t
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hT : L ≤ (1 / 400 : ℝ) * t := (s19% t3_l hb (sq_nonneg C)).trans_eq (by field_simp [h0]; ring)
    have hd : C * (√((t : ℝ) * Real.log t) + Real.log t) < (8 / 100 : ℝ) * t := by
      have e : C * √((t : ℝ) * Real.log t) ≤ (1 / 20 : ℝ) * t := le_of_sq_le_sq
        (by rw [mul_pow, sq_sqrt (by positivity), mul_left_comm]
            exact (s19% t3_l hT hp.le).trans_eq (by ring)) (by positivity)
      rw [mul_add]
      linarith [s19% t3_r (by nlinarith : C ≤ C ^ 2) hl]
    set R := Real.log 3 / Real.log 2
    have hg : (15 / 10 : ℝ) < R := (lt_div_iff₀ (s19% t3_2)).mpr
      (by nlinarith [log_three_gt_d9, log_two_lt_d9])
    have hr : R < 16 / 10 := s19% t3_3
    set T := (t : ℝ) * R - L
    have hT0 : 0 < T := by dsimp [T]; nlinarith
    have hT1 : T < (16 / 10 : ℝ) * t := by dsimp [T]; nlinarith
    let φt := ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left t s0)) (ZMod (3 ^ t))
    let O := s19% t3_O t (s0 + t) (Nat.le_add_left t s0)
    let p_M (Q : (Fin t → ℕ) → Prop) (X : ZMod (3 ^ (s0 + t))) : ℝ :=
      E_geom2 t (fun b => if Q b ∧ offsetRevZMod t (s0 + t) b +
        (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum b t = X then 1 else 0)
    have hp_M_nn (Q : (Fin t → ℕ) → Prop) (X : ZMod (3 ^ (s0 + t))) : 0 ≤ p_M Q X :=
      E_geom2_nonneg fun _ => by split_ifs <;> positivity
    have hp_M_sum (Q : (Fin t → ℕ) → Prop) : ∑ X : ZMod (3 ^ (s0 + t)), p_M Q X ≤ 1 := by
      unfold p_M
      rw [← s19% t3_E univ _ fun _ _ => ⟨1, fun _ => by split_ifs <;> norm_num⟩]
      refine (E_geom2_mono (fun _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (fun b => by by_cases hQ : Q b <;> simp [hQ])
        ⟨1, fun _ => by simp⟩).trans_eq (E_geom2_const t 1)
    let E := s19% t3_G C t t
    let P (k : Fin t) (u : Fin (k.1 + 1) → ℕ) := (s19% t3_G C t (k.1 + 1) u) ∧ (psum u k.1 : ℝ) ≤ T
    let F (k : Fin t) (l : ℕ) (a : Fin t → ℕ) :=
      P k (fun i => a (Fin.castLE k.2 i)) ∧ psum a (k.1 + 1) = l
    let I := univ.filter fun k : Fin t => 20 * (k.1 + 1) ≤ 17 * t
    let J : Finset ℕ := (range (2 * t)).filter fun l : ℕ => T < (l : ℝ) ∧ (l : ℝ) ≤ (t : ℝ) * R - (98 / 100 : ℝ) * L
    let S := I ×ˢ J
    let G (a : Fin t → ℕ) := ∃ k ∈ I, ∃ l ∈ J, F k l a
    let B := K * (t : ℝ) ^ (-A - 3)
    have hB : 0 ≤ B := by dsimp [B, K]; positivity
    have he (a) (he : E a) : G a := by
      have h0 : T < psum a t := by linarith [(abs_le.mp (he.1 t (by omega) le_rfl)).1]
      have hx : ∃ r, T < (psum a r : ℝ) := ⟨t, h0⟩
      set r := Nat.find hx
      have hr : 0 < r := Nat.pos_of_ne_zero fun e => by
        have h' : T < (psum a r : ℝ) := Nat.find_spec hx; rw [e] at h'; simp [psum] at h'; linarith
      have hk : r - 1 < t := by have := Nat.find_min' hx h0; omega
      let k : Fin t := ⟨r - 1, hk⟩
      set w := psum a (k.1 + 1)
      have h1 : (psum a k.1 : ℝ) ≤ T := le_of_not_gt (Nat.find_min hx (by dsimp [k]; omega))
      have h2 : T < (w : ℝ) := by simpa [w, k, Nat.sub_add_cancel hr] using Nat.find_spec hx
      have hb : 20 * (k.1 + 1) ≤ 17 * t := by
        by_contra e
        have : (84 : ℝ) * t ≤ 100 * k.1 := by exact_mod_cast (by omega : 84 * t ≤ 100 * k.1)
        have h3 : C * (√((k.1 : ℝ) * Real.log t) + Real.log t) ≤ C * (√((t : ℝ) * Real.log t) + Real.log t) := by gcongr
        linarith [(abs_le.mp (he.1 k.1 (by omega) hk.le)).1]
      have hu : (w : ℝ) ≤ t * R - (98 / 100 : ℝ) * L := by
        have := s19% t3_r (by nlinarith : 2 + C ≤ (2 / 100 : ℝ) * C ^ 2) hl
        rw [mul_assoc] at this; dsimp [T, L] at *
        linarith [he.2 k, show (w : ℝ) = psum a k.1 + a k from by exact_mod_cast s19% t3_s a hk]
      refine ⟨k, by simp [I, hb], w, mem_filter.mpr ⟨mem_range.mpr
        (by exact_mod_cast (by push_cast; dsimp [T] at hT1; linarith : (w : ℝ) < ((2 * t : ℕ) : ℝ))), h2, hu⟩,
        ⟨⟨fun r hr1 hrs => by rw [s19% t3_j k.2 a hrs]; exact he.1 r hr1 (hrs.trans k.2),
          fun i => he.2 (Fin.castLE k.2 i)⟩, by rw [s19% t3_j k.2 a (Nat.le_succ _)]; exact h1⟩, rfl⟩
    have hosc_eq : osc_pre s0 t u0 = O (p_pre s0 t u0) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [p_pre_pushforward le_rfl u0 _, show s0 + t - t = s0 by omega]
    have hs : osc_pre s0 t u0 ≤ O (p_M G) + 2 * (s19% t3_P (fun a => ¬ E a)) := by
      rw [hosc_eq, show p_pre s0 t u0 = fun Y => p_M G Y + p_M (fun a => ¬ G a) Y from funext fun Y => by
        simp only [p_pre, p_M]
        rw [← E_geom2_add ⟨1, fun _ => by split_ifs <;> norm_num⟩ ⟨1, fun _ => by split_ifs <;> norm_num⟩]
        congr 1; funext a
        by_cases g : G a <;> by_cases y : offsetRevZMod t (s0 + t) a +
          (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum a t = Y <;> simp [g, y]]
      have h2 := s19% t3_5 (Nat.le_add_left t s0) (univ : Finset Bool) (fun b => cond b (p_M G) (p_M (fun a => ¬ G a)))
      simp only [Fintype.sum_bool] at h2
      refine h2.trans (add_le_add le_rfl ((s19% t3_L (Nat.le_add_left t s0) (hp_M_nn _)).trans ?_))
      gcongr
      calc
        ∑ X : ZMod (3 ^ (s0 + t)), p_M (fun a => ¬ G a) X
            ≤ s19% t3_P (fun a => ¬ G a) := by
          unfold p_M
          rw [← s19% t3_E univ _ fun _ _ => ⟨1, fun _ => by split_ifs <;> norm_num⟩]
          refine E_geom2_mono (fun _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (fun a => by by_cases hG : G a <;> simp [hG])
            ⟨1, fun _ => by split_ifs <;> norm_num⟩
        _ ≤ s19% t3_P (fun a => ¬ E a) := s19% t3_m fun a h' hE => h' (he a hE)
    have hp' : p_M G = fun Y => ∑ p ∈ S, p_M (F p.1 p.2) Y := funext fun Y => by
      simp only [p_M]
      have hE_sum := s19% t3_E S (fun p b => if F p.1 p.2 b ∧ offsetRevZMod t (s0 + t) b +
        (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum b t = Y then 1 else 0)
        fun _ _ => ⟨1, fun _ => by split_ifs <;> norm_num⟩
      refine Eq.trans (congrArg (E_geom2 t) (funext fun a => ?_)) (hE_sum.trans (Finset.sum_congr rfl fun p _ => congrArg (E_geom2 t) (funext fun b => by convert rfl)))
      by_cases hy : offsetRevZMod t (s0 + t) a +
          (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum a t = Y
      · by_cases hg : G a
        · rcases hg with ⟨i, hi, j, hj, h0⟩
          have hp0 := mk_mem_product hi hj
          have hb (p) (hp : p ∈ S) (hF : F p.1 p.2 a) : (psum a p.1.1 : ℝ) ≤ T ∧ T < psum a (p.1.1 + 1) :=
            ⟨by simpa [s19% t3_j p.1.2 a (Nat.le_succ _)] using hF.1.2,
             by rw [hF.2]; exact (mem_filter.mp (mem_product.mp hp).2).2.1⟩
          have hl' (u v : Fin t) (hu : T < (psum a (u.1 + 1) : ℝ)) (hv : (psum a v.1 : ℝ) ≤ T) : v.1 ≤ u.1 := by
            by_contra e
            linarith [show (psum a (u.1 + 1) : ℝ) ≤ psum a v.1 from by exact_mod_cast s19% t3_k a (by omega)]
          rw [if_pos ⟨⟨i, hi, j, hj, h0⟩, hy⟩, sum_eq_single (i, j) (fun p hp hne => by
            rw [if_neg]
            rintro ⟨hf, _⟩
            have ⟨a1, a2⟩ := hb p hp hf
            have ⟨b1, b2⟩ := hb (i, j) hp0 h0
            have hk : p.1 = i := Fin.ext (le_antisymm (hl' i p.1 b2 a1) (hl' p.1 i a2 b1))
            exact hne (Prod.ext hk (by rw [← hf.2, hk, h0.2]))) (fun h' => (h' hp0).elim),
            if_pos ⟨h0, hy⟩]
        · rw [if_neg fun e => hg e.1, eq_comm]
          exact sum_eq_zero fun p hp => if_neg fun e =>
            hg ⟨p.1, (mem_product.mp hp).1, p.2, (mem_product.mp hp).2, e.1⟩
      · simp [hy]
    have hK : ∀ p ∈ S, O (p_M (F p.1 p.2)) ≤ B := by
      rintro ⟨k, l⟩ hps
      rcases mem_product.mp hps with ⟨hk, hl'⟩
      have h2 := (mem_filter.mp hk).2
      rcases (mem_filter.mp hl').2 with ⟨h1', h3'⟩
      dsimp only at h2 h1' h3'
      let q : ZMod (3 ^ (s0 + t)) → ℝ := fun y =>
        E_geom2 (k.1 + 1) (fun u => if (P k u ∧ psum u (k.1 + 1) = l) ∧
          offsetRevZMod (k.1 + 1) (s0 + t) u = y then 1 else 0)
      let U := univ.filter fun z : ZMod (3 ^ (s0 + t)) => ¬ (3 ^ s0 ∣ z.val)
      set M := E' * (20 : ℝ) ^ B' * (t : ℝ) ^ (-B')
      have hq_dft (z : ZMod (3 ^ (s0 + t))) :
          ZMod.dft (fun Y => (p_M (F k l) Y : ℂ)) z =
          E_geom2C t (fun b => if F k l b then
            ZMod.stdAddChar (-(z * (offsetRevZMod t (s0 + t) b +
              (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum b t))) else 0) := by
        simp only [ZMod.dft_apply, smul_eq_mul, p_M]
        simp_rw [← s19% t3_R, ← s19% t3_S]
        rw [← s19% t3_U univ _ fun _ _ => ⟨1, fun _ => by
          rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]; split_ifs <;> simp⟩]
        congr 1; funext b
        by_cases hb : F k l b
        · rw [sum_eq_single (offsetRevZMod t (s0 + t) b +
            (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum b t)
            (fun _ _ h => by simp [h.symm]) (by simp)]
          simp [hb, mul_comm z]
        · simp [hb]
      have hq_dft2 (z : ZMod (3 ^ (s0 + t))) :
          ZMod.dft (fun y => (q y : ℂ)) z =
          E_geom2C (k.1 + 1) (fun u => if P k u ∧ psum u (k.1 + 1) = l then
            ZMod.stdAddChar (-(z * offsetRevZMod (k.1 + 1) (s0 + t) u)) else 0) := by
        simp only [ZMod.dft_apply, smul_eq_mul, q]
        simp_rw [← s19% t3_R, ← s19% t3_S]
        rw [← s19% t3_U univ _ fun _ _ => ⟨1, fun _ => by
          rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]; split_ifs <;> simp⟩]
        congr 1; funext u
        by_cases hu : P k u ∧ psum u (k.1 + 1) = l
        · rw [sum_eq_single (offsetRevZMod (k.1 + 1) (s0 + t) u) (fun _ _ h => by simp [h.symm]) (by simp)]
          simp [hu, mul_comm z]
        · simp [hu]
      have hq : (O (p_M (F k l))) ^ 2 ≤ M ^ 2 * ((3 : ℝ) ^ (s0 + t) * ∑ y, (q y) ^ 2) :=
        calc
          _ ≤ ∑ z ∈ U, ‖ZMod.dft (fun Y => (p_M (F k l) Y : ℂ)) z‖ ^ 2 := by
                simpa only [U, show s0 + t - t = s0 by omega] using
                  s19% t3_D (Nat.le_add_left t s0) (p_M (F k l))
          _ ≤ ∑ z ∈ U, M ^ 2 * ‖ZMod.dft (fun y => (q y : ℂ)) z‖ ^ 2 := by
            refine sum_le_sum fun z hz => ?_
            have hz0 : ¬ (3 ^ s0 ∣ z.val) := (mem_filter.mp hz).2
            rw [hq_dft, hq_dft2]
            set k1 := k.1 + 1
            set d := t - k1
            have hkd : k1 + d = t := Nat.add_sub_of_le (by omega)
            have hd20 : t ≤ d * 20 := by omega
            have hd1 : 1 ≤ d := by omega
            set j := z.val.factorization 3
            set qz := z.val / 3 ^ j
            have hqz : 3 ^ j * qz = z.val := Nat.ordProj_mul_ordCompl_eq_self z.val 3
            have hq3 : ¬ (3 ∣ qz) := Nat.not_dvd_ordCompl Nat.prime_three fun h0 => hz0 (h0 ▸ dvd_zero _)
            have hj : j < s0 := by
              by_contra hge
              exact hz0 ((pow_dvd_pow 3 (by omega : s0 ≤ j)).trans (Nat.ordProj_dvd z.val 3))
            set m_ext := s0 - j
            have hm_ext : m_ext ≤ s0 := by omega
            have hadd : (k1 + j) + (d + m_ext) = s0 + t := by omega
            let z' : ZMod (3 ^ (d + m_ext)) := (qz : ZMod (3 ^ (d + m_ext))) * ((2 : ZMod (3 ^ (d + m_ext)))⁻¹) ^ l
            have hz'3 : ¬ (3 ∣ z'.val) := fun h3' => by
              let f := ZMod.castHom (dvd_pow_self 3 (by omega : d + m_ext ≠ 0)) (ZMod 3)
              have hf := congr_arg f (show (2 : ZMod (3 ^ (d + m_ext))) ^ l * z' = qz by
                dsimp only [z']
                rw [mul_left_comm, ← mul_pow, s19% t3_v, one_pow, mul_one])
              rw [map_mul, map_natCast, show f z' = 0 by
                dsimp only [f]; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]; exact h3',
                mul_zero] at hf
              exact hq3 ((ZMod.natCast_eq_zero_iff qz 3).mp hf.symm)
            let Φ : ℕ → ℂ := fun x =>
              ZMod.stdAddChar (-(z * (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 *
                ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ (l + x)))
            have hΦ : ∀ x, ‖Φ x‖ ≤ 1 := fun x => by
              dsimp only [Φ]; rw [ZMod.stdAddChar_apply, Circle.norm_coe]
            have hfac : E_geom2C t (fun b => if F k l b then
                ZMod.stdAddChar (-(z * (offsetRevZMod t (s0 + t) b +
                  (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ psum b t))) else 0) =
                E_geom2C k1 (fun u => if P k u ∧ psum u k1 = l then
                  ZMod.stdAddChar (-(z * offsetRevZMod k1 (s0 + t) u)) else 0) *
                E_geom2C d (fun v => ZMod.stdAddChar (-(z' * offsetRevZMod d (d + m_ext) v)) * Φ (psum v d)) := by
              rw [← s19% t3_d hkd, s19% t3_A k1 d]
              conv_rhs => rw [mul_comm, ← s19% t3_S]
              refine congrArg (E_geom2C k1) (funext fun u => ?_)
              have hF_app : ∀ v : Fin d → ℕ, F k l (Fin.append u v ∘ Fin.cast hkd.symm) ↔ P k u ∧ psum u k1 = l := fun v => by
                dsimp only [F]
                have h1 : (fun i : Fin k1 => (Fin.append u v ∘ Fin.cast hkd.symm) (Fin.castLE k.2 i)) = u := by
                  ext i; simp
                rw [h1, psum_append_cast hkd u v]
              by_cases hp : P k u ∧ psum u k1 = l
              · simp only [hF_app, hp, and_self, ↓reduceIte]
                conv_rhs => rw [mul_comm, ← s19% t3_S]
                congr 1; funext v
                have hrv : offsetRevZMod t (s0 + t) (Fin.append u v ∘ Fin.cast hkd.symm) =
                    offsetRevZMod k1 (s0 + t) u +
                      (3 : ZMod (3 ^ (s0 + t))) ^ k1 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l *
                        offsetRevZMod d (s0 + t) v := by
                  rw [rv_cast hkd (Fin.append u v)]
                  simpa only [hp.2] using rv_append k1 d (s0 + t) u v
                have hps : psum (Fin.append u v ∘ Fin.cast hkd.symm) t = l + psum v d := by
                  rw [psum_cast hkd (Fin.append u v)]
                  simpa only [hp.2] using psum_append_ge u v le_rfl
                have hz_cast : (z : ZMod (3 ^ (s0 + t))) =
                    (3 : ZMod (3 ^ (s0 + t))) ^ j * (qz : ZMod (3 ^ (s0 + t))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← hqz]
                  push_cast; rfl
                have hshift_eq : ZMod.stdAddChar (-(z * ((3 : ZMod (3 ^ (s0 + t))) ^ k1 *
                    ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l * offsetRevZMod d (s0 + t) v))) =
                    ZMod.stdAddChar (-(z' * offsetRevZMod d (d + m_ext) v)) := by
                  have hmul : z * ((3 : ZMod (3 ^ (s0 + t))) ^ k1 *
                      ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l * offsetRevZMod d (s0 + t) v) =
                      (3 : ZMod (3 ^ (s0 + t))) ^ (k1 + j) *
                        ((qz : ZMod (3 ^ (s0 + t))) * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l *
                          offsetRevZMod d (s0 + t) v) := by
                    rw [hz_cast, show k1 + j = j + k1 by omega, pow_add (3 : ZMod (3 ^ (s0 + t))) j k1]; ring
                  rw [hmul, show -( (3 : ZMod (3 ^ (s0 + t))) ^ (k1 + j) * _ ) =
                    (3 : ZMod (3 ^ (s0 + t))) ^ (k1 + j) * (-((qz : ZMod (3 ^ (s0 + t))) *
                      ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l * offsetRevZMod d (s0 + t) v)) by ring]
                  rw [s19% t3_9 hadd]
                  congr 1
                  simp only [map_neg, map_mul, map_natCast, map_pow, s19% t3_c (by omega : d + m_ext ≤ s0 + t),
                    s19% t3_g (by omega : d + m_ext ≤ s0 + t)]
                  dsimp only [z']
                rw [hrv, hps]
                rw [show -(z * (offsetRevZMod k1 (s0 + t) u +
                      (3 : ZMod (3 ^ (s0 + t))) ^ k1 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l *
                        offsetRevZMod d (s0 + t) v +
                      (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 * ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ (l + psum v d))) =
                    -(z * offsetRevZMod k1 (s0 + t) u) +
                    (-(z * ((3 : ZMod (3 ^ (s0 + t))) ^ k1 *
                      ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ l * offsetRevZMod d (s0 + t) v)) +
                     -(z * (3 : ZMod (3 ^ (s0 + t))) ^ t * u0 *
                      ((2 : ZMod (3 ^ (s0 + t)))⁻¹) ^ (l + psum v d))) by ring,
                  AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hshift_eq]
              · simp only [hF_app, hp, ↓reduceIte, s19% t3_C, mul_zero]
            rw [hfac, norm_mul, mul_pow, mul_comm (‖_‖ ^ 2)]
            gcongr
            have hd' : (t : ℝ) / 20 ≤ d := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hd20)
            have htw := hF d m_ext hd1 hm_ext z' hz'3 Φ hΦ
            exact htw.trans <| (s19% t3_l (rpow_le_rpow_of_nonpos (by positivity) hd'
              (by dsimp [B']; linarith [sq_nonneg C])) hE'.le).trans_eq
              (by rw [div_rpow hp.le (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 20), div_inv_eq_mul]
                  dsimp [M]; ring)
          _ ≤ ∑ z, M ^ 2 * ‖ZMod.dft (fun y => (q y : ℂ)) z‖ ^ 2 :=
                sum_le_univ_sum_of_nonneg fun _ => by positivity
          _ = M ^ 2 * ((3 : ℝ) ^ (s0 + t) * ∑ y, (q y) ^ 2) := by
                rw [← mul_sum, s19% t3_J]; simp [Complex.norm_real, norm_eq_abs, sq_abs]
      have hr' : (3 : ℝ) ^ (s0 + t) * ∑ y, (q y) ^ 2 ≤ (3 : ℝ) ^ (s0 : ℝ) * (t : ℝ) ^ (C ^ 2) := by
        have hinj (y : ZMod (3 ^ (s0 + t))) : ∀ a b, (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
            ((P k a ∧ psum a (k.1 + 1) = l) ∧ offsetRevZMod (k.1 + 1) (s0 + t) a = y) →
            ((P k b ∧ psum b (k.1 + 1) = l) ∧ offsetRevZMod (k.1 + 1) (s0 + t) b = y) → a = b := by
          intro a b ha hb ⟨⟨haP, hal⟩, haO⟩ ⟨⟨hbP, hbl⟩, hbO⟩
          have haO' : offsetRevZMod (k.1 + 1) t a = offsetRevZMod (k.1 + 1) t b := by
            have := congr_arg φt (haO.trans hbO.symm)
            rw [s19% t3_g (Nat.le_add_left t s0), s19% t3_g (Nat.le_add_left t s0)] at this
            exact this
          exact s19% t3_h hC (by omega : 2 ≤ t) k.2 h3' ha hb haP.1 hbP.1 hal hbl haO'
        have hl'' : ∀ y, q y ≤ ((2 : ℝ)⁻¹) ^ l := fun y =>
          s19% t3_u (fun a b ha hb h1 h2 => hinj y a b ha hb h1 h2) fun _ _ a1 => a1.1.2
        have hs' : ∑ y, q y ≤ 1 := by
          dsimp [q]
          rw [← s19% t3_E univ _ fun _ _ => ⟨1, fun _ => by split_ifs <;> norm_num⟩]
          refine (E_geom2_mono (fun _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (fun u => by by_cases hp : P k u ∧ psum u (k.1 + 1) = l <;> simp [hp])
            ⟨1, fun _ => by simp⟩).trans_eq (E_geom2_const _ 1)
        have hq_nn : ∀ y, 0 ≤ q y := fun y => E_geom2_nonneg fun _ => by split_ifs <;> positivity
        have h2' : ∑ y, (q y) ^ 2 ≤ ((2 : ℝ)⁻¹) ^ l :=
          (sum_le_sum (g := fun y => ((2 : ℝ)⁻¹) ^ l * q y) fun y _ => by
            rw [sq]; exact s19% t3_r (hl'' y) (hq_nn y)).trans <| by
            rw [← mul_sum]; simpa using s19% t3_l hs' (by positivity : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ l)
        have h3t : (3 : ℝ) ^ t * ∑ y, (q y) ^ 2 ≤ (t : ℝ) ^ (C ^ 2) := by
          refine (s19% t3_l h2' (by positivity)).trans ?_
          rw [inv_pow, s19% t3_x (by norm_num), s19% t3_x (by norm_num), ← exp_neg, ← exp_add, rpow_def_of_pos hp]
          apply exp_le_exp.mpr
          have e := mul_lt_mul_of_pos_right h1' (s19% t3_2)
          dsimp only [T, R] at e
          rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (s19% t3_2).ne'] at e
          nlinarith [log_two_lt_d9, show Real.log t * C ^ 2 = L by dsimp [L]; ring]
        calc
          (3 : ℝ) ^ (s0 + t) * ∑ y, (q y) ^ 2
              = (3 : ℝ) ^ (s0 : ℝ) * ((3 : ℝ) ^ t * ∑ y, (q y) ^ 2) := by
                rw [pow_add, rpow_natCast]; ring
          _ ≤ (3 : ℝ) ^ (s0 : ℝ) * (t : ℝ) ^ (C ^ 2) := by gcongr
      have h3s_le : (3 : ℝ) ^ (s0 : ℝ) ≤ ((3 : ℝ) ^ (s0 : ℝ)) ^ 2 := by
        have h1 : 1 ≤ (3 : ℝ) ^ (s0 : ℝ) := one_le_rpow (by norm_num) (by positivity)
        nlinarith
      have he' : ((t : ℝ) ^ (-B')) ^ 2 * (t : ℝ) ^ (C ^ 2) = ((t : ℝ) ^ (-A - 3)) ^ 2 := by
        rw [← rpow_two ((t : ℝ) ^ (-B')), ← rpow_two ((t : ℝ) ^ (-A - 3)), ← rpow_mul hp.le,
          ← rpow_mul hp.le, ← rpow_add hp]
        congr 1; dsimp [B']; ring
      refine le_of_sq_le_sq ?_ hB
      calc
        (O (p_M (F k l))) ^ 2 ≤ M ^ 2 * ((3 : ℝ) ^ (s0 : ℝ) * (t : ℝ) ^ (C ^ 2)) :=
            hq.trans (s19% t3_l hr' (sq_nonneg M))
        _ = (E' * (20 : ℝ) ^ B') ^ 2 * (3 : ℝ) ^ (s0 : ℝ) * (((t : ℝ) ^ (-B')) ^ 2 * (t : ℝ) ^ (C ^ 2)) := by
            dsimp [M]; ring
        _ ≤ (E' * (20 : ℝ) ^ B') ^ 2 * ((3 : ℝ) ^ (s0 : ℝ)) ^ 2 * ((t : ℝ) ^ (-A - 3)) ^ 2 := by
            rw [he']; gcongr
        _ = B ^ 2 := by dsimp [B, K]; ring
    have hG : O (p_M G) ≤ 2 * K * (t : ℝ) ^ (-A) := by
      have hc : (S.card : ℝ) ≤ (t : ℝ) * (2 * t) := by
        exact_mod_cast (show S.card ≤ t * (2 * t) by
          rw [card_product]
          exact Nat.mul_le_mul ((card_filter_le _ _).trans (by simp)) ((card_filter_le _ _).trans (by simp)))
      rw [hp']
      calc
        O (fun Y => ∑ p ∈ S, p_M (F p.1 p.2) Y)
            ≤ ∑ p ∈ S, O (p_M (F p.1 p.2)) := s19% t3_5 (Nat.le_add_left t s0) S (fun p => p_M (F p.1 p.2))
        _ ≤ (S.card : ℝ) * B := (sum_le_sum hK).trans (by simp)
        _ ≤ ((t : ℝ) * (2 * t)) * B := by gcongr
        _ = 2 * K * (t : ℝ) ^ (-A - 1) := by
            dsimp [B]
            rw [show (t : ℝ) * (2 * t) * (K * (t : ℝ) ^ (-A - 3)) = 2 * K * ((t : ℝ) ^ 2 * (t : ℝ) ^ (-A - 3)) by ring,
              ← rpow_two, ← rpow_add hp]
            congr 2; ring
        _ ≤ 2 * K * (t : ℝ) ^ (-A) := by gcongr; linarith
    have hE : s19% t3_P (fun a => ¬ E a) ≤ 4 * (t : ℝ) ^ (-A) := by
      calc
        s19% t3_P (fun a => ¬ E a) ≤ 4 * (t : ℝ) * (t : ℝ) ^ (-(C / 32)) := s19% t3_a0 hC (by omega)
        _ = 4 * (t : ℝ) ^ (1 - C / 32) := by rw [mul_assoc, sub_eq_add_neg, rpow_add hp, rpow_one]
        _ ≤ 4 * (t : ℝ) ^ (-A) := s19% t3_l (rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by norm_num)
    exact hs.trans ((add_le_add hG (s19% t3_l hE (by norm_num))).trans_eq (by dsimp [D0]; ring))
  refine ⟨max D0 (2 * (N : ℝ) ^ A), hDp.trans_le (le_max_left _ _), fun t ht u0 => ?_⟩
  by_cases hNt : N ≤ t
  · exact (hmain t hNt u0).trans (by gcongr; exact le_max_left _ _)
  · have h2 : osc_pre s0 t u0 ≤ 2 := by
      have h1 := s19% t3_L (Nat.le_add_left t s0) (p_pre_nn s0 t u0)
      rw [p_pre_sum] at h1
      have hosc_eq : osc_pre s0 t u0 = s19% t3_O t (s0 + t) (Nat.le_add_left t s0) (p_pre s0 t u0) := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [p_pre_pushforward le_rfl u0 _, show s0 + t - t = s0 by omega]
      linarith
    have hN0 : (0 : ℝ) < N := by dsimp [N]; positivity
    have htlN : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_not_le hNt
    have ht0 : (0 : ℝ) < t := by positivity
    calc
      osc_pre s0 t u0 ≤ 2 := h2
      _ = 2 * (N : ℝ) ^ A * (N : ℝ) ^ (-A) := by
          rw [mul_assoc, ← rpow_add hN0, add_neg_cancel, rpow_zero, mul_one]
      _ ≤ 2 * (N : ℝ) ^ A * (t : ℝ) ^ (-A) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht0 htlN (neg_nonpos.mpr hA.le)) (by positivity)
      _ ≤ max D0 (2 * (N : ℝ) ^ A) * (t : ℝ) ^ (-A) := by
          gcongr
          exact le_max_right _ _

end OscPre

/-! ## Section 4: Prefix-Conditioned Window Limit & Final Proof of S0315 -/

section PrefixWindow

def P_pre (k0 r : ℕ) (u : Fin (k0 - 1) → ℕ) : Prop :=
  ((3 : ZMod (2 ^ k0))⁻¹) ^ (k0 - 1) *
    ((2 : ZMod (2 ^ k0)) ^ psum u (k0 - 1) - (s19% t2_d (k0 - 1) u : ZMod (2 ^ k0))) =
    (r : ZMod (2 ^ k0))

lemma P_pre_iff {k0 r : ℕ} (hk0 : 2 ≤ k0) (hr : r < 2 ^ k0) {N : ℕ} (hN : N % 2 = 1) :
    N % 2 ^ k0 = r ↔ P_pre k0 r (valVec (k0 - 1) N) := by
  set s := k0 - 1
  have hs1 : s + 1 = k0 := by omega
  have hcop : Nat.Coprime 3 (2 ^ k0) := by
    have : Nat.Coprime 3 2 := by decide
    exact this.pow_right k0
  have h3inv : (3 : ZMod (2 ^ k0)) * (3 : ZMod (2 ^ k0))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 3 hcop
  have hM := s19% t2_M s N
  have hps : s ≤ psum (valVec s N) s := by
    have h1 : ∀ i : Fin s, 1 ≤ valVec s N i := s19% t2_ak hN s
    calc
      s = ∑ _i : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin s, valVec s N i := Finset.sum_le_sum fun i _ => h1 i
      _ = psum (valVec s N) s := by simp [psum]
  have hsy_odd : (syr^[s] N) % 2 = 1 := s19% t2_z hN s
  have hmod_pow : ((2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s) * (syr^[s] N : ZMod (2 ^ k0)) =
      (2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s := by
    have hq : syr^[s] N = 2 * (syr^[s] N / 2) + 1 := by omega
    have hdvd : 2 ^ k0 ∣ 2 ^ (psum (valVec s N) s + 1) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hzero : ((2 : ZMod (2 ^ k0)) ^ (psum (valVec s N) s + 1)) = 0 := by
      have h0 : ((2 ^ (psum (valVec s N) s + 1) : ℕ) : ZMod (2 ^ k0)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa using h0
    calc
      ((2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s) * (syr^[s] N : ZMod (2 ^ k0))
          = ((2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s) *
              (2 * ((syr^[s] N / 2 : ℕ) : ZMod (2 ^ k0)) + 1) := by
            conv_lhs => rw [hq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      _ = ((2 : ZMod (2 ^ k0)) ^ (psum (valVec s N) s + 1)) * ((syr^[s] N / 2 : ℕ) : ZMod (2 ^ k0)) +
            (2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s := by
            rw [pow_succ]; ring
      _ = (2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s := by rw [hzero, zero_mul, zero_add]
  have hN_eq : (N : ZMod (2 ^ k0)) =
      ((3 : ZMod (2 ^ k0))⁻¹) ^ s *
        ((2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s - (s19% t2_d s (valVec s N) : ZMod (2 ^ k0))) := by
    have hcast : (3 : ZMod (2 ^ k0)) ^ s * (N : ZMod (2 ^ k0)) +
        (s19% t2_d s (valVec s N) : ZMod (2 ^ k0)) =
        (2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s * (syr^[s] N : ZMod (2 ^ k0)) := by
      have := congr_arg (fun z : ℕ => (z : ZMod (2 ^ k0))) hM
      push_cast at this
      exact this
    rw [hmod_pow] at hcast
    have hsub : (3 : ZMod (2 ^ k0)) ^ s * (N : ZMod (2 ^ k0)) =
        (2 : ZMod (2 ^ k0)) ^ psum (valVec s N) s - (s19% t2_d s (valVec s N) : ZMod (2 ^ k0)) :=
      eq_sub_of_add_eq hcast
    rw [← hsub, ← mul_assoc, ← mul_pow, mul_comm ((3 : ZMod (2 ^ k0))⁻¹) 3, h3inv, one_pow, one_mul]
  have hmod_iff : N % 2 ^ k0 = r ↔ (N : ZMod (2 ^ k0)) = (r : ZMod (2 ^ k0)) := by
    constructor
    · intro h
      rw [← ZMod.natCast_mod N (2 ^ k0), h]
    · intro h
      have hv := congr_arg ZMod.val h
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hv
      exact hv
  rw [hmod_iff, hN_eq]
  rfl

def p_P_pre (k0 r : ℕ) : ℝ :=
  E_geom2 (k0 - 1) (fun a_pre => if P_pre k0 r a_pre then (1 : ℝ) else 0)

lemma p_P_pre_nn (k0 r : ℕ) : 0 ≤ p_P_pre k0 r :=
  E_geom2_nonneg fun _ => by split_ifs <;> positivity

lemma p_P_pre_le_one (k0 r : ℕ) : p_P_pre k0 r ≤ 1 := by
  have h := E_geom2_mono (fun _ => by split_ifs <;> positivity)
    (fun a => show (if P_pre k0 r a then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
    ⟨1, fun _ => by norm_num⟩
  exact h.trans_eq (E_geom2_const (k0 - 1) 1)

def t2_h_pre (k0 r : ℕ) (x : ℝ) (E : ℕ → Prop) (n : ℕ) : ℝ :=
  let k := n - s19% t2_c x
  (3 : ℝ) ^ k * ∑ a ∈ (s19% t2_v x k).filter (fun a =>
      P_pre k0 r (fun i : Fin (k0 - 1) => if h : i.1 < k then a ⟨i.1, h⟩ else 0)),
    ((2 : ℝ) ^ psum a k)⁻¹ *
      ∑ M ∈ (s19% t2_q x E).filter (fun M : ℕ => (M : ZMod (3 ^ k)) = offsetZMod k k a), (M : ℝ)⁻¹

lemma t2_h_pre_nn (k0 r : ℕ) (x : ℝ) (E : ℕ → Prop) (n : ℕ) : 0 ≤ t2_h_pre k0 r x E n := by
  unfold t2_h_pre
  positivity

lemma t2_h_pre_le_h (k0 r : ℕ) (x : ℝ) (E : ℕ → Prop) (n : ℕ) :
    t2_h_pre k0 r x E n ≤ s19% t2_h x E n := by
  unfold t2_h_pre
  change (3 : ℝ) ^ (n - s19% t2_c x) * _ ≤
    (3 : ℝ) ^ (n - s19% t2_c x) * ∑ a ∈ s19% t2_v x (n - s19% t2_c x),
      ((2 : ℝ) ^ psum a (n - s19% t2_c x))⁻¹ *
        ∑ M ∈ (s19% t2_q x E).filter (fun M : ℕ =>
          (M : ZMod (3 ^ (n - s19% t2_c x))) = offsetZMod (n - s19% t2_c x) (n - s19% t2_c x) a), (M : ℝ)⁻¹
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
    (by positivity)

lemma o_ge_c_add_s {x y : ℝ} (hx : s19% t2_k x) (hy : s19% t2_p x y) {n : ℕ}
    (hn : n ∈ s19% t2_o x y) (s0 : ℕ) (hLx : 500 * (s0 : ℝ) ≤ Real.log x) :
    2 * s19% t2_c x + s0 ≤ n := by
  have hF := (s19% t2_F hx hy hn).2.2.1
  change Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ (4 / 5 : ℝ) ≤ n at hF
  have hB : (3 / 1000 : ℝ) * Real.log x ≤ n := by
    have h1 : (1 / 1000 : ℝ) * Real.log x ≤ Real.log (y / x) := by
      have h1 := s19% t2_p.lxy hy
      have ha : (alpha - 1 : ℝ) = 1 / 1000 := by norm_num [alpha]
      rw [ha] at h1
      exact h1
    have h2 : (3 / 1000 : ℝ) * Real.log x ≤ Real.log (y / x) / Real.log (4 / 3) := by
      have hl43 : Real.log (4 / 3) ≤ 1 / 3 := s19% t2_D
      have hl43_pos : 0 < Real.log (4 / 3) := s19% t2_l
      rw [le_div_iff₀ hl43_pos]
      nlinarith [(s19% t2_k.Lp hx)]
    have h3 : (0 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) := Real.rpow_nonneg (s19% t2_k.Lp hx).le _
    linarith
  have hc : (s19% t2_c x : ℝ) ≤ Real.log x / 100000 :=
    Nat.floor_le (div_nonneg (s19% t2_k.Lp hx).le (by norm_num))
  have hcast : ((2 * s19% t2_c x + s0 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    nlinarith [(s19% t2_k.Lp hx)]
  exact_mod_cast hcast

lemma t2_aD_pre_aux (k0 r t : ℕ) {x y C14 : ℝ} (hx : s19% t2_k x) (hC14 : 0 < C14)
    (hosc : ∀ n m : ℕ, 1 ≤ m → m ≤ n → osc m n ≤ C14 * (m : ℝ) ^ (-1 : ℝ))
    {Cpre : ℝ} (hCpre : 0 < Cpre)
    (hosc_pre : ∀ t' : ℕ, 1 ≤ t' → ∀ u : ZMod (3 ^ ((k0 - 1) + t')),
      osc_pre (k0 - 1) t' u ≤ Cpre * (t' : ℝ) ^ (-1 : ℝ))
    (hLC : 800000 * (Cpre + C14) + 4 ≤ Real.log x)
    (hy : s19% t2_p x y) {n : ℕ} (hn : n ∈ s19% t2_o x y) (E : ℕ → Prop)
    (hkt : (k0 - 1) + t = n - s19% t2_c x) (hct : s19% t2_c x ≤ t) :
    |t2_h_pre k0 r x E n - p_P_pre k0 r * s19% t2_N x E| ≤
      (800000 * (Cpre + C14) + 4) * (Real.log x)⁻¹ := by
  set L := Real.log x
  have hLp : 0 < L := (s19% t2_k.Lp hx)
  set s0 := k0 - 1
  set c := s19% t2_c x
  set k := s0 + t
  have hs0k : s0 ≤ k := Nat.le_add_right s0 t
  have ht1 : 1 ≤ t := lt_of_lt_of_le (s19% t2_k.m1 hx) hct
  have hkle : k ≤ s19% t2_a x := by
    have := (s19% t2_F hx hy hn).2.1
    omega
  obtain ⟨hbound, _, _⟩ := s19% t2_aC hx hy hn E
  set C := s19% t2_q x E
  set Z := s19% t2_N x E
  let rM : ZMod (3 ^ k) → ℝ := fun X =>
    (3 : ℝ) ^ k * ∑ M ∈ C.filter (fun M : ℕ => (M : ZMod (3 ^ k)) = X), (M : ℝ)⁻¹
  have hrM_nn : ∀ X, 0 ≤ rM X := fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hrM_le : ∀ X, rM X ≤ 4 := by
    have hbound' : ∀ X : ZMod (3 ^ k),
        (3 : ℝ) ^ k * ∑ M ∈ C.filter (fun M : ℕ => (M : ZMod (3 ^ k)) = X), (M : ℝ)⁻¹ ≤ 4 := by
      rw [hkt]; exact hbound
    exact hbound'
  let f : (Fin k → ℕ) → ℝ := fun a =>
    if P_pre k0 r (fun i : Fin s0 => a ⟨i.1, lt_of_lt_of_le i.2 hs0k⟩) then rM (offsetZMod k k a) else 0
  let f1 : (Fin k → ℕ) → ℝ := fun a => if a ∈ s19% t2_v x k then f a else 0
  let f2 : (Fin k → ℕ) → ℝ := fun a => if a ∉ s19% t2_v x k then f a else 0
  have hf_bound : ∀ (P : (Fin k → ℕ) → Prop) [DecidablePred P], ∃ B, ∀ a, |if P a then f a else 0| ≤ B :=
    fun P _ => ⟨4, fun a => by
      dsimp only [f]
      split_ifs
      all_goals first | exact (abs_of_nonneg (hrM_nn _)).trans_le (hrM_le _) | norm_num⟩
  have hA_eq : t2_h_pre k0 r x E n = E_geom2 k f1 := by
    unfold t2_h_pre
    dsimp only
    rw [← hkt]
    rw [s19% t2_aG k]
    dsimp only [f1, f]
    rw [Finset.mul_sum]
    have hfilt : (s19% t2_v x k).filter (fun a =>
        P_pre k0 r (fun i : Fin s0 => if h : i.1 < k then a ⟨i.1, h⟩ else 0)) =
        (s19% t2_v x k).filter (fun a => P_pre k0 r (fun i : Fin s0 => a ⟨i.1, lt_of_lt_of_le i.2 hs0k⟩)) := by
      refine Finset.filter_congr fun a _ => ?_
      rw [show (fun i : Fin s0 => if h : i.1 < k then a ⟨i.1, h⟩ else 0) =
          (fun i : Fin s0 => a ⟨i.1, lt_of_lt_of_le i.2 hs0k⟩) from
        funext fun i => dif_pos (lt_of_lt_of_le i.2 hs0k)]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 := (s19% t2_H.mp ha).1
    by_cases hp : P_pre k0 r (fun i : Fin s0 => a ⟨i.1, lt_of_lt_of_le i.2 hs0k⟩)
    · simp only [hp, ↓reduceIte]
      rw [s19% t2_aK ha1]
      simp only [rM, C]
      ring
    · simp only [hp, ↓reduceIte, mul_zero]
  have hdiff_tail : |t2_h_pre k0 r x E n - E_geom2 k f| ≤ 2 * (L ^ 2)⁻¹ := by
    have hF : E_geom2 k f = E_geom2 k f1 + E_geom2 k f2 := by
      rw [← E_geom2_add (hf_bound (· ∈ s19% t2_v x k)) (hf_bound (· ∉ s19% t2_v x k))]
      congr 1; funext a; by_cases h : a ∈ s19% t2_v x k <;> simp [f1, f2, h]
    have hu : 0 ≤ E_geom2 k f2 := E_geom2_nonneg fun a => by
      by_cases h : a ∈ s19% t2_v x k <;> by_cases hp : P_pre k0 r (fun i : Fin s0 => a ⟨i.1, lt_of_lt_of_le i.2 hs0k⟩) <;>
        simp [f2, f, h, hp, hrM_nn]
    have hle_tail : E_geom2 k f2 ≤ 4 * E_geom2 (s19% t2_a x) (fun a => if ¬ s19% t2_g x (s19% t2_a x) a then 1 else 0) := by
      let s : (Fin k → ℕ) → ℝ := fun a => if ¬ s19% t2_g x k a then 1 else 0
      calc
        E_geom2 k f2 = E_geom2 k (fun a => if ¬ s19% t2_g x k a then f a else 0) :=
            s19% t2_ah k fun a hp => by
              have h1 : a ∈ s19% t2_v x k ↔ s19% t2_g x k a := by
                simp only [s19% t2_H]; exact ⟨And.right, fun h => ⟨hp, h⟩⟩
              simp [f2, h1]
        _ ≤ E_geom2 k (fun a => (4 : ℝ) * s a) :=
            E_geom2_mono
              (fun a => by dsimp only [f]; split_ifs <;> simp [hrM_nn])
              (fun a => by
                dsimp only [s, f]
                by_cases h : s19% t2_g x k a
                · simp [h]
                · split_ifs
                  · simp [h]; exact hrM_le _
                  · simp [h])
              ⟨4, fun _ => by dsimp only [s]; split_ifs <;> norm_num⟩
        _ = 4 * E_geom2 k s := E_geom2_smul 4 s
        _ = 4 * E_geom2 (s19% t2_a x) (fun a => s (fun i : Fin k => a ⟨i.1, lt_of_lt_of_le i.2 hkle⟩)) := by
            rw [s19% t2_Q hkle]
        _ ≤ 4 * E_geom2 (s19% t2_a x) (fun a => if ¬ s19% t2_g x (s19% t2_a x) a then 1 else 0) := by
            refine mul_le_mul_of_nonneg_left (E_geom2_mono (fun _ => by dsimp only [s]; split_ifs <;> norm_num) (fun a => ?_)
              ⟨1, fun _ => by split_ifs <;> norm_num⟩) (by norm_num)
            dsimp only [s]
            by_cases h1 : s19% t2_g x k (fun i : Fin k => a ⟨i.1, lt_of_lt_of_le i.2 hkle⟩)
            · simp [h1]; split_ifs <;> norm_num
            · have h2 : ¬ s19% t2_g x (s19% t2_a x) a := fun h => h1 fun j hj => by
                rw [s19% t2_A hkle a hj]; exact h j (hj.trans hkle)
              simp [h1, h2]
    have h4 : 4 * (2 * L ^ 2)⁻¹ = 2 * (L ^ 2)⁻¹ := by field_simp [hLp.ne']; ring
    rw [hA_eq, hF, show E_geom2 k f1 - (E_geom2 k f1 + E_geom2 k f2) = -E_geom2 k f2 by ring,
      abs_neg, abs_of_nonneg hu]
    linarith [(s19% t2_ay hx).1]
  have hf_pre_eq : E_geom2 k f =
      E_geom2 s0 (fun a_pre => if P_pre k0 r a_pre then
        ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X else 0) := by
    have hC_eq : (E_geom2 k f : ℂ) =
        E_geom2C s0 (fun a_pre => if P_pre k0 r a_pre then
          ∑ X : ZMod (3 ^ k), (rM X : ℂ) * (p_pre s0 t (offsetZMod s0 k a_pre) X : ℂ) else 0) := by
      rw [← s19% t3_R k f, s19% t3_A s0 t]
      congr 1; funext a_pre
      have hcast_f : (fun v : Fin t → ℕ => (f (Fin.append a_pre v) : ℂ)) =
          (fun v => if P_pre k0 r a_pre then (rM (offsetZMod k k (Fin.append a_pre v)) : ℂ) else 0) := by
        funext v
        have ha_eq : (fun i : Fin s0 => Fin.append a_pre v ⟨i.1, lt_of_lt_of_le i.2 hs0k⟩) = a_pre := by
          funext i; simp [Fin.append, Fin.addCases]
        dsimp only [f]
        rw [ha_eq]
        split_ifs <;> rfl
      rw [hcast_f]
      by_cases hp : P_pre k0 r a_pre
      · simp only [hp, ↓reduceIte]
        have hoz : ∀ v : Fin t → ℕ, (rM (offsetZMod k k (Fin.append a_pre v)) : ℂ) =
            ∑ X : ZMod (3 ^ k), (rM X : ℂ) *
              (if offsetZMod k k (Fin.append a_pre v) = X then (1 : ℂ) else 0) := by
          intro v; simp [mul_ite, Finset.sum_ite_eq, Finset.mem_univ]
        simp_rw [hoz]
        rw [s19% t3_U Finset.univ _ (fun X _ => ⟨4, fun _ => by split_ifs <;> simp [abs_of_nonneg (hrM_nn _), hrM_le]⟩)]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [s19% t3_S]
        congr 1
        rw [show (fun v : Fin t → ℕ => if offsetZMod k k (Fin.append a_pre v) = X then (1 : ℂ) else 0) =
            (fun v => ((if offsetZMod k k (Fin.append a_pre v) = X then (1 : ℝ) else 0 : ℝ) : ℂ)) from
          by funext v; split_ifs <;> simp]
        rw [s19% t3_R t]
        congr 1
        unfold p_pre
        symm
        rw [← s19% t2_aI t _ ⟨1, fun _ => by split_ifs <;> norm_num⟩]
        congr 1; funext v
        have h1 : offsetRevZMod t k (fun i => v i.rev) = offsetZMod t k v := by
          rw [← s19% t2_aN t k (fun i => v i.rev)]
          congr 1; funext i; simp
        have h2 : psum (fun i => v i.rev) t = psum v t := by
          simp only [psum, Fin.isLt, ↓reduceDIte]
          exact Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun _ => rfl
        rw [h1, h2, ← oz_append s0 t a_pre v]
      · simp [hp, s19% t3_C]
    have hR_eq : (E_geom2 s0 (fun a_pre => if P_pre k0 r a_pre then
        ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X else 0) : ℂ) =
        E_geom2C s0 (fun a_pre => if P_pre k0 r a_pre then
          ∑ X : ZMod (3 ^ k), (rM X : ℂ) * (p_pre s0 t (offsetZMod s0 k a_pre) X : ℂ) else 0) := by
      rw [← s19% t3_R]
      congr 1; funext a_pre; split_ifs <;> simp
    exact Complex.ofReal_injective (hC_eq.trans hR_eq.symm)
  let φc := ZMod.castHom (pow_dvd_pow 3 (hct.trans (Nat.le_add_left t s0))) (ZMod (3 ^ c))
  have havg_sum : ∑ X : ZMod (3 ^ k), rM X * (((3 : ℝ) ^ (k - c))⁻¹ * syracProb c (φc X)) = Z := by
    have hS : (3 : ℝ) ^ k * ((3 : ℝ) ^ (k - c))⁻¹ = (3 : ℝ) ^ c := by
      have hck : c ≤ k := hct.trans (Nat.le_add_left t s0)
      have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ c * (3 : ℝ) ^ (k - c) := by
        rw [← pow_add, Nat.add_sub_cancel' hck]
      rw [hpow]
      exact mul_inv_cancel_right₀ (by positivity) _
    calc
      ∑ X : ZMod (3 ^ k), rM X * (((3 : ℝ) ^ (k - c))⁻¹ * syracProb c (φc X))
          = (3 : ℝ) ^ c * ∑ X : ZMod (3 ^ k),
              ∑ M ∈ C.filter (fun M : ℕ => (M : ZMod (3 ^ k)) = X),
                syracProb c (M : ZMod (3 ^ c)) * (M : ℝ)⁻¹ := by
            rw [← hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ => ?_
            simp only [rM, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun M hM => ?_
            have hMX := (Finset.mem_filter.mp hM).2
            rw [← hMX, map_natCast]
            ring
      _ = Z := by
            dsimp only [Z]
            exact congrArg ((3 : ℝ) ^ c * ·)
              (Finset.sum_fiberwise_of_maps_to (g := fun M : ℕ => (M : ZMod (3 ^ k)))
                (fun _ _ => Finset.mem_univ _) _)
  have hinner_diff : ∀ a_pre : Fin s0 → ℕ,
      |∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X - Z| ≤
        4 * (Cpre * (t : ℝ) ^ (-1 : ℝ) + C14 * (c : ℝ) ^ (-1 : ℝ)) := by
    intro a_pre
    rw [← havg_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ X : ZMod (3 ^ k), |rM X * p_pre s0 t (offsetZMod s0 k a_pre) X -
          rM X * (((3 : ℝ) ^ (k - c))⁻¹ * syracProb c (φc X))|
          ≤ ∑ X : ZMod (3 ^ k), 4 * |p_pre s0 t (offsetZMod s0 k a_pre) X -
              ((3 : ℝ) ^ (k - c))⁻¹ * syracProb c (φc X)| := by
            refine Finset.sum_le_sum fun X _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hrM_nn X)]
            exact mul_le_mul_of_nonneg_right (hrM_le X) (abs_nonneg _)
      _ = 4 * osc_pre_c s0 c t hct (offsetZMod s0 k a_pre) := by
            rw [← Finset.mul_sum]; rfl
      _ ≤ 4 * (osc_pre s0 t (offsetZMod s0 k a_pre) + osc c t) := by
            gcongr; exact osc_pre_c_le hct _
      _ ≤ 4 * (Cpre * (t : ℝ) ^ (-1 : ℝ) + C14 * (c : ℝ) ^ (-1 : ℝ)) := by
            gcongr
            · exact hosc_pre t ht1 _
            · exact hosc t c (s19% t2_k.m1 hx) hct
  have hc_inv : (c : ℝ) ^ (-1 : ℝ) ≤ 200000 * L⁻¹ := by
    rw [Real.rpow_neg_one, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Nat.cast_pos.mpr (s19% t2_k.m1 hx)) hLp]
    linarith [s19% t2_k.mL hx]
  have ht_inv : (t : ℝ) ^ (-1 : ℝ) ≤ 200000 * L⁻¹ := by
    have hct_r : (c : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hct
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (s19% t2_k.m1 hx)
    have ht_inv1 : (t : ℝ) ^ (-1 : ℝ) ≤ (c : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ hc_pos hct_r
    exact ht_inv1.trans hc_inv
  have hmain_diff : |E_geom2 k f - p_P_pre k0 r * Z| ≤
      800000 * (Cpre + C14) * L⁻¹ := by
    rw [hf_pre_eq]
    have hZ_eq : p_P_pre k0 r * Z = E_geom2 s0 (fun a_pre => if P_pre k0 r a_pre then Z else 0) := by
      unfold p_P_pre
      rw [mul_comm, ← E_geom2_smul Z (fun a_pre => if P_pre k0 r a_pre then (1 : ℝ) else 0)]
      congr 1; funext a_pre; split_ifs <;> ring
    rw [hZ_eq]
    have hb1 : ∃ B, ∀ a_pre : Fin s0 → ℕ,
        |if P_pre k0 r a_pre then ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X else 0| ≤ B := by
      refine ⟨4, fun a_pre => ?_⟩
      split_ifs
      · rw [abs_of_nonneg (Finset.sum_nonneg fun X _ => mul_nonneg (hrM_nn X) (p_pre_nn _ _ _ _))]
        calc
          ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X
              ≤ ∑ X : ZMod (3 ^ k), 4 * p_pre s0 t (offsetZMod s0 k a_pre) X :=
                Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (hrM_le X) (p_pre_nn _ _ _ _)
          _ = 4 := by rw [← Finset.mul_sum, p_pre_sum, mul_one]
      · simp
    have hb2 : ∃ B, ∀ a_pre : Fin s0 → ℕ, |if P_pre k0 r a_pre then Z else 0| ≤ B :=
      ⟨|Z|, fun _ => by split_ifs <;> simp⟩
    have hsub_eg : E_geom2 s0 (fun a_pre => if P_pre k0 r a_pre then
          ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X else 0) -
        E_geom2 s0 (fun a_pre => if P_pre k0 r a_pre then Z else 0) =
        E_geom2 s0 (fun a_pre => if P_pre k0 r a_pre then
          ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X - Z else 0) := by
      rw [sub_eq_iff_eq_add, ← E_geom2_add _ hb2]
      · congr 1; funext a_pre; split_ifs <;> ring
      · exact ⟨4 + |Z|, fun a_pre => by
          split_ifs
          · exact (abs_sub _ _).trans (add_le_add (by
              rw [abs_of_nonneg (Finset.sum_nonneg fun X _ => mul_nonneg (hrM_nn X) (p_pre_nn _ _ _ _))]
              calc
                ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X
                    ≤ ∑ X : ZMod (3 ^ k), 4 * p_pre s0 t (offsetZMod s0 k a_pre) X :=
                      Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (hrM_le X) (p_pre_nn _ _ _ _)
                _ = 4 := by rw [← Finset.mul_sum, p_pre_sum, mul_one]) le_rfl)
          · simp; positivity⟩
    rw [hsub_eg]
    let B := 4 * (Cpre * (t : ℝ) ^ (-1 : ℝ) + C14 * (c : ℝ) ^ (-1 : ℝ))
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    let g : (Fin s0 → ℕ) → ℝ := fun a_pre => if P_pre k0 r a_pre then
        ∑ X : ZMod (3 ^ k), rM X * p_pre s0 t (offsetZMod s0 k a_pre) X - Z else 0
    have hg_bound : ∀ a_pre, |g a_pre| ≤ B := fun a_pre => by
      dsimp [g]; split_ifs
      · exact hinner_diff a_pre
      · simp [hB_nn]
    have hleB : E_geom2 s0 g ≤ B := by
      have h1 : E_geom2 s0 (fun a_pre => B + g a_pre) ≤ 2 * B :=
        (E_geom2_mono (fun a_pre => by linarith [(abs_le.mp (hg_bound a_pre)).1])
          (fun a_pre => by linarith [(abs_le.mp (hg_bound a_pre)).2])
          ⟨2 * B, fun a_pre => by linarith [(abs_le.mp (hg_bound a_pre)).2]⟩).trans_eq
          (E_geom2_const s0 (2 * B))
      have h2 : E_geom2 s0 (fun a_pre => B + g a_pre) = B + E_geom2 s0 g := by
        rw [E_geom2_add ⟨B, fun _ => by rw [abs_of_nonneg hB_nn]⟩ ⟨B, hg_bound⟩, E_geom2_const]
      linarith
    have hgeB : -B ≤ E_geom2 s0 g := by
      have h3 : E_geom2 s0 (fun a_pre => B - g a_pre) ≤ 2 * B :=
        (E_geom2_mono (fun a_pre => by linarith [(abs_le.mp (hg_bound a_pre)).2])
          (fun a_pre => by linarith [(abs_le.mp (hg_bound a_pre)).1])
          ⟨2 * B, fun a_pre => by linarith [(abs_le.mp (hg_bound a_pre)).1]⟩).trans_eq
          (E_geom2_const s0 (2 * B))
      have h4 : E_geom2 s0 (fun a_pre => B - g a_pre) = B - E_geom2 s0 g := by
        rw [show (fun a_pre => B - g a_pre) = (fun a_pre => B + (-1 : ℝ) * g a_pre) from by funext a_pre; ring]
        rw [E_geom2_add ⟨B, fun _ => by rw [abs_of_nonneg hB_nn]⟩ ⟨B, fun a_pre => by simpa using hg_bound a_pre⟩,
          E_geom2_const, E_geom2_smul]
        ring
      linarith
    have habs_le : |E_geom2 s0 g| ≤ B := abs_le.mpr ⟨hgeB, hleB⟩
    refine habs_le.trans ?_
    dsimp [B]
    have h1 : Cpre * (t : ℝ) ^ (-1 : ℝ) + C14 * (c : ℝ) ^ (-1 : ℝ) ≤ (Cpre + C14) * (200000 * L⁻¹) := by
      nlinarith [ht_inv, hc_inv]
    linarith
  have hL2 : 2 * (L ^ 2)⁻¹ ≤ 4 * L⁻¹ := by
    have hL1 : 1 ≤ L := by nlinarith [hLC]
    have : L ≤ L ^ 2 := by nlinarith
    have hinv : (L ^ 2)⁻¹ ≤ L⁻¹ := inv_anti₀ hLp this
    have hLi : 0 < L⁻¹ := inv_pos.mpr hLp
    linarith
  exact (abs_sub_le _ (E_geom2 k f) _).trans (by linarith)

lemma t2_aD_pre (k0 r : ℕ) {x y C14 : ℝ} (hx : s19% t2_k x) (hC14 : 0 < C14)
    (hosc : ∀ n m : ℕ, 1 ≤ m → m ≤ n → osc m n ≤ C14 * (m : ℝ) ^ (-1 : ℝ))
    {Cpre : ℝ} (hCpre : 0 < Cpre)
    (hosc_pre : ∀ t : ℕ, 1 ≤ t → ∀ u : ZMod (3 ^ ((k0 - 1) + t)),
      osc_pre (k0 - 1) t u ≤ Cpre * (t : ℝ) ^ (-1 : ℝ))
    (hLC : 800000 * (Cpre + C14) + 4 ≤ Real.log x)
    (hLs : 500 * ((k0 - 1 : ℕ) : ℝ) ≤ Real.log x)
    (hy : s19% t2_p x y) {n : ℕ} (hn : n ∈ s19% t2_o x y) (E : ℕ → Prop) :
    |t2_h_pre k0 r x E n - p_P_pre k0 r * s19% t2_N x E| ≤
      (800000 * (Cpre + C14) + 4) * (Real.log x)⁻¹ := by
  have h2cs := o_ge_c_add_s hx hy hn (k0 - 1) hLs
  exact t2_aD_pre_aux k0 r (n - s19% t2_c x - (k0 - 1)) hx hC14 hosc hCpre hosc_pre hLC hy hn E
    (by omega) (by omega)

set_option maxHeartbeats 800000 in
lemma t2_aV_pre {k0 r : ℕ} (hk0 : 2 ≤ k0) (hr : r < 2 ^ k0) {x y : ℝ}
    (hx : s19% t2_k x) (hy : s19% t2_p x y) (hLs : 500 * ((k0 - 1 : ℕ) : ℝ) ≤ Real.log x)
    (E : ℕ → Prop) :
    |logProb (s19% t2_b y) (fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r) -
        (((alpha - 1) / 2) * Real.log y)⁻¹ * ∑ n ∈ s19% t2_o x y, t2_h_pre k0 r x E n| ≤
      40000000 * ((Real.log x) ^ (4 / 5 : ℝ) / Real.log x) := by
  obtain ⟨_, q5, he, q8, _⟩ := s19% t2_X hx hy
  set L := Real.log x
  have hLp : 0 < L := (s19% t2_k.Lp hx)
  set e4 := L ^ (4 / 5 : ℝ)
  set W := s19% t2_b y
  set I := s19% t2_o x y
  set i := ((alpha - 1) / 2) * Real.log y
  set E' := s19% t2_q x E
  set C := logWeight W
  set v := C⁻¹
  set rad := x ^ (-(1 / 2 : ℝ))
  let w : ℕ → Prop := fun N => s19% t2_g x (s19% t2_a x) (valVec (s19% t2_a x) N)
  have hC_pos : 0 < C := by linarith
  have hv_pos : 0 < v := inv_pos.mpr hC_pos
  have hrad_nn : 0 ≤ rad := Real.rpow_nonneg (s19% t2_k.x0 hx).le _
  have hq2 : logProb W (fun N => ¬ w N) ≤ (L ^ 2)⁻¹ := (s19% t2_ay hx).2 y hy
  have hI_card : (I.card : ℝ) ≤ L := by
    have hsub : I ⊆ Finset.Icc 1 (s19% t2_a x) := fun n hn => by
      obtain ⟨h2m, hna, _, _⟩ := s19% t2_F hx hy hn
      exact Finset.mem_Icc.mpr ⟨by linarith [s19% t2_k.m1 hx], hna⟩
    have hc : I.card ≤ s19% t2_a x := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr hc).trans (by
      have h1 : (s19% t2_a x : ℝ) ≤ L / (10 * Real.log 2) := Nat.floor_le (div_nonneg hLp.le (by positivity))
      have h2 : 10 * Real.log 2 ≥ 1 := by nlinarith [Real.log_two_gt_d9]
      nlinarith [div_le_self hLp.le h2])
  let P1 : ℕ → ℝ := fun n => logProb W (fun N => syr^[n - s19% t2_c x] N ∈ E' ∧ w N ∧ N % 2 ^ k0 = r)
  let A_n : ℕ → ℝ := fun n => logProb W (fun N => syr^[n - s19% t2_c x] N ∈ E' ∧
    s19% t2_g x (n - s19% t2_c x) (valVec (n - s19% t2_c x) N) ∧ N % 2 ^ k0 = r)
  have hs1 : |logProb W (fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r) - ∑ n ∈ I, P1 n| ≤
      (L ^ 2)⁻¹ + 8000 * (e4 / L) := by
    have h0 : logProb W (fun N => (E (passLoc x N) ∧ N % 2 ^ k0 = r ∧ w N) ∧ passTime x N ∈ I) = ∑ n ∈ I, P1 n := by
      let Q : ℕ → Prop := fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r ∧ w N
      have hf : logProb W (fun N => Q N ∧ passTime x N ∈ I) = ∑ n ∈ I, logProb W (fun N => Q N ∧ passTime x N = n) := by
        unfold logProb
        rw [← Finset.sum_div]
        congr 1
        have hf1 := Finset.sum_fiberwise_eq_sum_filter (W.filter Q) I (fun N => passTime x N) (fun N => (N : ℝ)⁻¹)
        simp only [Finset.filter_filter] at hf1
        exact (Finset.sum_congr (by ext N; simp) (fun _ _ => rfl)).trans hf1.symm |>.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr (by ext N; simp) (fun _ _ => rfl))
      rw [show logProb W (fun N => (E (passLoc x N) ∧ N % 2 ^ k0 = r ∧ w N) ∧ passTime x N ∈ I) =
          ∑ n ∈ I, logProb W (fun N => Q N ∧ passTime x N = n) from hf]
      refine Finset.sum_congr rfl fun n hn => s19% t2_0 fun N hN => ?_
      constructor
      · rintro ⟨⟨hE, hrN, hw⟩, hpt⟩
        exact ⟨(s19% t2_aA hx hy hn hN hw E).mp ⟨hpt, hE⟩, hw, hrN⟩
      · rintro ⟨hsy, hw, hrN⟩
        obtain ⟨hpt, hE⟩ := (s19% t2_aA hx hy hn hN hw E).mpr hsy
        exact ⟨⟨hE, hrN, hw⟩, hpt⟩
    rw [← h0]
    have h_ae : |logProb W (fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r) -
          logProb W (fun N => (E (passLoc x N) ∧ N % 2 ^ k0 = r ∧ w N) ∧ passTime x N ∈ I)| ≤
        logProb W (fun N => ¬ (w N ∧ y * Real.exp e4 ≤ N ∧ (N : ℝ) ≤ y ^ alpha * Real.exp (-e4))) :=
      s19% t2_ae fun N hN hR =>
        ⟨fun h => ⟨⟨h.1, h.2, hR.1⟩, (s19% t2_az hx hy hN hR.1).2 hR.2.1 hR.2.2⟩,
          fun h => ⟨h.1.1, h.1.2.1⟩⟩
    refine h_ae.trans ?_
    let B : ℕ → Prop := fun N => (N : ℝ) < y * Real.exp e4 ∨ y ^ alpha * Real.exp (-e4) < N
    have hL_le : logProb W (fun N => ¬ (w N ∧ y * Real.exp e4 ≤ N ∧ (N : ℝ) ≤ y ^ alpha * Real.exp (-e4))) ≤
        logProb W (fun N => ¬ w N ∨ B N) :=
      s19% t2_L fun N _ h => by
        by_cases g : w N
        · right; by_contra b; dsimp only [B] at b; push_neg at b; exact h ⟨g, b.1, b.2⟩
        · exact Or.inl g
    refine hL_le.trans ?_
    linarith [s19% t2_ad W (fun N => ¬ w N) B, s19% t2_aU hx hy]
  have hs2 : |∑ n ∈ I, P1 n - ∑ n ∈ I, A_n n| ≤ L⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ n ∈ I, |P1 n - A_n n| ≤ (L ^ 2)⁻¹ := fun n hn => by
      have hkle : n - s19% t2_c x ≤ s19% t2_a x := by have := (s19% t2_F hx hy hn).2.1; omega
      refine (s19% t2_ae fun N _ (hg : w N) => ?_).trans hq2
      constructor
      · intro h
        refine ⟨h.1, fun j hj => ?_, h.2.2⟩
        rw [show psum (valVec (n - s19% t2_c x) N) j = psum (valVec (s19% t2_a x) N) j from
          s19% t2_A hkle (valVec (s19% t2_a x) N) hj]
        exact hg j (hj.trans hkle)
      · intro h
        exact ⟨h.1, hg, h.2.2⟩
    calc
      ∑ n ∈ I, |P1 n - A_n n| ≤ I.card * (L ^ 2)⁻¹ := s19% t2_t hterm
      _ ≤ L * (L ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hI_card (by positivity)
      _ = L⁻¹ := by field_simp [hLp.ne']
  have hq9 : ∀ n ∈ I, |A_n n - i⁻¹ * t2_h_pre k0 r x E n| ≤ 8 * rad + 32000000 * (L ^ 2)⁻¹ := by
    intro n hn
    obtain ⟨h2m, hnn0, _, _⟩ := s19% t2_F hx hy hn
    set k := n - s19% t2_c x
    have hkle : k ≤ s19% t2_a x := by omega
    have h2cs : 2 * s19% t2_c x + (k0 - 1) ≤ n := o_ge_c_add_s hx hy hn (k0 - 1) hLs
    have hs0k : k0 - 1 ≤ k := by omega
    set q := t2_h_pre k0 r x E n
    set As := (s19% t2_v x k).filter (fun a =>
      P_pre k0 r (fun i : Fin (k0 - 1) => if h : i.1 < k then a ⟨i.1, h⟩ else 0))
    let Fa : (Fin k → ℕ) → Finset ℕ := fun a => E'.filter (fun M : ℕ => (M : ZMod (3 ^ k)) = offsetZMod k k a)
    have hP : A_n n = v * (3 : ℝ) ^ k * ∑ a ∈ As, ((2 : ℝ) ^ psum a k)⁻¹ *
        ∑ M ∈ Fa a, ((M : ℝ) - s19% t2_e k a)⁻¹ := by
      have hA_unfold : A_n n = v * ∑ N ∈ W.filter (fun N => syr^[k] N ∈ E' ∧ s19% t2_g x k (valVec k N) ∧ N % 2 ^ k0 = r), (N : ℝ)⁻¹ := by
        unfold A_n logProb
        dsimp only [v, C, k]
        rw [div_eq_inv_mul]
        congr 1
        convert Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) (fun _ _ => rfl)
      rw [hA_unfold, mul_assoc]
      congr 1
      symm
      calc
        (3 : ℝ) ^ k * ∑ a ∈ As, ((2 : ℝ) ^ psum a k)⁻¹ * ∑ M ∈ Fa a, ((M : ℝ) - s19% t2_e k a)⁻¹
            = ∑ p ∈ As.sigma Fa, ((3 : ℝ) ^ k * ((2 : ℝ) ^ psum p.1 k)⁻¹ * ((p.2 : ℝ) - s19% t2_e k p.1)⁻¹) := by
              rw [Finset.sum_sigma, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Finset.mul_sum]
        _ = ∑ N ∈ W.filter (fun N => syr^[k] N ∈ E' ∧ s19% t2_g x k (valVec k N) ∧ N % 2 ^ k0 = r), (N : ℝ)⁻¹ := by
              refine Finset.sum_bij (fun p _ => (2 ^ psum p.1 k * p.2 - s19% t2_d k p.1) / 3 ^ k) ?_ ?_ ?_ ?_
              · rintro ⟨a, M⟩ hp
                rcases Finset.mem_sigma.mp hp with ⟨ha, hM⟩
                rcases Finset.mem_filter.mp ha with ⟨ha_v, ha_P⟩
                rcases Finset.mem_filter.mp hM with ⟨hME, hMZ⟩
                obtain ⟨hN_W, hsy, hvv, _⟩ := s19% t2_Y hx hy hn ha_v hME hMZ
                refine Finset.mem_filter.mpr ⟨hN_W, hsy.symm ▸ hME, hvv.symm ▸ (s19% t2_H.mp ha_v).2, ?_⟩
                have hN_odd : ((2 ^ psum a k * M - s19% t2_d k a) / 3 ^ k) % 2 = 1 := by
                  change _ ∈ logWin y (y ^ alpha) at hN_W
                  unfold logWin at hN_W
                  exact (Finset.mem_filter.mp hN_W).2
                dsimp only at hvv ha_P
                rw [P_pre_iff hk0 hr hN_odd]
                have hvv_sub : valVec (k0 - 1) ((2 ^ psum a k * M - s19% t2_d k a) / 3 ^ k) =
                    fun i : Fin (k0 - 1) => if h : i.1 < k then a ⟨i.1, h⟩ else 0 := by
                  funext j
                  rw [dif_pos (lt_of_lt_of_le j.2 hs0k)]
                  exact congr_fun hvv ⟨j.1, lt_of_lt_of_le j.2 hs0k⟩
                rw [hvv_sub]; exact ha_P
              · rintro ⟨a1, M1⟩ h1 ⟨a2, M2⟩ h2 e
                rcases Finset.mem_sigma.mp h1 with ⟨ha1, hM1⟩
                rcases Finset.mem_filter.mp hM1 with ⟨hME1, hMZ1⟩
                rcases Finset.mem_sigma.mp h2 with ⟨ha2, hM2⟩
                rcases Finset.mem_filter.mp hM2 with ⟨hME2, hMZ2⟩
                obtain ⟨_, hs1, hvv1, _⟩ := s19% t2_Y hx hy hn (Finset.mem_filter.mp ha1).1 hME1 hMZ1
                obtain ⟨_, hs2, hvv2, _⟩ := s19% t2_Y hx hy hn (Finset.mem_filter.mp ha2).1 hME2 hMZ2
                dsimp only at e hs1 hvv1 hs2 hvv2
                have ea : a1 = a2 := by rw [← hvv1, e, hvv2]
                have eM : M1 = M2 := by rw [← hs1, e, hs2]
                subst ea; subst eM; rfl
              · intro N hN_mem
                rw [Finset.mem_filter] at hN_mem
                have hN_odd : N % 2 = 1 := (Finset.mem_filter.mp hN_mem.1).2
                obtain ⟨hMZ, hN_eq, _⟩ := s19% t2_ao (s19% t2_M k N)
                have hP_vv : P_pre k0 r (fun i : Fin (k0 - 1) => if h : i.1 < k then valVec k N ⟨i.1, h⟩ else 0) := by
                  have hP0 := (P_pre_iff hk0 hr hN_odd).mp hN_mem.2.2.2
                  have heq : (fun i : Fin (k0 - 1) => if h : i.1 < k then valVec k N ⟨i.1, h⟩ else 0) =
                      valVec (k0 - 1) N := by
                    funext j; rw [dif_pos (lt_of_lt_of_le j.2 hs0k)]; rfl
                  rwa [heq]
                refine ⟨⟨valVec k N, syr^[k] N⟩, Finset.mem_sigma.mpr
                  ⟨Finset.mem_filter.mpr ⟨s19% t2_H.mpr ⟨s19% t2_ak hN_odd k, hN_mem.2.2.1⟩, hP_vv⟩,
                    Finset.mem_filter.mpr ⟨hN_mem.2.1, hMZ⟩⟩, hN_eq.symm⟩
              · rintro ⟨a, M⟩ hp
                rcases Finset.mem_sigma.mp hp with ⟨ha, hM⟩
                rcases Finset.mem_filter.mp hM with ⟨hME, hMZ⟩
                obtain ⟨_, _, _, hR⟩ := s19% t2_Y hx hy hn (Finset.mem_filter.mp ha).1 hME hMZ
                obtain ⟨hoff, hxh, hMp⟩ := s19% t2_aa hx hkle hME
                dsimp only at hR ⊢
                have hu : (M : ℝ) - s19% t2_e k a ≠ 0 := by nlinarith [hoff, hxh, hMp]
                rw [hR]; field_simp [hu]; rw [mul_comm (2 ^ psum a k : ℝ) (M : ℝ)]

    have hS : ∀ a ∈ As, ∀ M ∈ Fa a, (M : ℝ)⁻¹ ≤ ((M : ℝ) - s19% t2_e k a)⁻¹ ∧
        ((M : ℝ) - s19% t2_e k a)⁻¹ ≤ (1 + 2 * rad) * (M : ℝ)⁻¹ := by
      intro a _ M hM
      obtain ⟨hoff, hxh, hMp⟩ := s19% t2_aa hx hkle (Finset.mem_filter.mp hM).1
      set u := (M : ℝ) - s19% t2_e k a
      have hu_pos : 0 < u := by dsimp [u]; nlinarith [hoff, hxh, hMp]
      refine ⟨inv_anti₀ hu_pos (by dsimp [u]; linarith [show (0 : ℝ) ≤ s19% t2_e k a by positivity]), ?_⟩
      have hd : u⁻¹ - (M : ℝ)⁻¹ = s19% t2_e k a / (M * u) := by
        have h1 : (M : ℝ) - u = s19% t2_e k a := by dsimp [u]; ring
        rw [← h1]
        field_simp [hMp.ne', hu_pos.ne']
      have h1 : s19% t2_e k a / (M * u) ≤ 2 * rad * (M : ℝ)⁻¹ := by
        have hmu : (M : ℝ) * ((1 / 2 : ℝ) * M) ≤ M * u :=
          mul_le_mul_of_nonneg_left (by dsimp [u]; nlinarith [hoff, hxh, hMp]) hMp.le
        exact (div_le_div₀ (by positivity) hoff (by positivity) hmu).trans_eq
          (by dsimp [rad]; field_simp [hMp.ne'])
      rw [add_mul, one_mul]; linarith [hd, h1]
    have hq_def : q = (3 : ℝ) ^ k * ∑ a ∈ As, ((2 : ℝ) ^ psum a k)⁻¹ * ∑ M ∈ Fa a, (M : ℝ)⁻¹ := rfl
    have h9 : v * q ≤ A_n n := by
      rw [hP, hq_def, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun M hM => (hS a ha M hM).1) (by positivity))
        (mul_nonneg hv_pos.le (by positivity))
    have hb : A_n n ≤ (1 + 2 * rad) * (v * q) := by
      rw [hP, hq_def, mul_assoc v]
      have hsum_eq : ∑ a ∈ As, ((2 : ℝ) ^ psum a k)⁻¹ * ((1 + 2 * rad) * ∑ M ∈ Fa a, (M : ℝ)⁻¹) =
          (1 + 2 * rad) * ∑ a ∈ As, ((2 : ℝ) ^ psum a k)⁻¹ * ∑ M ∈ Fa a, (M : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun M hM => (hS a ha M hM).2).trans_eq (Finset.mul_sum _ _ _).symm)
            (by positivity))
          (by positivity))
        hv_pos.le).trans_eq ?_
      rw [hsum_eq]; ring
    have hq_nn : 0 ≤ q := t2_h_pre_nn k0 r x E n
    have hq_le : q ≤ 4 := (t2_h_pre_le_h k0 r x E n).trans (s19% t2_aC hx hy hn E).2.2
    have hq4 : |A_n n - v * q| ≤ 8 * rad := by
      have hv1 : v ≤ 1 := (inv_le_one₀ hC_pos).mpr q8
      have hq7 : v * q ≤ 4 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith
    have hq3 : |v * q - i⁻¹ * q| ≤ 32000000 * (L ^ 2)⁻¹ := by
      have hD : (alpha - 1 : ℝ) = 1 / 1000 := by norm_num [alpha]
      have h7 : L ≤ Real.log y := (s19% t2_p.lyL hy)
      have h3 : (1 / 4000 : ℝ) * Real.log y ≤ C := by
        rwa [show (alpha - 1) / 4 = (1 / 4000 : ℝ) by rw [hD]; norm_num] at he
      have hc : (1 / 4000 : ℝ) * L ≤ C := by linarith
      have hi_le : (1 / 2000 : ℝ) * L ≤ i := by
        dsimp [i]; rw [hD]; nlinarith
      have hCi : |C - i| ≤ 1 := by
        have : i = ((alpha - 1) / 2) * Real.log y := rfl
        rw [this]; exact q5
      have hdiff_vi : |v - i⁻¹| ≤ 8000000 * (L ^ 2)⁻¹ := by
        have hi_pos : 0 < i := by linarith
        rw [show v - i⁻¹ = (i - C) / (C * i) by dsimp [v]; field_simp [hC_pos.ne', hi_pos.ne']]
        rw [abs_div, abs_of_pos (mul_pos hC_pos hi_pos), abs_sub_comm]
        have hCi_le : C * i ≥ (1 / 8000000 : ℝ) * L ^ 2 := by nlinarith
        exact (div_le_div₀ (by positivity) hCi (by positivity) hCi_le).trans_eq (by ring)
      rw [← sub_mul, abs_mul, abs_of_nonneg hq_nn]
      exact (mul_le_mul hdiff_vi hq_le hq_nn (by positivity)).trans_eq (by ring)
    exact (abs_sub_le _ (v * q) _).trans (add_le_add hq4 hq3)
  have hsum_an : |∑ n ∈ I, A_n n - i⁻¹ * ∑ n ∈ I, t2_h_pre k0 r x E n| ≤
      L * (8 * rad + 32000000 * (L ^ 2)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((s19% t2_t hq9).trans (mul_le_mul_of_nonneg_right hI_card (by positivity)))
  have hgm : 18 * L ^ 2 ≤ x ^ (1 / 2 : ℝ) :=
    (s19% t2_k.hgm hx).trans (s19% t2_m (s19% t2_k.x1 hx).le (by norm_num))
  have h8 : L * (8 * rad) ≤ L⁻¹ := by
    dsimp [rad]
    rw [rpow_neg (s19% t2_k.x0 hx).le, ← mul_assoc, mul_inv_le_iff₀ (s19% t2_f (s19% t2_k.x0 hx) _),
      inv_mul_eq_div, le_div_iff₀ hLp]
    nlinarith [hgm, sq_nonneg L]
  have hhr : |∑ n ∈ I, A_n n - i⁻¹ * ∑ n ∈ I, t2_h_pre k0 r x E n| ≤ 32000001 * L⁻¹ := by
    have hqb : L * (32000000 * (L ^ 2)⁻¹) = 32000000 * L⁻¹ := by field_simp [hLp.ne']
    exact hsum_an.trans (by linarith [h8, hqb, mul_add L (8 * rad) (32000000 * (L ^ 2)⁻¹)])
  have hq0 : L⁻¹ ≤ e4 / L := by
    rw [← one_div]
    exact s19% t2_P (Real.one_le_rpow (s19% t2_k.L1 hx) (by norm_num)) hLp.le
  have hhw : (L ^ 2)⁻¹ ≤ L⁻¹ := inv_anti₀ hLp (by nlinarith [(s19% t2_k.L1 hx)])
  have htri : |logProb W (fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r) - i⁻¹ * ∑ n ∈ I, t2_h_pre k0 r x E n| ≤
      |logProb W (fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r) - ∑ n ∈ I, P1 n| +
      |∑ n ∈ I, P1 n - ∑ n ∈ I, A_n n| +
      |∑ n ∈ I, A_n n - i⁻¹ * ∑ n ∈ I, t2_h_pre k0 r x E n| := by
    linarith [abs_sub_le (logProb W (fun N => E (passLoc x N) ∧ N % 2 ^ k0 = r))
        (∑ n ∈ I, P1 n) (i⁻¹ * ∑ n ∈ I, t2_h_pre k0 r x E n),
      abs_sub_le (∑ n ∈ I, P1 n) (∑ n ∈ I, A_n n) (i⁻¹ * ∑ n ∈ I, t2_h_pre k0 r x E n)]
  have he4L : 0 ≤ e4 / L := by positivity
  linarith [hs1, hs2, hhr, hq0, hhw, htri, he4L]

end PrefixWindow

lemma p_P_pre_nonneg (k0 r : ℕ) : 0 ≤ p_P_pre k0 r := by
  unfold p_P_pre
  exact (E_geom2_const (k0 - 1) 0).symm.trans_le
    (E_geom2_mono (fun _ => le_rfl) (fun _ => by split_ifs <;> norm_num)
      ⟨1, fun _ => by split_ifs <;> norm_num⟩)

lemma uniform_windows_pre_ref {A : ℕ → Prop} (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    {k0 r : ℕ} (hk0 : 2 ≤ k0) (hr : r < 2 ^ k0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℝ, x ^ alpha ≤ y → y ≤ x ^ (alpha ^ 2) →
        |logProb (logWin y (y ^ alpha)) (fun N => A N ∧ N % 2 ^ k0 = r) -
          (2 / Real.log (4 / 3)) * (p_P_pre k0 r * s19% t2_N x A)| ≤ C * (Real.log x) ^ (-rate) := by
  obtain ⟨C14, hC14, hosc⟩ := prop_1_14 1 zero_lt_one
  obtain ⟨Cpre, hCpre, hosc_pre⟩ := osc_pre_bound 1 zero_lt_one (k0 - 1)
  let D : ℝ := 800000 * (Cpre + C14) + 4
  have pD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨11 + 40000000 + 10 * D + 40000, by positivity, ?_⟩
  filter_upwards [s19% t2_aT, tendsto_log_atTop.eventually (eventually_ge_atTop D),
    tendsto_log_atTop.eventually (eventually_ge_atTop (500 * ((k0 - 1 : ℕ) : ℝ))),
    eventually_ge_atTop (1 : ℝ)] with x hx hD hLs hx1
  let L := Real.log x
  have pL : 0 < L := lt_of_lt_of_le (by dsimp [D]; positivity) hD
  have L1 : 1 ≤ L := le_trans (by dsimp [D]; linarith) hD
  let q : ℝ := 2 / Real.log (4 / 3)
  let z := p_P_pre k0 r * s19% t2_N x A
  intro y h₁ h₂
  have hy := s19% t2_aw hx h₁ h₂
  let I := s19% t2_o x y
  let a := ((alpha - 1) / 2) * Real.log y
  have ya : 1 < y := by
    have high : 1 < x := Real.log_pos_iff (by linarith) |>.mp pL
    exact (one_lt_rpow high (by norm_num [alpha] : 0 < alpha)).trans_le h₁
  have pa : 0 < a := mul_pos (by norm_num [alpha]) (Real.log_pos ya)
  have hd : Doubles A := fun n hn => by
    have hT : T (2 * n) = n := by simp [T]
    have := hA (2 * n) (by omega)
    rwa [hT] at this
  have ha : Above A 0 := fun n hn _ => hA n hn
  have miss : |logProb (logWin y (y ^ alpha)) (fun N => A N ∧ N % 2 ^ k0 = r) -
      logProb (s19% t2_b y) (fun N => A (passLoc x N) ∧ N % 2 ^ k0 = r)| ≤ 11 * L ^ (-rate) := by
    have pass : ∀ N ∈ s19% t2_b y, HasPass x N →
        ((A N ∧ N % 2 ^ k0 = r) ↔ (A (passLoc x N) ∧ N % 2 ^ k0 = r)) := fun N hN hp => by
      have hAp := along_pass hd ha (by linarith : (0 : ℝ) ≤ x) (Finset.mem_filter.mp hN).2 hp
      exact ⟨fun h => ⟨hAp.mp h.1, h.2⟩, fun h => ⟨hAp.mpr h.1, h.2⟩⟩
    exact (s19% t2_ae pass).trans ((s19% t2_ax hx hy).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos pL
        (Real.log_le_self (by linarith : 0 ≤ x)) (neg_nonpos.mpr rate_pos.le)) (by norm_num)))
  obtain ⟨⟨n, hn⟩, hc, h10⟩ := s19% t2_aW hx hy
  have hD' : 800000 * C14 + 4 ≤ L := by linarith [hD, hCpre]
  have hzA : |s19% t2_N x A| ≤ 5 := (s19% t2_aD hx hC14 hD' hosc hy hn A).2
  have hz : |z| ≤ 5 := by
    dsimp [z]
    rw [abs_mul, abs_of_nonneg (p_P_pre_nonneg k0 r)]
    calc p_P_pre k0 r * |s19% t2_N x A| ≤ 1 * 5 :=
          mul_le_mul (p_P_pre_le_one k0 r) hzA (abs_nonneg _) (by positivity)
      _ = 5 := one_mul 5
  have approx : |logProb (s19% t2_b y) (fun N => A (passLoc x N) ∧ N % 2 ^ k0 = r) -
      a⁻¹ * ∑ i ∈ I, t2_h_pre k0 r x A i| ≤ 40000000 * (L ^ (4 / 5 : ℝ) / L) :=
    t2_aV_pre hk0 hr hx hy hLs A
  have mean : |a⁻¹ * ∑ i ∈ I, t2_h_pre k0 r x A i - (I.card / a) * z| ≤ 10 * D * L⁻¹ := by
    have sumle : |∑ i ∈ I, (t2_h_pre k0 r x A i - z)| ≤ I.card * (D * L⁻¹) := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact s19% t2_t (fun i hi => t2_aD_pre k0 r hx hC14 hosc hCpre hosc_pre hD hLs hy hi A)
    rw [show a⁻¹ * ∑ i ∈ I, t2_h_pre k0 r x A i - (I.card / a) * z =
          a⁻¹ * ∑ i ∈ I, (t2_h_pre k0 r x A i - z) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring,
      abs_mul, abs_of_pos (inv_pos.mpr pa)]
    calc a⁻¹ * |∑ i ∈ I, (t2_h_pre k0 r x A i - z)|
        ≤ a⁻¹ * (I.card * (D * L⁻¹)) := mul_le_mul_of_nonneg_left sumle (by positivity)
      _ = (I.card / a) * (D * L⁻¹) := by ring
      _ ≤ 10 * (D * L⁻¹) := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = 10 * D * L⁻¹ := by ring
  have bias : |(I.card / a) * z - q * z| ≤ 40000 * (L ^ (4 / 5 : ℝ) / L) := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul hc hz (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have frac : L ^ (4 / 5 : ℝ) / L ≤ L ^ (-rate) := by
    rw [← Real.rpow_sub_one pL.ne']
    exact rpow_le_rpow_of_exponent_le L1 (by norm_num [rate])
  have inv : L⁻¹ ≤ L ^ (-rate) := by
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le L1 (by norm_num [rate])
  apply (abs_sub_le _ (logProb (s19% t2_b y) (fun N => A (passLoc x N) ∧ N % 2 ^ k0 = r)) _).trans
  apply (add_le_add miss ((abs_sub_le _ (a⁻¹ * ∑ i ∈ I, t2_h_pre k0 r x A i) _).trans
    (add_le_add approx ((abs_sub_le _ ((I.card / a) * z) _).trans (add_le_add mean bias))))).trans
  change _ ≤ (11 + 40000000 + 10 * D + 40000) * L ^ (-rate)
  linarith only [frac, mul_le_mul_of_nonneg_left inv pD]

lemma uniform_windows_ref {A : ℕ → Prop} (hA : ∀ n, 0 < n → (A n ↔ A (T n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℝ, x ^ alpha ≤ y → y ≤ x ^ (alpha ^ 2) →
        |logProb (logWin y (y ^ alpha)) A - (2 / Real.log (4 / 3)) * s19% t2_N x A| ≤
          C * (Real.log x) ^ (-rate) := by
  obtain ⟨S, hS, oscillation⟩ := prop_1_14 1 zero_lt_one
  let D : ℝ := 800000 * S + 4
  have pD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨11 + 40000000 + 10 * D + 40000, by positivity, ?_⟩
  filter_upwards [s19% t2_aT, tendsto_log_atTop.eventually (eventually_ge_atTop D),
    eventually_ge_atTop (1 : ℝ)] with x hx hD hx1
  let L := Real.log x
  have pL : 0 < L := lt_of_lt_of_le (by dsimp [D]; positivity) hD
  have L1 : 1 ≤ L := le_trans (by dsimp [D]; linarith) hD
  let q : ℝ := 2 / Real.log (4 / 3)
  let z := s19% t2_N x A
  intro y h₁ h₂
  have hy := s19% t2_aw hx h₁ h₂
  let I := s19% t2_o x y
  let a := ((alpha - 1) / 2) * Real.log y
  have ya : 1 < y := by
    have high : 1 < x := Real.log_pos_iff (by linarith) |>.mp pL
    exact (one_lt_rpow high (by norm_num [alpha] : 0 < alpha)).trans_le h₁
  have pa : 0 < a := mul_pos (by norm_num [alpha]) (Real.log_pos ya)
  have hd : Doubles A := fun n hn => by
    have hT : T (2 * n) = n := by simp [T]
    have := hA (2 * n) (by omega)
    rwa [hT] at this
  have ha : Above A 0 := fun n hn _ => hA n hn
  have miss : |logProb (logWin y (y ^ alpha)) A - logProb (s19% t2_b y) (fun n => A (passLoc x n))| ≤
      11 * L ^ (-rate) := by
    have pass : ∀ n ∈ s19% t2_b y, HasPass x n → (A n ↔ A (passLoc x n)) :=
      fun n hn hp => along_pass hd ha (by linarith : (0 : ℝ) ≤ x) (Finset.mem_filter.mp hn).2 hp
    exact (s19% t2_ae pass).trans ((s19% t2_ax hx hy).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos pL
        (Real.log_le_self (by linarith : 0 ≤ x)) (neg_nonpos.mpr rate_pos.le)) (by norm_num)))
  obtain ⟨⟨n, hn⟩, hc, h10⟩ := s19% t2_aW hx hy
  have hz : |z| ≤ 5 := (s19% t2_aD hx hS hD oscillation hy hn A).2
  let g := s19% t2_h x A
  have approx : |logProb (s19% t2_b y) (fun n => A (passLoc x n)) - a⁻¹ * ∑ i ∈ I, g i| ≤
      40000000 * (L ^ (4 / 5 : ℝ) / L) := s19% t2_aV hx hy A
  have mean : |a⁻¹ * ∑ i ∈ I, g i - (I.card / a) * z| ≤ 10 * D * L⁻¹ := by
    have sumle : |∑ i ∈ I, (g i - z)| ≤ I.card * (D * L⁻¹) := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact s19% t2_t (fun i hi => (s19% t2_aD hx hS hD oscillation hy hi A).1)
    rw [show a⁻¹ * ∑ i ∈ I, g i - (I.card / a) * z = a⁻¹ * ∑ i ∈ I, (g i - z) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring,
      abs_mul, abs_of_pos (inv_pos.mpr pa)]
    calc a⁻¹ * |∑ i ∈ I, (g i - z)|
        ≤ a⁻¹ * (I.card * (D * L⁻¹)) := mul_le_mul_of_nonneg_left sumle (by positivity)
      _ = (I.card / a) * (D * L⁻¹) := by ring
      _ ≤ 10 * (D * L⁻¹) := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = 10 * D * L⁻¹ := by ring
  have bias : |(I.card / a) * z - q * z| ≤ 40000 * (L ^ (4 / 5 : ℝ) / L) := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul hc hz (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have frac : L ^ (4 / 5 : ℝ) / L ≤ L ^ (-rate) := by
    rw [← Real.rpow_sub_one pL.ne']
    exact rpow_le_rpow_of_exponent_le L1 (by norm_num [rate])
  have inv : L⁻¹ ≤ L ^ (-rate) := by
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le L1 (by norm_num [rate])
  apply (abs_sub_le _ (logProb (s19% t2_b y) (fun n => A (passLoc x n))) _).trans
  apply (add_le_add miss ((abs_sub_le _ (a⁻¹ * ∑ i ∈ I, g i) _).trans
    (add_le_add approx ((abs_sub_le _ ((I.card / a) * z) _).trans (add_le_add mean bias))))).trans
  change _ ≤ (11 + 40000000 + 10 * D + 40000) * L ^ (-rate)
  linarith only [frac, mul_le_mul_of_nonneg_left inv pD]

lemma window_limit_pre {A : ℕ → Prop} (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    {k0 r : ℕ} (hk0 : 2 ≤ k0) (hr : r < 2 ^ k0) :
    ∃ d, Tendsto (fun y : ℝ => logProb (logWin y (y ^ alpha)) (fun N => A N ∧ N % 2 ^ k0 = r)) atTop (𝓝 d) ∧
      (∀ dA, Tendsto (fun y : ℝ => logProb (logWin y (y ^ alpha)) A) atTop (𝓝 dA) →
        d = p_P_pre k0 r * dA) := by
  obtain ⟨C, hC, H⟩ := uniform_windows_pre_ref hA hk0 hr
  let f (t : ℝ) := logProb (logWin ((Real.exp t) ^ alpha) (((Real.exp t) ^ alpha) ^ alpha))
    (fun N => A N ∧ N % 2 ^ k0 = r)
  have a1 : 1 < alpha := by norm_num [alpha]
  have pa : 0 < alpha := zero_lt_one.trans a1
  have step : ∀ᶠ t : ℝ in atTop, ∀ u, t ≤ u → u ≤ alpha * t → |f t - f u| ≤ (2 * C) * t ^ (-rate) := by
    filter_upwards [tendsto_exp_atTop.eventually H] with t ht
    intro u tu ut
    have inside (v : ℝ) (tv : t ≤ v) (vt : v ≤ alpha * t) :
        |f v - (2 / Real.log (4 / 3)) * (p_P_pre k0 r * s19% t2_N (Real.exp t) A)| ≤ C * t ^ (-rate) := by
      have b : Real.exp v ≤ (Real.exp t) ^ alpha := by
        rw [← Real.log_le_log_iff (Real.exp_pos v) (rpow_pos_of_pos (Real.exp_pos _) _),
          Real.log_rpow (Real.exp_pos _), Real.log_exp, Real.log_exp]
        exact vt
      have b' : (Real.exp v) ^ alpha ≤ (Real.exp t) ^ (alpha ^ 2) := by
        rw [sq, Real.rpow_mul (Real.exp_pos _).le]
        exact rpow_le_rpow (Real.exp_pos _).le b pa.le
      have d := ht ((Real.exp v) ^ alpha) (rpow_le_rpow (Real.exp_pos _).le
        (Real.exp_le_exp.mpr tv) pa.le) b'
      rwa [Real.log_exp] at d
    have l := inside t le_rfl (tu.trans ut)
    have r := inside u tu ut
    rw [abs_sub_comm] at r
    exact (abs_sub_le _ _ _).trans ((add_le_add l r).trans_eq (by ring))
  obtain ⟨d, hd_f⟩ := scale_limit f a1 rate_pos (by positivity) step
  have hd : Tendsto (fun y : ℝ => logProb (logWin y (y ^ alpha)) (fun N => A N ∧ N % 2 ^ k0 = r)) atTop (𝓝 d) := by
    have lim := hd_f.comp (tendsto_log_atTop.comp (tendsto_rpow_atTop (inv_pos.mpr pa)))
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply, f, Real.exp_log (rpow_pos_of_pos hy _),
      rpow_inv_rpow hy.le pa.ne']
  refine ⟨d, hd, fun dA hdA => ?_⟩
  obtain ⟨C2, hC2, H2⟩ := uniform_windows_ref hA
  have hdiff : ∀ᶠ x : ℝ in atTop,
      |logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) (fun N => A N ∧ N % 2 ^ k0 = r) -
        p_P_pre k0 r * logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) A| ≤
      (C + C2) * (Real.log x) ^ (-rate) := by
    filter_upwards [H, H2, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hxgt
    have hx_le : x ^ alpha ≤ x ^ (alpha ^ 2) :=
      rpow_le_rpow_of_exponent_le hxgt.le (by norm_num [alpha])
    have h_pre := hx1 (x ^ alpha) le_rfl hx_le
    have h_ref := hx2 (x ^ alpha) le_rfl hx_le
    have hmul : |p_P_pre k0 r * logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) A -
        p_P_pre k0 r * ((2 / Real.log (4 / 3)) * s19% t2_N x A)| ≤ C2 * (Real.log x) ^ (-rate) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (p_P_pre_nonneg k0 r)]
      calc p_P_pre k0 r * |logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) A -
            (2 / Real.log (4 / 3)) * s19% t2_N x A|
          ≤ 1 * (C2 * (Real.log x) ^ (-rate)) :=
            mul_le_mul (p_P_pre_le_one k0 r) h_ref (abs_nonneg _) (by positivity)
        _ = C2 * (Real.log x) ^ (-rate) := one_mul _
    rw [show (2 / Real.log (4 / 3)) * (p_P_pre k0 r * s19% t2_N x A) =
        p_P_pre k0 r * ((2 / Real.log (4 / 3)) * s19% t2_N x A) by ring] at h_pre
    rw [abs_sub_comm] at hmul
    exact (abs_sub_le _ (p_P_pre k0 r * ((2 / Real.log (4 / 3)) * s19% t2_N x A)) _).trans
      ((add_le_add h_pre hmul).trans_eq (by ring))
  have ht0 : Tendsto (fun x : ℝ => (C + C2) * (Real.log x) ^ (-rate)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop rate_pos).comp tendsto_log_atTop)
  have hLHS : Tendsto (fun x : ℝ =>
      logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) (fun N => A N ∧ N % 2 ^ k0 = r) -
        p_P_pre k0 r * logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) A)
      atTop (𝓝 (d - p_P_pre k0 r * dA)) :=
    (hd.comp (tendsto_rpow_atTop pa)).sub
      (tendsto_const_nhds.mul (hdA.comp (tendsto_rpow_atTop pa)))
  have h_zero : |d - p_P_pre k0 r * dA| ≤ 0 :=
    le_of_tendsto_of_tendsto (hLHS.abs) ht0 hdiff
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h_zero)

lemma p_P_pre_eq {k0 r : ℕ} (hk0 : 2 ≤ k0) (hr : r < 2 ^ k0) (hodd : r % 2 = 1) :
    p_P_pre k0 r = ((2 : ℝ) ^ (k0 - 1))⁻¹ := by
  have hTrue : ∀ n, 0 < n → ((True : Prop) ↔ True) := fun _ _ => Iff.rfl
  obtain ⟨d, hd, hd_rel⟩ := window_limit_pre hTrue hk0 hr
  have a1 : 1 < alpha := by norm_num [alpha]
  have pa : 0 < alpha := zero_lt_one.trans a1
  have hd_True : Tendsto (fun y : ℝ => logProb (logWin y (y ^ alpha)) (fun _ => True)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have hinv : Tendsto (fun y : ℝ => y ^ alpha⁻¹) atTop atTop :=
      tendsto_rpow_atTop (inv_pos.mpr pa)
    filter_upwards [hinv.eventually (s19% t2_aT), eventually_gt_atTop (1 : ℝ)] with y hx hy1
    have hy_eq : (y ^ alpha⁻¹) ^ alpha = y := rpow_inv_rpow (by linarith) pa.ne'
    have hy_le : (y ^ alpha⁻¹) ^ alpha ≤ (y ^ alpha⁻¹) ^ (alpha ^ 2) := by
      have hx1 : 1 ≤ y ^ alpha⁻¹ := Real.one_le_rpow hy1.le (by positivity)
      exact rpow_le_rpow_of_exponent_le hx1 (by norm_num [alpha])
    have hy := s19% t2_aw hx le_rfl hy_le
    rw [hy_eq] at hy
    have hW_pos : 0 < logWeight (s19% t2_b y) := by linarith [(s19% t2_X hx hy).2.2.2.1]
    unfold logProb
    rw [Finset.filter_true]
    exact (div_self hW_pos.ne').symm
  have hd_eq : d = p_P_pre k0 r := by
    simpa using hd_rel 1 hd_True
  have h_bound : ∀ᶠ x : ℝ in atTop,
      |logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) (fun N => True ∧ N % 2 ^ k0 = r) -
        ((2 : ℝ) ^ (k0 - 1))⁻¹| ≤ 8 / (3 * Real.log x) := by
    filter_upwards [s19% t2_aT, tendsto_log_atTop.eventually (eventually_ge_atTop (8 * (k0 : ℝ))),
      eventually_gt_atTop (1 : ℝ)] with x hx hLk hx1
    have hx_le : x ^ alpha ≤ x ^ (alpha ^ 2) :=
      rpow_le_rpow_of_exponent_le hx1.le (by norm_num [alpha])
    have hy := s19% t2_aw hx le_rfl hx_le
    set y := x ^ alpha
    set W := s19% t2_b y
    set M := 3 * s19% t2_a x
    have hkM : k0 ≤ M := by
      have haL : Real.log x / 8 ≤ (s19% t2_a x : ℝ) := s19% t2_k.nL hx
      have hk_r : (k0 : ℝ) ≤ (s19% t2_a x : ℝ) := by linarith
      exact Nat.le_trans (Nat.cast_le.mp hk_r) (Nat.le_mul_of_pos_left _ (by norm_num))
    let S := (Finset.range (2 ^ M)).filter (fun r' => r' % 2 = 1 ∧ r' % 2 ^ k0 = r)
    have hS_sub : S ⊆ (Finset.range (2 ^ M)).filter (fun r' => r' % 2 = 1) := by
      intro r' hr'
      simp only [S, Finset.mem_filter] at hr' ⊢
      exact ⟨hr'.1, hr'.2.1⟩
    have hS_card : S.card = 2 ^ (M - k0) := by
      have hcard : S.card = (Finset.range (2 ^ (M - k0))).card := by
        refine Finset.card_bij (fun q _ => r + 2 ^ k0 * q) ?_ ?_ ?_ |>.symm
        · intro q hq
          rw [Finset.mem_range] at hq
          simp only [S, Finset.mem_filter, Finset.mem_range]
          have hpow : 2 ^ M = 2 ^ k0 * 2 ^ (M - k0) := by
            rw [← pow_add, Nat.add_sub_cancel' hkM]
          have hlt : r + 2 ^ k0 * q < 2 ^ M := by
            rw [hpow]
            calc r + 2 ^ k0 * q < 2 ^ k0 + 2 ^ k0 * q := by omega
              _ = 2 ^ k0 * (q + 1) := by ring
              _ ≤ 2 ^ k0 * 2 ^ (M - k0) := Nat.mul_le_mul_left _ hq
          refine ⟨hlt, ?_, ?_⟩
          · have h2k : 2 ∣ 2 ^ k0 := dvd_pow_self 2 (by omega)
            rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h2k q), add_zero, Nat.mod_mod]
            exact hodd
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        · intro q₁ _ q₂ _ hq
          have hpos : 0 < 2 ^ k0 := by positivity
          exact Nat.mul_left_cancel hpos (by linarith)
        · intro r' hr'
          simp only [S, Finset.mem_filter, Finset.mem_range] at hr'
          refine ⟨r' / 2 ^ k0, Finset.mem_range.mpr ?_, ?_⟩
          · have hpow : 2 ^ M = 2 ^ k0 * 2 ^ (M - k0) := by
              rw [← pow_add, Nat.add_sub_cancel' hkM]
            rw [hpow] at hr'
            exact Nat.div_lt_of_lt_mul hr'.1
          · rw [← hr'.2.2, Nat.mod_add_div]
      rw [hcard, Finset.card_range]
    have hlogProb_split : logProb W (fun N => True ∧ N % 2 ^ k0 = r) =
        ∑ r' ∈ S, logProb W (fun N => N % 2 ^ M = r') := by
      unfold logProb
      rw [← Finset.sum_div]
      congr 1
      have hf := Finset.sum_fiberwise_of_maps_to (f := fun N => (N : ℝ)⁻¹)
        (g := fun N => N % 2 ^ M) (s := W.filter (fun N => True ∧ N % 2 ^ k0 = r)) (t := S) ?_
      · simp only [Finset.sum_filter] at hf ⊢
        trans (∑ x ∈ S, ∑ a ∈ W, if True ∧ a % 2 ^ k0 = r then
            if a % 2 ^ M = x then (a : ℝ)⁻¹ else 0 else 0)
        · convert hf.symm
        · refine Finset.sum_congr rfl fun r' hr' => Finset.sum_congr rfl fun N _ => ?_
          have hr'_eq : r' % 2 ^ k0 = r := (Finset.mem_filter.mp hr').2.2
          have hdvd : 2 ^ k0 ∣ 2 ^ M := pow_dvd_pow 2 hkM
          by_cases hNM : N % 2 ^ M = r'
          · have hNk : N % 2 ^ k0 = r := by rw [← Nat.mod_mod_of_dvd N hdvd, hNM, hr'_eq]
            simp [hNM, hNk]
          · simp [hNM]
      · intro N hN
        have hNk : N % 2 ^ k0 = r := (Finset.mem_filter.mp hN).2.2
        simp only [S, Finset.mem_filter, Finset.mem_range]
        have hdvd1 : 2 ∣ 2 ^ k0 := dvd_pow_self 2 (by omega)
        have hdvd2 : 2 ^ k0 ∣ 2 ^ M := pow_dvd_pow 2 hkM
        refine ⟨Nat.mod_lt N (by positivity), ?_, ?_⟩
        · rw [Nat.mod_mod_of_dvd N (hdvd1.trans hdvd2), ← Nat.mod_mod_of_dvd N hdvd1, hNk, hodd]
        · rw [Nat.mod_mod_of_dvd N hdvd2, hNk]
    have h_sum_inv : ∑ _r' ∈ S, ((2 : ℝ) ^ (M - 1))⁻¹ = ((2 : ℝ) ^ (k0 - 1))⁻¹ := by
      rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      push_cast
      have hpow : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - k0) * (2 : ℝ) ^ (k0 - 1) := by
        rw [← pow_add, show M - k0 + (k0 - 1) = M - 1 by omega]
      rw [hpow]
      have h1 : (2 : ℝ) ^ (M - k0) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ (k0 - 1) ≠ 0 := by positivity
      field_simp [h1, h2]
    have htri : |logProb W (fun N => True ∧ N % 2 ^ k0 = r) - ((2 : ℝ) ^ (k0 - 1))⁻¹| ≤
        ((2 : ℝ) ^ M)⁻¹ := by
      rw [hlogProb_split, ← h_sum_inv, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => abs_nonneg _)).trans ?_
      simpa using (s19% t2_X hx hy).2.2.2.2
    refine htri.trans ?_
    have hM_lt : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have hML : (3 / 8 : ℝ) * Real.log x ≤ M := by
      have haL : Real.log x / 8 ≤ (s19% t2_a x : ℝ) := s19% t2_k.nL hx
      dsimp [M]; push_cast; linarith
    have hLp : 0 < Real.log x := s19% t2_k.Lp hx
    have hMp : (0 : ℝ) < (M : ℝ) := by linarith
    calc ((2 : ℝ) ^ M)⁻¹ ≤ (M : ℝ)⁻¹ := inv_anti₀ hMp hM_lt
      _ ≤ ((3 / 8 : ℝ) * Real.log x)⁻¹ := inv_anti₀ (by positivity) hML
      _ = 8 / (3 * Real.log x) := by ring
  have ht0 : Tendsto (fun x : ℝ => 8 / (3 * Real.log x)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (8 : ℝ) / 3)).mul (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm (3 : ℝ)⁻¹] using h
  have hLHS : Tendsto (fun x : ℝ =>
      logProb (logWin (x ^ alpha) ((x ^ alpha) ^ alpha)) (fun N => True ∧ N % 2 ^ k0 = r) -
        ((2 : ℝ) ^ (k0 - 1))⁻¹) atTop (𝓝 (p_P_pre k0 r - ((2 : ℝ) ^ (k0 - 1))⁻¹)) := by
    rw [← hd_eq]
    exact (hd.comp (tendsto_rpow_atTop pa)).sub tendsto_const_nhds
  have h_zero : |p_P_pre k0 r - ((2 : ℝ) ^ (k0 - 1))⁻¹| ≤ 0 :=
    le_of_tendsto_of_tendsto hLHS.abs ht0 h_bound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h_zero)

lemma odd_case (A : ℕ → Prop) (hA : ∀ n, 0 < n → (A n ↔ A (T n)))
    (k r : ℕ) (hk : 2 ≤ k) (hr : r < 2 ^ k) (hodd : r % 2 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0))
          - (1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
        ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
  have hd_doubles : Doubles A := fun n hn => by
    have hT : T (2 * n) = n := by simp [T]
    have := hA (2 * n) (by omega)
    rwa [hT] at this
  have ha_above : Above A 0 := fun n hn _ => hA n hn
  obtain ⟨dA, hdA⟩ := window_limit hd_doubles ha_above
  obtain ⟨d, hd, hd_rel⟩ := window_limit_pre hA hk hr
  have hd_eq : d = ((2 : ℝ) ^ (k - 1))⁻¹ * dA := by
    rw [hd_rel dA hdA, p_P_pre_eq hk hr hodd]
  obtain ⟨M1, hM1, hodd_b⟩ := odd_bound (fun N => A N ∧ N % 2 ^ k = r) d hd (ε / 4) (by positivity)
  obtain ⟨X2, hX2⟩ := from_windows A hd_doubles hdA (ε / 4) (by positivity)
  obtain ⟨X1, hX1⟩ := weight_grows (2 * (M1 + |d| * (1 / 2)) / ε)
  refine ⟨max X1 X2, fun x hx => ?_⟩
  have hx1 : X1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : X2 ≤ x := (le_max_right _ _).trans hx
  have hS_eq : ∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0) =
      ∑ i ∈ odds x, (if (A i ∧ i % 2 ^ k = r) then wt i else 0) := by
    rw [odds, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hmod : n % 2 = 1
    · simp [hmod, wt, one_div]
    · have hne : n % 2 ^ k ≠ r := by
        intro heq
        have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have : n % 2 = r % 2 := by rw [← Nat.mod_mod_of_dvd n hdvd, heq]
        omega
      simp [hmod, hne]
  have hodds_le : ∑ i ∈ odds x, wt i ≤ ∑ n ∈ Icc 1 x, wt n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => wt_nn i)
  have herr_sub : ∑ i ∈ odds x, err (fun N => A N ∧ N % 2 ^ k = r) d i =
      (∑ i ∈ odds x, (if (A i ∧ i % 2 ^ k = r) then wt i else 0)) - d * ∑ i ∈ odds x, wt i := by
    unfold err
    rw [sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have h1 : |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0)) - d * ∑ i ∈ odds x, wt i| ≤
      M1 + (ε / 4) * ∑ n ∈ Icc 1 x, wt n := by
    rw [hS_eq, ← herr_sub]
    exact (hodd_b x).trans (by gcongr)
  have hhalf : |∑ i ∈ odds x, wt i - (1 / 2 : ℝ) * ∑ n ∈ Icc 1 x, wt n| ≤ 1 / 2 := by
    have hps := parity_split wt wt_double x
    have hdiff := harm_half_diff (fun _ => True) x
    simp only [if_true, ← one_div] at hdiff
    have heq : ∑ i ∈ odds x, wt i - (1 / 2 : ℝ) * ∑ n ∈ Icc 1 x, wt n =
        ((1 / 2 : ℝ) * (∑ n ∈ Icc 1 x, wt n - ∑ n ∈ Icc 1 (x / 2), wt n)) := by
      linarith [hps]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sub_comm]
    have hdiff' : |∑ n ∈ Icc 1 (x / 2), wt n - ∑ n ∈ Icc 1 x, wt n| ≤ 1 := by
      simpa [wt, one_div] using hdiff
    linarith
  have hd_mul : d * ((1 / 2 : ℝ) * ∑ n ∈ Icc 1 x, wt n) =
      (1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n := by
    rw [hd_eq]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    ring
  have h2 : |d * ∑ i ∈ odds x, wt i - (1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n| ≤
      |d| * (1 / 2) := by
    rw [← hd_mul, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hhalf (abs_nonneg d)
  have h3 : |(1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n -
      (1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)| ≤
      (ε / 4) * ∑ n ∈ Icc 1 x, wt n := by
    have hX2' := hX2 x hx2
    have hpow_le : (1 / (2 : ℝ) ^ k : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact div_le_one_of_le₀ this (by positivity)
    rw [show (1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n -
        (1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0) =
        -(1 / (2 : ℝ) ^ k) * ((∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)) -
          dA * ∑ n ∈ Icc 1 x, (1 : ℝ) / n) by
      simp only [wt, one_div]; ring]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k)]
    calc (1 / (2 : ℝ) ^ k) * |(∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)) -
          dA * ∑ n ∈ Icc 1 x, (1 : ℝ) / n|
        ≤ 1 * ((ε / 4) * ∑ n ∈ Icc 1 x, (1 : ℝ) / n) :=
          mul_le_mul hpow_le hX2' (abs_nonneg _) (by positivity)
      _ = (ε / 4) * ∑ n ∈ Icc 1 x, wt n := by simp only [wt, one_div, one_mul]
  have hsmall : M1 + |d| * (1 / 2) ≤ (ε / 2) * ∑ n ∈ Icc 1 x, wt n := by
    have := (div_le_iff₀ hε).mp (hX1 x hx1)
    linarith
  have hwt_eq : ∑ n ∈ Icc 1 x, wt n = ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
    simp only [wt, one_div]
  rw [← hwt_eq]
  have htri : |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0)) -
        (1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)| ≤
      |(∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0)) - d * ∑ i ∈ odds x, wt i| +
      |d * ∑ i ∈ odds x, wt i - (1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n| +
      |(1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n -
        (1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)| := by
    linarith [abs_sub_le (∑ n ∈ Icc 1 x, (if (A n ∧ n % 2 ^ k = r) then (1 : ℝ) / n else 0))
        (d * ∑ i ∈ odds x, wt i) ((1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0)),
      abs_sub_le (d * ∑ i ∈ odds x, wt i) ((1 / (2 : ℝ) ^ k) * dA * ∑ n ∈ Icc 1 x, wt n)
        ((1 / (2 : ℝ) ^ k) * ∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0))]
  linarith [htri, h1, h2, h3, hsmall]

end

end Collatz.P.S0315Aux

/-- Every `T`-invariant set is equidistributed modulo `2 ^ k` in logarithmic density. -/
theorem Collatz.P.S0315 : Collatz.S.S0315 :=
  Collatz.P.S0315Aux.reduce_to_odd Collatz.P.S0315Aux.odd_case
