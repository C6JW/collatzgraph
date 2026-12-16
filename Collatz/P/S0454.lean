import Collatz.S.S0454
import Collatz.P.S0138

namespace Collatz.P.S0454Aux

open Collatz

private theorem distinct_of_unbounded {n : ℕ}
    (hunb : ∀ B : ℕ, ∃ j : ℕ, B < T^[j] n) :
    ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n := by
  intro i j hij heq
  let B := ∑ r ∈ Finset.range j, T^[r] n
  have hbd : ∀ m : ℕ, T^[m] n ≤ B := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < j
      · exact Finset.single_le_sum (f := fun r => T^[r] n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hm)
      · have hstep : T^[m] n = T^[m - j + i] n := by
          have hm' : m = (m - j) + j := by omega
          conv_lhs => rw [hm', Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
        rw [hstep]
        exact ih (m - j + i) (by omega)
  obtain ⟨m, hm⟩ := hunb B
  exact absurd (hbd m) (not_le.mpr hm)

private theorem pow_two_dvd_sub_of_parity_eq :
    ∀ (k x y : ℕ), (∀ t : Fin k, T^[t.1] x % 2 = T^[t.1] y % 2) →
      (2 : ℤ) ^ k ∣ (x : ℤ) - (y : ℤ)
  | 0, _, _, _ => by simp
  | k + 1, x, y, h => by
    have h0 : x % 2 = y % 2 := h ⟨0, Nat.zero_lt_succ k⟩
    have htail : ∀ t : Fin k, T^[t.1] (T x) % 2 = T^[t.1] (T y) % 2 := by
      intro t
      have ht := h ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩
      simpa [Function.iterate_succ_apply] using ht
    have ih := pow_two_dvd_sub_of_parity_eq k (T x) (T y) htail
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := h0.symm.trans hx
      have hTx : 2 * (T x : ℤ) = (x : ℤ) := by
        have : 2 * T x = x := by simp [T, hx]; omega
        exact_mod_cast this
      have hTy : 2 * (T y : ℤ) = (y : ℤ) := by
        have : 2 * T y = y := by simp [T, hy]; omega
        exact_mod_cast this
      have hsub : (x : ℤ) - y = 2 * ((T x : ℤ) - T y) := by linarith
      rw [hsub, pow_succ']
      exact mul_dvd_mul_left 2 ih
    · have hy : y % 2 = 1 := h0.symm.trans hx
      have hTx : 2 * (T x : ℤ) = 3 * (x : ℤ) + 1 := by
        have : 2 * T x = 3 * x + 1 := by simp [T, hx]; omega
        exact_mod_cast this
      have hTy : 2 * (T y : ℤ) = 3 * (y : ℤ) + 1 := by
        have : 2 * T y = 3 * y + 1 := by simp [T, hy]; omega
        exact_mod_cast this
      have hsub : 3 * ((x : ℤ) - y) = 2 * ((T x : ℤ) - T y) := by linarith
      have hdvd : (2 : ℤ) ^ (k + 1) ∣ 3 * ((x : ℤ) - y) := by
        rw [hsub, pow_succ']
        exact mul_dvd_mul_left 2 ih
      have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) 3 :=
        IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
      exact hcop.dvd_of_dvd_mul_left hdvd

private theorem pow_two_le_of_ne_of_parity_eq {k x y : ℕ} (hne : x ≠ y)
    (h : ∀ t : Fin k, T^[t.1] x % 2 = T^[t.1] y % 2) :
    2 ^ k ≤ x ∨ 2 ^ k ≤ y := by
  obtain ⟨q, hq⟩ := pow_two_dvd_sub_of_parity_eq k x y h
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne (by omega)
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · right
    have : (2 : ℤ) ^ k ≤ (y : ℤ) - x := by nlinarith [show (0 : ℤ) < 2 ^ k by positivity]
    exact_mod_cast (by linarith : (2 : ℤ) ^ k ≤ y)
  · left
    have : (2 : ℤ) ^ k ≤ (x : ℤ) - y := by nlinarith [show (0 : ℤ) < 2 ^ k by positivity]
    exact_mod_cast (by linarith : (2 : ℤ) ^ k ≤ x)

end Collatz.P.S0454Aux

open Collatz Collatz.P.S0454Aux in
theorem Collatz.P.S0454 : Collatz.S.S0454 := by
  obtain ⟨C, hC⟩ := Collatz.P.S0138
  intro n hn hunb i0 c d _hd hcomp
  have hdist := distinct_of_unbounded hunb
  refine ⟨2 ^ (d * i0) * (C * n) ^ c, fun t0 => ?_⟩
  let K := ∑ s ∈ Finset.range t0, T^[s] n
  obtain ⟨k, hkK, hk_card⟩ := hcomp K
  let f : ℕ → (Fin k → ℕ) := fun i t => T^[i + (t : ℕ)] n % 2
  have hfin : (f '' Set.Ici i0).Finite := by
    refine (Set.finite_range (fun g : Fin k → Fin 2 => fun t => (g t).1)).subset ?_
    rintro _ ⟨i, -, rfl⟩
    exact ⟨fun t => ⟨T^[i + (t : ℕ)] n % 2, Nat.mod_lt _ (by decide)⟩, rfl⟩
  let M := (f '' Set.Ici i0).ncard
  let A := Finset.Icc i0 (i0 + M)
  let B := hfin.toFinset
  have hBcard : B.card = M := (Set.ncard_eq_toFinset_card _ hfin).symm
  have hAcard : A.card = M + 1 := by simp [A]; omega
  have hlt : B.card < A.card := by omega
  have hmaps : ∀ i ∈ A, f i ∈ B := fun i hi =>
    hfin.mem_toFinset.mpr ⟨i, (Finset.mem_Icc.mp hi).1, rfl⟩
  obtain ⟨i, hiA, j, hjA, hij, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hpar : ∀ t : Fin k, T^[t.1] (T^[i] n) % 2 = T^[t.1] (T^[j] n) % 2 := by
    intro t
    have ht := congrFun hfeq t
    dsimp [f] at ht
    rw [Nat.add_comm i, Nat.add_comm j, Function.iterate_add_apply, Function.iterate_add_apply] at ht
    exact ht
  have hne_val : T^[i] n ≠ T^[j] n := by
    rcases lt_or_gt_of_ne hij with hlt' | hgt'
    · exact hdist i j hlt'
    · exact (hdist j i hgt').symm
  have h2k_or := pow_two_le_of_ne_of_parity_eq hne_val hpar
  obtain ⟨t, htA, h2k⟩ : ∃ t ∈ A, 2 ^ k ≤ T^[t] n := by
    rcases h2k_or with hi | hj
    · exact ⟨i, hiA, hi⟩
    · exact ⟨j, hjA, hj⟩
  have ht_ub : t ≤ i0 + M := (Finset.mem_Icc.mp htA).2
  have ht0 : t0 ≤ t := by
    by_contra hlt'
    have hlt_t0 : t < t0 := Nat.lt_of_not_ge hlt'
    have hleK : T^[t] n ≤ K :=
      Finset.single_le_sum (f := fun s => T^[s] n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hlt_t0)
    have hlt2k : T^[t] n < 2 ^ k := lt_of_le_of_lt (hleK.trans hkK) Nat.lt_two_pow_self
    omega
  have hlin : 2 ^ t * T^[t] n ≤ C * n * 3 ^ oddCount T n t :=
    hC n t hn (fun a b hab _ => hdist a b hab)
  have hexp : (c + d) * t ≤ d * i0 + c * (t + k) := by
    have hdt : d * t ≤ d * (i0 + M) := Nat.mul_le_mul_left d ht_ub
    have hdM : d * M ≤ c * k := hk_card
    nlinarith
  refine ⟨t, ht0, ?_⟩
  calc 2 ^ ((c + d) * t)
      ≤ 2 ^ (d * i0 + c * (t + k)) := Nat.pow_le_pow_right (by decide) hexp
    _ = 2 ^ (d * i0) * (2 ^ (t + k)) ^ c := by rw [pow_add, mul_comm c (t + k), pow_mul (2 : ℕ) (t + k) c]
    _ = 2 ^ (d * i0) * (2 ^ t * 2 ^ k) ^ c := by rw [pow_add]
    _ ≤ 2 ^ (d * i0) * (2 ^ t * T^[t] n) ^ c := by gcongr
    _ ≤ 2 ^ (d * i0) * (C * n * 3 ^ oddCount T n t) ^ c := by gcongr
    _ = 2 ^ (d * i0) * (C * n) ^ c * 3 ^ (c * oddCount T n t) := by
        rw [mul_pow, ← pow_mul, mul_comm (oddCount T n t) c, mul_assoc]
