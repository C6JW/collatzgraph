import Collatz.S.S0340

namespace Collatz.P.S0340Aux

private lemma T_growth (x : ℕ) : 2 * (T x + 1) ≤ 3 * (x + 1) := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_growth (x : ℕ) :
    ∀ t : ℕ, 2 ^ t * (T^[t] x + 1) ≤ 3 ^ t * (x + 1)
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    calc 2 ^ (t + 1) * (T (T^[t] x) + 1)
        = 2 ^ t * (2 * (T (T^[t] x) + 1)) := by ring
      _ ≤ 2 ^ t * (3 * (T^[t] x + 1)) := Nat.mul_le_mul_left _ (T_growth _)
      _ = 3 * (2 ^ t * (T^[t] x + 1)) := by ring
      _ ≤ 3 * (3 ^ t * (x + 1)) := Nat.mul_le_mul_left _ (T_iter_growth x t)
      _ = 3 ^ (t + 1) * (x + 1) := by ring

private lemma mod_pow_two_of_parity_eq_le :
    ∀ k a b : ℕ, a ≤ b → (∀ t < k, T^[t] a % 2 = T^[t] b % 2) → a ≡ b [MOD 2 ^ k]
  | 0, a, b, _, _ => by simp [Nat.ModEq, Nat.mod_one]
  | k + 1, a, b, hab, h => by
    have h0 : a % 2 = b % 2 := by simpa using h 0 (Nat.zero_lt_succ k)
    have hTab : T a ≤ T b := by
      unfold T
      split_ifs with ha hb <;> omega
    have hT : T a ≡ T b [MOD 2 ^ k] :=
      mod_pow_two_of_parity_eq_le k (T a) (T b) hTab fun t ht => by
        simpa [Function.iterate_succ_apply] using h (t + 1) (Nat.succ_lt_succ ht)
    rw [Nat.modEq_iff_dvd' hTab] at hT
    rw [Nat.modEq_iff_dvd' hab]
    rcases hT with ⟨c, hc⟩
    by_cases ha : a % 2 = 0
    · have hb : b % 2 = 0 := h0.symm.trans ha
      have hsub : b - a = 2 * (T b - T a) := by
        have hTa : 2 * T a = a := by simp [T, ha]; omega
        have hTb : 2 * T b = b := by simp [T, hb]; omega
        omega
      refine ⟨c, ?_⟩
      rw [hsub, hc, pow_succ']
      ring
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := h0.symm.trans ha1
      have hsub : 3 * (b - a) = 2 * (T b - T a) := by
        have hTa : 2 * T a = 3 * a + 1 := by simp [T, ha1]; omega
        have hTb : 2 * T b = 3 * b + 1 := by simp [T, hb1]; omega
        omega
      have hdvd : 2 ^ (k + 1) ∣ 3 * (b - a) := by
        refine ⟨c, ?_⟩
        rw [hsub, hc, pow_succ']
        ring
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 :=
        Nat.Coprime.pow_left (k + 1) (by decide : Nat.Coprime 2 3)
      exact hcop.dvd_of_dvd_mul_left hdvd

private lemma mod_pow_two_of_parity_eq (k a b : ℕ)
    (h : ∀ t < k, T^[t] a % 2 = T^[t] b % 2) : a ≡ b [MOD 2 ^ k] := by
  rcases le_total a b with hab | hba
  · exact mod_pow_two_of_parity_eq_le k a b hab h
  · exact (mod_pow_two_of_parity_eq_le k b a hba fun t ht => (h t ht).symm).symm

private lemma pow_gap_step : 2 * (3 ^ 17) ^ 19 ≤ (2 ^ 27) ^ 19 := by norm_num

private lemma pow_gap_bound (M q : ℕ) (hq : 19 * (M + 1) ≤ q) :
    (3 ^ 17) ^ q * M < (2 ^ 27) ^ q := by
  set r := q / 19
  have hr : M + 1 ≤ r := Nat.le_div_iff_mul_le (by decide : 0 < 19) |>.mpr (by omega)
  have hMlt : M < 2 ^ r := lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hqr : 19 * r ≤ q := Nat.mul_div_le q 19
  have h32 : 3 ^ 17 ≤ 2 ^ 27 := by norm_num
  calc (3 ^ 17) ^ q * M
      < (3 ^ 17) ^ q * 2 ^ r := Nat.mul_lt_mul_of_pos_left hMlt (by positivity)
    _ = ((3 ^ 17) ^ 19) ^ r * 2 ^ r * (3 ^ 17) ^ (q - 19 * r) := by
        rw [mul_right_comm, ← pow_mul (3 ^ 17) 19 r, ← pow_add, Nat.add_sub_of_le hqr]
    _ = (2 * (3 ^ 17) ^ 19) ^ r * (3 ^ 17) ^ (q - 19 * r) := by
        rw [mul_comm (((3 ^ 17) ^ 19) ^ r), ← mul_pow]
    _ ≤ ((2 ^ 27) ^ 19) ^ r * (2 ^ 27) ^ (q - 19 * r) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left pow_gap_step r) (Nat.pow_le_pow_left h32 _)
    _ = (2 ^ 27) ^ q := by
        rw [← pow_mul (2 ^ 27) 19 r, ← pow_add, Nat.add_sub_of_le hqr]

private lemma eventually_periodic_add {f : ℕ → ℕ} {a p : ℕ}
    (h : f^[a + p] n = f^[a] n) : ∀ c r : ℕ, f^[a + c * p + r] n = f^[a + r] n
  | 0, r => by simp
  | c + 1, r => by
    have hstep : f^[a + (c + 1) * p + r] n = f^[c * p + r] (f^[a + p] n) := by
      rw [← Function.iterate_add_apply]
      congr 1; ring
    rw [hstep, h, ← Function.iterate_add_apply]
    have hrew : c * p + r + a = a + c * p + r := by ring
    rw [hrew]
    exact eventually_periodic_add h c r

end Collatz.P.S0340Aux

theorem Collatz.P.S0340 : Collatz.S.S0340 := by
  intro n _hn i0 hcomp
  set M0 := T^[i0] n + 1
  set A := 3 ^ 15 * M0 + 1
  set K := 190 * A
  obtain ⟨k, hKk, hcard⟩ := hcomp K
  set m := 17 * k / 10
  set f : ℕ → Fin k → ℕ := fun i t => T^[i + (t : ℕ)] n % 2
  set S : Set (Fin k → ℕ) := f '' Set.Ici i0
  have hSfin : S.Finite := by
    have hsub : S ⊆ Set.pi Set.univ (fun _ : Fin k => ({0, 1} : Set ℕ)) := by
      rintro _ ⟨i, _, rfl⟩ t _
      have := Nat.mod_lt (T^[i + (t : ℕ)] n) (by decide : 0 < 2)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, f]
      omega
    exact (Set.Finite.pi fun _ => Set.toFinite _).subset hsub
  have hScard : S.ncard ≤ m := by omega
  set g : ℕ → Fin k → ℕ := fun t => f (i0 + t)
  have himg_sub : (↑((Finset.range (m + 1)).image g) : Set (Fin k → ℕ)) ⊆ S := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨t, _, rfl⟩
    exact ⟨i0 + t, Nat.le_add_right i0 t, rfl⟩
  have himg_card : ((Finset.range (m + 1)).image g).card < (Finset.range (m + 1)).card := by
    rw [Finset.card_range, ← Set.ncard_coe_finset]
    exact lt_of_le_of_lt (Set.ncard_le_ncard himg_sub hSfin) (by omega)
  obtain ⟨u, hu, v, hv, huv, hguv⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to himg_card fun t ht =>
      Finset.mem_image_of_mem g ht
  rw [Finset.mem_range] at hu hv
  have hbound : ∀ t ≤ m, T^[i0 + t] n < 2 ^ k := by
    intro t htm
    set q := k / 10
    have hq : 19 * A ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by calc 19 * A * 10 = 190 * A := by ring
      _ ≤ k := hKk)
    have hm_le : m ≤ 17 * q + 15 := by omega
    have hkm_ge : 27 * q ≤ k + m := by omega
    have hgap : 3 ^ m * M0 < 2 ^ (k + m) := by
      calc 3 ^ m * M0
          ≤ 3 ^ (17 * q + 15) * M0 :=
            Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right (by decide) hm_le)
        _ = (3 ^ 17) ^ q * (3 ^ 15 * M0) := by rw [pow_add, pow_mul]; ring
        _ < (2 ^ 27) ^ q := Collatz.P.S0340Aux.pow_gap_bound (3 ^ 15 * M0) q hq
        _ = 2 ^ (27 * q) := (pow_mul 2 27 q).symm
        _ ≤ 2 ^ (k + m) := Nat.pow_le_pow_right (by decide) hkm_ge
    have hgrow : 2 ^ t * (T^[i0 + t] n + 1) ≤ 3 ^ t * M0 := by
      rw [add_comm i0 t, Function.iterate_add_apply]
      exact Collatz.P.S0340Aux.T_iter_growth (T^[i0] n) t
    have hmul : 2 ^ t * 2 ^ (m - t) * (T^[i0 + t] n + 1) < 2 ^ t * 2 ^ (m - t) * 2 ^ k := by
      calc 2 ^ t * 2 ^ (m - t) * (T^[i0 + t] n + 1)
          = 2 ^ (m - t) * (2 ^ t * (T^[i0 + t] n + 1)) := by ring
        _ ≤ 3 ^ (m - t) * (3 ^ t * M0) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hgrow
        _ = 3 ^ m * M0 := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel htm]
        _ < 2 ^ (k + m) := hgap
        _ = 2 ^ t * 2 ^ (m - t) * 2 ^ k := by
            rw [← pow_add, Nat.add_sub_of_le htm, ← pow_add, add_comm]
    have hlt := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have heq : T^[i0 + u] n = T^[i0 + v] n := by
    have hmod : T^[i0 + u] n ≡ T^[i0 + v] n [MOD 2 ^ k] :=
      Collatz.P.S0340Aux.mod_pow_two_of_parity_eq k (T^[i0 + u] n) (T^[i0 + v] n) fun t ht => by
        have h := congr_fun hguv ⟨t, ht⟩
        dsimp only [g, f] at h
        rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          add_comm t (i0 + u), add_comm t (i0 + v)]
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hbound u (by omega)),
      Nat.mod_eq_of_lt (hbound v (by omega))] at hmod
    exact hmod
  wlog hlt : u < v generalizing u v
  · exact this v hv u hu huv.symm hguv.symm heq.symm (by omega)
  set a := i0 + u
  set p := v - u
  have hp : 0 < p := by omega
  have hper : T^[a + p] n = T^[a] n := by
    have : a + p = i0 + v := by omega
    rw [this, heq.symm]
  refine ⟨((Finset.range (a + p)).image (fun j => T^[j] n)).sup id, fun j => ?_⟩
  have hmem_le : ∀ idx < a + p,
      T^[idx] n ≤ ((Finset.range (a + p)).image (fun j => T^[j] n)).sup id := by
    intro idx hidx
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hidx))
  by_cases hja : j < a
  · exact hmem_le j (by omega)
  · have hdecomp : j = a + ((j - a) / p) * p + (j - a) % p := by
      have hdm := Nat.div_add_mod (j - a) p
      rw [mul_comm] at hdm
      omega
    rw [hdecomp, Collatz.P.S0340Aux.eventually_periodic_add hper]
    exact hmem_le (a + (j - a) % p) (by have := Nat.mod_lt (j - a) hp; omega)
