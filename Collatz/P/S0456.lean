import Collatz.S.S0456

open Collatz

namespace Collatz.P.S0456Aux

private theorem iter_mod_periodic {n i p : ℕ} (hp : 0 < p) (hper : T^[i + p] n = T^[i] n) :
    ∀ k, T^[i + k] n = T^[i + k % p] n := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : p ≤ k := Nat.le_of_not_lt hlt
      have hsub : k - p + p = k := Nat.sub_add_cancel hge
      have hlt' : k - p < k := by omega
      calc
        T^[i + k] n = T^[i + (k - p + p)] n := by rw [hsub]
        _ = T^[(k - p) + (i + p)] n := by congr 1; omega
        _ = T^[k - p] (T^[i + p] n) := Function.iterate_add_apply T (k - p) (i + p) n
        _ = T^[k - p] (T^[i] n) := by rw [hper]
        _ = T^[i + (k - p)] n := by
          rw [← Function.iterate_add_apply, add_comm]
        _ = T^[i + (k - p) % p] n := ih (k - p) hlt'
        _ = T^[i + k % p] n := by
          have hmod : k % p = (k - p) % p := by
            conv_lhs => rw [← hsub]
            exact Nat.add_mod_right (k - p) p
          rw [hmod]

private theorem unbounded_injective {n : ℕ} (hunb : ∀ B : ℕ, ∃ j : ℕ, B < T^[j] n) :
    ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n := by
  intro i j hij heq
  set p := j - i
  have hp : 0 < p := by omega
  have hper : T^[i + p] n = T^[i] n := by
    have : i + p = j := by omega
    rw [this, heq]
  set B := ((Finset.range j).image (fun r => T^[r] n)).sup id
  obtain ⟨m, hm⟩ := hunb B
  have hle : T^[m] n ≤ B := by
    by_cases hmi : m < i
    · exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (lt_trans hmi hij), rfl⟩)
    · have hm_eq : m = i + (m - i) := by omega
      rw [hm_eq, iter_mod_periodic hp hper]
      have hlt : i + (m - i) % p < j := by
        have := Nat.mod_lt (m - i) hp
        omega
      exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i + (m - i) % p, Finset.mem_range.mpr hlt, rfl⟩)
  omega

private theorem two_mul_T_even {x : ℕ} (hx : x % 2 = 0) : 2 * T x = x := by
  unfold T; simp [hx]; omega

private theorem two_mul_T_odd {x : ℕ} (hx : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  unfold T
  have hne : x % 2 ≠ 0 := by omega
  simp [hne]
  omega

private theorem parity_word_mod_eq :
    ∀ k a b : ℕ, (∀ t, t < k → T^[t] a % 2 = T^[t] b % 2) → a % 2 ^ k = b % 2 ^ k
  | 0, a, b, _ => by simp [Nat.mod_one]
  | k + 1, a, b, h => by
    have h0 : a % 2 = b % 2 := h 0 (Nat.zero_lt_succ k)
    have htail : ∀ t, t < k → T^[t] (T a) % 2 = T^[t] (T b) % 2 := by
      intro t ht
      have h1 := h (t + 1) (Nat.succ_lt_succ ht)
      simpa [Function.iterate_succ_apply] using h1
    have ih : T a % 2 ^ k = T b % 2 ^ k := parity_word_mod_eq k (T a) (T b) htail
    have hmul : (2 * T a) % 2 ^ (k + 1) = (2 * T b) % 2 ^ (k + 1) := by
      rw [pow_succ', Nat.mul_mod_mul_left, ih, ← Nat.mul_mod_mul_left]
    by_cases hev : a % 2 = 0
    · have hbv : b % 2 = 0 := by omega
      rw [two_mul_T_even hev, two_mul_T_even hbv] at hmul
      exact hmul
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      rw [two_mul_T_odd ha1, two_mul_T_odd hb1] at hmul
      have hdvd3 : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ 3 * ((a : ℤ) - (b : ℤ)) := by
        have hmodZ : ((3 * a + 1 : ℕ) : ℤ) % ((2 ^ (k + 1) : ℕ) : ℤ) =
            ((3 * b + 1 : ℕ) : ℤ) % ((2 ^ (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast hmul
        have hd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ ((3 * a + 1 : ℕ) : ℤ) - ((3 * b + 1 : ℕ) : ℤ) :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
        have heq : ((3 * a + 1 : ℕ) : ℤ) - ((3 * b + 1 : ℕ) : ℤ) = 3 * ((a : ℤ) - (b : ℤ)) := by
          push_cast; ring
        rwa [heq] at hd
      have hcop : IsCoprime ((2 ^ (k + 1) : ℕ) : ℤ) 3 := by
        have hnat : Nat.Coprime (2 ^ (k + 1)) 3 := Nat.Coprime.pow_left (k + 1) (by decide)
        exact_mod_cast hnat.isCoprime
      have hdvd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
        hcop.dvd_of_dvd_mul_left hdvd3
      have hmodZ : (a : ℤ) % ((2 ^ (k + 1) : ℕ) : ℤ) = (b : ℤ) % ((2 ^ (k + 1) : ℕ) : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      exact_mod_cast hmodZ

private theorem mod_eq_ne_max_ge {a b m : ℕ} (hmod : a % m = b % m) (hne : a ≠ b) :
    m ≤ a ∨ m ≤ b := by
  by_contra h
  push Not at h
  rw [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2] at hmod
  exact hne hmod

private theorem factors_finite (n i0 k : ℕ) :
    ((fun i : ℕ => fun t : Fin k => T^[i + (t : ℕ)] n % 2) '' Set.Ici i0).Finite := by
  have hsub : ((fun i : ℕ => fun t : Fin k => T^[i + (t : ℕ)] n % 2) '' Set.Ici i0) ⊆
      Set.pi Set.univ (fun _ : Fin k => Set.Iio 2) := by
    rintro w ⟨i, _, rfl⟩ t _
    exact Nat.mod_lt _ (by decide)
  exact ((Set.Finite.pi fun _ => Set.finite_lt_nat 2)).subset hsub

end Collatz.P.S0456Aux

theorem Collatz.P.S0456 : Collatz.S.S0456 := by
  rintro ⟨C, hC⟩ n hn hunb i0 c d hd hcomp
  refine ⟨2 ^ (d * i0) * (C * n) ^ c, ?_⟩
  intro t0
  set M := ((Finset.range t0).image (fun r => T^[r] n)).sup id
  obtain ⟨k, hk_ge, hk_card⟩ := hcomp (M + 1)
  set f : ℕ → (Fin k → ℕ) := fun i t => T^[i + (t : ℕ)] n % 2
  set S : Set (Fin k → ℕ) := f '' Set.Ici i0
  have hSfin : S.Finite := Collatz.P.S0456Aux.factors_finite n i0 k
  set F := hSfin.toFinset
  have hFcard : F.card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card S hSfin]
  have hlt_card : Fintype.card F < Fintype.card (Fin (F.card + 1)) := by
    simp
  let g : Fin (F.card + 1) → F := fun r =>
    ⟨f (i0 + r.1), hSfin.mem_toFinset.mpr ⟨i0 + r.1, Nat.le_add_right i0 r.1, rfl⟩⟩
  obtain ⟨r1, r2, hr_ne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt_card
  have hfeq : f (i0 + r1.1) = f (i0 + r2.1) := congrArg Subtype.val hgeq
  have hval_ne : r1.1 ≠ r2.1 := fun h => hr_ne (Fin.ext h)
  have hmod : T^[i0 + r1.1] n % 2 ^ k = T^[i0 + r2.1] n % 2 ^ k := by
    apply Collatz.P.S0456Aux.parity_word_mod_eq
    intro t ht
    have hpt := congrFun hfeq ⟨t, ht⟩
    dsimp only [f] at hpt
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm t, add_comm t]
    exact hpt
  have hinj := Collatz.P.S0456Aux.unbounded_injective hunb
  have hTne : T^[i0 + r1.1] n ≠ T^[i0 + r2.1] n := by
    rcases lt_or_gt_of_ne hval_ne with h12 | h21
    · exact hinj _ _ (by omega)
    · exact (hinj _ _ (by omega)).symm
  have hge_pow : 2 ^ k ≤ T^[i0 + r1.1] n ∨ 2 ^ k ≤ T^[i0 + r2.1] n :=
    Collatz.P.S0456Aux.mod_eq_ne_max_ge hmod hTne
  have hex : ∃ t : ℕ, t ≤ i0 + S.ncard ∧ 2 ^ k ≤ T^[t] n := by
    rcases hge_pow with h1 | h2
    · exact ⟨i0 + r1.1, by have := r1.2; omega, h1⟩
    · exact ⟨i0 + r2.1, by have := r2.2; omega, h2⟩
  obtain ⟨t, ht_le, ht_pow⟩ := hex
  have ht_ge : t0 ≤ t := by
    by_contra hlt
    have hlt' : t < t0 := Nat.lt_of_not_ge hlt
    have hleM : T^[t] n ≤ M :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr hlt', rfl⟩)
    have h2k : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  refine ⟨t, ht_ge, ?_⟩
  have hlin : 2 ^ t * T^[t] n ≤ C * n * 3 ^ oddCount T n t :=
    hC n t hn (fun i j hij _ => hinj i j hij)
  have h2tk : 2 ^ (t + k) ≤ C * n * 3 ^ oddCount T n t := by
    calc
      2 ^ (t + k) = 2 ^ t * 2 ^ k := pow_add 2 t k
      _ ≤ 2 ^ t * T^[t] n := Nat.mul_le_mul_left _ ht_pow
      _ ≤ C * n * 3 ^ oddCount T n t := hlin
  have hexp : (c + d) * t ≤ d * i0 + c * (t + k) := by
    have hdt : d * t ≤ d * i0 + d * S.ncard := by
      have := Nat.mul_le_mul_left d ht_le
      nlinarith
    nlinarith
  calc
    2 ^ ((c + d) * t) ≤ 2 ^ (d * i0 + c * (t + k)) := Nat.pow_le_pow_right (by decide) hexp
    _ = 2 ^ (d * i0) * (2 ^ (t + k)) ^ c := by rw [pow_add, mul_comm c (t + k)]; congr 1; rw [pow_mul]
    _ ≤ 2 ^ (d * i0) * (C * n * 3 ^ oddCount T n t) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2tk c)
    _ = 2 ^ (d * i0) * (C * n) ^ c * 3 ^ (c * oddCount T n t) := by
        rw [mul_pow, ← pow_mul, mul_comm (oddCount T n t) c, mul_assoc]
