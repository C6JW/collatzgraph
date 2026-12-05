import Collatz.Known.Tasks.T004
import Mathlib.Analysis.SpecificLimits.Basic

namespace Collatz.Loop

open Filter Topology

/-- A repeated value makes the orbit bounded. -/
theorem bounded_of_repeat (n i j : ℕ) (hij : i < j) (h : T^[i] n = T^[j] n) :
    BoundedOrbit n := by
  refine ⟨∑ u ∈ Finset.range j, T^[u] n, fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < j
    · exact Finset.single_le_sum (f := fun u => T^[u] n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr ht)
    · have e : T^[t] n = T^[t - (j - i)] n := by
        calc T^[t] n = T^[(t - j) + j] n := by congr 1; omega
          _ = T^[t - j] (T^[j] n) := Function.iterate_add_apply _ _ _ _
          _ = T^[t - j] (T^[i] n) := by rw [h]
          _ = T^[(t - j) + i] n := (Function.iterate_add_apply _ _ _ _).symm
          _ = T^[t - (j - i)] n := by congr 1; omega
      rw [e]; exact ih _ (by omega)

/-- An unbounded orbit tends to infinity. -/
theorem eventually_ge (n : ℕ) (hU : ¬ BoundedOrbit n) (M : ℕ) :
    ∃ K0, ∀ k, K0 ≤ k → M ≤ T^[k] n := by
  have hinj : Function.Injective (fun k => T^[k] n) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hU (bounded_of_repeat n i j h hij)
    · exact hU (bounded_of_repeat n j i h hij.symm)
  have hfin : Set.Finite ((fun k => T^[k] n) ⁻¹' Set.Iio M) :=
    Set.Finite.preimage hinj.injOn (Set.finite_Iio M)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  have : k ≤ B := hB (show k ∈ (fun k => T^[k] n) ⁻¹' Set.Iio M from hlt)
  omega

theorem oddCount_add (n K : ℕ) : ∀ t,
    oddCount T n (K + t) = oddCount T n K + oddCount T (T^[K] n) t := by
  intro t
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount]
    rw [ih, Nat.add_comm K t, Function.iterate_add_apply]
    ring

/-- Above level `M`, an odd step multiplies by at most `(3M+1)/(2M)`. -/
theorem growth_bound (M x : ℕ) (hM : ∀ u, M ≤ T^[u] x) : ∀ t,
    2 ^ t * M ^ (oddCount T x t) * T^[t] x ≤ (3 * M + 1) ^ (oddCount T x t) * x := by
  intro t
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hy := hM t
    set y := T^[t] x with hydef
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have hT : 2 * T y = y := by unfold T; rw [if_pos h]; omega
      have ho : oddCount T x (t + 1) = oddCount T x t := by simp [oddCount, ← hydef, h]
      rw [ho]
      calc 2 ^ (t + 1) * M ^ oddCount T x t * T y
          = 2 ^ t * M ^ oddCount T x t * (2 * T y) := by ring
        _ = 2 ^ t * M ^ oddCount T x t * y := by rw [hT]
        _ ≤ _ := ih
    · have hT : 2 * T y = 3 * y + 1 := by unfold T; rw [if_neg (by omega)]; omega
      have ho : oddCount T x (t + 1) = oddCount T x t + 1 := by
        simp [oddCount, ← hydef, h]
      rw [ho]
      have hstep : M * (3 * y + 1) ≤ (3 * M + 1) * y := by nlinarith
      calc 2 ^ (t + 1) * M ^ (oddCount T x t + 1) * T y
          = 2 ^ t * M ^ oddCount T x t * (M * (2 * T y)) := by ring
        _ = 2 ^ t * M ^ oddCount T x t * (M * (3 * y + 1)) := by rw [hT]
        _ ≤ 2 ^ t * M ^ oddCount T x t * ((3 * M + 1) * y) := Nat.mul_le_mul_left _ hstep
        _ = (3 * M + 1) * (2 ^ t * M ^ oddCount T x t * y) := by ring
        _ ≤ (3 * M + 1) * ((3 * M + 1) ^ oddCount T x t * x) := Nat.mul_le_mul_left _ ih
        _ = (3 * M + 1) ^ (oddCount T x t + 1) * x := by ring

/-- Bernoulli-type estimate. -/
theorem bern (A : ℕ) : ∀ t, A ^ t * (A + t) ≤ A * (A + 1) ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : A ^ t ≤ (A + 1) ^ t := Nat.pow_le_pow_left (by omega) t
    calc A ^ (t + 1) * (A + (t + 1)) = A * (A ^ t * (A + t)) + A * A ^ t := by ring
      _ ≤ A * (A * (A + 1) ^ t) + A * (A + 1) ^ t := by
          gcongr
      _ = A * (A + 1) ^ (t + 1) := by ring

theorem geom_beats (A B C : ℕ) (h : A < B) : ∃ T0, ∀ t, T0 ≤ t → C * A ^ t < B ^ t := by
  rcases Nat.eq_zero_or_pos A with hA | hA
  · refine ⟨1, fun t ht => ?_⟩
    subst hA
    rw [zero_pow (by omega), Nat.mul_zero]
    positivity
  · refine ⟨C * A + 1, fun t ht => ?_⟩
    have h1 := bern A t
    have h2 : (A + 1) ^ t ≤ B ^ t := Nat.pow_le_pow_left h t
    have hpos : 0 < A ^ t := by positivity
    have h3 : C * A * A ^ t < (A + t) * A ^ t := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h4 : A * (C * A ^ t) < A * B ^ t := by
      calc A * (C * A ^ t) = C * A * A ^ t := by ring
        _ < (A + t) * A ^ t := h3
        _ = A ^ t * (A + t) := by ring
        _ ≤ A * (A + 1) ^ t := h1
        _ ≤ A * B ^ t := Nat.mul_le_mul_left _ h2
    exact Nat.lt_of_mul_lt_mul_left h4

/-- Room between `3^c` and `2^d` survives replacing 3 by `3 + 1/M` for large `M`. -/
theorem exists_level (c d : ℕ) (h : 3 ^ c < 2 ^ d) :
    ∃ M : ℕ, 1 ≤ M ∧ (3 * M + 1) ^ c < 2 ^ d * M ^ c := by
  have ht : Tendsto (fun m : ℕ => ((3 : ℝ) + 1 / (m : ℝ)) ^ c) atTop (𝓝 ((3 : ℝ) ^ c)) := by
    have := ((tendsto_const_nhds (x := (3 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow c
    simpa using this
  have h3 : (3 : ℝ) ^ c < 2 ^ d := by exact_mod_cast h
  obtain ⟨m, hm1, hm2⟩ := ((ht.eventually (gt_mem_nhds h3)).and (eventually_ge_atTop 1)).exists
  refine ⟨m, hm2, ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm2
  have e : ((3 * m + 1 : ℕ) : ℝ) ^ c = (m : ℝ) ^ c * (3 + 1 / (m : ℝ)) ^ c := by
    rw [← mul_pow]; congr 1; push_cast; field_simp
  have : ((3 * m + 1 : ℕ) : ℝ) ^ c < (2 : ℝ) ^ d * (m : ℝ) ^ c := by
    rw [e, mul_comm ((2 : ℝ) ^ d)]
    exact mul_lt_mul_of_pos_left hm1 (by positivity)
  exact_mod_cast this

theorem T004_proved : T004_statement := by
  intro n c d hU hcd
  obtain ⟨M, hM1, hM⟩ := exists_level c d hcd
  obtain ⟨K0, hK0⟩ := eventually_ge n hU M
  set x := T^[K0] n with hx
  have hMx : ∀ u, M ≤ T^[u] x := by
    intro u
    rw [hx, ← Function.iterate_add_apply]
    exact hK0 _ (by omega)
  set R := 3 * M + 1 with hR
  obtain ⟨T0, hT0⟩ := geom_beats (R ^ c) (2 ^ d * M ^ c) (R ^ (c * K0) * x ^ d) hM
  by_contra hcon
  push_neg at hcon
  obtain ⟨k, hk, hlt⟩ := hcon (K0 + T0)
  set t := k - K0 with ht
  have hk' : k = K0 + t := by omega
  set o := oddCount T x t with ho
  have hodd : d * o < c * (K0 + t) := by
    have e1 := oddCount_add n K0 t
    rw [← hk', ← hx, ← ho] at e1
    have e2 : d * o ≤ d * oddCount T n k := Nat.mul_le_mul_left _ (by omega)
    have e3 : c * k = c * (K0 + t) := by rw [hk']
    omega
  have hG := growth_bound M x hMx t
  have h1 := (Nat.mul_le_mul_left (2 ^ t * M ^ o) (show 1 ≤ T^[t] x from
    le_trans hM1 (hMx t))).trans hG
  rw [Nat.mul_one] at h1
  have h2 : (2 ^ t * M ^ o) ^ d ≤ (R ^ o * x) ^ d := Nat.pow_le_pow_left h1 d
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
  set L := c * (K0 + t) with hL
  have hML : M ≤ R := by omega
  have h3 : 2 ^ (t * d) * M ^ L ≤ R ^ L * x ^ d := by
    obtain ⟨r, hr⟩ : ∃ r, L = o * d + r := ⟨L - o * d, by rw [Nat.mul_comm o d]; omega⟩
    have hp : M ^ r ≤ R ^ r := Nat.pow_le_pow_left hML _
    rw [hr, pow_add, pow_add]
    calc 2 ^ (t * d) * (M ^ (o * d) * M ^ r) = (2 ^ (t * d) * M ^ (o * d)) * M ^ r := by ring
      _ ≤ (R ^ (o * d) * x ^ d) * R ^ r := Nat.mul_le_mul h2 hp
      _ = R ^ (o * d) * R ^ r * x ^ d := by ring
  have hB : (2 ^ d * M ^ c) ^ t ≤ 2 ^ (t * d) * M ^ L := by
    rw [mul_pow, ← pow_mul, ← pow_mul, hL, Nat.mul_add, pow_add, Nat.mul_comm d t]
    have : 1 ≤ M ^ (c * K0) := Nat.one_le_pow _ _ hM1
    calc 2 ^ (t * d) * M ^ (c * t) = 2 ^ (t * d) * M ^ (c * t) * 1 := by ring
      _ ≤ 2 ^ (t * d) * M ^ (c * t) * M ^ (c * K0) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hA : R ^ L * x ^ d = R ^ (c * K0) * x ^ d * (R ^ c) ^ t := by
    rw [hL, Nat.mul_add, pow_add, ← pow_mul]; ring
  have hfin := hT0 t (by omega)
  exact absurd hfin (not_lt.mpr ((hB.trans h3).trans hA.le))

end Collatz.Loop
