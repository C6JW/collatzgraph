import Collatz.S.S0256

namespace Collatz.P

private lemma orbit_bounded_of_repeat_256 {n i j : ℕ} (hij : i < j) (heq : T^[i] n = T^[j] n) :
    ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B := by
  have hper : ∀ q : ℕ, T^[i + (j - i) * q] n = T^[i] n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (i + (j - i) * q),
          Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show j - i + i = j by omega, heq]
  refine ⟨(Finset.range j).sup (fun r => T^[r] n), ?_⟩
  intro k
  by_cases hki : k < i
  · exact Finset.le_sup (f := fun r => T^[r] n) (Finset.mem_range.mpr (by omega))
  · set d := j - i
    have hd : 0 < d := by omega
    have hstep : T^[k] n = T^[i + (k - i) % d] n := by
      have hk : k = (k - i) % d + (i + d * ((k - i) / d)) := by
        have := Nat.div_add_mod (k - i) d
        omega
      conv_lhs => rw [hk, Function.iterate_add_apply, hper ((k - i) / d)]
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [hstep]
    have hlt : i + (k - i) % d < j := by
      have := Nat.mod_lt (k - i) hd
      omega
    exact Finset.le_sup (f := fun r => T^[r] n) (Finset.mem_range.mpr hlt)

private lemma unbounded_tends_to_top {n : ℕ} (hunb : ∀ M : ℕ, ∃ i, M < T^[i] n) :
    ∀ B : ℕ, ∃ i0 : ℕ, ∀ i, i0 ≤ i → B < T^[i] n := by
  intro B
  have hfin : {i : ℕ | T^[i] n ≤ B}.Finite := by
    have hinj : Set.InjOn (fun i => T^[i] n) {i : ℕ | T^[i] n ≤ B} := by
      intro i _ j _ hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨M, hM⟩ := orbit_bounded_of_repeat_256 hlt hij
        obtain ⟨k, hk⟩ := hunb M
        exact absurd (hM k) (by omega)
      · obtain ⟨M, hM⟩ := orbit_bounded_of_repeat_256 hgt hij.symm
        obtain ⟨k, hk⟩ := hunb M
        exact absurd (hM k) (by omega)
    exact Set.Finite.of_finite_image (Set.finite_le_nat B |>.subset (fun y hy => by
      rcases hy with ⟨i, hi, rfl⟩; exact hi)) hinj
  rcases hfin.bddAbove with ⟨K, hK⟩
  refine ⟨K + 1, ?_⟩
  intro i hi
  by_contra hle
  have hmem : i ∈ {i : ℕ | T^[i] n ≤ B} := Nat.le_of_not_lt hle
  have := hK hmem
  omega

theorem S0256 : Collatz.S.S0256 := by
  intro h255 n _ hunb J hJ
  let y : ℕ → ℝ := fun i => (T^[i] n : ℝ)
  have hstep : ∀ i, y (i + 1) = y i / 2 ∨ y (i + 1) = (3 * y i + 1) / 2 := by
    intro i
    dsimp only [y]
    rw [Function.iterate_succ_apply']
    by_cases hpar : T^[i] n % 2 = 0
    · left
      have hnat : 2 * T (T^[i] n) = T^[i] n := by simp only [T, hpar, ↓reduceIte]; omega
      have hr : (2 : ℝ) * (T (T^[i] n) : ℝ) = (T^[i] n : ℝ) := by exact_mod_cast hnat
      linarith
    · right
      have hnat : 2 * T (T^[i] n) = 3 * T^[i] n + 1 := by simp only [T, hpar, ↓reduceIte]; omega
      have hr : (2 : ℝ) * (T (T^[i] n) : ℝ) = 3 * (T^[i] n : ℝ) + 1 := by exact_mod_cast hnat
      linarith
  have htop : ∀ B : ℝ, ∃ i0 : ℕ, ∀ i, i0 ≤ i → B < y i := by
    intro B
    obtain ⟨M, hM⟩ := exists_nat_ge B
    obtain ⟨i0, hi0⟩ := unbounded_tends_to_top hunb M
    refine ⟨i0, ?_⟩
    intro i hi
    have hlt : (M : ℝ) < (T^[i] n : ℝ) := by exact_mod_cast hi0 i hi
    dsimp only [y]
    linarith
  obtain ⟨i0, hi0⟩ := h255 y hstep htop J hJ
  refine ⟨i0, ?_⟩
  intro i j hi hj1 hjJ
  have h := hi0 i j hi hj1 hjJ
  dsimp only [y] at h
  rw [Nat.add_comm i j, Function.iterate_add_apply] at h
  have hj15 : 1 ≤ J ^ 15 := Nat.one_le_pow 15 J (by omega)
  rcases h with h1 | h2
  · left
    exact_mod_cast h1
  · right
    have hcast : ((J ^ 15 - 1 : ℕ) : ℝ) = (J : ℝ) ^ 15 - 1 := by
      rw [Nat.cast_sub hj15]
      push_cast
      rfl
    rw [← hcast] at h2
    exact_mod_cast h2

end Collatz.P
