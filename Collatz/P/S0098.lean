import Collatz.S.S0098
import Collatz.S.S0097
import Collatz.P.S0088
import Collatz.Known.Sol.T004
import Mathlib.Analysis.SpecificLimits.Basic

namespace Collatz.P.S0098Aux

open Collatz Collatz.Loop

private lemma oddCount_add (n s k : ℕ) :
    oddCount T n (s + k) = oddCount T n s + oddCount T (T^[s] n) k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc]
    congr 1
    rw [Nat.add_comm s k, Function.iterate_add_apply]

private lemma q_step (n t : ℕ) :
    ((T^[t] n : ℝ) / ((3 : ℝ) ^ oddCount T n t / (2 : ℝ) ^ t)) ≤
    ((T^[t + 1] n : ℝ) / ((3 : ℝ) ^ oddCount T n (t + 1) / (2 : ℝ) ^ (t + 1))) := by
  have hL1 : (0 : ℝ) < (3 : ℝ) ^ oddCount T n t / (2 : ℝ) ^ t := by positivity
  have hL2 : (0 : ℝ) < (3 : ℝ) ^ oddCount T n (t + 1) / (2 : ℝ) ^ (t + 1) := by positivity
  rw [div_le_div_iff₀ hL1 hL2]
  have hiter : T^[t + 1] n = T (T^[t] n) := Function.iterate_succ_apply' T t n
  rw [hiter, oddCount]
  by_cases he : T^[t] n % 2 = 0
  · have hT : 2 * T (T^[t] n) = T^[t] n := by simp [T, he]; omega
    have hT' : (2 : ℝ) * (T (T^[t] n) : ℝ) = (T^[t] n : ℝ) := by exact_mod_cast hT
    simp only [he, Nat.add_zero, pow_succ]
    field_simp
    linarith
  · have ho : T^[t] n % 2 = 1 := by omega
    have hT : 2 * T (T^[t] n) = 3 * T^[t] n + 1 := by simp [T, he]; omega
    have hT' : (2 : ℝ) * (T (T^[t] n) : ℝ) = 3 * (T^[t] n : ℝ) + 1 := by exact_mod_cast hT
    simp only [ho, pow_succ]
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ oddCount T n t := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    field_simp
    nlinarith

private lemma L_step_le (n t : ℕ) :
    ((3 : ℝ) ^ oddCount T n (t + 1) / (2 : ℝ) ^ (t + 1)) ≤
    (3 / 2 : ℝ) * ((3 : ℝ) ^ oddCount T n t / (2 : ℝ) ^ t) := by
  rw [oddCount, pow_succ (2 : ℝ)]
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ oddCount T n t := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rcases Nat.mod_two_eq_zero_or_one (T^[t] n) with he | ho
  · rw [he, Nat.add_zero]
    field_simp
    nlinarith
  · rw [ho, pow_succ (3 : ℝ)]
    field_simp
    linarith

end Collatz.P.S0098Aux

open Collatz Collatz.Loop Collatz.P.S0098Aux in
private theorem s0097_aux : Collatz.S.S0097 := by
  classical
  intro n hn hdiv r hr
  obtain ⟨C, hC⟩ := (Collatz.P.S0088 n hn).mp hdiv
  let L : ℕ → ℝ := fun t => (3 : ℝ) ^ oddCount T n t / (2 : ℝ) ^ t
  let q : ℕ → ℝ := fun t => (T^[t] n : ℝ) / L t
  have hLpos : ∀ t, 0 < L t := fun t => by positivity
  have hqL : ∀ t, q t * L t = (T^[t] n : ℝ) := fun t => div_mul_cancel₀ _ (hLpos t).ne'
  have hq_mono : Monotone q := monotone_nat_of_le_succ (fun t => q_step n t)
  have hq_le_C : ∀ t, q t ≤ (C : ℝ) := by
    intro t
    have hCt : ((2 ^ t * T^[t] n : ℕ) : ℝ) ≤ ((C * 3 ^ oddCount T n t : ℕ) : ℝ) := by
      exact_mod_cast hC t
    push_cast at hCt
    change (T^[t] n : ℝ) / ((3 : ℝ) ^ oddCount T n t / (2 : ℝ) ^ t) ≤ (C : ℝ)
    rw [div_le_iff₀ (hLpos t)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [mul_div_assoc', le_div_iff₀ h2pos]
    linarith
  have hbdd : BddAbove (Set.range q) := ⟨(C : ℝ), by rintro _ ⟨t, rfl⟩; exact hq_le_C t⟩
  let M : ℝ := ⨆ t, q t
  have hq_le_M : ∀ t, q t ≤ M := fun t => le_ciSup hbdd t
  have hq0 : q 0 = (n : ℝ) := by simp [q, L, oddCount]
  have hMpos : 0 < M := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith [hq_le_M 0]
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hltM : (r : ℝ) / ((r : ℝ) + 1) * M < M := by
    have hfrac : (r : ℝ) / ((r : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    nlinarith
  obtain ⟨t0, ht0⟩ := exists_lt_of_lt_ciSup hltM
  have hq_ge : ∀ t, t0 ≤ t → (r : ℝ) / ((r : ℝ) + 1) * M < q t := fun t ht =>
    lt_of_lt_of_le ht0 (hq_mono ht)
  -- Orbit is injective, so T^[t] n -> infinity
  have hu : ¬ BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hdiv B
    exact hj.not_ge (hB j)
  have hinj : Function.Injective (fun j => T^[j] n) := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hu (bounded_of_repeat n i j h he)).elim
    · exact h
    · exact (hu (bounded_of_repeat n j i h he.symm)).elim
  have htend : ∀ B : ℕ, ∃ N : ℕ, ∀ t, N ≤ t → B < T^[t] n := by
    intro B
    have hfin : {t : ℕ | T^[t] n ≤ B}.Finite := (Set.finite_Iic B).preimage hinj.injOn
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun t ht => ?_⟩
    by_contra hle
    have hmem : t ∈ {t : ℕ | T^[t] n ≤ B} := Nat.not_lt.mp hle
    have := hN hmem
    omega
  -- Every tail of L attains its minimum
  have htail_min : ∀ b : ℕ, ∃ s, b ≤ s ∧ ∀ v, b ≤ v → L s ≤ L v := by
    intro b
    obtain ⟨B, hB⟩ := exists_nat_gt (M * L b)
    obtain ⟨N1, hN1⟩ := htend B
    let N := max b N1
    have hne : (Finset.Icc b N).Nonempty := ⟨b, Finset.left_mem_Icc.mpr (le_max_left _ _)⟩
    obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image (Finset.Icc b N) L hne
    refine ⟨s, (Finset.mem_Icc.mp hs_mem).1, fun v hv => ?_⟩
    by_cases hvN : v ≤ N
    · exact hs_min v (Finset.mem_Icc.mpr ⟨hv, hvN⟩)
    · have hBv : B < T^[v] n := hN1 v (le_trans (le_max_right b N1) (Nat.le_of_not_le hvN))
      have hBvR : (B : ℝ) < (T^[v] n : ℝ) := by exact_mod_cast hBv
      have hMLv : M * L b < M * L v := calc
        M * L b < (B : ℝ) := hB
        _ < (T^[v] n : ℝ) := hBvR
        _ = q v * L v := (hqL v).symm
        _ ≤ M * L v := mul_le_mul_of_nonneg_right (hq_le_M v) (hLpos v).le
      have hLbLv : L b < L v := lt_of_mul_lt_mul_left hMLv hMpos.le
      exact le_trans (hs_min b (Finset.left_mem_Icc.mpr (le_max_left _ _))) hLbLv.le
  -- Choose X0 = T^[t0] n + 1
  refine ⟨T^[t0] n + 1, fun X hX => ?_⟩
  have hfinX : {t : ℕ | T^[t] n < X}.Finite :=
    ((Set.finite_Iic X).preimage hinj.injOn).subset (fun t ht => Set.mem_preimage.mpr (Set.mem_Iic.mpr (le_of_lt ht)))
  let S : Finset ℕ := hfinX.toFinset
  have ht0S : t0 ∈ S := hfinX.mem_toFinset.mpr (show T^[t0] n < X by omega)
  let u : ℕ := S.max' ⟨t0, ht0S⟩
  have huS : u ∈ S := Finset.max'_mem S ⟨t0, ht0S⟩
  have ht0u : t0 ≤ u := Finset.le_max' S t0 ht0S
  have huX : T^[u] n < X := hfinX.mem_toFinset.mp huS
  have hgeX : ∀ v, u + 1 ≤ v → X ≤ T^[v] n := by
    intro v hv
    by_contra hlt
    have hvS : v ∈ S := hfinX.mem_toFinset.mpr (Nat.lt_of_not_ge hlt)
    have hvu : v ≤ u := Finset.le_max' S v hvS
    omega
  obtain ⟨s, hsu, hsmin⟩ := htail_min (u + 1)
  refine ⟨s, hgeX s hsu, ?_, ?_⟩
  · -- Upper bound: 2 * r * T^[s] n ≤ 3 * (r + 1) * X
    have hLs : L s ≤ (3 / 2 : ℝ) * L u := le_trans (hsmin (u + 1) le_rfl) (L_step_le n u)
    have hTs : (T^[s] n : ℝ) ≤ M * ((3 / 2 : ℝ) * L u) := calc
      (T^[s] n : ℝ) = q s * L s := (hqL s).symm
      _ ≤ M * L s := mul_le_mul_of_nonneg_right (hq_le_M s) (hLpos s).le
      _ ≤ M * ((3 / 2 : ℝ) * L u) := mul_le_mul_of_nonneg_left hLs hMpos.le
    have hqu : (r : ℝ) / ((r : ℝ) + 1) * M < q u := hq_ge u ht0u
    have hTuX : (T^[u] n : ℝ) ≤ (X : ℝ) := by exact_mod_cast huX.le
    have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hMqu : (r : ℝ) * M ≤ ((r : ℝ) + 1) * q u := by
      have := (div_lt_iff₀ hr1pos).mp (by
        simpa [mul_div_right_comm] using hqu : ((r : ℝ) * M) / ((r : ℝ) + 1) < q u)
      linarith
    have hreal : (2 : ℝ) * (r : ℝ) * (T^[s] n : ℝ) ≤ 3 * ((r : ℝ) + 1) * (X : ℝ) := calc
      (2 : ℝ) * (r : ℝ) * (T^[s] n : ℝ)
        ≤ (2 : ℝ) * (r : ℝ) * (M * ((3 / 2 : ℝ) * L u)) :=
          mul_le_mul_of_nonneg_left hTs (by positivity)
      _ = 3 * ((r : ℝ) * M) * L u := by ring
      _ ≤ 3 * (((r : ℝ) + 1) * q u) * L u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMqu (by norm_num)) (hLpos u).le
      _ = 3 * ((r : ℝ) + 1) * (q u * L u) := by ring
      _ = 3 * ((r : ℝ) + 1) * (T^[u] n : ℝ) := by rw [hqL u]
      _ ≤ 3 * ((r : ℝ) + 1) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hTuX (by positivity)
    exact_mod_cast hreal
  · -- Infinite coefficient stopping time: ∀ k, 2^k ≤ 3^(oddCount T (T^[s] n) k)
    intro k
    have hLsk : L s ≤ L (s + k) := hsmin (s + k) (by omega)
    have hLfact : L (s + k) = L s * ((3 : ℝ) ^ oddCount T (T^[s] n) k / (2 : ℝ) ^ k) := by
      simp only [L, Loop.oddCount_add, pow_add]
      ring
    rw [hLfact] at hLsk
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ oddCount T (T^[s] n) k / (2 : ℝ) ^ k := by
      nlinarith [hLpos s]
    have h2 : ((2 : ℝ) ^ k) ≤ (3 : ℝ) ^ oddCount T (T^[s] n) k :=
      (one_le_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h1
    exact_mod_cast h2

theorem Collatz.P.S0098 : Collatz.S.S0098 := by
  intro ⟨r, hr, hclean⟩ n hn
  by_contra h
  push Not at h
  obtain ⟨X0, hX0⟩ := s0097_aux n hn h r hr
  obtain ⟨X, hX, hm⟩ := hclean X0
  obtain ⟨s, hs1, hs2, hinf⟩ := hX0 X hX
  obtain ⟨k, hk⟩ := hm (T^[s] n) hs1 hs2
  exact Nat.not_lt_of_ge (hinf k) hk
