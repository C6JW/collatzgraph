import Collatz.S.S0443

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

private lemma iter_mul_fixed {f : ℕ → ℕ} {x p : ℕ} (hp : f^[p] x = x) :
    ∀ r : ℕ, f^[r * p] x = x
  | 0 => by simp
  | r + 1 => by
    rw [add_mul, one_mul, Function.iterate_add_apply, hp]
    exact iter_mul_fixed hp r

private lemma reaches_trans {f : ℕ → ℕ} {a b c : ℕ}
    (h1 : Reaches f a b) (h2 : Reaches f b c) : Reaches f a c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k2 + k1, ?_⟩
  rw [Function.iterate_add_apply, hk1, hk2]

theorem S0443 : Collatz.S.S0443 := by
  classical
  intro h312 h439 h440
  obtain ⟨m, hm, c, hc, X0, hX0⟩ := h312
  by_cases hunb : ∀ M : ℕ, ∃ k : ℕ, M < T^[k] m
  · exfalso
    obtain ⟨X1, hX1⟩ := h439 (c / 2) (by linarith)
    let x := max X0 (max X1 1)
    have hx0 : X0 ≤ x := le_max_left _ _
    have hx1 : X1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    have hx_ge1 : 1 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
    have hlo := hX0 x hx0
    have hhi := hX1 x hx1
    have hle :
        (∑ n ∈ Finset.Icc 1 x, if (∃ i j : ℕ, T^[i] n = T^[j] m) then (1 : ℝ) / n else 0) ≤
        (∑ n ∈ Finset.Icc 1 x, if (∀ M : ℕ, ∃ k, M < T^[k] n) then (1 : ℝ) / n else 0) := by
      apply Finset.sum_le_sum
      intro n _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        intro M
        obtain ⟨i, j, hij⟩ := h1
        let M1 := max M ((Finset.range (j + 1)).sup (fun r => T^[r] m))
        obtain ⟨k, hk⟩ := hunb M1
        have hkj : j < k := by
          by_contra hle_kj
          have hmem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
          have hsup : T^[k] m ≤ (Finset.range (j + 1)).sup (fun r => T^[r] m) :=
            Finset.le_sup (f := fun r => T^[r] m) hmem
          have : T^[k] m ≤ M1 := le_trans hsup (le_max_right _ _)
          omega
        refine ⟨(k - j) + i, ?_⟩
        rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply]
        have hadd : (k - j) + j = k := by omega
        rw [hadd]
        exact lt_of_le_of_lt (le_max_left _ _) hk
      · positivity
      · exact le_rfl
    have hH_pos : (0 : ℝ) < ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨le_rfl, hx_ge1⟩
      have h1 : (1 : ℝ) / (1 : ℕ) ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
        Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / n) (fun n _ => by positivity) h1_mem
      simp only [Nat.cast_one, div_one] at h1
      linarith
    nlinarith
  · push Not at hunb
    obtain ⟨M, hM⟩ := hunb
    have hmaps : Set.MapsTo (fun k => T^[k] m) (Finset.range (M + 2)) (Finset.Icc 0 M) := by
      intro k _
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.zero_le _, hM k⟩
    have hcard : (Finset.Icc 0 M).card < (Finset.range (M + 2)).card := by
      rw [Nat.card_Icc, Finset.card_range]
      omega
    obtain ⟨a, ha, b, hb, hne, hab⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hne.symm hab.symm (by omega)
    let m' := T^[a] m
    let p := b - a
    have hm'_pos : 0 < m' := T_iter_pos hm a
    have hp_pos : 0 < p := by omega
    have hcyc : T^[p] m' = m' := by
      simp only [m', p]
      rw [← Function.iterate_add_apply]
      have : b - a + a = b := by omega
      rw [this, ← hab]
    have hall_reach : ∀ n : ℕ, (∃ i j : ℕ, T^[i] n = T^[j] m) → Reaches T n m' := by
      intro n ⟨i, j, hij⟩
      by_cases hja : j ≤ a
      · refine ⟨(a - j) + i, ?_⟩
        rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply]
        have : a - j + j = a := by omega
        rw [this]
      · let r := j - a
        have hge : j ≤ r * p + a := by
          have : r ≤ r * p := Nat.le_mul_of_pos_right r hp_pos
          omega
        refine ⟨(r * p + a - j) + i, ?_⟩
        rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply]
        have hadd : (r * p + a - j) + j = r * p + a := by omega
        rw [hadd, Function.iterate_add_apply]
        exact iter_mul_fixed hcyc r
    by_cases hreach1 : Reaches T m' 1
    · refine ⟨c, hc, X0, fun x hx => ?_⟩
      refine le_trans (hX0 x hx) ?_
      apply Finset.sum_le_sum
      intro n _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (reaches_trans (hall_reach n h1) hreach1)
      · positivity
      · exact le_rfl
    · exfalso
      obtain ⟨x, hx0, hlt_sum⟩ := h440 m' hm'_pos ⟨p, hp_pos, hcyc⟩ hreach1 c hc X0
      have hlo := hX0 x hx0
      have hle :
          (∑ n ∈ Finset.Icc 1 x, if (∃ i j : ℕ, T^[i] n = T^[j] m) then (1 : ℝ) / n else 0) ≤
          (∑ n ∈ Finset.Icc 1 x, if Reaches T n m' then (1 : ℝ) / n else 0) := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (hall_reach n h1)
        · positivity
        · exact le_rfl
      linarith

end Collatz.P
