import Collatz.S.S0316

namespace Collatz.P.S0316Aux

open Collatz

private def grandOrbit (m n : ℕ) : Prop :=
  ∃ i j : ℕ, T^[i] n = T^[j] m

private lemma grandOrbit_inv (m n : ℕ) (_hn : 0 < n) :
    grandOrbit m n ↔ grandOrbit m (T n) := by
  constructor
  · rintro ⟨i, j, hij⟩
    cases i with
    | zero =>
      simp at hij
      refine ⟨0, j + 1, ?_⟩
      simp [Function.iterate_succ_apply', hij]
    | succ i =>
      rw [Function.iterate_succ_apply] at hij
      exact ⟨i, j, hij⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨i + 1, j, by rw [Function.iterate_succ_apply]; exact hij⟩

private lemma T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

private lemma H_nonneg (x : ℕ) : 0 ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private lemma H_pos {x : ℕ} (hx : 1 ≤ x) : 0 < ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨le_refl 1, hx⟩
  have hle : (1 : ℝ) / (1 : ℕ) ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / n) (fun _ _ => by positivity) h1
  linarith

private def U (M n : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ grandOrbit m n

private lemma seq_strictMono (f : ℕ → ℕ) (hstep : ∀ k, f k < f (k + 1)) :
    StrictMono f :=
  strictMono_nat_of_lt_succ hstep

private lemma strictMono_ge (f : ℕ → ℕ) (hf : StrictMono f) : ∀ k, k ≤ f k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have : f k < f (k + 1) := hf (Nat.lt_succ_self k)
    omega

end Collatz.P.S0316Aux

open Classical in
theorem Collatz.P.S0316 : Collatz.S.S0316 := by
  intro h019 h158
  by_contra hnot
  have hzero_single : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      (∑ n ∈ Finset.Icc 1 x,
          (if Collatz.P.S0316Aux.grandOrbit m n then (1 : ℝ) / n else 0))
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
    intro m hm
    obtain ⟨d, hd⟩ := h158 (Collatz.P.S0316Aux.grandOrbit m)
      (Collatz.P.S0316Aux.grandOrbit_inv m)
    have hd_le : d ≤ 0 := by
      by_contra hd_pos
      have hd_pos' : 0 < d := lt_of_not_ge hd_pos
      obtain ⟨X, hX⟩ := hd (d / 2) (by linarith)
      apply hnot
      refine ⟨m, hm, d / 2, by linarith, X, fun x hx => ?_⟩
      have hlo := (abs_le.mp (hX x hx)).1
      change -(d / 2 * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n) ≤
        (∑ n ∈ Finset.Icc 1 x, (if (∃ i j : ℕ, Collatz.T^[i] n = Collatz.T^[j] m) then (1 : ℝ) / n else 0))
          - d * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n at hlo
      linarith
    intro ε hε
    obtain ⟨X, hX⟩ := hd ε hε
    refine ⟨X, fun x hx => ?_⟩
    have hhi := (abs_le.mp (hX x hx)).2
    have hH : 0 ≤ ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := Collatz.P.S0316Aux.H_nonneg x
    have hdH : d * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd_le hH
    linarith
  have hzero_U : ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      (∑ n ∈ Finset.Icc 1 x, (if Collatz.P.S0316Aux.U M n then (1 : ℝ) / n else 0))
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
    intro M
    induction M with
    | zero =>
      intro ε hε
      refine ⟨1, fun x _ => ?_⟩
      have h0 : ∑ n ∈ Finset.Icc 1 x, (if Collatz.P.S0316Aux.U 0 n then (1 : ℝ) / n else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        have hnotU : ¬ Collatz.P.S0316Aux.U 0 n := by
          rintro ⟨m, hm1, hm0, _⟩; omega
        simp [hnotU]
      rw [h0]
      exact mul_nonneg (le_of_lt hε) (Collatz.P.S0316Aux.H_nonneg x)
    | succ M ih =>
      intro ε hε
      obtain ⟨X1, hX1⟩ := ih (ε / 2) (by linarith)
      obtain ⟨X2, hX2⟩ := hzero_single (M + 1) (by omega) (ε / 2) (by linarith)
      refine ⟨max X1 X2, fun x hx => ?_⟩
      have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
      have hx2 : X2 ≤ x := le_trans (le_max_right _ _) hx
      have hsplit : ∑ n ∈ Finset.Icc 1 x,
            (if Collatz.P.S0316Aux.U (M + 1) n then (1 : ℝ) / n else 0) ≤
          (∑ n ∈ Finset.Icc 1 x, (if Collatz.P.S0316Aux.U M n then (1 : ℝ) / n else 0)) +
          (∑ n ∈ Finset.Icc 1 x,
            (if Collatz.P.S0316Aux.grandOrbit (M + 1) n then (1 : ℝ) / n else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro n _
        have h1n : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
        by_cases h1 : Collatz.P.S0316Aux.U (M + 1) n
        · by_cases h2 : Collatz.P.S0316Aux.U M n
          · by_cases h3 : Collatz.P.S0316Aux.grandOrbit (M + 1) n
            · simp only [h1, h2, h3, ↓reduceIte]; linarith
            · simp only [h1, h2, h3, ↓reduceIte]; linarith
          · by_cases h3 : Collatz.P.S0316Aux.grandOrbit (M + 1) n
            · simp only [h1, h2, h3, ↓reduceIte]; linarith
            · exfalso
              obtain ⟨m, hm1, hmle, hgo⟩ := h1
              by_cases hmeq : m = M + 1
              · subst hmeq; exact h3 hgo
              · exact h2 ⟨m, hm1, by omega, hgo⟩
        · simp only [h1, ↓reduceIte]
          split_ifs <;> linarith
      have hb1 := hX1 x hx1
      have hb2 := hX2 x hx2
      linarith
  let Xfor : ℕ → ℕ := fun M => Classical.choose (hzero_U M (1 / 4) (by norm_num))
  have hXfor : ∀ M x, Xfor M ≤ x →
      (∑ n ∈ Finset.Icc 1 x, (if Collatz.P.S0316Aux.U M n then (1 : ℝ) / n else 0))
        ≤ (1 / 4 : ℝ) * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n :=
    fun M => Classical.choose_spec (hzero_U M (1 / 4) (by norm_num))
  let seq : ℕ → ℕ := Nat.rec 1 (fun M prev => max (prev + 1) (Xfor M))
  have hseq_step : ∀ M, seq M < seq (M + 1) := by
    intro M
    change seq M < max (seq M + 1) (Xfor M)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hseq_mono : StrictMono seq := Collatz.P.S0316Aux.seq_strictMono seq hseq_step
  have hseq_Xfor : ∀ M, Xfor M ≤ seq (M + 1) := by
    intro M
    change Xfor M ≤ max (seq M + 1) (Xfor M)
    exact le_max_right _ _
  have hseq_ge : ∀ M, M ≤ seq M := Collatz.P.S0316Aux.strictMono_ge seq hseq_mono
  let f : ℕ → ℝ := fun N =>
    (((Finset.range (N + 1)).filter (fun j => seq (j + 1) ≤ N)).card : ℝ)
  have hf_unb : ∀ R : ℝ, ∃ N0 : ℕ, ∀ N, N0 ≤ N → R ≤ f N := by
    intro R
    obtain ⟨K, hK⟩ := exists_nat_ge R
    refine ⟨seq (K + 1), fun N hN => ?_⟩
    have hsub : Finset.range K ⊆ (Finset.range (N + 1)).filter (fun j => seq (j + 1) ≤ N) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hj1 : j + 1 ≤ K + 1 := by omega
      have hseq_le : seq (j + 1) ≤ seq (K + 1) := hseq_mono.monotone hj1
      have hj_le_N : j < N + 1 := by
        have := hseq_ge (K + 1)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_le_N, le_trans hseq_le hN⟩
    have hcard : K ≤ ((Finset.range (N + 1)).filter (fun j => seq (j + 1) ≤ N)).card := by
      simpa using Finset.card_le_card hsub
    have hcardR : (K : ℝ) ≤ f N := Nat.cast_le.mpr hcard
    linarith
  obtain ⟨XT, hXT⟩ := h019 f hf_unb (1 / 4) (by norm_num)
  let M := XT
  let x := seq (M + 1)
  have hx_XT : XT ≤ x := by
    have := hseq_ge (M + 1)
    omega
  have hx_pos : 1 ≤ x := by
    have := hseq_ge (M + 1)
    omega
  have htao := hXT x hx_XT
  have hUbound := hXfor M x (hseq_Xfor M)
  have hf_le : ∀ n, n ≤ x → f n ≤ (M + 1 : ℝ) := by
    intro n hn
    have hsub : (Finset.range (n + 1)).filter (fun j => seq (j + 1) ≤ n) ⊆
        Finset.range (M + 1) := by
      intro j hj
      have hle : seq (j + 1) ≤ seq (M + 1) := le_trans (Finset.mem_filter.mp hj).2 hn
      have hjle : j + 1 ≤ M + 1 := hseq_mono.le_iff_le.mp hle
      exact Finset.mem_range.mpr (by omega)
    have hcard : ((Finset.range (n + 1)).filter (fun j => seq (j + 1) ≤ n)).card ≤ M + 1 := by
      simpa using Finset.card_le_card hsub
    have hR : f n ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    push_cast at hR
    exact hR
  have hcover : ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n ≤
      (∑ n ∈ Finset.Icc 1 x,
        (if (∀ k, f n ≤ ((Collatz.T^[k] n : ℕ) : ℝ)) then (1 : ℝ) / n else 0)) +
      (∑ n ∈ Finset.Icc 1 x, (if Collatz.P.S0316Aux.U M n then (1 : ℝ) / n else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
    have h1n : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
    by_cases hstay : ∀ k, f n ≤ ((Collatz.T^[k] n : ℕ) : ℝ)
    · by_cases hUM : Collatz.P.S0316Aux.U M n
      · simp only [hstay, hUM, implies_true, ↓reduceIte]; linarith
      · simp only [hstay, hUM, implies_true, ↓reduceIte]; linarith
    · by_cases hUM : Collatz.P.S0316Aux.U M n
      · simp only [hstay, hUM, implies_true, ↓reduceIte]; linarith
      · exfalso
        have hex : ∃ k, ((Collatz.T^[k] n : ℕ) : ℝ) < f n := by
          by_contra hno
          apply hstay
          intro k
          by_contra hlt
          exact hno ⟨k, lt_of_not_ge hlt⟩
        obtain ⟨k, hk⟩ := hex
        have hfn : f n ≤ (M + 1 : ℝ) := hf_le n hnx
        have hltR : ((Collatz.T^[k] n : ℕ) : ℝ) < (M + 1 : ℝ) := lt_of_lt_of_le hk hfn
        have hltN : Collatz.T^[k] n < M + 1 := by exact_mod_cast hltR
        have hpos : 0 < Collatz.T^[k] n := Collatz.P.S0316Aux.T_iter_pos (by omega) k
        exact hUM ⟨Collatz.T^[k] n, by omega, by omega, ⟨k, 0, by simp⟩⟩
  have hHpos : 0 < ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := Collatz.P.S0316Aux.H_pos hx_pos
  linarith
