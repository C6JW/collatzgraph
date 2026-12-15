import Collatz.S.S0379
import Mathlib.Tactic

namespace Collatz.P.S0379Aux

private noncomputable def seq : ℕ → ℝ
  | 0 => 1
  | i + 1 => if seq i ≤ (i : ℝ) / 2 + 1 then (3 * seq i + 1) / 2 else seq i / 2

private lemma seq_step (i : ℕ) :
    seq (i + 1) = seq i / 2 ∨ seq (i + 1) = (3 * seq i + 1) / 2 := by
  simp only [seq]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma seq_le (t : ℕ) : seq t ≤ (t : ℝ) + 2 := by
  induction t with
  | zero =>
    simp [seq]
  | succ t ih =>
    simp only [seq]
    split_ifs with h
    · push_cast
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    · push_cast
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith

private lemma seq_ge (t : ℕ) : (t : ℝ) / 4 ≤ seq t := by
  induction t with
  | zero =>
    simp [seq]
  | succ t ih =>
    simp only [seq]
    split_ifs with h
    · push_cast
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    · push_cast
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith

end Collatz.P.S0379Aux

theorem Collatz.P.S0379 : Collatz.S.S0379 := by
  refine ⟨Collatz.P.S0379Aux.seq, rfl, Collatz.P.S0379Aux.seq_step, ?_, Collatz.P.S0379Aux.seq_le⟩
  intro B
  obtain ⟨i0, hi0⟩ := exists_nat_gt (4 * B)
  refine ⟨i0, fun i hi => ?_⟩
  have hle : (i0 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
  have hge := Collatz.P.S0379Aux.seq_ge i
  linarith
