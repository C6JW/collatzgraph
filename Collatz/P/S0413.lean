import Collatz.S.S0413

namespace Collatz.P.S0413Aux

private lemma oddCount_add (f : ℕ → ℕ) (n a b : ℕ) :
    oddCount f n (a + b) = oddCount f n a + oddCount f (f^[a] n) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, add_comm a b, Function.iterate_add_apply]
    omega

private lemma T_iter_one_two :
    ∀ r, T^[r] 1 = (if r % 2 = 0 then 1 else 2) ∧ T^[r] 2 = (if r % 2 = 0 then 2 else 1) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
    split_ifs with h1 h2 h3 <;> first | omega | decide

private lemma oddCount_one_two (r : ℕ) :
    2 * oddCount T 1 r ≤ r + 1 ∧ 2 * oddCount T 2 r ≤ r := by
  induction r with
  | zero => simp [oddCount]
  | succ r ih =>
    have h1 := (T_iter_one_two r).1
    have h2 := (T_iter_one_two r).2
    have hstep1 : oddCount T 1 (r + 1) = oddCount T 1 r + (T^[r] 1 % 2) := rfl
    have hstep2 : oddCount T 2 (r + 1) = oddCount T 2 r + (T^[r] 2 % 2) := rfl
    -- Stronger exact parity relation via 2-step or induction
    clear hstep1 hstep2
    have exact : ∀ t, oddCount T 1 t = (t + 1) / 2 ∧ oddCount T 2 t = t / 2 := by
      intro t
      induction t with
      | zero => simp [oddCount]
      | succ t iht =>
        have ht1 := (T_iter_one_two t).1
        have ht2 := (T_iter_one_two t).2
        unfold oddCount
        rw [iht.1, iht.2, ht1, ht2]
        split_ifs <;> omega
    have h := exact (r + 1)
    omega

end Collatz.P.S0413Aux

theorem Collatz.P.S0413 : Collatz.S.S0413 := by
  open Collatz.P.S0413Aux in
  intro h411 h182 m hm
  obtain ⟨C, hC⟩ := h411 m hm
  refine ⟨C + 4, fun n k hkm => ?_⟩
  classical
  have hex : ∃ j, T^[j] n = m := ⟨k, hkm⟩
  let j0 := Nat.find hex
  have hj0_eq : T^[j0] n = m := Nat.find_spec hex
  have hj0_le : j0 ≤ k := Nat.find_min' hex hkm
  have hj0_first : ∀ j, j < j0 → T^[j] n ≠ m := fun j hj => Nat.find_min hex hj
  have hfirst : 8 * oddCount T n j0 ≤ 5 * j0 + C := hC n j0 hj0_eq hj0_first
  let r := k - j0
  have hsplit : oddCount T n k = oddCount T n j0 + oddCount T m r := by
    rw [show k = j0 + r by omega, oddCount_add, hj0_eq]
  rw [hsplit]
  by_cases hr : r = 0
  · rw [hr]; simp [oddCount]; omega
  · have hcyc : T^[r] m = m := by
      calc T^[r] m = T^[r] (T^[j0] n) := by rw [hj0_eq]
        _ = T^[r + j0] n := by rw [← Function.iterate_add_apply]
        _ = m := by rw [show r + j0 = k by omega, hkm]
    rcases h182 m r hm (by omega) hcyc with rfl | rfl
    · have h1 := (oddCount_one_two r).1
      omega
    · have h2 := (oddCount_one_two r).2
      omega
