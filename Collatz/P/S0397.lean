import Collatz.S.S0397
import Collatz.P.S0285

open Collatz Collatz.P.S0285Aux Collatz.P.S0285Aux.Canopy

theorem Collatz.P.S0397 : Collatz.S.S0397 := by
  intro m hm hndvd
  by_cases hper : ∃ k : ℕ, 0 < k ∧ T^[k] m = m
  · obtain ⟨k, hk, hkm⟩ := hper
    exact ⟨32400 * m, by positivity, fun x hmx => periodic hm hk hkm hmx⟩
  · push Not at hper
    have htree : Tree m := ⟨hm, by omega, hper⟩
    refine ⟨2025 * m, by positivity, fun x hmx => ?_⟩
    let D := {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n m}
    have hfin : D.Finite := (Set.finite_Iic x).subset (fun _ hn => hn.2.1)
    have hpos : 0 < D.ncard := (Set.ncard_pos hfin).mpr ⟨m, hm, hmx, ⟨0, rfl⟩⟩
    have hsub : (band x m).card ≤ D.ncard := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ hfin
      intro v hv
      obtain ⟨⟨hle, hre⟩, hlo, _⟩ := mem_band.mp (Finset.mem_coe.mp hv)
      exact ⟨by omega, hle, hre⟩
    apply (Nat.pow_le_pow_iff_left (by decide : 19 ≠ 0)).mp
    calc
      x ^ 19 ≤ (45 * (band x m).card) ^ 25 * m ^ 19 := scale htree hmx
      _ ≤ (45 * D.ncard) ^ 25 * m ^ 19 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsub) _)
      _ ≤ (45 * D.ncard) ^ (2 * 19) * m ^ 19 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by decide))
      _ = (2025 * m * D.ncard ^ 2) ^ 19 := by
        rw [pow_mul, ← mul_pow]; congr 1; ring
      _ ≤ (2025 * m * D.ncard ^ 3) ^ 19 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by decide))) _
