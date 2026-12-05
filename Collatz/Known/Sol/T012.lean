import Collatz.Known.Tasks.T012
import Collatz.Known.Sol.T004

namespace Collatz.Loop

theorem T012_proved : T012_statement := by
  intro n hU
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨K0, hK0⟩ := eventually_ge n hU (B + 3)
  have hex : ∃ v, ∃ k, K0 ≤ k ∧ T^[k] n = v := ⟨_, K0, le_refl _, rfl⟩
  classical
  obtain ⟨k, hk, hkm⟩ := Nat.find_spec hex
  have hmin : ∀ v, (∃ k, K0 ≤ k ∧ T^[k] n = v) → Nat.find hex ≤ v :=
    fun v hv => Nat.find_min' hex hv
  have hge : B + 3 ≤ Nat.find hex := hkm ▸ hK0 k hk
  have hmem : Nat.find hex ∈ {m : ℕ | 2 ≤ m ∧ NoStop m ∧ ∃ j, T^[j] n = m} := by
    refine ⟨by omega, fun j _ => ?_, k, hkm⟩
    apply hmin
    refine ⟨j + k, by omega, ?_⟩
    rw [Function.iterate_add_apply, hkm]
  have := hB hmem
  omega

end Collatz.Loop
