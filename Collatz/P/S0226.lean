import Collatz.S.S0226

namespace Collatz.P

private lemma orbit_bounded_of_repeat {n i j : ℕ} (hij : i < j) (heq : T^[i] n = T^[j] n) :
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

theorem S0226 : Collatz.S.S0226 := by
  intro h223 n _ hunb m N hfloor
  refine h223 n m N ?_ (fun t _ => hfloor t)
  intro i j hij _ heq
  obtain ⟨B, hB⟩ := orbit_bounded_of_repeat hij heq
  obtain ⟨k, hk⟩ := hunb B
  exact absurd (hB k) (by omega)

end Collatz.P
