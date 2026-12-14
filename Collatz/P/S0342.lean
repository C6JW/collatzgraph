import Collatz.S.S0342
import Collatz.P.S0250
import Collatz.P.S0225

namespace Collatz.P

private lemma iter_ne_of_unbounded {n : ℕ} (hunb : ∀ B : ℕ, ∃ j, B < T^[j] n) :
    ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n := by
  intro i j hij hEq
  have hper : ∀ k : ℕ, T^[i + k] n = T^[i + k % (j - i)] n := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < j - i
      · rw [Nat.mod_eq_of_lt hk]
      · have hsub : j - i ≤ k := Nat.le_of_not_lt hk
        have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
        have hlt : k - (j - i) < k := Nat.sub_lt (lt_of_lt_of_le hpos hsub) hpos
        have hstep : T^[i + k] n = T^[i + (k - (j - i))] n := by
          have h1 : i + k = (k - (j - i)) + j := by omega
          have h2 : i + (k - (j - i)) = (k - (j - i)) + i := by omega
          rw [h1, h2, Function.iterate_add_apply, Function.iterate_add_apply, hEq]
        rw [hstep, ih _ hlt, Nat.mod_eq_sub_mod hsub]
  let B := (Finset.range j).sup (fun m => T^[m] n)
  obtain ⟨m, hm⟩ := hunb B
  have hle : T^[m] n ≤ B := by
    by_cases hmi : m < i
    · exact Finset.le_sup (f := fun m => T^[m] n) (Finset.mem_range.mpr (lt_trans hmi hij))
    · have him : i ≤ m := Nat.le_of_not_lt hmi
      have hrew : T^[m] n = T^[i + (m - i) % (j - i)] n := by
        have := hper (m - i)
        rwa [Nat.add_sub_cancel' him] at this
      rw [hrew]
      have hmod : (m - i) % (j - i) < j - i := Nat.mod_lt _ (Nat.sub_pos_of_lt hij)
      exact Finset.le_sup (f := fun m => T^[m] n) (Finset.mem_range.mpr (by omega))
  omega

theorem S0342 : Collatz.S.S0342 := by
  intro n hn
  constructor
  · intro hunb t
    by_contra hle
    have hle' : n * 3 ^ oddCount T n t ≤ 2 ^ t := Nat.le_of_not_lt hle
    have hdist := iter_ne_of_unbounded hunb
    have h1 : T^[t] n = 1 :=
      Collatz.P.S0250 n t hn (fun i j hij _ => hdist i j hij) hle'
    have h2 : T^[t + 2] n = 1 := by
      rw [add_comm, Function.iterate_add_apply, h1]
      decide
    exact hdist t (t + 2) (by omega) (h1.trans h2.symm)
  · intro h
    refine (Collatz.P.S0225 n hn).mpr (fun t => ?_)
    have ht := h t
    have hpos : 1 ≤ 2 ^ 693 := Nat.one_le_two_pow
    calc 2 ^ t ≤ n * 3 ^ oddCount T n t := Nat.le_of_lt ht
      _ = 1 * (n * 3 ^ oddCount T n t) := (one_mul _).symm
      _ ≤ 2 ^ 693 * (n * 3 ^ oddCount T n t) := Nat.mul_le_mul_right _ hpos
      _ = 2 ^ 693 * n * 3 ^ oddCount T n t := by rw [mul_assoc]

end Collatz.P
