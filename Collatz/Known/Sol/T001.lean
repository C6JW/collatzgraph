import Collatz.Known.Tasks.T001
import Collatz.Known.Sol1

namespace Collatz.Loop

theorem reaches_one_of_lt (h : ∀ n : ℕ, 2 ≤ n → ∃ k, T^[k] n < n) :
    ∀ n : ℕ, 0 < n → Reaches T n 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h1 | h1
    · exact ⟨0, by simp; omega⟩
    · obtain ⟨k, hk⟩ := h n h1
      obtain ⟨k', hk'⟩ := ih _ hk (iter_pos (by omega) k)
      exact ⟨k' + k, by rw [Function.iterate_add_apply]; exact hk'⟩

theorem T001_proved : T001_statement := by
  refine ⟨⟨fun hG => ⟨?_, ?_⟩, ?_⟩, ⟨fun hG n hn => ?_, reaches_one_of_lt⟩⟩
  · -- no nontrivial cycle
    intro x p hx hp hcyc
    obtain ⟨k, hk⟩ := hG x hx
    have hm : T^[p * k] x = x := iter_period hcyc k
    have hge : k ≤ p * k := Nat.le_mul_of_pos_left _ hp
    have hsplit : p * k = (p * k - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply, hk] at hm
    rcases iter_one (p * k - k) with h | h
    · left; exact hm.symm.trans h
    · right; exact hm.symm.trans h
  · -- no divergent orbit
    intro n hn
    obtain ⟨k, hk⟩ := hG n hn
    refine ⟨2 + ∑ j ∈ Finset.range k, T^[j] n, fun i => ?_⟩
    rcases Nat.lt_or_ge i k with hi | hi
    · have := Finset.single_le_sum (f := fun j => T^[j] n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi)
      omega
    · have hsplit : i = (i - k) + k := by omega
      rw [hsplit, Function.iterate_add_apply, hk]
      rcases iter_one (i - k) with h | h <;> omega
  · -- converse
    rintro ⟨hC, hD⟩ n hn
    obtain ⟨M, hM⟩ := hD n hn
    have hmaps : ∀ i ∈ Finset.range (M + 2), T^[i] n ∈ Finset.range (M + 1) := by
      intro i _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM i))
    obtain ⟨i, hi, j, hj, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
    have key : ∀ i j : ℕ, i < j → T^[i] n = T^[j] n → Reaches T n 1 := by
      intro i j hij heq
      have hx : 0 < T^[i] n := iter_pos hn i
      have hcyc : T^[j - i] (T^[i] n) = T^[i] n := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]; exact heq.symm
      rcases hC _ (j - i) hx (by omega) hcyc with h | h
      · exact ⟨i, h⟩
      · exact ⟨i + 1, by rw [Function.iterate_succ_apply', h]; rfl⟩
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h heq
    · exact key j i h heq.symm
  · obtain ⟨k, hk⟩ := hG n (by omega)
    exact ⟨k, by omega⟩

end Collatz.Loop
