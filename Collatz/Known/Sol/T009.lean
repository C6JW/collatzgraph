import Collatz.Known.Tasks.T009
import Collatz.Known.Sol.T002
import Collatz.Known.Sol.T004

namespace Collatz.Loop

/-- A repeat `T^i n = T^j n` (`i ≤ j`) makes the orbit periodic from `i` on. -/
theorem iter_shift_of_repeat {n i j : ℕ} (hij : i ≤ j) (h : T^[i] n = T^[j] n) (l : ℕ)
    (hl : i ≤ l) : T^[l + (j - i)] n = T^[l] n := by
  calc T^[l + (j - i)] n = T^[(l - i) + j] n := by congr 1; omega
    _ = T^[l - i] (T^[j] n) := Function.iterate_add_apply _ _ _ _
    _ = T^[l - i] (T^[i] n) := by rw [h]
    _ = T^[(l - i) + i] n := (Function.iterate_add_apply _ _ _ _).symm
    _ = T^[l] n := by congr 1; omega

/-- A bounded orbit repeats a value. -/
theorem repeat_of_bounded {n : ℕ} (hB : BoundedOrbit n) :
    ∃ i j, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨M, hM⟩ := hB
  have hcard : (Finset.range (M + 1)).card < (Finset.range (M + 2)).card := by simp
  obtain ⟨x, _, y, _, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun k => T^[k] n) (fun a _ => by simpa [Nat.lt_succ_iff] using hM a)
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, hfxy⟩
  · exact ⟨y, x, h, hfxy.symm⟩

/-- Two naturals whose parity sequences agree forever are equal. -/
theorem eq_of_parity_eq {a b : ℕ} (h : ∀ i, T^[i] a % 2 = T^[i] b % 2) : a = b := by
  have := (T002_part1 (a + b + 1) a b).mp (fun i _ => h i)
  have ha : a < 2 ^ (a + b + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (by omega))
  have hb : b < 2 ^ (a + b + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (by omega))
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem T009_proved : T009_statement := by
  intro n
  constructor
  · intro hB
    obtain ⟨i, j, hij, h⟩ := repeat_of_bounded hB
    refine ⟨i, j - i, by omega, fun l hl => ?_⟩
    rw [iter_shift_of_repeat hij.le h l hl]
  · rintro ⟨K, p, hp, hper⟩
    have heq : T^[K] n = T^[K + p] n := by
      apply eq_of_parity_eq
      intro i
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      have := hper (i + K) (by omega)
      rw [show i + (K + p) = i + K + p by omega]
      exact this.symm
    exact bounded_of_repeat n K (K + p) (by omega) heq

end Collatz.Loop
