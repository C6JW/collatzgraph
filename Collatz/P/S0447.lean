import Collatz.S.S0447
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Collatz Collatz.D

namespace Collatz.P.S0447Aux

private abbrev D : ℕ := 1738366812781
private abbrev N : ℕ := 1436919762280970
private abbrev Y : ℕ := 490121922519007

private theorem step_even {d x y : ℕ} (hx : x % 2 = 0) (hy : 2 * y = x) : T3d d x = y := by
  unfold T3d; simp [hx]; omega

private theorem step_odd {d x y : ℕ} (hx : x % 2 = 1) (hy : 2 * y = 3 * x + d) : T3d d x = y := by
  unfold T3d; split_ifs; omega; omega

private def val (i : ℕ) : ℕ := (if i ≤ 22 then (if i ≤ 11 then (if i ≤ 5 then (if i ≤ 2 then (if i ≤ 1 then (if i ≤ 0 then 1436919762280970 else 718459881140485) else 1078559005117118) else (if i ≤ 4 then (if i ≤ 3 then 539279502558559 else 809788437244229) else 1215551839272734)) else (if i ≤ 8 then (if i ≤ 7 then (if i ≤ 6 then 607775919636367 else 912533062860941) else 1369668777697802) else (if i ≤ 10 then (if i ≤ 9 then 684834388848901 else 1028120766679742) else 514060383339871))) else (if i ≤ 17 then (if i ≤ 14 then (if i ≤ 13 then (if i ≤ 12 then 771959758416197 else 1158808821030686) else 579404410515343) else (if i ≤ 16 then (if i ≤ 15 then 869975799179405 else 1305832882175498) else 652916441087749)) else (if i ≤ 20 then (if i ≤ 19 then (if i ≤ 18 then 980243845038014 else 490121922519007) else 736052067184901) else (if i ≤ 21 then 1104947284183742 else 552473642091871)))) else (if i ≤ 34 then (if i ≤ 28 then (if i ≤ 25 then (if i ≤ 24 then (if i ≤ 23 then 829579646544197 else 1245238653222686) else 622619326611343) else (if i ≤ 27 then (if i ≤ 26 then 934798173323405 else 1403066443391498) else 701533221695749)) else (if i ≤ 31 then (if i ≤ 30 then (if i ≤ 29 then 1053169015950014 else 526584507975007) else 790745945368901) else (if i ≤ 33 then (if i ≤ 32 then 1186988101459742 else 593494050729871) else 891110259501197))) else (if i ≤ 40 then (if i ≤ 37 then (if i ≤ 36 then (if i ≤ 35 then 1337534572658186 else 668767286329093) else 1004020112900030) else (if i ≤ 39 then (if i ≤ 38 then 502010056450015 else 753884268081413) else 1131695585528510)) else (if i ≤ 43 then (if i ≤ 42 then (if i ≤ 41 then 565847792764255 else 849640872552773) else 1275330492235550) else (if i ≤ 44 then 637665246117775 else 957367052583053)))))
private def perm (k : ℕ) : ℕ := (if k ≤ 22 then (if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 19 else 38) else 11) else (if k ≤ 4 then (if k ≤ 3 then 30 else 3) else 22)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 41 else 14) else 33) else (if k ≤ 10 then (if k ≤ 9 then 6 else 25) else 44))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 17 else 36) else 9) else (if k ≤ 16 then (if k ≤ 15 then 28 else 1) else 20)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 39 else 12) else 31) else (if k ≤ 21 then 4 else 23)))) else (if k ≤ 34 then (if k ≤ 28 then (if k ≤ 25 then (if k ≤ 24 then (if k ≤ 23 then 42 else 15) else 34) else (if k ≤ 27 then (if k ≤ 26 then 7 else 26) else 45)) else (if k ≤ 31 then (if k ≤ 30 then (if k ≤ 29 then 18 else 37) else 10) else (if k ≤ 33 then (if k ≤ 32 then 29 else 2) else 21))) else (if k ≤ 40 then (if k ≤ 37 then (if k ≤ 36 then (if k ≤ 35 then 40 else 13) else 32) else (if k ≤ 39 then (if k ≤ 38 then 5 else 24) else 43)) else (if k ≤ 43 then (if k ≤ 42 then (if k ≤ 41 then 16 else 35) else 8) else (if k ≤ 44 then 27 else 0)))))
private def invPerm (i : ℕ) : ℕ := (if i ≤ 22 then (if i ≤ 11 then (if i ≤ 5 then (if i ≤ 2 then (if i ≤ 1 then (if i ≤ 0 then 45 else 16) else 33) else (if i ≤ 4 then (if i ≤ 3 then 4 else 21) else 38)) else (if i ≤ 8 then (if i ≤ 7 then (if i ≤ 6 then 9 else 26) else 43) else (if i ≤ 10 then (if i ≤ 9 then 14 else 31) else 2))) else (if i ≤ 17 then (if i ≤ 14 then (if i ≤ 13 then (if i ≤ 12 then 19 else 36) else 7) else (if i ≤ 16 then (if i ≤ 15 then 24 else 41) else 12)) else (if i ≤ 20 then (if i ≤ 19 then (if i ≤ 18 then 29 else 0) else 17) else (if i ≤ 21 then 34 else 5)))) else (if i ≤ 34 then (if i ≤ 28 then (if i ≤ 25 then (if i ≤ 24 then (if i ≤ 23 then 22 else 39) else 10) else (if i ≤ 27 then (if i ≤ 26 then 27 else 44) else 15)) else (if i ≤ 31 then (if i ≤ 30 then (if i ≤ 29 then 32 else 3) else 20) else (if i ≤ 33 then (if i ≤ 32 then 37 else 8) else 25))) else (if i ≤ 40 then (if i ≤ 37 then (if i ≤ 36 then (if i ≤ 35 then 42 else 13) else 30) else (if i ≤ 39 then (if i ≤ 38 then 1 else 18) else 35)) else (if i ≤ 43 then (if i ≤ 42 then (if i ≤ 41 then 6 else 23) else 40) else (if i ≤ 44 then 11 else 28)))))

private theorem perm_inv (i : ℕ) (hi : i < 46) : perm (invPerm i) = i := by
  interval_cases i <;> decide

private theorem invPerm_lt (i : ℕ) (hi : i < 46) : invPerm i < 46 := by
  interval_cases i <;> decide

private theorem val_perm_lt (k : ℕ) (hk : k < 45) : val (perm k) < val (perm (k + 1)) := by
  interval_cases k <;> norm_num [val, perm]

private theorem val_perm_strictMono_aux : ∀ (d a b : ℕ), b < 46 → b = a + 1 + d → val (perm a) < val (perm b) := by
  intro d
  induction d with
  | zero =>
    intro a b hb h
    subst h
    exact val_perm_lt a (by omega)
  | succ d ih =>
    intro a b hb h
    have h1 := ih a (a + 1 + d) (by omega) rfl
    have h2 : val (perm (a + 1 + d)) < val (perm b) := by
      rw [h]; exact val_perm_lt (a + 1 + d) (by omega)
    exact h1.trans h2

private theorem val_ne_of_lt {a b : ℕ} (hab : a < b) (hb : b < 46) : val a ≠ val b := by
  intro heq
  have ha : a < 46 := lt_trans hab hb
  have hia : invPerm a < 46 := invPerm_lt a ha
  have hib : invPerm b < 46 := invPerm_lt b hb
  have hneq : invPerm a ≠ invPerm b := by
    intro h
    have : a = b := by rw [← perm_inv a ha, ← perm_inv b hb, h]
    omega
  have heq' : val (perm (invPerm a)) = val (perm (invPerm b)) := by
    rw [perm_inv a ha, perm_inv b hb]; exact heq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have := val_perm_strictMono_aux (invPerm b - invPerm a - 1) (invPerm a) (invPerm b) hib (by omega)
    omega
  · have := val_perm_strictMono_aux (invPerm a - invPerm b - 1) (invPerm b) (invPerm a) hia (by omega)
    omega

private theorem iter_eq_val : ∀ i, i < 46 → (T3d D)^[i] N = val i := by
  have h0 : (T3d D)^[0] N = 1436919762280970 := rfl
  have h1 : (T3d D)^[1] N = 718459881140485 := by
    rw [Function.iterate_succ_apply', h0]; exact step_even (by norm_num) (by norm_num)
  have h2 : (T3d D)^[2] N = 1078559005117118 := by
    rw [Function.iterate_succ_apply', h1]; exact step_odd (by norm_num) (by norm_num)
  have h3 : (T3d D)^[3] N = 539279502558559 := by
    rw [Function.iterate_succ_apply', h2]; exact step_even (by norm_num) (by norm_num)
  have h4 : (T3d D)^[4] N = 809788437244229 := by
    rw [Function.iterate_succ_apply', h3]; exact step_odd (by norm_num) (by norm_num)
  have h5 : (T3d D)^[5] N = 1215551839272734 := by
    rw [Function.iterate_succ_apply', h4]; exact step_odd (by norm_num) (by norm_num)
  have h6 : (T3d D)^[6] N = 607775919636367 := by
    rw [Function.iterate_succ_apply', h5]; exact step_even (by norm_num) (by norm_num)
  have h7 : (T3d D)^[7] N = 912533062860941 := by
    rw [Function.iterate_succ_apply', h6]; exact step_odd (by norm_num) (by norm_num)
  have h8 : (T3d D)^[8] N = 1369668777697802 := by
    rw [Function.iterate_succ_apply', h7]; exact step_odd (by norm_num) (by norm_num)
  have h9 : (T3d D)^[9] N = 684834388848901 := by
    rw [Function.iterate_succ_apply', h8]; exact step_even (by norm_num) (by norm_num)
  have h10 : (T3d D)^[10] N = 1028120766679742 := by
    rw [Function.iterate_succ_apply', h9]; exact step_odd (by norm_num) (by norm_num)
  have h11 : (T3d D)^[11] N = 514060383339871 := by
    rw [Function.iterate_succ_apply', h10]; exact step_even (by norm_num) (by norm_num)
  have h12 : (T3d D)^[12] N = 771959758416197 := by
    rw [Function.iterate_succ_apply', h11]; exact step_odd (by norm_num) (by norm_num)
  have h13 : (T3d D)^[13] N = 1158808821030686 := by
    rw [Function.iterate_succ_apply', h12]; exact step_odd (by norm_num) (by norm_num)
  have h14 : (T3d D)^[14] N = 579404410515343 := by
    rw [Function.iterate_succ_apply', h13]; exact step_even (by norm_num) (by norm_num)
  have h15 : (T3d D)^[15] N = 869975799179405 := by
    rw [Function.iterate_succ_apply', h14]; exact step_odd (by norm_num) (by norm_num)
  have h16 : (T3d D)^[16] N = 1305832882175498 := by
    rw [Function.iterate_succ_apply', h15]; exact step_odd (by norm_num) (by norm_num)
  have h17 : (T3d D)^[17] N = 652916441087749 := by
    rw [Function.iterate_succ_apply', h16]; exact step_even (by norm_num) (by norm_num)
  have h18 : (T3d D)^[18] N = 980243845038014 := by
    rw [Function.iterate_succ_apply', h17]; exact step_odd (by norm_num) (by norm_num)
  have h19 : (T3d D)^[19] N = 490121922519007 := by
    rw [Function.iterate_succ_apply', h18]; exact step_even (by norm_num) (by norm_num)
  have h20 : (T3d D)^[20] N = 736052067184901 := by
    rw [Function.iterate_succ_apply', h19]; exact step_odd (by norm_num) (by norm_num)
  have h21 : (T3d D)^[21] N = 1104947284183742 := by
    rw [Function.iterate_succ_apply', h20]; exact step_odd (by norm_num) (by norm_num)
  have h22 : (T3d D)^[22] N = 552473642091871 := by
    rw [Function.iterate_succ_apply', h21]; exact step_even (by norm_num) (by norm_num)
  have h23 : (T3d D)^[23] N = 829579646544197 := by
    rw [Function.iterate_succ_apply', h22]; exact step_odd (by norm_num) (by norm_num)
  have h24 : (T3d D)^[24] N = 1245238653222686 := by
    rw [Function.iterate_succ_apply', h23]; exact step_odd (by norm_num) (by norm_num)
  have h25 : (T3d D)^[25] N = 622619326611343 := by
    rw [Function.iterate_succ_apply', h24]; exact step_even (by norm_num) (by norm_num)
  have h26 : (T3d D)^[26] N = 934798173323405 := by
    rw [Function.iterate_succ_apply', h25]; exact step_odd (by norm_num) (by norm_num)
  have h27 : (T3d D)^[27] N = 1403066443391498 := by
    rw [Function.iterate_succ_apply', h26]; exact step_odd (by norm_num) (by norm_num)
  have h28 : (T3d D)^[28] N = 701533221695749 := by
    rw [Function.iterate_succ_apply', h27]; exact step_even (by norm_num) (by norm_num)
  have h29 : (T3d D)^[29] N = 1053169015950014 := by
    rw [Function.iterate_succ_apply', h28]; exact step_odd (by norm_num) (by norm_num)
  have h30 : (T3d D)^[30] N = 526584507975007 := by
    rw [Function.iterate_succ_apply', h29]; exact step_even (by norm_num) (by norm_num)
  have h31 : (T3d D)^[31] N = 790745945368901 := by
    rw [Function.iterate_succ_apply', h30]; exact step_odd (by norm_num) (by norm_num)
  have h32 : (T3d D)^[32] N = 1186988101459742 := by
    rw [Function.iterate_succ_apply', h31]; exact step_odd (by norm_num) (by norm_num)
  have h33 : (T3d D)^[33] N = 593494050729871 := by
    rw [Function.iterate_succ_apply', h32]; exact step_even (by norm_num) (by norm_num)
  have h34 : (T3d D)^[34] N = 891110259501197 := by
    rw [Function.iterate_succ_apply', h33]; exact step_odd (by norm_num) (by norm_num)
  have h35 : (T3d D)^[35] N = 1337534572658186 := by
    rw [Function.iterate_succ_apply', h34]; exact step_odd (by norm_num) (by norm_num)
  have h36 : (T3d D)^[36] N = 668767286329093 := by
    rw [Function.iterate_succ_apply', h35]; exact step_even (by norm_num) (by norm_num)
  have h37 : (T3d D)^[37] N = 1004020112900030 := by
    rw [Function.iterate_succ_apply', h36]; exact step_odd (by norm_num) (by norm_num)
  have h38 : (T3d D)^[38] N = 502010056450015 := by
    rw [Function.iterate_succ_apply', h37]; exact step_even (by norm_num) (by norm_num)
  have h39 : (T3d D)^[39] N = 753884268081413 := by
    rw [Function.iterate_succ_apply', h38]; exact step_odd (by norm_num) (by norm_num)
  have h40 : (T3d D)^[40] N = 1131695585528510 := by
    rw [Function.iterate_succ_apply', h39]; exact step_odd (by norm_num) (by norm_num)
  have h41 : (T3d D)^[41] N = 565847792764255 := by
    rw [Function.iterate_succ_apply', h40]; exact step_even (by norm_num) (by norm_num)
  have h42 : (T3d D)^[42] N = 849640872552773 := by
    rw [Function.iterate_succ_apply', h41]; exact step_odd (by norm_num) (by norm_num)
  have h43 : (T3d D)^[43] N = 1275330492235550 := by
    rw [Function.iterate_succ_apply', h42]; exact step_odd (by norm_num) (by norm_num)
  have h44 : (T3d D)^[44] N = 637665246117775 := by
    rw [Function.iterate_succ_apply', h43]; exact step_even (by norm_num) (by norm_num)
  have h45 : (T3d D)^[45] N = 957367052583053 := by
    rw [Function.iterate_succ_apply', h44]; exact step_odd (by norm_num) (by norm_num)
  intro i hi
  interval_cases i
  · rw [h0]; norm_num [val]
  · rw [h1]; norm_num [val]
  · rw [h2]; norm_num [val]
  · rw [h3]; norm_num [val]
  · rw [h4]; norm_num [val]
  · rw [h5]; norm_num [val]
  · rw [h6]; norm_num [val]
  · rw [h7]; norm_num [val]
  · rw [h8]; norm_num [val]
  · rw [h9]; norm_num [val]
  · rw [h10]; norm_num [val]
  · rw [h11]; norm_num [val]
  · rw [h12]; norm_num [val]
  · rw [h13]; norm_num [val]
  · rw [h14]; norm_num [val]
  · rw [h15]; norm_num [val]
  · rw [h16]; norm_num [val]
  · rw [h17]; norm_num [val]
  · rw [h18]; norm_num [val]
  · rw [h19]; norm_num [val]
  · rw [h20]; norm_num [val]
  · rw [h21]; norm_num [val]
  · rw [h22]; norm_num [val]
  · rw [h23]; norm_num [val]
  · rw [h24]; norm_num [val]
  · rw [h25]; norm_num [val]
  · rw [h26]; norm_num [val]
  · rw [h27]; norm_num [val]
  · rw [h28]; norm_num [val]
  · rw [h29]; norm_num [val]
  · rw [h30]; norm_num [val]
  · rw [h31]; norm_num [val]
  · rw [h32]; norm_num [val]
  · rw [h33]; norm_num [val]
  · rw [h34]; norm_num [val]
  · rw [h35]; norm_num [val]
  · rw [h36]; norm_num [val]
  · rw [h37]; norm_num [val]
  · rw [h38]; norm_num [val]
  · rw [h39]; norm_num [val]
  · rw [h40]; norm_num [val]
  · rw [h41]; norm_num [val]
  · rw [h42]; norm_num [val]
  · rw [h43]; norm_num [val]
  · rw [h44]; norm_num [val]
  · rw [h45]; norm_num [val]

private theorem iter_46 : (T3d D)^[46] N = N := by
  rw [Function.iterate_succ_apply', iter_eq_val 45 (by decide)]
  have hv : val 45 = 957367052583053 := by norm_num [val]
  rw [hv]
  exact step_odd (by norm_num) (by norm_num)

private theorem oddCount_46 : oddCount (T3d D) N 46 = 29 := by
  have h0 : oddCount (T3d D) N 0 = 0 := rfl
  have h1 : oddCount (T3d D) N 1 = 0 := by
    rw [oddCount, h0, iter_eq_val 0 (by decide)]; norm_num [val]
  have h2 : oddCount (T3d D) N 2 = 1 := by
    rw [oddCount, h1, iter_eq_val 1 (by decide)]; norm_num [val]
  have h3 : oddCount (T3d D) N 3 = 1 := by
    rw [oddCount, h2, iter_eq_val 2 (by decide)]; norm_num [val]
  have h4 : oddCount (T3d D) N 4 = 2 := by
    rw [oddCount, h3, iter_eq_val 3 (by decide)]; norm_num [val]
  have h5 : oddCount (T3d D) N 5 = 3 := by
    rw [oddCount, h4, iter_eq_val 4 (by decide)]; norm_num [val]
  have h6 : oddCount (T3d D) N 6 = 3 := by
    rw [oddCount, h5, iter_eq_val 5 (by decide)]; norm_num [val]
  have h7 : oddCount (T3d D) N 7 = 4 := by
    rw [oddCount, h6, iter_eq_val 6 (by decide)]; norm_num [val]
  have h8 : oddCount (T3d D) N 8 = 5 := by
    rw [oddCount, h7, iter_eq_val 7 (by decide)]; norm_num [val]
  have h9 : oddCount (T3d D) N 9 = 5 := by
    rw [oddCount, h8, iter_eq_val 8 (by decide)]; norm_num [val]
  have h10 : oddCount (T3d D) N 10 = 6 := by
    rw [oddCount, h9, iter_eq_val 9 (by decide)]; norm_num [val]
  have h11 : oddCount (T3d D) N 11 = 6 := by
    rw [oddCount, h10, iter_eq_val 10 (by decide)]; norm_num [val]
  have h12 : oddCount (T3d D) N 12 = 7 := by
    rw [oddCount, h11, iter_eq_val 11 (by decide)]; norm_num [val]
  have h13 : oddCount (T3d D) N 13 = 8 := by
    rw [oddCount, h12, iter_eq_val 12 (by decide)]; norm_num [val]
  have h14 : oddCount (T3d D) N 14 = 8 := by
    rw [oddCount, h13, iter_eq_val 13 (by decide)]; norm_num [val]
  have h15 : oddCount (T3d D) N 15 = 9 := by
    rw [oddCount, h14, iter_eq_val 14 (by decide)]; norm_num [val]
  have h16 : oddCount (T3d D) N 16 = 10 := by
    rw [oddCount, h15, iter_eq_val 15 (by decide)]; norm_num [val]
  have h17 : oddCount (T3d D) N 17 = 10 := by
    rw [oddCount, h16, iter_eq_val 16 (by decide)]; norm_num [val]
  have h18 : oddCount (T3d D) N 18 = 11 := by
    rw [oddCount, h17, iter_eq_val 17 (by decide)]; norm_num [val]
  have h19 : oddCount (T3d D) N 19 = 11 := by
    rw [oddCount, h18, iter_eq_val 18 (by decide)]; norm_num [val]
  have h20 : oddCount (T3d D) N 20 = 12 := by
    rw [oddCount, h19, iter_eq_val 19 (by decide)]; norm_num [val]
  have h21 : oddCount (T3d D) N 21 = 13 := by
    rw [oddCount, h20, iter_eq_val 20 (by decide)]; norm_num [val]
  have h22 : oddCount (T3d D) N 22 = 13 := by
    rw [oddCount, h21, iter_eq_val 21 (by decide)]; norm_num [val]
  have h23 : oddCount (T3d D) N 23 = 14 := by
    rw [oddCount, h22, iter_eq_val 22 (by decide)]; norm_num [val]
  have h24 : oddCount (T3d D) N 24 = 15 := by
    rw [oddCount, h23, iter_eq_val 23 (by decide)]; norm_num [val]
  have h25 : oddCount (T3d D) N 25 = 15 := by
    rw [oddCount, h24, iter_eq_val 24 (by decide)]; norm_num [val]
  have h26 : oddCount (T3d D) N 26 = 16 := by
    rw [oddCount, h25, iter_eq_val 25 (by decide)]; norm_num [val]
  have h27 : oddCount (T3d D) N 27 = 17 := by
    rw [oddCount, h26, iter_eq_val 26 (by decide)]; norm_num [val]
  have h28 : oddCount (T3d D) N 28 = 17 := by
    rw [oddCount, h27, iter_eq_val 27 (by decide)]; norm_num [val]
  have h29 : oddCount (T3d D) N 29 = 18 := by
    rw [oddCount, h28, iter_eq_val 28 (by decide)]; norm_num [val]
  have h30 : oddCount (T3d D) N 30 = 18 := by
    rw [oddCount, h29, iter_eq_val 29 (by decide)]; norm_num [val]
  have h31 : oddCount (T3d D) N 31 = 19 := by
    rw [oddCount, h30, iter_eq_val 30 (by decide)]; norm_num [val]
  have h32 : oddCount (T3d D) N 32 = 20 := by
    rw [oddCount, h31, iter_eq_val 31 (by decide)]; norm_num [val]
  have h33 : oddCount (T3d D) N 33 = 20 := by
    rw [oddCount, h32, iter_eq_val 32 (by decide)]; norm_num [val]
  have h34 : oddCount (T3d D) N 34 = 21 := by
    rw [oddCount, h33, iter_eq_val 33 (by decide)]; norm_num [val]
  have h35 : oddCount (T3d D) N 35 = 22 := by
    rw [oddCount, h34, iter_eq_val 34 (by decide)]; norm_num [val]
  have h36 : oddCount (T3d D) N 36 = 22 := by
    rw [oddCount, h35, iter_eq_val 35 (by decide)]; norm_num [val]
  have h37 : oddCount (T3d D) N 37 = 23 := by
    rw [oddCount, h36, iter_eq_val 36 (by decide)]; norm_num [val]
  have h38 : oddCount (T3d D) N 38 = 23 := by
    rw [oddCount, h37, iter_eq_val 37 (by decide)]; norm_num [val]
  have h39 : oddCount (T3d D) N 39 = 24 := by
    rw [oddCount, h38, iter_eq_val 38 (by decide)]; norm_num [val]
  have h40 : oddCount (T3d D) N 40 = 25 := by
    rw [oddCount, h39, iter_eq_val 39 (by decide)]; norm_num [val]
  have h41 : oddCount (T3d D) N 41 = 25 := by
    rw [oddCount, h40, iter_eq_val 40 (by decide)]; norm_num [val]
  have h42 : oddCount (T3d D) N 42 = 26 := by
    rw [oddCount, h41, iter_eq_val 41 (by decide)]; norm_num [val]
  have h43 : oddCount (T3d D) N 43 = 27 := by
    rw [oddCount, h42, iter_eq_val 42 (by decide)]; norm_num [val]
  have h44 : oddCount (T3d D) N 44 = 27 := by
    rw [oddCount, h43, iter_eq_val 43 (by decide)]; norm_num [val]
  have h45 : oddCount (T3d D) N 45 = 28 := by
    rw [oddCount, h44, iter_eq_val 44 (by decide)]; norm_num [val]
  have h46 : oddCount (T3d D) N 46 = 29 := by
    rw [oddCount, h45, iter_eq_val 45 (by decide)]; norm_num [val]
  exact h46

private theorem odd_ge_Y : ∀ i, i < 46 → val i % 2 = 1 → Y ≤ val i := by
  intro i hi hodd
  interval_cases i
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]
  · norm_num [val] at hodd
  · norm_num [val, Y]
  · norm_num [val, Y]

end Collatz.P.S0447Aux

theorem Collatz.P.S0447 : Collatz.S.S0447 := by
  refine ⟨Collatz.P.S0447Aux.D, Collatz.P.S0447Aux.N, 46, Collatz.P.S0447Aux.Y,
    by norm_num, by norm_num, by norm_num, by norm_num, Collatz.P.S0447Aux.iter_46,
    ?_, ?_, by norm_num, ?_, ?_⟩
  · intro a b hab hb
    rw [Collatz.P.S0447Aux.iter_eq_val a (lt_trans hab hb), Collatz.P.S0447Aux.iter_eq_val b hb]
    exact Collatz.P.S0447Aux.val_ne_of_lt hab hb
  · rw [Collatz.P.S0447Aux.oddCount_46]
    norm_num
  · intro i hi hodd
    rw [Collatz.P.S0447Aux.iter_eq_val i hi] at hodd ⊢
    exact Collatz.P.S0447Aux.odd_ge_Y i hi hodd
  · rw [Collatz.P.S0447Aux.oddCount_46]
    set x : ℝ := (2 : ℝ) ^ (46 : ℕ) / (3 : ℝ) ^ (29 : ℕ)
    have hxpos : 0 < x := by positivity
    have hlogx : Real.log x = (46 : ℝ) * Real.log 2 - (29 : ℝ) * Real.log 3 := by
      dsimp only [x]
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hlog_ge : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hxpos
    have hinv : 1 - x⁻¹ = (1738366812781 : ℝ) / (2 : ℝ) ^ (46 : ℕ) := by
      dsimp only [x]; norm_num
    rw [hinv] at hlog_ge
    have h1 : 4 * (1738366812781 : ℝ) < ((1738366812781 : ℝ) / (2 : ℝ) ^ (46 : ℕ)) * (490121922519007 : ℝ) := by
      norm_num
    have h2 : ((1738366812781 : ℝ) / (2 : ℝ) ^ (46 : ℕ)) * (490121922519007 : ℝ) ≤ Real.log x * (490121922519007 : ℝ) :=
      mul_le_mul_of_nonneg_right hlog_ge (by norm_num)
    dsimp only [Collatz.P.S0447Aux.D, Collatz.P.S0447Aux.Y]
    push_cast
    rw [← hlogx]
    exact h1.trans_le h2
