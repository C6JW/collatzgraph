import Collatz.S.S0219
import Collatz.P.S0154
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A strict reduction of the exponential base in run telescoping

Charge one block for an initial odd run followed by all its halvings.
The initial run may be empty. At a source x the run length is at most
log₂(x+1), which gives the usual base δ = log₂ 3. We show that a fixed
positive fraction is saved in every sufficiently long string of blocks.

For the base bound see Hercher, J. Integer Sequences 26 (2023), 23.3.5.
For related stronger asymptotic results on rise groups, see rStation
paper 174. Here the saving comes from a two-run obstruction and the
finite two-prime estimate proved in S0154. No external computation or
quantitative subspace theorem is used.
-/

namespace Collatz.P.S0219Aux
open Finset Real

noncomputable def delta := logb 2 3
noncomputable def H (x : ℕ) := logb 2 ((x:ℝ)+1)

lemma limits : (3:ℝ) / 2 ≤ delta ∧ delta ≤ 2 := by
  have l := logb_le_logb_of_le (b:=2) (by norm_num)
    (by positivity : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  have h := logb_le_logb_of_le (b:=2) (by norm_num)
    (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
  rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num)] at l
  rw [logb_pow,logb_self_eq_one (by norm_num)] at h
  norm_num at l h
  unfold delta
  constructor <;> linarith

lemma hmin {x : ℕ} (hx : 0 < x) : 1 ≤ H x := by
  have a : (1:ℝ) ≤ x := by exact_mod_cast hx
  unfold H
  simpa [logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
    logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ x+1 by linarith)

lemma hmono {x y : ℕ} (h : x ≤ y) : H x ≤ H y :=
  logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr)

structure Block where
  r : ℕ
  c : ℕ
  e : ℕ
  y : ℕ

def Valid (x : ℕ) (v : Block) : Prop :=
  0 < v.c ∧ 0 < v.e ∧ v.y % 2 = 1 ∧
  x + 1 = 2^v.r * v.c ∧ 3^v.r * v.c = 2^v.e * v.y + 1

lemma exists_block (x : ℕ) : ∃ v, 0 < x → Valid x v := by
  by_cases hx : 0 < x
  · obtain ⟨r,c,hc,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show x+1 ≠ 0 by omega)
    have cp := Nat.odd_iff.mp hc
    have le : 2^r * c ≤ 3^r * c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    obtain ⟨e,y,hy,t⟩ := Nat.exists_eq_two_pow_mul_odd (show 3^r*c-1 ≠ 0 by omega)
    have odd : (3^r*c)%2 = 1 := Nat.odd_iff.mp (((show Odd (3:ℕ) by decide).pow).mul hc)
    have he : 0 < e := by
      by_contra! h
      rw [show e = 0 by omega,pow_zero,one_mul] at t
      have := Nat.odd_iff.mp hy
      omega
    exact ⟨⟨r,c,e,y⟩,fun _ => ⟨by change 0 < c; omega,he,Nat.odd_iff.mp hy,eq,
      show 3^r*c = 2^e*y+1 by omega⟩⟩
  · exact ⟨⟨0,0,0,0⟩,fun h => (hx h).elim⟩

noncomputable def block (x : ℕ) := Classical.choose (exists_block x)
noncomputable def succVal (x : ℕ) := (block x).y
noncomputable def len (x : ℕ) := (block x).r

lemma valid {x : ℕ} (hx : 0 < x) : Valid x (block x) :=
  Classical.choose_spec (exists_block x) hx

lemma succ_pos {x : ℕ} (hx : 0 < x) : 0 < succVal x := by
  have h : succVal x % 2 = 1 := (valid hx).2.2.1
  omega

lemma source {x : ℕ} (hx : 0 < x) :
    H x = len x + logb 2 ((block x).c:ℝ) := by
  obtain ⟨hc,_,_,eq,_⟩ := valid hx
  have e : (x:ℝ)+1 = 2^(len x) * (block x).c := by
    unfold len
    exact_mod_cast eq
  unfold H
  rw [e,logb_mul (by positivity) (by positivity),logb_pow,
    logb_self_eq_one (by norm_num),mul_one]

lemma len_le {x : ℕ} (hx : 0 < x) : (len x:ℝ) ≤ H x := by
  have h : (1:ℝ) ≤ (block x).c := by exact_mod_cast (valid hx).1
  rw [source hx]
  exact le_add_of_nonneg_right (logb_nonneg (by norm_num) h)

lemma height_next {x : ℕ} (hx : 0 < x) :
    H (succVal x) ≤ H x + (delta-1) * len x := by
  have h := valid hx
  have hc := h.1
  have a : succVal x + 1 ≤ 3^(len x)*(block x).c := by
    unfold succVal len
    rw [h.2.2.2.2]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) 1
  have b := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < (succVal x:ℝ)+1)
    (by exact_mod_cast a : (succVal x:ℝ)+1 ≤ (3:ℝ)^len x*(block x).c)
  rw [logb_mul (by positivity) (by positivity),logb_pow] at b
  rw [source hx]
  unfold H delta
  linarith


noncomputable def v (x i : ℕ) := succVal^[i] x

noncomputable def R (x j : ℕ) := ∑ i ∈ range j, len (v x i)

noncomputable def E (x j : ℕ) := H x + (delta-1)*(R x j:ℝ)

lemma v_pos {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < v x j := by
  induction j with
  | zero => exact hx
  | succ i ih =>
    unfold v
    rw [Function.iterate_succ_apply']
    exact succ_pos ih

lemma E_zero (x : ℕ) : E x 0 = H x := by simp [E,R]

lemma step (x i : ℕ) : E x (i+1) = E x i + (delta-1)*len (v x i) := by
  simp [E,R,sum_range_succ,mul_add,add_assoc]

lemma dominates {x : ℕ} (hx : 0 < x) (j : ℕ) : H (v x j) ≤ E x j := by
  induction j with
  | zero => rw [E_zero]; exact le_rfl
  | succ i ih =>
    rw [step,show v x (i+1) = succVal (v x i) from Function.iterate_succ_apply' ..]
    exact (height_next (v_pos hx i)).trans (by gcongr)

lemma at_least {x : ℕ} (hx : 0 < x) (j : ℕ) : 1 ≤ E x j :=
  (hmin (v_pos hx j)).trans (dominates hx j)

lemma incr : 0 ≤ delta-1 := by linarith [limits.1]

lemma growth (x : ℕ) : Monotone (E x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  exact le_add_of_nonneg_right (mul_nonneg incr (Nat.cast_nonneg _))

lemma rate {x : ℕ} (hx : 0 < x) (i : ℕ) : E x (i+1) ≤ delta*E x i := by
  rw [step]
  have b := (len_le (v_pos hx i)).trans (dominates hx i)
  linarith [mul_le_mul_of_nonneg_left b incr]

lemma two {x : ℕ} (hx : 0 < x) (i : ℕ) : E x (i+1) ≤ 2*E x i :=
  (rate hx i).trans (mul_le_mul_of_nonneg_right limits.2 (by linarith [at_least hx i]))

lemma dpos : 0 < delta := by linarith [limits.1]

lemma rates {x : ℕ} (hx : 0 < x) (i j : ℕ) : E x (i+j) ≤ delta^j * E x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc,pow_succ',mul_assoc]
    exact (rate hx _).trans (mul_le_mul_of_nonneg_left ih dpos.le)

/-! If two runs are both exceptionally long for their respective
heights, the intervening halving gives a near equality of a 3-multiple
and a 2-multiple. The small difference is nonzero because e is positive. -/

lemma next_bound {L x : ℕ} (free : ¬ S0154Aux.Resonance L) (hx : 0 < x)
    (a : len x ≤ 704*L) (c : (block x).c ≤ 2^L) : len (succVal x) ≤ 9*L := by
  by_contra! bad
  let r := len x
  let q := (block x).c
  let y := succVal x
  let e := (block x).e
  let p := 2^(len y-8*L)*(block y).c
  have cp : 0 < q := (valid hx).1
  have ep : 0 < e := (valid hx).2.1
  have yp : 0 < y := succ_pos hx
  have fx : 3^r*q = 2^e*y + 1 := (valid hx).2.2.2.2
  have fy : y + 1 = 2^len y * (block y).c := (valid yp).2.2.2.1
  change 9*L < len y at bad
  have b : 2^(9*L+1) ≤ y+1 :=
    fy.symm ▸ (Nat.pow_le_pow_right (by decide) bad).trans
      (Nat.le_mul_of_pos_right _ (valid yp).1)
  rw [pow_succ] at b
  have by' : 2^(9*L) ≤ y := by omega
  have ep' : 1 < 2^e := one_lt_pow₀ (by decide) ep.ne'
  have gap : 2^(e+8*L)*p = 3^r*q+(2^e-1) := by
    dsimp only [p]
    rw [pow_add,mul_assoc,← mul_assoc (2^(8*L)),← pow_add,
      Nat.add_sub_of_le (by omega : 8*L ≤ len y),← fy,Nat.mul_add,mul_one,fx]
    omega
  apply free
  refine ⟨r,e+8*L,p,q,2^e-1,a,?_,cp,c,by omega,by omega,gap.le,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos L)
    calc
      _ = 2^e * 2^(9*L) := by rw [← pow_add,← pow_add];congr 1;omega
      _ ≤ 2^e * y := Nat.mul_le_mul_left _ by'
      _ ≤ 3^r * q := by omega
      _ ≤ 3^r * 2^L := Nat.mul_le_mul_left _ c
  · rw [add_comm e,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

lemma one_short {L x i : ℕ} (free : ¬ S0154Aux.Resonance L) (hx : 0 < x)
    (low : 32*L ≤ E x i) (high : E x i ≤ 64*L) :
    ∃ j, i ≤ j ∧ j ≤ i+1 ∧ (len (v x j):ℝ) + L ≤ E x j := by
  by_cases h : (len (v x i):ℝ) + L ≤ E x i
  · exact ⟨i,le_rfl,by omega,h⟩
  have p := v_pos hx i
  have c : (block (v x i)).c ≤ 2^L := by
    have a := dominates hx i
    rw [source p] at a
    have b := (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (valid p).1 : (0:ℝ) < (block (v x i)).c)).mp
      (show logb 2 ((block (v x i)).c:ℝ) ≤ L by linarith)
    rw [rpow_natCast] at b
    exact_mod_cast b
  have a : len (v x i) ≤ 704*L := by
    have z := (len_le p).trans ((dominates hx i).trans high)
    exact_mod_cast (show (len (v x i):ℝ) ≤ 704*L by linarith [Nat.cast_nonneg (α:=ℝ) L])
  have b : (len (succVal (v x i)):ℝ) ≤ 9*L := by exact_mod_cast next_bound free p a c
  refine ⟨i+1,by omega,le_rfl,?_⟩
  rw [show v x (i+1) = succVal (v x i) from Function.iterate_succ_apply' ..]
  linarith [growth x (Nat.le_succ i),Nat.cast_nonneg (α:=ℝ) L]

noncomputable def ratio : ℝ := 1023/1024

lemma ratio_bounds : 1/2 ≤ ratio ∧ ratio ≤ 1 := by norm_num [ratio]

lemma discount {L x i : ℕ} (free : ¬ S0154Aux.Resonance L) (hx : 0 < x)
    (low : 32*L ≤ E x i) (high : E x i ≤ 64*L) :
    ∃ j, i ≤ j ∧ j ≤ i+1 ∧ E x (j+1) ≤ ratio * delta * E x j := by
  obtain ⟨j,ji,ij,h⟩ := one_short free hx low high
  refine ⟨j,ji,ij,?_⟩
  have ub : E x j ≤ 128*L := by linarith [growth x ij,two hx i]
  have big := at_least hx j
  have small : delta*E x j ≤ 256*L := by
    linarith [mul_le_mul_of_nonneg_right limits.2 (by linarith : 0 ≤ E x j)]
  rw [step]
  unfold ratio
  linarith [mul_le_mul_of_nonneg_left h incr,
    mul_le_mul_of_nonneg_right limits.1 (Nat.cast_nonneg (α:=ℝ) L)]

lemma saved_rates {x j s t : ℕ} (hx : 0 < x) (lo : s ≤ j) (hi : j < s+t)
    (save : E x (j+1) ≤ ratio*delta*E x j) :
    E x (s+t) ≤ ratio * delta^t * E x s := by
  let a := j-s
  let b := s+t-(j+1)
  have eq : t = b+(a+1) := by dsimp [a,b];omega
  have r := rates hx s a
  rw [show s+a=j by dsimp [a];omega] at r
  have q := rates hx (j+1) b
  rw [show j+1+b=s+t by dsimp [b];omega] at q
  have := dpos
  have rp : 0 < ratio := by linarith [ratio_bounds.1]
  calc
    _ ≤ delta^b * E x (j+1) := q
    _ ≤ delta^b * (ratio*delta*E x j) := by gcongr
    _ ≤ delta^b * (ratio*delta*(delta^a*E x s)) := by gcongr
    _ = _ := by rw [eq,pow_add,pow_succ];ring

/-- A bounded number of consecutive blocks always beats the naive
exponential bound by the same factor, uniformly in their starting value.
Either the charged height stays small, or we catch it crossing a good
scale and improve the estimate at one of the next two runs. -/
lemma window : ∃ W : ℕ, 2 ≤ W ∧ ∀ x : ℕ, 0 < x → ∀ s : ℕ,
    E x (s+W) ≤ ratio * delta^W * E x s := by
  classical
  obtain ⟨C,hC⟩ := S0154Aux.free_scale
  have d1 : 1 < delta := by linarith [limits.1]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (768*(C:ℝ)) d1
  refine ⟨k+2,by omega,?_⟩
  intro x hx s
  have h := at_least hx s
  obtain ⟨_,L,_,_,gt,le,free⟩ := hC ⌈E x s⌉₊
  have gt' : E x s < L := (Nat.le_ceil _).trans_lt (by exact_mod_cast gt)
  have le' : (L:ℝ) ≤ 3*C*E x s := by
    have a : (L:ℝ) ≤ C*((⌈E x s⌉₊:ℝ)+1) := by exact_mod_cast le
    have b := Nat.ceil_lt_add_one (show 0 ≤ E x s by linarith)
    linarith only [a,mul_le_mul_of_nonneg_left
      (show (⌈E x s⌉₊:ℝ)+1 ≤ 3*E x s by linarith) (Nat.cast_nonneg (α:=ℝ) C)]
  by_cases crossing : ∃ i, s ≤ i ∧ i ≤ s+k ∧ 32*L ≤ E x i
  · let i := Nat.find crossing
    obtain ⟨hi,ki,low⟩ : s ≤ i ∧ i ≤ s+k ∧ 32*L ≤ E x i := Nat.find_spec crossing
    have is : s < i := by
      by_contra! a
      rw [show i = s by omega] at low
      linarith
    have lt : E x (i-1) < 32*L := by
      by_contra! b
      exact Nat.find_min crossing (show i-1 < i by omega) ⟨by omega,by omega,b⟩
    have up := two hx (i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at up
    obtain ⟨j,a,b,q⟩ := discount free hx low (by linarith)
    exact saved_rates hx (by omega : s ≤ j) (by omega : j < s+(k+2)) q
  · have lt : E x (s+k) < 32*L := by
      by_contra! b
      exact crossing ⟨s+k,by omega,le_rfl,b⟩
    have a : E x (s+(k+2)) ≤ 128*L := by
      rw [← add_assoc]
      linarith [two hx (s+k),two hx (s+k+1)]
    have b : 768*C ≤ delta^(k+2) :=
      hk.le.trans (pow_le_pow_right₀ d1.le (by omega))
    have d : 384*C ≤ ratio*delta^(k+2) := by
      linarith [mul_le_mul_of_nonneg_right ratio_bounds.1
        (pow_nonneg dpos.le (k+2))]
    linarith only [a,le',mul_le_mul_of_nonneg_right d (show 0 ≤ E x s by linarith)]

lemma uniform : ∃ W : ℕ, 2 ≤ W ∧ ∀ x : ℕ, 0 < x → ∀ j : ℕ,
    E x j ≤ ratio^(j/W)*delta^j*H x := by
  obtain ⟨W,hW,w⟩ := window
  refine ⟨W,hW,?_⟩
  intro x hx j
  have rp : 0 < ratio := by linarith [ratio_bounds.1]
  have := dpos
  have a (q : ℕ) : E x (W*q) ≤ ratio^q*delta^(W*q)*H x := by
    induction q with
    | zero => simp [E_zero]
    | succ q ih =>
      rw [Nat.mul_succ]
      calc
        _ ≤ ratio*delta^W*E x (W*q) := w x hx _
        _ ≤ ratio*delta^W*(ratio^q*delta^(W*q)*H x) := by gcongr
        _ = _ := by rw [pow_succ,pow_add];ring
  have f := rates hx (W*(j/W)) (j%W)
  rw [Nat.div_add_mod] at f
  calc
    _ ≤ delta^(j%W)*E x (W*(j/W)) := f
    _ ≤ delta^(j%W)*(ratio^(j/W)*delta^(W*(j/W))*H x) := by gcongr;exact a _
    _ = ratio^(j/W)*delta^(W*(j/W)+j%W)*H x := by rw [pow_add];ring
    _ = _ := by rw [Nat.div_add_mod]

/-! Transfer estimates to arbitrary finite prefixes of the original map. -/

def switches (x k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i+1] x % 2 = 1)).card

lemma sw_step (x k : ℕ) :
    switches x (k+1) = switches x k +
      if T^[k] x%2=0 ∧ T^[k+1] x%2=1 then 1 else 0 := by
  unfold switches
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    intro h
    exact Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

lemma shift (x k l : ℕ) : T^[k+l] x = T^[l] (T^[k] x) := by
  rw [add_comm,Function.iterate_add_apply]

lemma counts (x k l : ℕ) :
    oddCount T x (k+l) = oddCount T x k + oddCount T (T^[k] x) l ∧
    switches x (k+l) = switches x k + switches (T^[k] x) l := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    rw [← add_assoc]
    constructor
    · rw [oddCount,ih.1,shift x k l,oddCount,add_assoc]
    · rw [sw_step,ih.2,sw_step (T^[k] x),shift x k l,
        add_assoc k l 1,shift x k (l+1),add_assoc]

lemma sw_mono (x : ℕ) : Monotone (switches x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [sw_step]
  exact Nat.le_add_right _ _

lemma even_steps (e y i : ℕ) (hi : i ≤ e) :
    oddCount T (2^e*y) i = 0 ∧ T^[i] (2^e*y) = 2^(e-i)*y := by
  induction i with
  | zero => simp [oddCount]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [show e-i=e-(i+1)+1 by omega,pow_succ',mul_assoc] at b
    rw [oddCount,a,Function.iterate_succ_apply',b]
    simp [T]

lemma whole {x : ℕ} (hx : 0 < x) :
    let d := len x + (block x).e
    T^[d] x = succVal x ∧ oddCount T x d = len x ∧ 1 ≤ switches x d := by
  let e := (block x).e
  let y := succVal x
  let r := len x
  have ep : 0 < e := (valid hx).2.1
  have h := valid hx
  obtain ⟨a,b⟩ := S0154Aux.initial h.2.2.2.1 r le_rfl
  change T^[r] x + 1 = 2^(r-r) * (3^r*(block x).c) at b
  rw [Nat.sub_self,pow_zero,one_mul] at b
  have top : T^[r] x = 2^e*y := Nat.add_right_cancel (b.trans h.2.2.2.2)
  obtain ⟨c,d⟩ := even_steps e y e le_rfl
  rw [Nat.sub_self,pow_zero,one_mul] at d
  have bot : T^[r+e] x = y := by rw [shift,top,d]
  refine ⟨bot,?_,?_⟩
  · change oddCount T x (r+e) = r
    rw [S0154Aux.add_count,top,a,c,add_zero]
  · have pre := (even_steps e y (e-1) (by omega)).2
    rw [show e-(e-1)=1 by omega,pow_one] at pre
    change 1 ≤ switches x (r+e)
    have eq : r+e = r+(e-1)+1 := by omega
    have he : T^[r+(e-1)] x % 2 = 0 := by rw [shift,top,pre];omega
    have ho : T^[r+e] x % 2 = 1 := by rw [bot];exact h.2.2.1
    rw [eq] at ho ⊢
    rw [sw_step,ite_eq_left ⟨he,ho⟩]
    omega

noncomputable def ticks (x j : ℕ) :=
  ∑ i ∈ range j, (len (v x i) + (block (v x i)).e)

lemma concatenate {x : ℕ} (hx : 0 < x) (j : ℕ) :
    T^[ticks x j] x = v x j ∧ oddCount T x (ticks x j) = R x j ∧
      j ≤ switches x (ticks x j) := by
  induction j with
  | zero => simp [ticks,R,v,oddCount]
  | succ i ih =>
    obtain ⟨a,b,c⟩ := whole (v_pos hx i)
    rw [show ticks x (i+1) = ticks x i + (len (v x i)+(block (v x i)).e)
        from sum_range_succ ..,show R x (i+1) = R x i + len (v x i) from sum_range_succ ..,
      (counts ..).1,(counts ..).2,shift,ih.1,ih.2.1,a,b]
    exact ⟨(Function.iterate_succ_apply' ..).symm,rfl,Nat.add_le_add ih.2.2 c⟩

/-- The saving applies to every prefix, with one extra block possible
at the end. There is no periodicity or no-descent hypothesis. -/
theorem prefix_bound : ∃ W : ℕ, 2 ≤ W ∧ ∀ x : ℕ, 0 < x → ∀ k : ℕ,
    (delta-1)*(oddCount T x k:ℝ) ≤
      (ratio^((switches x k+1)/W)*delta^(switches x k+1)-1)*H x := by
  obtain ⟨W,hW,A⟩ := uniform
  refine ⟨W,hW,?_⟩
  intro x hx k
  let j := switches x k+1
  have a := concatenate hx j
  have h : k ≤ ticks x j := by
    by_contra! b
    exact Nat.not_succ_le_self _ (a.2.2.trans (sw_mono x b.le))
  have c : (oddCount T x k:ℝ) ≤ R x j := by
    exact_mod_cast ((S0154Aux.count_mono x h).trans_eq a.2.1)
  have b := A x hx j
  unfold E at b
  change _ ≤ (ratio^(j/W)*delta^j-1)*H x
  linarith only [b,mul_le_mul_of_nonneg_left c incr]

lemma positive {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < T^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply',T]
    split <;> omega

/-- Cut at a global minimum. The last step into the cut is even to odd.
Both counts are unchanged by rotation, including for nonminimal periods. -/
lemma rotate {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (cycle : T^[p] x = x) :
    ∃ y, 0 < y ∧ y ≤ x ∧ Reaches T x y ∧ T^[p] y = y ∧
      (∀ j : ℕ, y ≤ T^[j] y) ∧
      oddCount T y (p-1) = oddCount T x p ∧ switches y (p-1)+1 = switches x p := by
  classical
  have ex : ∃ y, Reaches T x y := ⟨x,0,rfl⟩
  let y := Nat.find ex
  have rt : Reaches T x y := Nat.find_spec ex
  obtain ⟨i,hi⟩ := rt
  have pos : 0 < y := hi ▸ positive hx i
  have m (j : ℕ) : y ≤ T^[j] y := by
    apply Nat.find_min' ex
    exact ⟨i+j,by rw [shift,hi]⟩
  have per : T^[p] y = y := by
    rw [← hi,← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,cycle]
  have a := counts x i p
  have b := counts x p i
  rw [hi] at a
  rw [cycle,add_comm p i] at b
  refine ⟨y,pos,Nat.find_min' ex ⟨0,rfl⟩,⟨i,hi⟩,per,m,?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  have he : T^[k] y % 2 = 0 := by
    have h := m k
    rw [Function.iterate_succ_apply',T] at per
    split at per <;> omega
  have ho : T^[k+1] y % 2 = 1 := by
    rw [per]
    have h : y ≤ T y := m 1
    rw [T] at h
    split at h <;> omega
  have count_eq : oddCount T y (k+1) = oddCount T x (k+1) ∧
      switches y (k+1) = switches x (k+1) := by omega
  rw [oddCount] at count_eq
  rw [he,add_zero,sw_step y,ite_eq_left ⟨he,ho⟩] at count_eq
  exact count_eq

/-- Uniform improvement for cycles. The effective exponential base
is δ (1023/1024)^(1/W), strictly below δ. W is existential here. -/
theorem improved : ∃ W : ℕ, 2 ≤ W ∧ ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x →
    (delta-1)*(oddCount T x p:ℝ) ≤
      (ratio^(switches x p/W)*delta^(switches x p)-1)*H x := by
  obtain ⟨W,hW,f⟩ := prefix_bound
  refine ⟨W,hW,?_⟩
  intro x p hx hp cycle
  obtain ⟨y,hy,h,_,_,_,a,b⟩ := rotate hx hp cycle
  have g := f y hy (p-1)
  rw [a,b] at g
  refine g.trans (mul_le_mul_of_nonneg_left (hmono h) ?_)
  by_contra! z
  exact (mul_neg_of_neg_of_pos z (by linarith [hmin hy])).not_ge
    ((mul_nonneg incr (Nat.cast_nonneg _)).trans g)

theorem main : Collatz.S.S0219 := by
  obtain ⟨W,_,f⟩ := improved
  intro x p hx hp cycle
  have xp : 0 < x := by omega
  have r : 0 ≤ ratio := by linarith [ratio_bounds.1]
  refine (f x p xp hp cycle).trans ?_
  change _ ≤ (delta^(switches x p)-1)*H x
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_of_le_one_left (pow_nonneg dpos.le _)
      (pow_le_one₀ r ratio_bounds.2)) le_rfl) (by linarith [hmin xp])

end Collatz.P.S0219Aux

theorem Collatz.P.S0219 : Collatz.S.S0219 := Collatz.P.S0219Aux.main
