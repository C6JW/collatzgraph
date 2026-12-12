import Collatz.S.S0244
import Collatz.P.S0035
import Collatz.P.S0136
import Collatz.P.S0219
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiplicative near returns, affine error and a uniform exceptional set

Let a be the odd count, λ = 3^a/2^j, z = T^[j] y and E = z - λ y.
We also treat arbitrary upward deviations when λ < 1 (paradoxical
segments), as well as the downward side of the prescribed band.

* `all_lengths` gives log y < j log(2) log(3/2)/log(3) + 13.3 log j
  + log 4. This gives the leading time coefficient log(3)/log(3/2)
  in front of log₂ y. `long` subtracts c log j on the right for some
  c > log 2 / log(log₂ 3) > 3/2 and all sufficiently large j.
* `transfer` proves an equivalence for arbitrary prefixes. Controlling
  the odd count given few even steps is equivalent, with the same
  exponent, to controlling it given a large fraction of the maximum
  additive error and a bound on y/2^(j-a). The crucial cut is made at
  the first r with (3/2)^r at least twice the allowed loss factor.
  We apply the saved exponential base from S0219.
* `Inverse.counting` gives a cover of size at most
  11000 J^14.3 2^(2399 J/9000) simultaneously for all lengths 2 to J.
  Merely counting two predecessors per step would lose the improvement
  over the leading time coefficient. We weight six residue classes
  modulo 9 and split the time budget in the proportions 49 to 41.
* `Inverse.typical` takes H = floor((15/4) log₂ X). For large X,
  at most X^(1-1/4800) positive starts in the entire half-line need
  be discarded. For all offsets i and lengths j with 90i+49j ≤ 49H,
  j ≥ 1, the affine error is below X^(-1/10000) times the larger
  endpoint. The final endpoint alone suffices unless the decrease
  exceeds a factor X^(1/10000). For j ≥ 2, the coefficient predicts
  the sign and both directions have explicit multiplicative gaps.

Related work includes Rozier and Terracol (arXiv:2502.00948), Niu
(arXiv:2605.13886), Inselmann's natural-density approximation
(arXiv:2402.03276), and Applegate and Lagarias, Density Bounds for
the 3x+1 Problem I, for sharper numerical inverse-tree estimates.
See also rStation Collatz papers 147 for the same leading time scale
with stronger linear-form estimates, and 174 for stronger asymptotic
bounds on rise groups. The proof uses the linear-form estimate
already verified in S0035 and no finite verification of convergence.
-/

namespace Collatz.P.S0244Aux
open Real S0219Aux
noncomputable section

variable {y j a : ℕ}

def A (a : ℕ) := (3/2:ℝ)^a
def lin (j a : ℕ) := (3:ℝ)^a/2^j
def err (y j : ℕ) := (T^[j] y:ℝ) - lin j (oddCount T y j)*y
def power : ℝ := 133/10
def scale (j : ℕ) := (j:ℝ)^power
def Near (y j : ℕ) :=
  (j^15-1)*y < j^15*T^[j] y ∧ j^14*T^[j] y < (j^14+1)*y

lemma ap (a : ℕ) : 0<A a := by unfold A;positivity
lemma lp (j a : ℕ) : 0<lin j a := by unfold lin;positivity
lemma sp (hj : 0<j) : 0<scale j := by unfold scale;positivity
lemma lnext (j a : ℕ) : lin (j+1) a=lin j a/2 := by
  unfold lin
  rw [pow_succ,div_div]

lemma anext (a : ℕ) : A (a+1) = 3/2*A a := by
  unfold A
  rw [pow_succ,mul_comm]

lemma intercept (y j : ℕ) : 0≤err y j ∧ err y j+1 ≤ A (oddCount T y j) := by
  induction j with
  | zero => simp [err,lin,oddCount,A]
  | succ j ih =>
    rw [err,Function.iterate_succ_apply',oddCount]
    unfold err at ih
    rcases Nat.mod_two_eq_zero_or_one (T^[j] y) with e|e
    · have u : 2*(T (T^[j] y):ℝ)=T^[j] y := by exact_mod_cast two_T_even e
      rw [e,add_zero,lnext]
      constructor <;> linarith
    · have u : 2*(T (T^[j] y):ℝ)=3*(T^[j] y:ℝ)+1 := by exact_mod_cast two_T_odd e
      have f (a : ℕ) : lin (j+1) (a+1)=3/2*lin j a := by
        unfold lin
        rw [pow_succ,pow_succ]
        ring
      rw [e,f,anext]
      constructor <;> linarith

lemma err_lt (y j : ℕ) : err y j < A (oddCount T y j) := by linarith [intercept y j]

lemma growth_le (a : ℕ) : 1≤A a :=
  one_le_pow₀ (by norm_num : (1:ℝ)≤3/2)

lemma scale_range (hj : 2≤j) : 3≤scale j ∧ scale j ≤ (j:ℝ)^14 := by
  have jp : (2:ℝ)≤j := by exact_mod_cast hj
  have v (m : ℕ) (h : (m:ℝ)≤power) : (j:ℝ)^m≤scale j := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) h
  constructor
  · have := v 2 (by norm_num [power])
    nlinarith
  · rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [power])

lemma log_sep (hj : 2≤j) (ha : a≤j) : 1/scale j ≤ |log (lin j a)| := by
  have height : max |-(j:ℤ)| |(a:ℤ)|=(j:ℤ) := by
    rw [abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast ha)
  have h := S0035 0 (-(j:ℤ)) a (by rw [height];exact_mod_cast hj)
  simp only [height, Int.cast_natCast, Int.cast_zero, Int.cast_neg, zero_add,
    neg_mul, neg_add_eq_sub, Real.rpow_neg (Nat.cast_nonneg j)] at h
  rw [lin,log_div (by positivity) (by positivity),log_pow,log_pow,scale,one_div,power]
  exact h

lemma contract (hj : 2≤j) (u : Near y j) :
    lin j (oddCount T y j) < 1 := by
  let a := oddCount T y j
  by_contra! v
  change 1 ≤ lin j a at v
  have g := log_sep hj (S0136Aux.count_le y j)
  rw [abs_of_nonneg (log_nonneg v)] at g
  have jp : (0:ℝ)<j := by positivity
  have p := sp (by omega : 0<j)
  have q := one_div_le_one_div_of_le p (scale_range hj).2
  have e : 1+1/(j:ℝ)^14 ≤ lin j a := by
    linarith only [g,q,Real.log_le_sub_one_of_pos (lp j a)]
  have f := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg y)
  have h : lin j a*y ≤ (T^[j] y:ℝ) := sub_nonneg.mp (intercept y j).1
  have r : (j:ℝ)^14*(T^[j] y:ℝ) < ((j:ℝ)^14+1)*y := by exact_mod_cast u.2
  have w := f.trans h
  field_simp at w
  linarith only [w,r]

/-- Allow arbitrary growth on the rising side as long as the
multiplicative coefficient would have predicted a drop. -/
def Window (y j : ℕ) :=
  (j^15-1)*y < j^15*T^[j] y ∧ lin j (oddCount T y j)<1

lemma window (hj : 2≤j) (u : Near y j) : Window y j := ⟨u.1,contract hj u⟩

lemma paradoxical (hy : 0<y) (hj : 2≤j)
    (fall : 3^oddCount T y j < 2^j) (rise : y≤T^[j] y) : Window y j := by
  constructor
  · have p : 0<j^15 := by positivity
    exact (Nat.mul_lt_mul_of_pos_right (by omega : j^15-1 < j^15) hy).trans_le
      (Nat.mul_le_mul_left _ rise)
  · rw [lin,div_lt_one (by positivity)]
    exact_mod_cast fall

lemma strong_gap (hj : 2≤j) (u : Window y j) :
    (y:ℝ) < 4*scale j*err y j := by
  let a := oddCount T y j
  have v := u.2
  have b := lp j a
  have g : 1/scale j ≤ |log (lin j a)| := log_sep hj (S0136Aux.count_le y j)
  rw [abs_of_neg (Real.log_neg b v)] at g
  have w := Real.log_le_sub_one_of_pos (inv_pos.mpr b)
  rw [Real.log_inv] at w
  obtain ⟨d,e⟩ := scale_range hj
  have p := sp (by omega : 0<j)
  have c : (1+1/scale j)*lin j a ≤ 1 := by
    rw [←le_div_iff₀ b,one_div,one_div]
    linarith only [g,w,one_div (scale j)]
  have gap : 4*scale j*(1-lin j a) ≥ 3 := by
    field_simp at c
    have lv : lin j a≤1 := v.le
    nlinarith only [c,mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr lv)]
  have f := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg y)
  have q : (0:ℝ)<j := by positivity
  have ep : (2:ℝ)≤j := by exact_mod_cast hj
  have m : 2*scale j ≤ (j:ℝ)^15 := by
    rw [pow_succ,mul_comm ((j:ℝ)^14)]
    exact mul_le_mul ep e p.le q.le
  have d0 : 1≤j^15 := Nat.one_le_pow _ _ (by omega)
  have r : ((j:ℝ)^15-1)*y < (j:ℝ)^15*(T^[j] y:ℝ) := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_pow,←Nat.cast_sub d0]
    exact_mod_cast u.1
  have z : (y:ℝ)-T^[j] y < y/(2*scale j) := by
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_left (Nat.cast_nonneg y) (by positivity) m)
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [r]
  have z' := (lt_div_iff₀ (by positivity)).mp z
  unfold err
  change (y:ℝ) < 4*scale j*((T^[j] y:ℝ)-lin j a*y)
  linarith only [z',f]

theorem direct (hj : 2≤j) (u : Window y j) :
    (y:ℝ) < 4*scale j*A (oddCount T y j) := by
  have p := sp (by omega : 0<j)
  exact (strong_gap hj u).trans (mul_lt_mul_of_pos_left (err_lt _ _) (by positivity))

lemma solved (hj : 2≤j) (u : Window y j) :
    y^2 < 2^(j+1)*j^32 := by
  let a := oddCount T y j
  have r : (3:ℝ)^a<2^j := by
    simpa only [lin,div_lt_iff₀ (by positivity : (0:ℝ)<2^j),one_mul] using u.2
  have e : A a ^ 2 ≤ (3:ℝ)^a := by
    rw [A,←pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have a0 := ap a
  have p := sp (by omega : 0<j)
  have v := pow_le_pow_left₀ p.le (scale_range hj).2 2
  have w : (2:ℝ)≤j := by exact_mod_cast hj
  have m : (16:ℝ)≤(j:ℝ)^4 := by
    have v4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) w 4
    norm_num at v4
    exact v4
  suffices (y:ℝ)^2 < (2:ℝ)^(j+1)*(j:ℝ)^32 by exact_mod_cast this
  calc
    _ < (4*scale j*A a)^2 := pow_lt_pow_left₀ (direct hj u) (by positivity) (by decide)
    _ = 16*(scale j)^2*(A a)^2 := by ring
    _ ≤ 16*((j:ℝ)^14)^2*2^j :=
      mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num)) (e.trans r.le)
        (by positivity) (by positivity)
    _ ≤ (2*(j:ℝ)^4)*((j:ℝ)^14)^2*2^j := by gcongr;linarith
    _ = (2:ℝ)^(j+1)*(j:ℝ)^32 := by ring

/-! ## Splitting the additive term at a variable time -/

variable {D Q : ℝ} {i k : ℕ}

lemma a_add (r b : ℕ) : A (r+b)=A r*A b := pow_add _ _ _

lemma compose (i k r b : ℕ) : lin (i+k) (r+b) = lin k b*lin i r := by
  unfold lin
  rw [pow_add,pow_add,mul_comm ((3:ℝ)^r),mul_comm ((2:ℝ)^i),mul_div_mul_comm]

lemma even_cost (x k : ℕ) :
    (2:ℝ)^(k-oddCount T x k)*lin k (oddCount T x k)=A (oddCount T x k) := by
  have e : (2:ℝ)^(k-oddCount T x k)*2^oddCount T x k=2^k := by
    rw [←pow_add,Nat.sub_add_cancel (S0136Aux.count_le x k)]
  unfold lin A
  rw [div_pow]
  field_simp
  exact e

lemma split_err (y i k : ℕ) :
    err y (i+k) = lin k (oddCount T (T^[i] y) k)*err y i + err (T^[i] y) k := by
  unfold err
  rw [shift,(counts y i k).1,compose]
  ring

lemma cross (h : 1≤D) (y j : ℕ) :
    ∃ i k, j=i+k ∧ A (oddCount T y i) ≤ 3*D ∧ (k=0 ∨ 2*D ≤ A (oddCount T y i)) := by
  classical
  have ex : ∃ i, i=j ∨ 2*D ≤ A (oddCount T y i) := ⟨j,.inl rfl⟩
  let i := Nat.find ex
  have u : i≤j := Nat.find_min' ex (.inl rfl)
  refine ⟨i,j-i,(Nat.add_sub_of_le u).symm,?_,?_⟩
  · by_cases a : i=0
    · rw [a,oddCount,A,pow_zero]
      linarith
    obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero a
    have l : A (oddCount T y r) < 2*D :=
      lt_of_not_ge (fun b => Nat.find_min ex (show r < i by omega) (Or.inr b))
    rw [e,oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[r] y) with v|v
    · rw [v,add_zero]
      linarith
    · rw [v,anext]
      linarith
  · rcases (show i=j ∨ 2*D ≤ A (oddCount T y i) from Nat.find_spec ex) with b|b
    · exact .inl (by omega)
    · exact .inr b

lemma few_even (d : 1≤D) (h : A (oddCount T y (i+k)) ≤ D*err y (i+k))
    (v : k=0 ∨ 2*D ≤ A (oddCount T y i)) :
    (2:ℝ)^(k-oddCount T (T^[i] y) k) ≤ 2*D := by
  rcases v with rfl|v
  · simp only [oddCount,Nat.sub_zero,pow_zero];linarith
  let x := T^[i] y
  let r := oddCount T y i
  let b := oddCount T x k
  have p := lp k b
  have q : 0<D := by linarith
  have f := mul_le_mul_of_nonneg_left (err_lt y i).le p.le
  have g := (err_lt x k).le
  rw [(counts y i k).1,a_add,split_err] at h
  have a : A r*A b ≤ D*(lin k b*A r+A b) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add f g) q.le)
  have c : A b ≤ 2*D*lin k b := by
    apply le_of_mul_le_mul_left _ (ap r)
    linarith only [a,mul_le_mul_of_nonneg_right v (ap b).le]
  apply le_of_mul_le_mul_right _ p
  rw [even_cost]
  exact c

lemma cut_height (d : 1≤D) (q : 1≤Q)
    (e : lin (i+k) (oddCount T y (i+k))*y ≤ Q*A (oddCount T y (i+k)))
    (a : A (oddCount T y i) ≤ 3*D)
    (v : (2:ℝ)^(k-oddCount T (T^[i] y) k) ≤ 2*D) :
    (T^[i] y:ℝ)+1 ≤ 10*Q*D^2 := by
  let x := T^[i] y
  let r := oddCount T y i
  let b := oddCount T x k
  have p := lp k b
  have z : 0<D := by linarith
  have y0 : 0<Q := by linarith
  rw [(counts y i k).1,a_add,compose] at e
  have f : lin i r*y ≤ Q*A r*(2:ℝ)^(k-b) := by
    apply le_of_mul_le_mul_left _ p
    have g := even_cost x k
    change (2:ℝ)^(k-b)*lin k b=A b at g
    rw [←mul_assoc,mul_left_comm (lin k b) (Q*A r),mul_comm (lin k b) ((2:ℝ)^(k-b)),g]
    exact e.trans_eq (by ring)
  have l : Q*A r*(2:ℝ)^(k-b) ≤ Q*(3*D)*(2*D) :=
    mul_le_mul (mul_le_mul_of_nonneg_left a y0.le) v (by positivity) (by positivity)
  have b1 : 3*D ≤ 3*Q*D^2 := by
    nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg D)]
  have b2 : 1≤Q*D^2 := one_le_mul_of_one_le_of_one_le q (one_le_pow₀ d)
  have c : (x:ℝ)-lin i r*y < A r := err_lt _ _
  linarith only [c,a,f,l,b1,b2]

theorem cut (d : 1≤D) (q : 1≤Q)
    (c : lin j (oddCount T y j)*y ≤ Q*A (oddCount T y j))
    (w : A (oddCount T y j) ≤ D*err y j) :
    ∃ i k, j=i+k ∧ A (oddCount T y i) ≤ 3*D ∧
      (2:ℝ)^(k-oddCount T (T^[i] y) k) ≤ 2*D ∧
      (T^[i] y:ℝ)+1 ≤ 10*Q*D^2 := by
  obtain ⟨i,k,rfl,a,v⟩ := cross d y j
  have u := few_even d w v
  exact ⟨i,k,rfl,a,u,cut_height d q c a u⟩

/-! ## Transfer a run-count bound to an estimate for the additive term -/

lemma even_count (x k : ℕ) : switches x k + oddCount T x k ≤ k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [sw_step,oddCount]
    split
    · next h => omega
    · omega

def beta (W : ℕ) := (log delta + log ratio / (W:ℝ))/log 2

lemma rp : 0<ratio := by norm_num [ratio]
lemma rsmall : ratio<1 := by norm_num [ratio]
lemma dp : 1<delta := by linarith [limits.1]
lemma bp : 0<log 2 := log_pos (by norm_num)

lemma brange {W : ℕ} (w : 2≤W) : 0<beta W ∧ beta W < log delta/log 2 := by
  have w1 : (1:ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have z : (0:ℝ)<W := by positivity
  have h := log_neg rp rsmall
  have f : 1<delta*ratio := by unfold ratio;linarith [limits.1]
  have c := log_pos f
  rw [log_mul dpos.ne' rp.ne'] at c
  have r : log ratio ≤ log ratio/W := (le_div_iff₀ z).mpr (by nlinarith)
  unfold beta
  constructor
  · exact div_pos (by linarith) bp
  · exact div_lt_div_of_pos_right (by linarith [div_neg_of_neg_of_pos h z]) bp

lemma clipped {W m : ℕ} (w : 2≤W) :
    log (ratio^(m/W)*delta^m) ≤ (m:ℝ)*log 2*beta W - log ratio := by
  have z : (0:ℝ)<W := by positivity
  have h : (m:ℝ) < W*((m/W:ℕ):ℝ)+W := by
    rw [←mul_add_one]
    exact_mod_cast Nat.lt_mul_div_succ m (show 0<W by omega)
  have c : (m:ℝ)/W-1 ≤ (m/W:ℕ) := by
    rw [sub_le_iff_le_add,div_le_iff₀ z]
    linarith
  have l := mul_le_mul_of_nonpos_right c (log_neg rp rsmall).le
  have r := rp
  have b := dpos
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,beta]
  have p := bp
  field_simp at l ⊢
  linarith only [l]

lemma envelope {W m : ℕ} (w : 2≤W) (d : 1≤D) (h : (2:ℝ)^m ≤ 4*D) :
    ratio^(m/W)*delta^m ≤ 8*D^beta W := by
  have z : 0<D := by linarith
  have p := log_le_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) z.ne',show (4:ℝ)=2^2 by norm_num,log_pow] at p
  push_cast at p
  obtain ⟨q,v⟩ := brange w
  have l : log delta/log 2 ≤ 1 := (div_le_one bp).mpr (log_le_log dpos limits.2)
  have u := mul_le_mul_of_nonneg_right p q.le
  have y := mul_le_mul_of_nonneg_right (v.trans_le l).le bp.le
  have a := log_le_log (by norm_num : (0:ℝ)<1/2) ratio_bounds.1
  rw [log_div (by norm_num) (by norm_num),log_one] at a
  have t := rp
  have b := dpos
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num : (8:ℝ)≠0) (by positivity),log_rpow z,show (8:ℝ)=2^3 by norm_num,log_pow]
  push_cast
  linarith only [clipped (m:=m) w,u,y,a]

theorem prefix_rate : ∃ b : ℝ, 0<b ∧ b<log delta/log 2 ∧
    ∀ x k : ℕ, 0<x → ∀ D : ℝ, 1≤D → (2:ℝ)^(k-oddCount T x k) ≤ 2*D →
      (oddCount T x k:ℝ) ≤ 32*log ((x:ℝ)+1)*D^b := by
  obtain ⟨W,w,l⟩ := prefix_bound
  obtain ⟨p,q⟩ := brange w
  refine ⟨beta W,p,q,?_⟩
  intro x k hx D d e
  have h := even_count x k
  have m : (2:ℝ)^(switches x k+1) ≤ 4*D := by
    rw [pow_succ]
    linarith only [e,pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show switches x k≤k-oddCount T x k by omega)]
  have a := envelope w d m
  have f := mul_le_mul_of_nonneg_right a ((show (0:ℝ)≤1 by norm_num).trans (hmin hx))
  have v := mul_le_mul_of_nonneg_right limits.1 (Nat.cast_nonneg (α:=ℝ) (oddCount T x k))
  have t : H x ≤ 2*log ((x:ℝ)+1) := by
    unfold H logb
    rw [div_le_iff₀ bp]
    have := log_nonneg (show 1≤(x:ℝ)+1 by simp)
    nlinarith [log_two_gt_d9]
  have z : 0<D := by linarith
  have g := mul_le_mul_of_nonneg_right t (show 0≤D^beta W by positivity)
  linarith only [f,v,g,l x hx k,hmin hx]

/-! ## Two equivalent forms of a uniform growth bound

For exponent b, Few concerns prefixes with few even steps. Loss concerns
prefixes where the additive term loses at most a factor D relative to
(3/2)^a, and y/2^(j-a) is at most Q. All constants are uniform in these
parameters and the equivalence preserves b. -/

def Few (b : ℝ) := ∃ C : ℝ, 0<C ∧ ∀ x k : ℕ, 0<x → ∀ D : ℝ, 1≤D →
  (2:ℝ)^(k-oddCount T x k) ≤ 2*D →
  (oddCount T x k:ℝ) ≤ C*(1+log ((x:ℝ)+1)+log D)*D^b

def Loss (b : ℝ) := ∃ C : ℝ, 0<C ∧ ∀ y j : ℕ, 0<y → ∀ Q D : ℝ, 1≤Q → 1≤D →
  lin j (oddCount T y j)*y ≤ Q*A (oddCount T y j) →
  A (oddCount T y j) ≤ D*err y j →
  (oddCount T y j:ℝ) ≤ C*(1+log Q+log D)*D^b

lemma run_length {a : ℕ} (d : 1≤D) (h : A a≤3*D) :
    (a:ℝ) ≤ 3*(2+log D) := by
  have dp' : 0<D := by linarith
  have e := log_le_log (ap _) h
  rw [A,log_pow,log_div (by norm_num) (by norm_num),log_mul (by norm_num) dp'.ne'] at e
  have g : (1:ℝ)≤3*(log 3-log 2) := by linarith [log_three_gt_d9,log_two_lt_d9]
  linarith only [e,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg a),log_three_lt_d9]

lemma first_term (y j : ℕ) (h : 0<oddCount T y j) :
    lin j (oddCount T y j) ≤ 3*err y j := by
  induction j with
  | zero => simp [oddCount] at h
  | succ j ih =>
    rw [oddCount] at h
    rw [err,Function.iterate_succ_apply',oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[j] y) with e|e
    · rw [e,add_zero] at h ⊢
      rw [lnext]
      have u : 2*(T (T^[j] y):ℝ)=T^[j] y := by exact_mod_cast two_T_even e
      have a := ih h
      unfold err at a
      linarith
    · have u : 2*(T (T^[j] y):ℝ)=3*(T^[j] y:ℝ)+1 := by exact_mod_cast two_T_odd e
      have f (a : ℕ) : lin (j+1) (a+1)=3/2*lin j a := by
        unfold lin
        rw [pow_succ,pow_succ]
        ring
      rw [e,f]
      by_cases g : 0<oddCount T y j
      · have a := ih g
        unfold err at a
        linarith
      · have a := (intercept y j).1
        unfold err at a
        have b : lin j (oddCount T y j)≤1 := by
          rw [show oddCount T y j=0 by omega,lin,pow_zero]
          simpa using one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num)
            (one_le_pow₀ (n:=j) (show (1:ℝ)≤2 by norm_num))
        linarith

theorem transfer {b : ℝ} (hb : 0≤b) : Few b ↔ Loss b := by
  constructor
  · rintro ⟨C,cp,g⟩
    refine ⟨6+4*C, by positivity, ?_⟩
    intro y j hy Q D q d h u
    obtain ⟨i,k,rfl,r,e,a⟩ := cut d q h u
    let x := T^[i] y
    have xp : 0<x := positive hy _
    have t := g x k xp D d e
    have dp' : 0<D := by linarith
    have qp' : 0<Q := by linarith
    have ld := log_nonneg d
    have lq := log_nonneg q
    have l : log ((x:ℝ)+1) ≤ log (10*Q*D^2) := log_le_log (by positivity) a
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) qp'.ne',
      log_pow,log_ten_eq] at l
    push_cast at l
    have s : 1+log ((x:ℝ)+1)+log D ≤ 4*(1+log Q+log D) := by
      linarith [log_two_lt_d9,log_five_lt_d9]
    have v : C*(1+log ((x:ℝ)+1)+log D)*D^b ≤ C*(4*(1+log Q+log D))*D^b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s cp.le) (by positivity)
    have w := mul_le_mul_of_nonneg_left (one_le_rpow d hb)
      (show 0≤1+log Q+log D by positivity)
    rw [(counts y i k).1,Nat.cast_add]
    linarith only [run_length d r,t,v,w,lq,ld]
  · rintro ⟨C,cp,g⟩
    refine ⟨3*C*6^b, by positivity, ?_⟩
    intro x k hx D d h
    have dp' : 0<D := by linarith
    have q : (1:ℝ)≤x+1 := by simp
    have lq := log_nonneg q
    have ld := log_nonneg d
    by_cases a : 0<oddCount T x k
    · have u : lin k (oddCount T x k)*x ≤ ((x:ℝ)+1)*A (oddCount T x k) := by
        have v := le_mul_of_one_le_left (lp k (oddCount T x k)).le
          (one_le_pow₀ (n:=k-oddCount T x k) (by norm_num : (1:ℝ)≤2))
        rw [even_cost] at v
        rw [mul_comm _ (A _)]
        exact mul_le_mul v (by simp) (by positivity) (ap _).le
      have w : A (oddCount T x k) ≤ 6*D*err x k := by
        rw [←even_cost]
        have e := mul_le_mul h (first_term x k a) (lp _ _).le (by positivity)
        linarith only [e]
      have z := g x k hx _ (6*D) q (by linarith) u w
      rw [log_mul (by norm_num) dp'.ne',Real.mul_rpow (by norm_num) dp'.le] at z
      have l : 1+log ((x:ℝ)+1)+(log 6+log D) ≤ 3*(1+log ((x:ℝ)+1)+log D) := by
        rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith [log_two_lt_d9,log_three_lt_d9]
      exact z.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l cp.le)
        (show 0≤(6:ℝ)^b*D^b by positivity)).trans_eq (by ring))
    · rw [show oddCount T x k=0 by omega,Nat.cast_zero]
      positivity

theorem loss_rate : ∃ b : ℝ, 0<b ∧ b<log delta/log 2 ∧ Loss b := by
  obtain ⟨b,p,t,g⟩ := prefix_rate
  refine ⟨b,p,t,(transfer p.le).mp ⟨32,by norm_num,?_⟩⟩
  intro x k hx D d e
  have dp' : 0<D := by linarith
  exact (g x k hx D d e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [log_nonneg d]) (by norm_num)) (by positivity))

/-! ## Consequences for long segments -/

open Filter

lemma slow_log (C : ℝ) {r : ℝ} (h : 0<r) :
    ∀ᶠ t : ℕ in atTop, C*log t < (t:ℝ)^r := by
  have h0 := ((isLittleO_log_rpow_atTop h).const_mul_left C).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h0.bound (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop 1] with t ht t1
  have p : 0<(t:ℝ)^r := by positivity
  change ‖C*log (t:ℝ)‖ ≤ 1/2*‖(t:ℝ)^r‖ at ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p] at ht
  linarith only [p,ht,le_abs_self (C*log (t:ℝ))]

/-- Uniformly over all lengths and starts with at least t/2 odd steps
and y/2^(j-a) at most t^p, the additive term loses a factor t^c.
The scale t can be the odd count itself. -/
theorem saving {b c p : ℝ} (h : Loss b) (cp : 0<c) (pp : 0≤p) (gap : c*b<1) :
    ∀ᶠ t : ℕ in atTop, ∀ y j : ℕ, 0<y → t≤2*oddCount T y j →
      lin j (oddCount T y j)*y ≤ (t:ℝ)^p*A (oddCount T y j) →
      (t:ℝ)^c * err y j < A (oddCount T y j) := by
  obtain ⟨C,Cp,F⟩ := h
  have lim := slow_log (2*C*(2+p+c)) (sub_pos.mpr gap)
  filter_upwards [lim,eventually_ge_atTop 2] with t ht t2
  intro y j hy tj h
  by_contra! w
  have t0 : (0:ℝ)<t := by positivity
  have t1 : 1≤(t:ℝ) := by exact_mod_cast (show 1≤t by omega)
  have f := F y j hy _ _ (one_le_rpow t1 pp) (one_le_rpow t1 cp.le) h w
  rw [log_rpow t0,log_rpow t0,←Real.rpow_mul t0.le] at f
  have e : (1:ℝ) ≤ 2*log t := by
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast t2 : (2:ℝ)≤t),
      log_two_gt_d9]
  have m := mul_le_mul_of_nonneg_right e
    (show 0≤C*(t:ℝ)^(c*b) by positivity)
  have d := mul_lt_mul_of_pos_right ht (show 0<(t:ℝ)^(c*b) by positivity)
  rw [←Real.rpow_add t0,sub_add_cancel,rpow_one] at d
  have l : (t:ℝ)≤2*(oddCount T y j:ℝ) := by exact_mod_cast tj
  linarith only [l,d,m,f]

def crit : ℝ := log 2 / log delta
def slope : ℝ := (log 2 / log 3)*log (3/2)

lemma crit_gt : 3/2<crit := by
  have f : delta < 1586/1000 := by
    rw [delta,logb,div_lt_iff₀ bp]
    linarith [log_three_lt_d9,log_two_gt_d9]
  have e : delta^3 < (2:ℝ)^2 :=
    (pow_lt_pow_left₀ f dpos.le (by decide : 3≠0)).trans (by norm_num)
  have h := log_lt_log (by have := dpos;positivity) e
  rw [log_pow,log_pow] at h
  push_cast at h
  unfold crit
  rw [lt_div_iff₀ (log_pos dp)]
  linarith

lemma saving_exponent :
    ∃ b c : ℝ, 0<b ∧ crit<c ∧ c*b<1 ∧ Loss b := by
  obtain ⟨b,bp',v,h⟩ := loss_rate
  have p : crit < 1/b := by
    rw [crit,div_lt_div_iff₀ (log_pos dp) bp',one_mul,mul_comm]
    exact (lt_div_iff₀ bp).mp v
  obtain ⟨c,l,u⟩ := exists_between p
  exact ⟨b,c,bp',l,(lt_div_iff₀ bp').mp u,h⟩

lemma gpos : 0<log (3/2) := log_pos (by norm_num)
lemma spos : log (3/2)/2 < slope := by
  have g : 1/2 < log 2 / log 3 := by
    rw [lt_div_iff₀ (log_pos (by norm_num))]
    linarith [log_three_lt_d9,log_two_gt_d9]
  unfold slope
  linarith [mul_lt_mul_of_pos_right g gpos]

lemma height (_hj : 2≤j) (u : Window y j) :
    log (A (oddCount T y j)) < j*slope := by
  have h := Real.log_neg (lp _ _) (u.2)
  rw [lin,log_div (by positivity) (by positivity),log_pow,log_pow] at h
  have p : (oddCount T y j:ℝ) < j*(log 2/log 3) := by
    rw [←mul_div_assoc,lt_div_iff₀ (log_pos (by norm_num))]
    linarith
  rw [A,log_pow,slope,←mul_assoc]
  exact mul_lt_mul_of_pos_right p gpos

theorem all_lengths (hy : 0<y) (hj : 2≤j) (u : Window y j) :
    log y < j*slope + power*log j + log 4 := by
  have e := log_lt_log (by positivity) (direct hj u)
  have a := ap (oddCount T y j)
  have p := sp (by omega : 0<j)
  rw [log_mul (by positivity) a.ne',log_mul (by norm_num) p.ne',scale,
    log_rpow (by positivity)] at e
  linarith only [e,height hj u]

lemma small_a {c : ℝ} :
    ∀ᶠ j : ℕ in atTop, ∀ a : ℕ, 2*a<j → log (A a)+c*log j < j*slope := by
  have v := sub_pos.mpr spos
  filter_upwards [slow_log (c/(slope-log (3/2)/2)) (by norm_num : (0:ℝ)<1)] with j hj
  intro a ha
  rw [rpow_one,div_mul_eq_mul_div,div_lt_iff₀ v] at hj
  have w : 2*(a:ℝ)<j := by exact_mod_cast ha
  rw [A,log_pow]
  linarith only [hj,mul_lt_mul_of_pos_right w gpos]

lemma upper_input (hj : 2≤j) (u : Window y j) :
    lin j (oddCount T y j)*y ≤ (j:ℝ)^(16:ℝ)*A (oddCount T y j) := by
  have ep : (2:ℝ)≤j := by exact_mod_cast hj
  have d : 4*scale j ≤ (j:ℝ)^(16:ℝ) := by
    have f : (4:ℝ)≤(j:ℝ)^2 := by nlinarith
    calc
      _ ≤ (j:ℝ)^2*(j:ℝ)^14 :=
        mul_le_mul f (scale_range hj).2 (sp (by omega : 0<j)).le (by positivity)
      _ = _ := by rw [←pow_add,←Real.rpow_natCast];norm_num
  exact (mul_le_of_le_one_left (Nat.cast_nonneg y) (u.2).le).trans
    ((direct hj u).le.trans (mul_le_mul_of_nonneg_right d (ap _).le))

theorem long_of_loss {c b : ℝ} (cp : 0<c) (gap : c*b<1) (h : Loss b) :
    ∀ᶠ j : ℕ in atTop, ∀ y : ℕ, 0<y → Window y j →
      log y < j*slope+(power-c)*log j+log 4 := by
  filter_upwards [saving h cp (by norm_num : (0:ℝ)≤16) gap,small_a (c:=c),
    eventually_ge_atTop 2] with j v w hj
  intro y hy u
  let a := oddCount T y j
  have p := sp (by omega : 0<j)
  have e := log_lt_log (by positivity) (strong_gap hj u)
  have f := log_lt_log (by positivity) (direct hj u)
  have q := ap a
  have z : 0<err y j := pos_of_mul_pos_right ((show (0:ℝ)<y by positivity).trans
    (strong_gap hj u)) (by positivity)
  rw [log_mul (by positivity) z.ne',log_mul (by norm_num) p.ne',scale,
    log_rpow (by positivity)] at e
  rw [log_mul (by positivity) q.ne',log_mul (by norm_num) p.ne',scale,
    log_rpow (by positivity)] at f
  rcases lt_or_ge (2*a) j with l|l
  · linarith only [f,w a l]
  have g := log_lt_log (by positivity) (v y j hy l (upper_input hj u))
  rw [log_mul (by positivity) z.ne',log_rpow (by positivity)] at g
  linarith only [e,g,height hj u]

theorem long :
    ∃ c : ℝ, crit<c ∧ ∃ N : ℕ, ∀ j≥N, ∀ y : ℕ, 0<y → Window y j →
      log y < j*slope+(power-c)*log j+log 4 := by
  obtain ⟨b,c,_,l,v,h⟩ := saving_exponent
  have p : 0<c := by linarith [crit_gt]
  exact ⟨c,l,eventually_atTop.mp (long_of_loss p v h)⟩

/-! ## Counting all starts admitting a near return at any length up to J

A six-weight estimate on the units modulo 9 is enough here. At a
multiple of three there is just the even preimage. -/

namespace Inverse
open Finset

def weight (x : ℕ) : ℕ :=
  if x%9=1 then 649 else if x%9=2 then 911 else if x%9=4 then 630 else
  if x%9=5 then 463 else if x%9=7 then 330 else if x%9=8 then 884 else 1

def cost (x : ℕ) := (weight x:ℝ)
def index : ℝ := 351/250
def mass (s : Finset ℕ) := ∑ x ∈ s, cost x

lemma range_cost (x : ℕ) : 1≤cost x ∧ cost x≤911 := by
  unfold cost weight
  split_ifs <;> norm_num

lemma nn (x : ℕ) : 0≤cost x := le_trans zero_le_one (range_cost x).1

lemma branch (y : ℕ) :
    250*(weight (2*y)+(if y%3=2 then weight ((2*y-1)/3) else 0)) ≤ 351*weight y := by
  have high (x : ℕ) : weight x ≤ 911 := by unfold weight;split_ifs <;> omega
  have mid (x : ℕ) (h : x%3=1) : weight x ≤ 649 := by unfold weight;split_ifs <;> omega
  have low (x : ℕ) (h : x%3=0) : weight x = 1 := by unfold weight;split_ifs <;> omega
  have d (a : ℕ) (h : y%9=a) (l : a<9) : 2*y%9=2*a%9 := by omega
  have cl : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  rcases cl with u|u|u
  · rw [low y u,low (2*y) (by omega),ite_eq_right (by omega)]
    decide
  · rw [ite_eq_right (by omega)]
    have r : y%9=1 ∨ y%9=4 ∨ y%9=7 := by omega
    rcases r with h|h|h <;> norm_num [weight,h,d _ h (by decide)]
  · rw [ite_eq_left u]
    have r : y%9=2 ∨ y%9=5 ∨ y%9=8 := by omega
    rcases r with h|h|h
    · have e := mid ((2*y-1)/3) (by omega)
      have w : weight y=911 := by norm_num [weight,h]
      have z : weight (2*y)=630 := by norm_num [weight,d _ h (by decide)]
      omega
    · rw [low ((2*y-1)/3) (by omega)]
      norm_num [weight,h,d _ h (by decide)]
    · have e := high ((2*y-1)/3)
      have w : weight y=884 := by norm_num [weight,h]
      have z : weight (2*y)=330 := by norm_num [weight,d _ h (by decide)]
      omega

def pred (y : ℕ) : Finset ℕ :=
  if y%3=2 then {2*y,(2*y-1)/3} else {2*y}

lemma mem_pred {x y : ℕ} : x ∈ pred y ↔ T x=y := by
  unfold pred T
  split <;> split <;> simp only [mem_insert,mem_singleton] <;> omega

lemma pre_mass (y : ℕ) : mass (pred y) ≤ index*cost y := by
  have h := branch y
  unfold pred
  split
  · next u =>
    rw [ite_eq_left u] at h
    rw [mass,sum_pair (by omega)]
    unfold cost index
    have b : 250*((weight (2*y):ℝ)+weight ((2*y-1)/3))≤351*weight y := by exact_mod_cast h
    linarith
  · next u =>
    rw [ite_eq_right u] at h
    rw [mass,sum_singleton]
    unfold cost index
    rw [add_zero] at h
    have b : 250*(weight (2*y):ℝ)≤351*weight y := by exact_mod_cast h
    linarith

def grow (s : Finset ℕ) := s.biUnion pred

lemma mass_grow (s : Finset ℕ) : mass (grow s) ≤ index * mass s := by
  have d : (s:Set ℕ).PairwiseDisjoint pred := by
    intro x _ y _ e
    apply disjoint_left.mpr
    intro z h k
    exact e ((mem_pred.mp h).symm.trans (mem_pred.mp k))
  rw [mass,grow,sum_biUnion d,mass,mul_sum]
  exact sum_le_sum fun x _ => pre_mass x

lemma mass_union (s t : Finset ℕ) : mass (s∪t) ≤ mass s+mass t := by
  have a : 0≤mass (s∩t) := sum_nonneg (fun i _ => nn i)
  have f : mass (s∪t) + mass (s∩t) = mass s + mass t := sum_union_inter
  linarith only [f,a]

lemma card_le (s : Finset ℕ) : (s.card:ℝ) ≤ mass s := by
  simpa [mass] using sum_le_sum (s:=s) (fun x _ => (range_cost x).1)

def tree (s : Finset ℕ) : ℕ → Finset ℕ
  | 0 => s
  | k+1 => s ∪ grow (tree s k)

theorem tree_size (s : Finset ℕ) (k : ℕ) :
    ((tree s k).card:ℝ) ≤ 4*index^k*mass s := by
  have nn' : 0≤mass s := sum_nonneg (fun i _ => nn i)
  have h (k : ℕ) : mass (tree s k) + 3*mass s ≤ 4*index^k*mass s := by
    induction k with
    | zero => rw [tree,pow_zero];linarith
    | succ k ih =>
      rw [tree,pow_succ]
      have z : (4:ℝ)/3 ≤ index := by norm_num [index]
      linarith only [mass_union s (grow (tree s k)),mass_grow (tree s k),
        mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ index),
        mul_le_mul_of_nonneg_right z nn']
  linarith only [card_le (tree s k),h k,nn']

lemma covers {s : Finset ℕ} (v : i≤k) (h : T^[i] y ∈ s) : y ∈ tree s k := by
  induction k generalizing i y with
  | zero =>
    rw [tree]
    simpa [show i=0 by omega] using h
  | succ k ih =>
    rw [tree,mem_union]
    cases i with
    | zero => exact Or.inl h
    | succ i =>
      right
      rw [Function.iterate_succ_apply] at h
      exact mem_biUnion.mpr ⟨T y,ih (by omega : i≤k) h,mem_pred.mpr rfl⟩

end Inverse

/-! ## A uniform dip on both sides of the starting value -/

lemma small_error (y j : ℕ) (M : ℝ)
    (h : ∀ i, i<j → T^[i] y%2=1 → M ≤ (T^[i] y:ℝ)) :
    3*M*err y j ≤ (oddCount T y j:ℝ)*T^[j] y := by
  induction j with
  | zero => simp [err,lin,oddCount]
  | succ j ih =>
    have f := ih (fun i hi => h i (by omega))
    unfold err at f ⊢
    rw [Function.iterate_succ_apply',oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[j] y) with e|e
    · have u : 2*(T (T^[j] y):ℝ)=T^[j] y := by exact_mod_cast two_T_even e
      rw [e,add_zero,lnext]
      rw [←u] at f
      linarith only [f]
    · have u : 2*(T (T^[j] y):ℝ)=3*(T^[j] y:ℝ)+1 := by exact_mod_cast two_T_odd e
      have g (a : ℕ) : lin (j+1) (a+1)=3/2*lin j a := by
        unfold lin
        rw [pow_succ,pow_succ]
        ring
      rw [e,g,Nat.cast_add,Nat.cast_one]
      linarith only [f,h j (by omega) e,congrArg (fun t : ℝ => 3*M*t) u,
        congrArg (fun t : ℝ => (oddCount T y j:ℝ)*t) u,u,Nat.cast_nonneg (α:=ℝ) (oddCount T y j)]

theorem dip (hy : 0<y) (hj : 2≤j) (u : Window y j) :
    ∃ i, i<j ∧ T^[i] y%2=1 ∧ (T^[i] y:ℝ)<2*j*scale j := by
  by_contra! e
  have v := small_error y j (2*j*scale j) e
  have g := strong_gap hj u
  have p := sp (by omega : 0<j)
  have w : 0<err y j := pos_of_mul_pos_right ((show (0:ℝ)<y by positivity).trans g)
    (by positivity)
  have a : (T^[j] y:ℝ) < (4*scale j+1)*err y j := by
    have h := mul_le_of_le_one_left (Nat.cast_nonneg y) u.2.le
    linarith only [h,g,show err y j=(T^[j] y:ℝ)-lin j (oddCount T y j)*y from rfl]
  have l := mul_le_mul_of_nonneg_right
    (show (oddCount T y j:ℝ) ≤ j by exact_mod_cast S0136Aux.count_le y j)
    (Nat.cast_nonneg (α:=ℝ) (T^[j] y))
  have m := mul_le_mul_of_nonneg_right (scale_range hj).1 (show 0≤(j:ℝ)*err y j by positivity)
  linarith only [v,l,m,mul_lt_mul_of_pos_left a (show (0:ℝ)<j by positivity),
    show 0≤(j:ℝ)*err y j by positivity]

lemma endpoint (hy : 0<y) (hj : 2≤j) (u : Window y j) : y<2*T^[j] y := by
  have h : 2≤j^15 := hj.trans (Nat.le_self_pow (by decide : 15≠0) _)
  have e := u.1
  have q : 0<T^[j] y := positive hy _
  by_contra! v
  have p := Nat.mul_le_mul_left (j^15-1) v
  linarith only [e,p,Nat.mul_le_mul_right (T^[j] y) (show j^15≤2*(j^15-1) by omega)]

lemma forward (x k : ℕ) : (T^[k] x:ℝ)+1 ≤ A k*((x:ℝ)+1) := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    rw [Function.iterate_succ_apply',anext]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with e|e
    · have u : 2*(T (T^[k] x):ℝ)=T^[k] x := by exact_mod_cast two_T_even e
      linarith [Nat.cast_nonneg (α:=ℝ) (T^[k] x)]
    · have u : 2*(T (T^[k] x):ℝ)=3*(T^[k] x:ℝ)+1 := by exact_mod_cast two_T_odd e
      linarith

namespace Inverse
open Finset

def threshold (J : ℕ) := ⌈2*J*scale J⌉₊
def rate (J : ℕ) := (2:ℝ)^((2399:ℝ)/9000*J)

lemma rate_ge (J : ℕ) : 1≤rate J :=
  one_le_rpow (by norm_num) (by positivity)

lemma balance {b : ℝ} (hb : 1≤b) {R J : ℕ} (p : b^R≤(2:ℝ)^24*(124/125))
    (h : 90*k≤R*J) : b^k ≤ rate J := by
  have bp : 0<b := by linarith
  have t := rate_ge J
  apply (pow_le_pow_iff_left₀ (n:=90) (by positivity) (by linarith) (by decide)).mp
  calc
    _ = b^(90*k) := by rw [mul_comm 90,pow_mul]
    _ ≤ b^(R*J) := pow_le_pow_right₀ hb h
    _ = (b^R)^J := pow_mul ..
    _ ≤ ((2:ℝ)^24*(124/125))^J := pow_le_pow_left₀ (by positivity) p _
    _ ≤ rate J ^90 := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<124/125)
      rw [log_pow,log_mul (by positivity) (by norm_num),log_pow,log_pow,rate,
        log_rpow (by norm_num)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg J),
        mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg J)]

lemma backward (J : ℕ) : index^(49*J/90) ≤ rate J := by
  apply balance (R:=49) (by norm_num [index]) (by norm_num [index])
  omega

lemma late {J : ℕ} (h : 90*k≤41*J) : A k ≤ rate J :=
  balance (by norm_num) (by norm_num) h

lemma at_scale {J : ℕ} (l : j≤J) : 2*j*scale j ≤ (threshold J:ℝ) := by
  have p : 0≤scale j := by unfold scale;positivity
  have u : scale j ≤ scale J := rpow_le_rpow (by positivity)
    (by exact_mod_cast l) (by norm_num [power])
  exact (mul_le_mul (by gcongr : 2*(j:ℝ)≤2*J) u p (by positivity)).trans (Nat.le_ceil _)

/-- Cover starts that pass below B and subsequently recover to
at least 1/D times their initial value, by time J. -/
def pool (B : ℕ) (D : ℝ) (J : ℕ) :=
  (range ⌈D*rate J*B⌉₊) ∪ tree (range B) (49*J/90)

lemma in_pool {J B : ℕ} (d : 0<D) (h : j≤J)
    (low : ∃ i, i<j ∧ T^[i] y<B) (recovery : (y:ℝ) ≤ D*T^[j] y) :
    y ∈ pool B D J := by
  obtain ⟨i,hi,v⟩ := low
  apply mem_union.mpr
  by_cases b : i≤49*J/90
  · exact .inr (covers b (mem_range.mpr v))
  left
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hi.le
  have g : A k ≤ rate J := late (by omega)
  have r : (T^[j] y:ℝ)+1 ≤ rate J*B := by
    rw [e,shift]
    exact (forward (T^[i] y) k).trans
      (mul_le_mul g (by exact_mod_cast (show T^[i] y+1 ≤ B from v))
        (by positivity) (zero_le_one.trans (rate_ge J)))
  exact mem_range.mpr (Nat.lt_ceil.mpr
    (by linarith only [recovery,d,mul_le_mul_of_nonneg_left r d.le]))

def candidates (J : ℕ) := pool (threshold J) 2 J

theorem contains {J : ℕ} (hy : 0<y) (hj : 2≤j) (l : j≤J) (u : Window y j) :
    y ∈ candidates J := by
  obtain ⟨i,hi,_,a⟩ := dip hy hj u
  have v : T^[i] y<threshold J := by exact_mod_cast a.trans_le (at_scale l)
  exact in_pool (by norm_num) l ⟨i,hi,v⟩ (by exact_mod_cast (endpoint hy hj u).le)

lemma tree_bound (s : Finset ℕ) (k : ℕ) :
    ((tree s k).card:ℝ) ≤ 3644*index^k*s.card := by
  have m : mass s ≤ 911*s.card := by
    have e := sum_le_sum (s:=s) fun x _ => (range_cost x).2
    simpa [mass,mul_comm] using e
  have p : 0 < index := by norm_num [index]
  exact (tree_size _ _).trans ((mul_le_mul_of_nonneg_left m
    (by positivity : 0≤4*index^k)).trans_eq (by ring))

lemma pool_bound {B : ℕ} (J : ℕ) (b : 0<B) (d : 1≤D) :
    ((pool B D J).card:ℝ) ≤ (3645+D)*B*rate J := by
  let k := 49*J/90
  have w := rate_ge J
  have dp' : 0<D := by linarith
  have rp : 0<rate J := by linarith
  have z := tree_bound (range B) k
  rw [card_range] at z
  have l := mul_le_mul_of_nonneg_right (backward J) (Nat.cast_nonneg (α:=ℝ) B)
  have a : (⌈D*rate J*B⌉₊:ℝ)<D*rate J*B+1 := Nat.ceil_lt_add_one (by positivity)
  have u : ((pool B D J).card:ℝ) ≤ ⌈D*rate J*B⌉₊ + ((tree (range B) k).card:ℝ) := by
    exact_mod_cast (card_union_le (range ⌈D*rate J*B⌉₊)
      (tree (range B) k)).trans (by rw [card_range])
  change index^k*B ≤ rate J*B at l
  have h : (1:ℝ)≤B := by exact_mod_cast (show 1≤B from b)
  linarith only [u,a,z,l,one_le_mul_of_one_le_of_one_le h w]

/-- One finite cover for all lengths at once, including all
paradoxical windows. The polynomial factor is J^(143/10). -/
theorem counting {J : ℕ} (hj : 2≤J) :
    ((candidates J).card:ℝ) ≤ 11000*(J:ℝ)^(143/10:ℝ)*rate J := by
  have p := sp (by omega : 0<J)
  have rp : 0<rate J := by unfold rate;positivity
  have s : (1:ℝ)≤J*scale J := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1≤J by omega)) (by linarith [(scale_range hj).1])
  have upper : (threshold J:ℝ) ≤ 3*(J*scale J) := by
    have e : (threshold J:ℝ)<2*J*scale J+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have b : 0<threshold J := Nat.ceil_pos.mpr (by positivity)
  have e : (J:ℝ)^(143/10:ℝ)=J*scale J := by
    rw [show (143/10:ℝ)=1+power by norm_num [power],rpow_add (by positivity),rpow_one,scale]
  rw [e]
  unfold candidates
  linarith only [pool_bound J b (by norm_num : (1:ℝ)≤2),
    mul_le_mul_of_nonneg_right upper rp.le,one_le_mul_of_one_le_of_one_le s (rate_ge J)]

/-- For the reference scale X this set covers every eligible positive
start, even above X, through (15/4) log₂ X steps. -/
def horizon (X : ℕ) := ⌊(15:ℝ)/4*(log X/log 2)⌋₊

lemma horizon_bounds {X : ℕ} (h : 2≤X) :
    2≤horizon X ∧ (horizon X:ℝ) ≤ 15/4*(log X/log 2) := by
  have p := bp
  have u : 1≤log X/log 2 :=
    (one_le_div p).mpr (log_le_log (by norm_num) (by exact_mod_cast h))
  exact ⟨(Nat.le_floor (by push_cast;linarith)),Nat.floor_le (by linarith)⟩

theorem detects {X : ℕ} (hy : 0<y) (hj : 2≤j) (h : 2^(4*j)≤X^15)
    (u : Near y j ∨ (3^oddCount T y j<2^j ∧ y≤T^[j] y)) :
    y ∈ candidates (horizon X) := by
  apply contains hy hj
  · have a := log_le_log (by positivity : (0:ℝ)<2^(4*j))
      (show (2:ℝ)^(4*j)≤(X:ℝ)^15 by exact_mod_cast h)
    rw [log_pow,log_pow] at a
    push_cast at a
    apply Nat.le_floor
    rw [←mul_div_assoc,le_div_iff₀ bp]
    linarith only [a]
  · exact u.elim (window hj) (fun g => paradoxical hy hj g.1 g.2)

lemma endpoint_rate {X : ℕ} (h : 2≤X) :
    rate (horizon X) ≤ (X:ℝ)^(2399/2400:ℝ) := by
  have a := (horizon_bounds h).2
  rw [←mul_div_assoc,le_div_iff₀ bp] at a
  apply (log_le_log_iff (by unfold rate;positivity) (by positivity)).mp
  rw [rate,log_rpow (by norm_num),log_rpow (by positivity)]
  linarith only [a]

/-! ## Simultaneous control over starting positions -/

def layer (B : ℕ) (D : ℝ) (J j : ℕ) := tree (pool B D j) (49*(J-j)/90)
def spread (B : ℕ) (D : ℝ) (J : ℕ) := (range (J+1)).biUnion (layer B D J)

lemma subwindow {J B : ℕ} (d : 0<D) (l : 90*i+49*j ≤ 49*J)
    (low : ∃ k, k<j ∧ T^[k] (T^[i] y)<B)
    (recovery : (T^[i] y:ℝ) ≤ D*T^[i+j] y) :
    y ∈ spread B D J := by
  rw [shift] at recovery
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),?_⟩
  exact covers (by omega : i ≤ 49*(J-j)/90) (in_pool d le_rfl low recovery)

lemma layer_bound {J B : ℕ} (l : j≤J) (b : 0<B) (d : 1≤D) :
    ((layer B D J j).card:ℝ) ≤ 14000000*D*B*rate J := by
  have z (k : ℕ) : 0<rate k := by unfold rate;positivity
  have e : rate (J-j)*rate j = rate J := by
    rw [rate,rate,rate,←rpow_add (by norm_num),Nat.cast_sub l]
    ring_nf
  have u := mul_le_mul (backward (J-j)) (pool_bound j b d) (Nat.cast_nonneg _) (z _).le
  have f := tree_bound (pool B D j) (49*(J-j)/90)
  have h := mul_le_mul_of_nonneg_right (show 3644*(3645+D) ≤ 14000000*D by linarith)
    (show 0≤(B:ℝ)*rate (J-j)*rate j from
      mul_nonneg (mul_nonneg (by positivity) (z _).le) (z _).le)
  rw [←e,layer]
  linarith only [u,f,h]

theorem spread_bound {J B : ℕ} (hj : 1≤J) (b : 0<B) (d : 1≤D) :
    ((spread B D J).card:ℝ) ≤ 28000000*D*B*J*rate J := by
  have f : ((spread B D J).card:ℝ) ≤
      ∑ j ∈ range (J+1), ((layer B D J j).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have g := f.trans (sum_le_sum (s:=range (J+1)) (fun j h =>
    layer_bound (Nat.le_of_lt_succ (mem_range.mp h)) b d))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at g
  have h : (1:ℝ)≤J := by exact_mod_cast hj
  have z : 0<rate J := by unfold rate;positivity
  have dp' : 0<D := by linarith
  linarith only [g,mul_le_mul_of_nonneg_right h (show 0≤D*B*rate J by positivity)]

def precision (X : ℕ) := (X:ℝ)^(1/10000:ℝ)
def floorSize (X : ℕ) := ⌈precision X*horizon X⌉₊
def exceptional (X : ℕ) := spread (floorSize X) (precision X) (horizon X)

lemma small {X : ℕ} (hx : 2≤X) : 1≤precision X :=
  one_le_rpow (by exact_mod_cast (show 1≤X by omega)) (by norm_num)

lemma sparse_exceptions : ∃ N : ℕ, ∀ X≥N, 2≤X ∧
    ((exceptional X).card:ℝ) ≤ (X:ℝ)^(4799/4800:ℝ) ∧
    2*scale (horizon X) ≤ precision X := by
  have e := slow_log (56000000 * (15/4) / log 2) (by norm_num : (0:ℝ)<1/240000)
  apply eventually_atTop.mp
  filter_upwards [e,eventually_ge_atTop 2] with X h hx
  obtain ⟨t,u⟩ := horizon_bounds hx
  have a : (1:ℝ)≤horizon X := by exact_mod_cast (show 1≤horizon X by omega)
  have xp : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have v : 56000000*(horizon X:ℝ)≤(X:ℝ)^(1/240000:ℝ) := by
    refine le_trans ?_ h.le
    linarith only [u,show 56000000*(15/4)/log 2*log X = 56000000*(15/4)*(log X/log 2) by ring]
  have z : 56000000*(horizon X:ℝ)^2 ≤ (X:ℝ)^(1/120000:ℝ) := by
    have f := pow_le_pow_left₀ (by positivity) v 2
    rw [←rpow_mul_natCast (by positivity),show (1/240000:ℝ)*(↑(2:ℕ))=1/120000 by norm_num] at f
    exact le_trans (by nlinarith [sq_nonneg (horizon X:ℝ)]) f
  have l := small hx
  have p : 0<precision X := by linarith
  have q := rate_ge (horizon X)
  have r : 0<rate (horizon X) := by linarith
  have b : 0<floorSize X := Nat.ceil_pos.mpr (by positivity)
  have upper : (floorSize X:ℝ) ≤ 2*(precision X*horizon X) := by
    have f : (floorSize X:ℝ)<precision X*horizon X+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_mul_of_one_le_of_one_le l a]
  refine ⟨hx,?_,?_⟩
  · have g := spread_bound (by omega : 1≤horizon X) b l
    calc
      _ ≤ 56000000*(horizon X:ℝ)^2*precision X^2*rate (horizon X) := by
        unfold exceptional
        linarith only [g,mul_le_mul_of_nonneg_right upper
          (show 0≤precision X*horizon X*rate (horizon X) by positivity)]
      _ ≤ (X:ℝ)^(1/120000:ℝ)*precision X^2*(X:ℝ)^(2399/2400:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right z (sq_nonneg _))
          (endpoint_rate hx) r.le (by positivity)
      _ = _ := by
        rw [precision,←rpow_mul_natCast (by positivity),←rpow_add (by positivity),
          ←rpow_add (by positivity)]
        norm_num
  · calc
      _ ≤ 2*(horizon X:ℝ)^14 := mul_le_mul_of_nonneg_left (scale_range t).2 (by norm_num)
      _ ≤ (56000000*(horizon X:ℝ))^14 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ ((X:ℝ)^(1/240000:ℝ))^14 := pow_le_pow_left₀ (by positivity) v 14
      _ ≤ _ := by
        rw [←rpow_mul_natCast (by positivity)]
        exact rpow_le_rpow_of_exponent_le xp (by norm_num)

/-- Relative to the endpoint, even after a drop by a factor as large
as X^(1/10000). For deeper drops we measure error against the start. -/
def Accurate (X y i j : ℕ) : Prop :=
  let x := T^[i] y
  let z := (T^[i+j] y:ℝ)
  let e := precision X * err x j
  ((x:ℝ) ≤ precision X*z → e<z) ∧ e<max (x:ℝ) z

theorem accurate {X : ℕ} (hx : 2≤X) (hy : 0<y) (v : y ∉ exceptional X)
    (hj : 1≤j) (l : 90*i+49*j≤49*horizon X) : Accurate X y i j := by
  let x := T^[i] y
  let z := T^[j] x
  have zp : (0:ℝ)<z := by exact_mod_cast positive (positive hy i) j
  have p : 0<precision X := zero_lt_one.trans_le (small hx)
  have h (a : (x:ℝ)≤precision X*z) : precision X*err x j < z := by
    have m (k) (hk : k<j) (_ : T^[k] x%2=1) : (floorSize X:ℝ)≤T^[k] x := by
      by_contra! g
      exact v (subwindow p l ⟨k,hk,by exact_mod_cast g⟩ (by rw [shift]; exact a))
    have u := small_error x j _ m
    have b : precision X*j ≤ (floorSize X:ℝ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j≤horizon X by omega)) p.le).trans
        (Nat.le_ceil _)
    have d := mul_le_mul_of_nonneg_right b (intercept x j).1
    have c := mul_le_mul_of_nonneg_right
      (show (oddCount T x j:ℝ)≤j by exact_mod_cast S0136Aux.count_le x j) zp.le
    by_contra! r
    have f := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg j)
    linarith only [u,d,c,f,show 0<(j:ℝ)*z by positivity]
  unfold Accurate
  rw [shift]
  refine ⟨h,?_⟩
  by_cases a : (x:ℝ)≤precision X*z
  · exact (h a).trans_le (le_max_right ..)
  have r : err x j ≤ (z:ℝ) := sub_le_self _ (mul_nonneg (lp _ _).le (by positivity))
  exact ((mul_le_mul_of_nonneg_left r p.le).trans_lt (lt_of_not_ge a)).trans_le (le_max_left ..)

lemma miss {X : ℕ} (hx : 2≤X) (p : 2*scale (horizon X) ≤ precision X)
    (hy : 0<y) (v : y ∉ exceptional X) (hj : 2≤j)
    (l : 90*i+49*j≤49*horizon X) : ¬ Window (T^[i] y) j := by
  intro w
  have t : j≤horizon X := by omega
  have q : 2≤precision X := by linarith [(scale_range (horizon_bounds hx).1).1]
  have r : scale j ≤ scale (horizon X) :=
    rpow_le_rpow (by positivity) (by exact_mod_cast t) (by norm_num [power])
  obtain ⟨k,hk,_,e⟩ := dip (positive hy i) hj w
  have b : 2*(j:ℝ)*scale j ≤ (floorSize X:ℝ) := by
    rw [mul_right_comm]
    exact (mul_le_mul (by linarith : 2*scale j≤precision X)
      (by exact_mod_cast t : (j:ℝ)≤horizon X) (by positivity)
      (by linarith)).trans (Nat.le_ceil _)
  apply v
  apply subwindow (by linarith : 0<precision X) l ⟨k,hk,by exact_mod_cast e.trans_le b⟩
  rw [shift]
  have a : (T^[i] y:ℝ) < 2*(T^[j] (T^[i] y):ℝ) := by
    exact_mod_cast endpoint (positive hy i) hj w
  exact a.le.trans (mul_le_mul_of_nonneg_right q (by positivity))

def Separated (y i j : ℕ) : Prop :=
  let x := T^[i] y
  let z := T^[i+j] y
  let a := oddCount T x j
  (3^a<2^j ∧ j^15*z ≤ (j^15-1)*x) ∨ (2^j≤3^a ∧ (j^14+1)*x ≤ j^14*z)

lemma separate (hy : 0<y) (hj : 2≤j) (u : ¬Window (T^[i] y) j) :
    Separated y i j := by
  let x := T^[i] y
  have z : 0<x := positive hy _
  change ¬ Window x j at u
  unfold Separated
  rw [shift]
  dsimp only
  by_cases c : 3^oddCount T x j < 2^j
  · refine Or.inl ⟨c,le_of_not_gt (fun h => u ⟨h,?_⟩)⟩
    rw [lin,div_lt_one (by positivity)]
    exact_mod_cast c
  · have r : 2^j≤3^oddCount T x j := le_of_not_gt c
    have p : 1 ≤ lin j (oddCount T x j) := by
      rw [lin,one_le_div (by positivity)]
      exact_mod_cast r
    have g : x≤T^[j] x := by
      have a := (le_mul_of_one_le_left (Nat.cast_nonneg x) p).trans
        (sub_nonneg.mp (intercept x j).1)
      exact_mod_cast a
    refine Or.inr ⟨r,le_of_not_gt (fun e => u (window hj ⟨?_,e⟩))⟩
    have b : 0<j^15 := by positivity
    exact (Nat.mul_lt_mul_of_pos_right (by omega : j^15-1 < j^15) z).trans_le
      (Nat.mul_le_mul_left _ g)

def walk (y i : ℕ) := lin i (oddCount T y i)

/-- The parity walk and the actual orbit give the same strict comparison
on every such pair of dates. For i = 0 this compares the stopping tests. -/
lemma order (hy : 0<y) (hj : 1≤j) (h : 2≤j → Separated y i j) :
    (T^[i+j] y<T^[i] y ∧ walk y (i+j)<walk y i) ∨
    (T^[i] y < T^[i+j] y ∧ walk y i<walk y (i+j)) := by
  let x := T^[i] y
  let a := oddCount T x j
  have xp : 0<x := positive hy i
  have p := lp i (oddCount T y i)
  have f : walk y (i+j)=lin j a*walk y i := by
    rw [walk,(counts y i j).1,compose]
    rfl
  have b : (T^[i+j] y<x ∧ lin j a<1) ∨ (x<T^[i+j] y ∧ 1<lin j a) := by
    by_cases t : 2≤j
    · have sep := h t
      change (3^a<2^j ∧ j^15*T^[i+j] y≤(j^15-1)*x) ∨
        (2^j≤3^a ∧ (j^14+1)*x≤j^14*T^[i+j] y) at sep
      rcases sep with ⟨s,u⟩|⟨s,u⟩
      · have jp : 0<j^15 := by positivity
        left
        constructor
        · exact Nat.lt_of_mul_lt_mul_left (u.trans_lt
            (Nat.mul_lt_mul_of_pos_right (by omega : j^15-1<j^15) xp))
        · rw [lin,div_lt_one (by positivity)]
          exact_mod_cast s
      · right
        constructor
        · exact Nat.lt_of_mul_lt_mul_left
            ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (j^14)) xp).trans_le u)
        · have l : 1≤lin j a := by
            rw [lin,one_le_div (by positivity)]
            exact_mod_cast s
          refine lt_of_le_of_ne l ?_
          intro e
          have g := log_sep t (S0136Aux.count_le x j)
          change 1/scale j≤|log (lin j a)| at g
          rw [←e,log_one,abs_zero] at g
          exact (not_le.mpr (one_div_pos.mpr (sp (by omega : 0<j)))) g
    · have j1 : j=1 := by omega
      have eq : a=x%2 := by simp [a,j1,oddCount]
      rw [j1,shift,eq]
      change (T x < x ∧ lin 1 (x%2)<1) ∨ (x<T x ∧ 1<lin 1 (x%2))
      rcases Nat.mod_two_eq_zero_or_one x with e|e
      · exact Or.inl ⟨by have := two_T_even e;omega,by norm_num [lin,e]⟩
      · exact Or.inr ⟨by have := two_T_odd e;omega,by norm_num [lin,e]⟩
  rw [f]
  rcases b with ⟨c,d⟩|⟨c,d⟩
  · exact .inl ⟨c,(mul_lt_mul_of_pos_right d p).trans_eq (one_mul _)⟩
  · exact .inr ⟨c,(one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right d p)⟩

/-- Outside one exceptional set of size at most X^(1-1/4800), every
window with 90i+49j ≤ 49 floor((15/4) log₂ X) predicts the actual
sign from its coefficient and has a quantitative multiplicative gap.
This is simultaneous in both the offset i and the length j. -/
theorem typical : ∃ N : ℕ, ∀ X≥N, ∃ E : Finset ℕ,
    (E.card:ℝ) ≤ (X:ℝ)^(4799/4800:ℝ) ∧
    ∀ y : ℕ, 0<y → y ∉ E → ∀ i j : ℕ, 1≤j →
      90*i+49*j≤49*horizon X → Accurate X y i j ∧ (2≤j → Separated y i j) := by
  obtain ⟨N,h⟩ := sparse_exceptions
  refine ⟨N,?_⟩
  intro X hX
  obtain ⟨hx,a,b⟩ := h X hX
  refine ⟨_,a,?_⟩
  intro y hy v i j hj l
  exact ⟨accurate hx hy v hj l,fun t => separate hy t (miss hx b hy v t l)⟩

end Inverse

end
end Collatz.P.S0244Aux

theorem Collatz.P.S0244 : Collatz.S.S0244 := by
  intro y j _ hj low high
  exact Collatz.P.S0244Aux.solved hj (Collatz.P.S0244Aux.window hj ⟨low,high⟩)
