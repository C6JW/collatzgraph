import Collatz.S.S0246
import Collatz.P.S0022
import Collatz.Known.Sol1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Collatz.P.S0246Aux
open Real

def First (n k : ℕ) : Prop :=
  3^oddCount T n k < 2^k ∧ ∀ j, j<k → 2^j ≤ 3^oddCount T n j

def Margin (n k a : ℕ) : Prop :=
  3000000*(3*n+1)^a < 2999999*2^k*n^a

/-! ## An affine cover for the small end

The node (m,x,k,a) represents n = m + 2^k q, x_k = x + 3^a q.
Split the quotient at its low bit. The first coefficient crossing
closes a whole class with just its least element. -/

def cover (L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | d+1, m, x, k, a =>
    if 3^a < 2^k then decide (3000000*(3*m+1)^a < 2999999*2^k*m^a)
    else
      cover L d m (T x) (k+1) (a+x%2) &&
      (if L < m+2^k then true
        else cover L d (m+2^k) (T (x+3^a)) (k+1) (a+(x+3^a)%2))

variable {n k a m j : ℕ}

lemma monotone (hm : 0<m) (h : m≤n) (w : Margin m k a) : Margin n k a := by
  have hn := hm.trans_le h
  unfold Margin at *
  have e : (3*n+1)*m ≤ (3*m+1)*n := by nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=m^a)
  calc
    _ = 3000000*((3*n+1)*m)^a := by rw [mul_pow];ring
    _ ≤ 3000000*((3*m+1)*n)^a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = 3000000*(3*m+1)^a*n^a := by rw [mul_pow];ring
    _ < 2999999*2^k*m^a*n^a := Nat.mul_lt_mul_of_pos_right w (by positivity)
    _ = _ := by ring

lemma branch (x a q : ℕ) :
    (x + 3^a*(2*q))%2=x%2 ∧ T (x + 3^a*(2*q))= T x + 3^(a+x%2)*q := by
  rw [show 3^a*(2*q)=2*(3^a*q) by ring]
  have e : (x+2*(3^a*q))%2=x%2 := by omega
  refine ⟨e,?_⟩
  unfold T
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one x with w|w
  · simp only [w,ite_true,add_zero]
    omega
  · simp only [w,one_ne_zero,ite_false,pow_succ]
    rw [mul_right_comm (3^a) 3 q]
    omega

lemma advance {x q : ℕ} (u : T^[k] n=x+3^a*(2*q)) (v : oddCount T n k=a) :
    T^[k+1] n=T x+3^(a+x%2)*q ∧ oddCount T n (k+1)=a+x%2 := by
  rw [Function.iterate_succ_apply',oddCount,u,v,(branch x a q).1,(branch x a q).2]
  exact ⟨rfl,rfl⟩

theorem sound {L d m x q : ℕ} (h : cover L d m x k a = true)
    (hm : 0<m) (v : n=m+2^k*q) (u : T^[k] n=x+3^a*q) (r : oddCount T n k=a)
    (f : First n j) (b : n≤L) (l : k≤j) : Margin n j (oddCount T n j) := by
  induction d generalizing m x k a q with
  | zero => simp [cover] at h
  | succ d ih =>
    rw [cover] at h
    split at h
    · next z =>
      have e : k=j := l.eq_or_lt.resolve_right fun w =>
        z.not_ge (r ▸ f.2 k w)
      subst j
      rw [r]
      exact monotone hm (by omega) (by unfold Margin;exact of_decide_eq_true h)
    next z =>
    have l' : k+1≤j := l.eq_or_lt.resolve_left (by
      intro e
      subst j
      exact z (r ▸ f.1))
    obtain ⟨p,w⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨t,ht⟩ : ∃ t, q=2*t ∨ q=1+2*t := ⟨q/2,by omega⟩
    rcases ht with ht|ht
    · rw [ht] at u v
      obtain ⟨c,e⟩ := advance u r
      apply ih p hm _ c e l'
      rw [v,pow_succ]
      ring
    · rw [ht,mul_add,mul_one,←add_assoc] at u v
      rw [ite_eq_right (by omega : ¬L<m+2^k)] at w
      obtain ⟨c,e⟩ := advance u r
      apply ih w (by positivity) _ c e l'
      rw [v,pow_succ]
      ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
theorem closed : cover 12999 106 64 64 0 0 = true := by decide +kernel

theorem small (hn : 64≤n) (v : n<13000) (f : First n k) : Margin n k (oddCount T n k) := by
  refine sound (n:=n) (q:=n-64) closed (by decide) ?_ ?_ rfl f (by omega) (Nat.zero_le k)
  · simp;omega
  · simp;omega

/-! ## Uniform separation at adjacent slopes -/

lemma lower_coord {R S : ℕ} (hs : 0<S)
    (f : (R:ℝ)*log 2 < S*log 3) (w : 3^a<2^k) : R*a<S*k := by
  have v := log_lt_log (by positivity) (show (3:ℝ)^a<2^k by exact_mod_cast w)
  rw [log_pow,log_pow] at v
  suffices (R:ℝ)*a<S*k by exact_mod_cast this
  apply lt_of_mul_lt_mul_right _ (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [mul_le_mul_of_nonneg_left f.le (Nat.cast_nonneg a),
    mul_lt_mul_of_pos_left v (show (0:ℝ)<S by positivity)]

theorem farey {P Q R S : ℕ} (det : P*S=Q*R+1) (e : R*a<S*k) (b : k<P+R) :
    P*a≤Q*k := by
  by_contra! h
  have u := Nat.mul_le_mul_left P (show R*a+1≤S*k from e)
  have v := Nat.mul_le_mul_left R (show Q*k+1≤P*a from h)
  linarith only [u,v,congrArg (fun z => z*k) det,b]

/-- The same integer coordinates work after a change of slope. -/
theorem separate {P Q R S : ℕ} {δ y : ℝ} (det : P*S=Q*R+1) (hs : 0<S)
    (f : (R:ℝ)*log 2<S*log 3) (w : 3^a<2^k) (b : k<P+R)
    (g : log 3≤y) (d : 0≤δ) (u : δ < (P:ℝ)*log 2-Q*y) :
    δ < (k:ℝ)*log 2-a*y := by
  have x := lower_coord hs f w
  have v := farey det x b
  have i : 1≤(S:ℝ)*k-R*a := by
    rw [le_sub_iff_add_le',add_comm]
    exact_mod_cast (show 1+R*a≤S*k by omega)
  have j : 0≤(Q:ℝ)*k-P*a := sub_nonneg.mpr (by exact_mod_cast v)
  have p : (P:ℝ)*S=Q*R+1 := by exact_mod_cast det
  have t : 0≤(S:ℝ)*y-R*log 2 := sub_nonneg.mpr
    (f.le.trans (mul_le_mul_of_nonneg_left g (by positivity)))
  refine u.trans_le ?_
  calc
    _ ≤ ((S:ℝ)*k-R*a)*(P*log 2-Q*y) :=
      le_mul_of_one_le_left (d.trans u.le) i
    _ ≤ _ + ((Q:ℝ)*k-P*a)*(S*y-R*log 2) := le_add_of_nonneg_right (mul_nonneg j t)
    _ = _ := by linear_combination (k*log 2-a*y)*p

def Safe (n k a : ℕ) : Prop :=
  1/2999999 < (k:ℝ)*log 2-a*(log 3+1/(3*n))

theorem safe {P Q R S M : ℕ} (det : P*S=Q*R+1) (hs : 0<S)
    (f : (R:ℝ)*log 2<S*log 3) (w : 3^a<2^k) (b : k<P+R)
    (p : 0<M) (v : M≤n) (u : Safe M P Q) : Safe n k a := by
  have e := separate det hs f w b (le_add_of_nonneg_right (by positivity)) (by norm_num) u
  unfold Safe
  refine e.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add_right ?_ _) (by positivity)) _)
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem margin_of_safe (hn : 0<n) (w : Safe n k a) : Margin n k a := by
  have p : (0:ℝ)<n := by positivity
  have t := log_le_sub_one_of_pos (show (0:ℝ)<3000000/2999999 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at t
  have u := log_le_sub_one_of_pos (show (0:ℝ)<(3*n+1)/(3*n) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) p.ne',
    show (3*(n:ℝ)+1)/(3*n)-1=1/(3*n) by field_simp;ring] at u
  unfold Safe at w
  suffices 3000000*(3*(n:ℝ)+1)^a < 2999999*2^k*n^a by unfold Margin;exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  linarith only [w,t,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg a)]

set_option maxRecDepth 4096 in
theorem logs :
    (6931471805599453094 : ℝ)/10^19 < log 2 ∧
    log 2 < 6931471805599453095/10^19 ∧
    (10986122886681096913 : ℝ)/10^19 < log 3 ∧
    log 3 < 10986122886681096914/10^19 := by
  have hl := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 13
  have hu := Real.log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 16
  have hl' := Real.sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 10
  have hu' := Real.log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu hl' hu'
  have h₁ : log ((4:ℝ)/3) = 2*log 2-log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have h₂ : log ((9:ℝ)/8) = 2*log 3-3*log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9:ℝ)=3^2 by norm_num,
      show (8:ℝ)=2^3 by norm_num,Real.log_pow,Real.log_pow]
    norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hu,hl',hu',h₁,h₂]

lemma short (h : 2≤n) (v : n≤1500000000) (f : First n k) : k≤400 := by
  obtain ⟨j,hj,u⟩ := S0022Aux.drops_1500000000_400 n h v
  by_contra! hk
  have r := Nat.mul_le_mul_right n (f.2 j (by omega))
  exact (Nat.mul_lt_mul_of_pos_left u (by positivity : 0<2^j)).not_ge
    (r.trans (pow_oddCount_mul_le n j))

theorem main (hn : 64≤n) (hk : k<125743) (f : First n k) :
    Margin n k (oddCount T n k) := by
  by_cases sm : n<13000
  · exact small hn sm f
  obtain ⟨l,u,r,v⟩ := logs
  apply margin_of_safe (by omega)
  by_cases c : n≤1500000000
  · have h := short (by omega) c f
    refine safe (P:=317) (Q:=200) (R:=84) (S:=53) (M:=13000)
      (by decide) (by decide) ?_ f.1 (by omega) (by decide) (by omega) ?_
    · push_cast;linarith only [u,r]
    unfold Safe
    push_cast
    linarith only [l,v]
  refine safe (P:=75235) (Q:=47468) (R:=50508) (S:=31867) (M:=1500000000)
    (by decide) (by decide) ?_ f.1 (by omega) (by decide) (by omega) ?_
  · push_cast;linarith only [u,r]
  unfold Safe
  push_cast
  linarith only [l,v]

end Collatz.P.S0246Aux

open Collatz.P.S0246Aux in
theorem Collatz.P.S0246 : Collatz.S.S0246 := by
  intro n k hn hk w g
  have e := main (n:=n) (k:=k) hn (by omega) ⟨w,g⟩
  unfold Margin at e
  rw [mul_assoc] at e
  omega
