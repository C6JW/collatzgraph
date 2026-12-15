import Collatz.P.S0336
import Collatz.S.S0334
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
noncomputable section
section
namespace Collatz.P.S0334Reduction
open Collatz Finset BigOperators Real Function
def vecHeight {n : ℕ} (x : Fin n → ℤ) : ℕ := univ.sup fun i => (x i).natAbs
def padicAbs (p : ℕ) (z : ℤ) : ℝ :=
 if z = 0 then 0 else (p : ℝ) ^ (-((z.natAbs.factorization p : ℕ) : ℤ))
def PAdicSubspaceTheorem : Prop :=
 ∀ (n : ℕ), 2 ≤ n →
 ∀ (Linf L2 L3 : Matrix (Fin n) (Fin n) ℤ),
  Linf.det ≠ 0 → L2.det ≠ 0 → L3.det ≠ 0 →
 ∀ (ε : ℝ), 0 < ε →
 ∃ (H : Finset (Fin n → ℤ)),
  (∀ a ∈ H, a ≠ 0) ∧
  ∀ (x : Fin n → ℤ), x ≠ 0 →
   (∀ i, Linf.mulVec x i ≠ 0) →
   (∀ i, L2.mulVec x i ≠ 0) →
   (∀ i, L3.mulVec x i ≠ 0) →
   (∏ i : Fin n, |(Linf.mulVec x i : ℝ)| *
    padicAbs 2 (L2.mulVec x i) *
    padicAbs 3 (L3.mulVec x i)) < (vecHeight x : ℝ) ^ (-ε) →
   ∃ a ∈ H, ∑ i : Fin n, a i * x i = 0
local notation "pA" => padicAbs
local notation "lg" => logb 2
local macro "o" : tactic => `(tactic| omega)
local macro "P" : tactic => `(tactic| positivity)
local macro "N" : tactic => `(tactic| norm_num)
local macro "L" : tactic => `(tactic| linarith)
local macro "R" : tactic => `(tactic| ring)
local macro "C" : tactic => `(tactic| push_cast)
local macro "G" : tactic => `(tactic| gcongr)
local macro "E" t:term : tactic => `(tactic| exact_mod_cast $t)
local notation "mL" => mul_le_mul_of_nonneg_left
local notation "mR" => mul_le_mul_of_nonneg_right
local notation "nL" => Nat.mul_le_mul_left
local notation "rP" => rpow_pos_of_pos
local notation "iN" => Int.natAbs_natCast
local notation "sC" => sum_congr rfl
local notation "p2" => Nat.prime_two
local notation "p3" => Nat.prime_three
local notation "lL" => logb_le_logb_of_le (b:=2)
local notation "l1" => logb_self_eq_one
local notation "iS" => iterate_succ_apply'
local notation "iA" => Int.natAbs_pos.mpr
local notation "pR" => Nat.pow_le_pow_right
local notation "nR" => Nat.mul_le_mul_right
local notation "sCS" => Fin.sum_univ_castSucc
local notation "pw" => pow_add
local notation "zN" => zpow_neg
local notation "zC" => zpow_natCast
local notation "oV" => Matrix.one_mulVec
local macro "D" : tactic => `(tactic| decide)
local macro "IF" : tactic => `(tactic| split_ifs)
local notation "oC" => oddCount
local notation "mE" => mem_erase.mp
local notation "qR" => pow_le_pow_right₀
local notation "sU" => Fin.sum_univ_succ
abbrev pf {n:ℕ} (A B C:Matrix (Fin n) (Fin n) ℤ) (v:Fin n->ℤ) (i:Fin n):ℝ:=|(A.mulVec v i:ℝ)| * pA 2 (B.mulVec v i)*pA 3 (C.mulVec v i)
lemma a0 (p:ℕ) (z:ℤ):0<=pA p z:=by unfold padicAbs;IF;exact le_rfl;P
lemma aN (p:ℕ) (z:ℤ):pA p (-z)=pA p z:=by unfold padicAbs;simp [Int.natAbs_neg]
lemma a1 {p:ℕ} (h:1<=p) (z:ℤ):pA p z<=1:=by unfold padicAbs;IF;N;rw [zN,zC];exact inv_le_one_of_one_le₀ (one_le_pow₀ (by E h))
lemma aM {p:ℕ} (hp:p.Prime) (a b:ℤ):pA p (a*b)=pA p a*pA p b:=by
 unfold padicAbs;by_cases ha:a=0;· simp [ha]
 by_cases hb:b=0;· simp [hb]
 simp only [mul_ne_zero ha hb,ha,hb,↓reduceIte]
 have f:(a*b).natAbs.factorization p=a.natAbs.factorization p+b.natAbs.factorization p:=by rw [Int.natAbs_mul,Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)];rfl
 rw [f,Nat.cast_add,neg_add,zpow_add₀ (by E hp.ne_zero)]
lemma aD {p k:ℕ} (hp:p.Prime) {z:ℤ} (hz:z≠0) (hd:p^k∣z.natAbs):pA p z<=(p:ℝ)^(-(k:ℤ)):=by
 unfold padicAbs;simp only [hz,↓reduceIte];rw [zN,zN,zC,zC]
 exact inv_anti₀ (by E pow_pos hp.pos k) (qR (by E hp.one_le) ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mp hd))
lemma u23 (p q:ℕ):pA 2 ((2^p*3^q:ℕ):ℤ)=(2:ℝ)^(-(p:ℤ))/\pA 3 ((2^p*3^q:ℕ):ℤ)=(3:ℝ)^(-(q:ℤ)):=by
 have f (r:ℕ):(2^p*3^q).factorization r=(if 2=r then p else 0)+(if 3=r then q else 0):=by
  rw [Nat.factorization_mul (by P) (by P),Finsupp.add_apply,Nat.Prime.factorization_pow p2,Nat.Prime.factorization_pow p3];simp [Finsupp.single_apply]
 constructor <;> (unfold padicAbs;simp only [(by P:((2^p*3^q:ℕ):ℤ)≠0),↓reduceIte,iN,f];simp)
lemma u1 (p q:ℕ):|((2^p*3^q:ℕ):ℝ)| * pA 2 ((2^p*3^q:ℕ):ℤ)*pA 3 ((2^p*3^q:ℕ):ℤ)=1:=by rw [(u23 p q).1,(u23 p q).2,abs_of_nonneg (by P)];C;rw [zN,zN,zC,zC];field_simp
lemma pz (a:ℝ) (h:a≠0) (k:ℕ):a^k*a^(-(k:ℤ))=1:=by rw [zN,zC,mul_inv_cancel₀ (pow_ne_zero k h)]
lemma aU (c:ℤ) (p q:ℕ):|((-(c*((2^p*3^q:ℕ):ℤ)):ℤ):ℝ)| = ↑c.natAbs*((2^p*3^q:ℕ):ℝ):=by
 C;rw [abs_neg,abs_mul,abs_of_nonneg (by P:(0:ℝ)<=2^p*3^q),<- Int.cast_abs,<- Int.natCast_natAbs,Int.cast_natCast]
lemma p2s {p A r:ℕ} (h:p+r<=A):(2:ℝ)^p*(2:ℝ)^(-(A:ℤ))<=(2:ℝ)^(-(r:ℤ)):=by
 rw [zN,zN,zC,zC,<- div_eq_mul_inv,div_le_iff₀ (by P),<- div_eq_inv_mul,le_div_iff₀ (by P),<- pw];exact qR (by N) h
lemma fR {M r:ℕ} {c ε:ℝ} (hM:1<=M) (hc:(M:ℝ)^(-ε)<=c*(2:ℝ)^(-(r:ℤ))):(2:ℝ)^r<=c*(M:ℝ)^ε:=by
 have h:(0:ℝ)<M:=by E hM
 rw [rpow_neg h.le,zN,zC] at hc
 have:=mR (mL hc (by P:(0:ℝ)<=(2:ℝ)^r)) (rP h ε).le
 field_simp [(rP h ε).ne',(by P:(0:ℝ)<2^r).ne'] at this;rwa [mul_comm] at this
lemma rV {n M:ℕ} {v:Fin n->ℤ} {ε:ℝ} (hv:v≠0) (hH:vecHeight v<=M) (hε:0<ε):(M:ℝ)^(-ε)<=(vecHeight v:ℝ)^(-ε):=by
 have p:(0:ℝ)<vecHeight v:=by
  have ⟨i,hi⟩:∃ i,v i≠0:=by by_contra g;push Not at g;exact hv (funext g)
  E lt_of_lt_of_le (iA hi) (le_sup (f:=λ j=>(v j).natAbs) (mem_univ i))
 rw [rpow_neg (by P),rpow_neg p.le];exact inv_anti₀ (rP p ε) (rpow_le_rpow p.le (by E hH) hε.le)
def rR (n:ℕ) (r:Fin n) (w:Fin n->ℤ):Matrix (Fin n) (Fin n) ℤ:=λ i j=>if i=r then w j else if i=j then 1 else 0
lemma rH {n:ℕ} (r:Fin n) (w v:Fin n->ℤ):(rR n r w).mulVec v r=∑ j,w j*v j:=by simp [Matrix.mulVec,dotProduct,rR]
lemma rN {n:ℕ} (r:Fin n) (w v:Fin n->ℤ) {i:Fin n} (h:i≠r):(rR n r w).mulVec v i=v i:=by
 simp only [Matrix.mulVec,dotProduct,rR,h,↓reduceIte];rw [sum_eq_single i];· simp
 · intro j _ g;simp [g.symm]
 · simp
lemma dR (n:ℕ) (r:Fin n) (w:Fin n->ℤ):(rR n r w).det=w r:=by
 rw [Matrix.det_apply',sum_eq_single 1]
 · simp;rw [prod_eq_single r];· simp [rR]
   · intro i _ h;simp [rR,h]
   · simp
 · intro σ _ hσ
   have ⟨i,h1,h2⟩:∃ i,σ i≠r/\σ i≠i:=by
    by_contra h;push Not at h;apply hσ;apply Equiv.ext;intro i;simp only [Equiv.Perm.coe_one,id_eq]
    by_cases g:σ i=r
    · by_contra e;have s:=h (σ.symm i) (by rw [Equiv.apply_symm_apply];intro q;exact e (g.trans q.symm));rw [Equiv.apply_symm_apply] at s;exact e (by simpa using congrArg σ s)
    · exact h i g
   rw [prod_eq_zero (f:=λ j=>rR n r w (σ j) j) (mem_univ i) (by simp [rR,h1,h2]),mul_zero]
 · simp
abbrev nS {k:ℕ} (β:Fin k->ℤ):=univ.filter λ i=>β i≠0
lemma cF {n:ℕ} (β:Fin n->ℤ) (k:Fin n) (h:β k=0):(nS β).card<n:=by
 have:=card_le_card (subset_erase.mpr ⟨subset_univ _,show k∉nS β by simp [h]⟩)
 rw [card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin] at this;have:=k.isLt;o
lemma mF {α:Type*} (H:Finset α) (c:ℝ) (f:∀ a∈H,ℝ) (hf:∀ a (h:a∈H),0<f a h):∃ C,c<=C/\∀ a (h:a∈H),f a h<=C:=
 ⟨max c (H.attach.sum λ a=>f a.1 a.2),le_max_left _ _,λ a ha=>(single_le_sum (λ b _=>(hf b.1 b.2).le) (mem_attach H ⟨a,ha⟩)).trans (le_max_right _ _)⟩
abbrev eqF {α:Type*} [DecidableEq α] (S:Finset α):=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
lemma eS {α:Type*} [DecidableEq α] (S:Finset α) (f:α->ℤ):∑ j:Fin S.card,f (eqF S j).1=∑ i∈S,f i:=by
 rw [Equiv.sum_comp _ (λ s:S=>f s.1),sum_coe_sort S f]
lemma bB {X A r p q k M:ℕ} {a c:ℤ} {ε:ℝ} (h2:2^A∣X) (hp:p+r<=A) (hc:c≠0) (hk:0<k) (hM:1<=M) (hε:0<ε) (he:a*↑X+c*↑(2^p*3^q*k)=0):(2:ℝ)^r<=↑c.natAbs*↑k*(M:ℝ)^ε:=by
 have ⟨t,ht⟩:=h2
 have dZ:((2^A:ℕ):ℤ)∣c*↑(2^p*3^q*k):=⟨-a*↑t,by have hX:(X:ℤ)=((2^A:ℕ):ℤ)*↑t:=(by E ht);have:c*↑(2^p*3^q*k)=-(a*↑X):=(by L);rw [this,hX];R⟩
 have dN:2^p*2^(A-p)∣2^p*(c.natAbs*k*3^q):=by rw [<- pw,Nat.add_sub_of_le (by o)];have:=Int.natAbs_dvd_natAbs.mpr dZ;rw [Int.natAbs_mul,iN,iN] at this;simpa [mul_comm,mul_left_comm,mul_assoc] using this
 have:(2:ℝ)^r<=↑c.natAbs*↑k:=by E (pR (by D) (by o:r<=A-p)).trans (Nat.le_of_dvd (mul_pos (iA hc) hk) (((by D:Nat.Coprime 2 3).pow (A-p) q).dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by P:0<2^p)).mp dN)))
 have:(1:ℝ)<=(M:ℝ)^ε:=one_le_rpow (by E hM) hε.le;nlinarith [show (0:ℝ)<=↑c.natAbs*↑k by P]
def U (A r w:ℕ):Prop:=∃ p q:ℕ,w=2^p*3^q/\p+r<=A
structure XD (b:Bool) (n:ℕ) where
 x:Fin (n+1)->ℕ
 c₀:ℕ
 A:ℕ
 D:ℕ
 r:ℕ
 M:ℕ
 hp:∀ i,0<x i
 hM:1<=M
 hL:∀ i,x i<=M
 h2:2^A∣x 0
 hY:b=true->∀ h1:1<n+1,x ⟨1,h1⟩=3^D*c₀
 hc:0<c₀
 hr:r<=A
 hu:∀ i:Fin (n+1),i.1≠0->(b=true->i.1≠1)->U A r (x i)
lemma rx {n:ℕ} (β:Fin (n+1)->ℤ) (h0:β 0≠0) (hc:(nS β).card<n+1) (b:Bool):
  ∃ (n':ℕ) (b':Bool) (f:Fin (n'+1)->Fin (n+1)),n'<n/\(∀ i,β (f i)≠0)/\f 0=0/\
    (b'=true->∀ h1':1<n'+1,b=true/\∃ h1:1<n+1,f ⟨1,h1'⟩=⟨1,h1⟩)/\
    (∀ i:Fin (n'+1),i.1≠0->(b'=true->i.1≠1)->(f i).1≠0/\(b=true->(f i).1≠1))/\
    ∀ x:Fin (n+1)->ℕ,∑ i,β (f i)*↑(x (f i))=∑ i,β i*↑(x i):=by
 have s0:(0:Fin (n+1))∈nS β:=by simp [h0]
 have hs:∀ x:Fin (n+1)->ℕ,∑ i∈nS β,β i*↑(x i)=∑ i,β i*↑(x i):=λ x=>sum_subset (subset_univ _) λ i _ g=>by simp only [nS,mem_filter,mem_univ,true_and,not_not] at g;simp [g]
 by_cases h1c:b=true/\∃ h1:1<n+1,β ⟨1,h1⟩≠0
 · have ⟨hb,h1,b1⟩:=h1c;set j:Fin (n+1):=⟨1,h1⟩
   have j0:j≠0:=by simp [j,Fin.ext_iff]
   have s1:j∈(nS β).erase 0:=mem_erase.mpr ⟨j0,by simp [b1]⟩
   set S:=((nS β).erase 0).erase j
   have hC:S.card+2=(nS β).card:=by rw [card_erase_of_mem s1,card_erase_of_mem s0];have:=one_lt_card.mpr ⟨0,s0,j,by simp [b1],j0.symm⟩;o
   let f:Fin (S.card+2)->Fin (n+1):=λ i=>if h:i.1=0 then 0 else if h':i.1=1 then j else (eqF S ⟨i.1-2,by o⟩).1
   refine ⟨S.card+1,true,f,by o,λ i=>?_,by simp [f],λ _ _=>⟨hb,h1,by simp [f,j]⟩,λ i g0 g1=>?_,λ x=>?_⟩
   · dsimp [f];IF
     · exact h0
     · exact b1
     · exact (mem_filter.mp (mE (mE (eqF S _).2).2).2).2
   · have g1':i.1≠1:=g1 rfl;dsimp [f];simp only [g0,g1',↓reduceDIte];have m:=(eqF S ⟨i.1-2,by o⟩).2
     exact ⟨λ h=>(mE (mE m).2).1 (Fin.ext h),λ _ h=>(mE m).1 (Fin.ext h)⟩
   · rw [sU,sU,<- hs x,<- add_sum_erase _ _ s0,<- add_sum_erase _ _ s1,<- eS S (λ i=>β i*↑(x i))];simp [f,j]
 · set S:=(nS β).erase 0
   have hC:S.card+1=(nS β).card:=by rw [card_erase_of_mem s0];have:=card_pos.mpr ⟨0,s0⟩;o
   let f:Fin (S.card+1)->Fin (n+1):=λ i=>if h:i.1=0 then 0 else (eqF S ⟨i.1-1,by o⟩).1
   refine ⟨S.card,false,f,by o,λ i=>?_,by simp [f],(λ h _=>by cases h),λ i g0 _=>?_,λ x=>?_⟩
   · dsimp [f];IF
     · exact h0
     · exact (mem_filter.mp (mE (eqF S _).2).2).2
   · dsimp [f];simp only [g0,↓reduceDIte];have m:=(eqF S ⟨i.1-1,by o⟩).2
     refine ⟨λ h=>(mE m).1 (Fin.ext h),λ hb h1=>h1c ⟨hb,by have:=(eqF S ⟨i.1-1,by o⟩).1.isLt;o,?_⟩⟩
     have:=(mem_filter.mp (mE m).2).2;convert this using 2;exact Fin.ext h1.symm
   · rw [sU,<- hs x,<- add_sum_erase _ _ s0,<- eS S (λ i=>β i*↑(x i))];simp [f]
lemma xB (S:PAdicSubspaceTheorem):∀ n (b:Bool) (c:Fin (n+1)->ℤ),(∀ i,c i≠0)->∀ ε:ℝ,0<ε->
  ∃ C:ℝ,0<C/\∀ d:XD b n,∑ i,c i*↑(d.x i)=0->(2:ℝ)^d.r<=C*(d.M:ℝ)^ε\/(2:ℝ)^d.A<=C*↑d.c₀*(d.M:ℝ)^ε:=by
 intro n;induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro b c hc ε hε;rcases n with _ | _ | n
  · refine ⟨1,by N,λ d e=>False.elim ?_⟩;rw [Fin.sum_univ_one] at e;have:=d.hp 0;exact absurd ((mul_eq_zero.mp e).resolve_left (hc 0)) (by P)
  · refine ⟨↑(c 1).natAbs,by E iA (hc 1),λ d e=>?_⟩;rw [Fin.sum_univ_two] at e
    cases b
    · have ⟨p,q,w,h⟩:=d.hu 1 (by D) (λ h=>by cases h);exact Or.inl (by simpa using bB d.h2 h (hc 1) Nat.one_pos d.hM hε (by simpa [w] using e))
    · have Y:d.x 1=3^d.D*d.c₀:=d.hY rfl (by o);exact Or.inr (bB (p:=0) d.h2 (by o) (hc 1) d.hc d.hM hε (by simpa [Y,pow_zero,one_mul] using e))
  · let m:=n+2;let lI:Fin (m+1):=Fin.last m;let w:Fin m->ℤ:=λ j=>c j.castSucc;let i0:Fin m:=⟨0,by o⟩;let i1:Fin m:=⟨1,by o⟩
    let L:=rR m i0 w;let L2:=if b then rR m i1 w else 1
    have d1:L.det≠0:=by rw [dR];exact hc 0
    have d2:L2.det≠0:=by
     dsimp [L2];IF
     · rw [dR];exact hc ⟨1,by o⟩
     · simp
    have ⟨H,H0,Hc⟩:=S m (by o) L L2 L d1 d2 d1 ε hε
    have Hb:∀ a∈H,∃ Ca:ℝ,0<Ca/\∀ d:XD b m,∑ i,c i*↑(d.x i)=0->∑ j:Fin m,a j*↑(d.x j.castSucc)=0->
      (2:ℝ)^d.r<=Ca*(d.M:ℝ)^ε\/(2:ℝ)^d.A<=Ca*↑d.c₀*(d.M:ℝ)^ε:=by
     intro a ha;let a':Fin (m+1)->ℤ:=λ i=>if h:i.1<m then a ⟨i.1,h⟩ else 0
     have hs:∃ β:Fin (m+1)->ℤ,β 0≠0/\(nS β).card<m+1/\∀ x:Fin (m+1)->ℕ,∑ i,c i*↑(x i)=0->∑ i,a' i*↑(x i)=0->∑ i,β i*↑(x i)=0:=by
      by_cases g:a' 0≠0
      · exact ⟨a',g,cF a' lI (by simp [a',lI]),λ _ _ h=>h⟩
      · push Not at g
        have ⟨k,hk⟩:∃ k:Fin (m+1),a' k≠0:=by by_contra q;push Not at q;apply H0 a ha;ext j;have:=q j.castSucc;simpa [a',j.isLt] using this
        refine ⟨λ i=>a' k*c i-c k*a' i,by dsimp;rw [g,mul_zero,sub_zero];exact mul_ne_zero hk (hc 0),cF _ k (by R),λ x h1 h2=>by simp_rw [sub_mul,mul_assoc];rw [sum_sub_distrib,<- mul_sum,<- mul_sum,h1,h2];R⟩
     have ⟨β,b0,bc,bs⟩:=hs;have ⟨n',b',f,hn,fn,f0,f1,fu,fs⟩:=rx β b0 bc b
     have ⟨Ca,Cp,hCa⟩:=ih n' hn b' (λ i=>β (f i)) fn ε hε
     refine ⟨Ca,Cp,λ d h1 h2=>hCa ⟨λ i=>d.x (f i),d.c₀,d.A,d.D,d.r,d.M,λ _=>d.hp _,d.hM,λ _=>d.hL _,
       by rw [f0];exact d.h2,λ hb' h1'=>by have ⟨hb,h1,e⟩:=f1 hb' h1';rw [e];exact d.hY hb h1,d.hc,d.hr,
       λ i g0 g1=>d.hu (f i) (fu i g0 g1).1 (fu i g0 g1).2⟩ (by rw [fs];exact bs d.x h1 (by rw [sCS];simpa [a',Fin.isLt] using h2))⟩
    choose fC fp fc using Hb;let C0:ℝ:=↑(c lI).natAbs;have cp:0<C0:=by dsimp [C0];E iA (hc lI)
    have ⟨Cm,cl,fl⟩:=mF H C0 fC fp;refine ⟨Cm,lt_of_lt_of_le cp cl,λ d he=>?_⟩
    let v:Fin m->ℤ:=λ j=>↑(d.x j.castSucc)
    have vp (i:Fin m):v i≠0:=by have:=d.hp i.castSucc;dsimp [v];P
    have vn:v≠0:=λ h=>vp i0 (congrFun h i0)
    have rv:∑ j,w j*v j=-(c lI*↑(d.x lI)):=by rw [sCS] at he;dsimp [w,v,lI];L
    have L0:L.mulVec v i0=-(c lI*↑(d.x lI)):=by rw [rH,rv]
    have ln:-(c lI*↑(d.x lI))≠0:=neg_ne_zero.mpr (mul_ne_zero (hc lI) (by have:=d.hp lI;P))
    have v1:∀ i,L.mulVec v i≠0:=λ i=>by
     rcases eq_or_ne i i0 with rfl|hi
     · rwa [L0]
     · rw [rN _ _ _ hi];exact vp i
    have v2:∀ i,L2.mulVec v i≠0:=λ i=>by
     dsimp [L2];IF
     · rcases eq_or_ne i i1 with rfl|hi
       · rwa [rH,rv]
       · rw [rN _ _ _ hi];exact vp i
     · rw [oV];exact vp i
    have hH:vecHeight v<=d.M:=Finset.sup_le λ j _=>by simpa [v] using d.hL j.castSucc
    by_cases hlt:(∏ i,pf L L2 L v i)<(vecHeight v:ℝ)^(-ε)
    · have ⟨a,ha,has⟩:=Hc v vn v1 v2 v1 hlt
      rcases fc a ha d he has with h1 | h2
      · exact Or.inl (h1.trans (mR (fl a ha) (by P)))
      · exact Or.inr (h2.trans (mR (mR (fl a ha) (by P)) (by P)))
    · push Not at hlt;have ⟨p,q,wl,hpA⟩:=d.hu lI (by dsimp [lI];o) (λ _=>by dsimp [lI];o)
      set cL:=c lI;set x0:=d.x 0;set tA:=(2:ℝ)^(-(d.A:ℤ));set tq:=(3:ℝ)^(-(q:ℤ))
      have X2:pA 2 ↑x0<=tA:=by simpa [tA] using aD p2 (z:=↑x0) (by have:=d.hp 0;P) (by simpa using d.h2)
      have α3:=a1 (p:=3) (by D) cL;have:=a0 3 cL;have:=a0 2 ↑x0
      let pq:ℝ:=((2^p*3^q:ℕ):ℝ);have pqp:0<=pq:=by P
      have hF:=λ {c':ℝ} {r':ℕ} (pl:(∏ i,pf L L2 L v i)<=c'*(2:ℝ)^(-(r':ℤ)))=>fR d.hM ((rV vn hH hε).trans (hlt.trans pl))
      cases b
      · left;have pl:(∏ i,pf L L2 L v i)<=C0*(2:ℝ)^(-(d.r:ℤ)):=by
         rw [<- mul_prod_erase univ _ (mem_univ i0)]
         have hr:∏ i∈univ.erase i0,pf L L2 L v i=1:=prod_eq_one λ i hi=>by
          have g:i≠i0:=(mE hi).1;dsimp [pf,L2];rw [rN _ _ _ g,oV]
          have ⟨p',q',hw,_⟩:=d.hu i.castSucc (λ h=>g (Fin.ext h)) (λ h=>by cases h);dsimp [v];rw [hw];E u1 p' q'
         rw [hr,mul_one];dsimp [pf,L2];rw [L0,oV];dsimp [v];rw [aN,aM p3,wl,(u23 p q).2,aU]
         calc C0*pq*pA 2 ↑x0*(pA 3 cL*tq)
           <=C0*pq*tA*(1*tq):=by G
          _=C0*((2:ℝ)^p*tA)*((3:ℝ)^q*tq):=by dsimp [pq];C;R
          _=C0*((2:ℝ)^p*tA):=by rw [pz 3 (by N),mul_one]
          _<=C0*(2:ℝ)^(-(d.r:ℤ)):=mL (p2s hpA) cp.le
        exact (hF pl).trans (mR cl (rP (by E d.hM) ε).le)
      · right;have pl:(∏ i,pf L L2 L v i)<=C0*↑d.c₀*tA:=by
         have h01:i0≠i1:=by simp [i0,i1]
         rw [<- mul_prod_erase univ _ (mem_univ i0),<- mul_prod_erase (univ.erase _) _ (mem_erase.mpr ⟨h01.symm,mem_univ _⟩)]
         have hr:∏ i∈(univ.erase i0).erase i1,pf L L2 L v i=1:=prod_eq_one λ i hi=>by
          have g1:i≠i1:=(mE hi).1;have g0:i≠i0:=(mE (mE hi).2).1
          dsimp [pf,L2];rw [rN _ _ _ g0,rN _ _ _ g1]
          have ⟨p',q',hw,_⟩:=d.hu i.castSucc (λ h=>g0 (Fin.ext h)) (λ _ h=>g1 (Fin.ext h));dsimp [v];rw [hw];E u1 p' q'
         have L1:L2.mulVec v i1=-(cL*↑(d.x lI)):=by dsimp [L2];rw [rH,rv]
         set y1:=d.x i1.castSucc;have hY:y1=3^d.D*d.c₀:=d.hY rfl (by o)
         rw [hr,mul_one];dsimp [pf];rw [L0,L1];dsimp [L2];rw [rN _ _ _ h01,rN _ _ _ h01.symm]
         dsimp [v];rw [aN,aM p3,aN,aM p2,wl,(u23 p q).1,(u23 p q).2,aU]
         rw [show |((y1:ℤ):ℝ)|=3^d.D*↑d.c₀ by rw [Int.cast_natCast,abs_of_nonneg (by P),hY];C;rfl]
         set tp:=(2:ℝ)^(-(p:ℤ));set tD:=(3:ℝ)^(-(d.D:ℤ))
         have Y3:pA 3 ↑y1<=tD:=by simpa [tD] using aD p3 (z:=↑y1) (by have:=d.hp i1.castSucc;P) (by rw [hY,iN];exact dvd_mul_right _ _)
         have α2:=a1 (p:=2) (by D) cL;have:=a0 2 cL;have:=a0 3 ↑y1
         calc (C0*pq*pA 2 ↑x0*(pA 3 cL*tq))*((3:ℝ)^d.D*↑d.c₀*(pA 2 cL*tp)*pA 3 ↑y1)
           <=(C0*pq*tA*(1*tq))*((3:ℝ)^d.D*↑d.c₀*(1*tp)*tD):=by G
          _=C0*↑d.c₀*tA*((2:ℝ)^p*tp)*((3:ℝ)^q*tq)*((3:ℝ)^d.D*tD):=by dsimp [pq];C;R
          _=C0*↑d.c₀*tA:=by rw [pz 2 (by N),pz 3 (by N),pz 3 (by N)];R
        exact (hF pl).trans (mR (mR cl (by P)) (rP (by E d.hM) ε).le)
lemma l0 (x:ℕ):0<=lg ((x:ℝ)+1):=logb_nonneg (by N) (by E (show 1<=x+1 by o))
lemma lG {x:ℕ} (h:x%2=1):1<=lg ((x:ℝ)+1):=by have g:=lL (by N) (by N) (show (2:ℝ)<=(x:ℝ)+1 by E (show 2<=x+1 by o));rwa [l1 (by N)] at g
lemma lP {k:ℕ} {a:ℝ} (h:(2:ℝ)^k<=a):(k:ℝ)<=lg a:=by have g:=lL (by N) (by P) h;rwa [logb_pow,l1 (by N),mul_one] at g
lemma lM {k M:ℕ} {a ε:ℝ} (ha:0<a) (hM:1<=M) (h:(2:ℝ)^k<=a*(M:ℝ)^ε):(k:ℝ)<=lg a+ε*lg (M:ℝ):=by
 have g:=lP h;rwa [logb_mul ha.ne' (rP (by E hM) ε).ne',logb_rpow_eq_mul_logb_of_pos (by E hM)] at g
lemma v2 {N:ℕ} (hN:0<N) (he:N%2=0):1<=N.factorization 2/\(N/2^N.factorization 2)%2=1/\N=2^N.factorization 2*(N/2^N.factorization 2):=by
 have m:=Nat.mul_div_cancel' (Nat.ordProj_dvd N 2)
 refine ⟨(Nat.Prime.pow_dvd_iff_le_factorization p2 hN.ne').mp (by simp;o),?_,m.symm⟩
 by_contra h;have ⟨t,ht⟩:2∣N/2^N.factorization 2:=by o
 have:=(Nat.Prime.pow_dvd_iff_le_factorization p2 hN.ne').mp ⟨t,by rw [<- m,ht,pow_succ];R⟩;o
def O (x:ℕ):ℕ:=(x+1).factorization 2
def J (x:ℕ):ℕ:=(x+1)/2^O x
def I (x:ℕ):ℕ:=(3^O x*J x-1).factorization 2
def Z (x:ℕ):ℕ:=(3^O x*J x-1)/2^I x
lemma sO {x:ℕ} (h:x%2=1):1<=O x/\J x%2=1/\x+1=2^O x*J x:=v2 (by o) (by o)
lemma sE {x:ℕ} (h:x%2=1):1<=I x/\Z x%2=1/\3^O x*J x=2^I x*Z x+1:=by
 have ⟨r1,c,_⟩:=sO h
 have:3<=3^O x*J x:=(show 3=3*1 by rfl).trans_le (Nat.mul_le_mul ((show 3=3^1 by N).trans_le (pR (by D) r1)) (by o))
 have:(3^O x*J x)%2=1:=by rw [Nat.mul_mod,Nat.pow_mod];norm_num [c]
 have ⟨h1,h2,h3⟩:=v2 (N:=3^O x*J x-1) (by o) (by o);exact ⟨h1,h2,by dsimp [I,Z];o⟩
def Q (x:ℕ):ℕ->ℕ| 0=>0| t+1=>Q x t+O (Z^[t] x)
def V (x:ℕ):ℕ->ℕ| 0=>0| t+1=>V x t+I (Z^[t] x)
lemma Rm (x:ℕ) {a b:ℕ} (h:a<=b):Q x a<=Q x b:=by induction h with | refl=>exact le_rfl | step _ ih=>rw [Q];o
lemma Em (x:ℕ) {a b:ℕ} (h:a<=b):V x a<=V x b:=by induction h with | refl=>exact le_rfl | step _ ih=>rw [V];o
lemma oB (x:ℕ) {t:ℕ} (h:1<=t):O x<=Q x t:=(show O x=Q x 1 by simp [Q]).trans_le (Rm x h)
lemma nD {x:ℕ} (h:x%2=1) (t:ℕ):(Z^[t] x)%2=1:=by induction t with | zero=>exact h | succ t ih=>rw [iS];exact (sE ih).2.1
abbrev e0 (x a b:ℕ):ℕ:=V x a+(Q x b-O x)
lemma bG {x:ℕ} (h:x%2=1):∀ B,2^(V x B+Q x B)*(Z^[B] x+1)<=2^B*3^Q x B*(x+1):=by
 intro B;induction B with | zero=>simp [V,Q] | succ B ih =>
  set y:=Z^[B] x;have hy:=nD h B;have ⟨_,_,ys⟩:=sO hy;have ⟨_,yo,es⟩:=sE hy
  have h1:2^I y*(Z y+1)<=2*(3^O y*J y):=by have:=nL (2^I y) (show Z y+1<=2*Z y by dsimp [y];o);dsimp [y] at *;L
  have hs:2^(I y+O y)*(Z y+1)<=2*3^O y*(y+1):=by rw [pw,mul_comm (2^I y),mul_assoc];exact (nL _ h1).trans_eq (by rw [ys];R)
  rw [iS,V,Q,show V x B+I y+(Q x B+O y)=V x B+Q x B+(I y+O y) by o,pw,mul_assoc]
  exact (nL _ hs).trans ((by R:2^(V x B+Q x B)*(2*3^O y*(y+1))=2*3^O y*(2^(V x B+Q x B)*(y+1))).trans_le ((nL _ ih).trans_eq (by rw [pow_succ,pw];R)))
lemma nL' {x:ℕ} (h:x%2=1):((Z x:ℝ)+1)<=(3/2:ℝ)^O x*((x:ℝ)+1):=by
 have ⟨_,_,xc⟩:=sO h;have ⟨e1,_,es⟩:=sE h
 have h1:Z x+1<=3^O x*J x:=by have:=nR (Z x) ((show 2=2^1 by N).trans_le (pR (by D) e1));o
 have:(2:ℝ)^O x*((Z x:ℝ)+1)<=(3:ℝ)^O x*((x:ℝ)+1):=by E (nL (2^O x) h1).trans_eq (by rw [xc];R)
 rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by P)];L
abbrev X0 (x B:ℕ):ℕ:=2^(e0 x B (B+1))*J (Z^[B] x)
abbrev T0 (x B j:ℕ):ℤ:=((3^(Q x B-Q x (j+1))*2^(e0 x (j+1) (j+1)):ℕ):ℤ)-((3^(Q x B-Q x (j+1))*2^(e0 x j (j+1)):ℕ):ℤ)
lemma bI {x:ℕ} (hx:x%2=1):∀ B,1<=B->(X0 x B:ℤ)-((3^Q x B*J x:ℕ):ℤ)-∑ j:Fin B,T0 x B j.1=0:=by
 intro B hB;induction B with | zero=>o | succ B ih =>
  rcases Nat.eq_zero_or_pos B with rfl | Bp
  · have ⟨_,_,e⟩:=sE hx;have ⟨_,_,x1⟩:=sO (sE hx).2.1
    rw [Fin.sum_univ_one];simp [X0,T0,e0,Q,V]
    have:((2^(I x+O (Z x))*J (Z x):ℕ):ℤ)+1=((3^O x*J x:ℕ):ℤ)+((2^I x:ℕ):ℤ):=by E (show 2^(I x+O (Z x))*J (Z x)+1=3^O x*J x+2^I x by rw [pw,mul_assoc,<- x1,mul_add,mul_one,add_right_comm,<- e])
    push_cast at this;L
  · have hih:=ih Bp;set y:=Z^[B] x with hy;have yo:=nD hx B;set r:=O y;set e:=I y;set c:=J y;set y':=Z y
    have ⟨_,_,eB⟩:=sE yo;have ⟨_,_,yc⟩:=sO (sE yo).2.1
    have R1:Q x (B+1)=Q x B+r:=rfl;have R2:Q x (B+2)=Q x (B+1)+O y':=by simp [Q,iS,hy,y']
    have E1:V x (B+1)=V x B+e:=rfl;set K:=e0 x B (B+1);set a:=e0 x (B+1) (B+2);set b:=e0 x (B+1) (B+1);set s3:ℤ:=((3^r:ℕ):ℤ)
    have Ae:K+e+O y'=a:=by dsimp [a,K,e0];rw [E1,R2];have:=oB x (t:=B+1) (by o);o
    have sN:2^a*J y'+2^K=3^r*(2^K*c)+2^b:=by
     rw [show 2^a*J y'=2^K*(2^e*(y'+1)) by rw [<- Ae,pw,pw,mul_assoc,<- yc];R,
      show 2^K*(2^e*(y'+1))+2^K=2^K*(2^e*(y'+1)+1) by R,show 2^e*(y'+1)+1=3^r*c+2^e by rw [mul_add,mul_one,add_right_comm,<- eB],
      mul_add,show 2^K*2^e=2^b by rw [<- pw];dsimp [b,K,e0];rw [E1];congr 1;o];R
    have:((2^a*J y':ℕ):ℤ)+((2^K:ℕ):ℤ)=s3*((2^K*c:ℕ):ℤ)+((2^b:ℕ):ℤ):=by dsimp [s3];E sN
    rw [sCS]
    have cs:∑ j:Fin B,T0 x (B+1) j.castSucc.1=s3*∑ j:Fin B,T0 x B j.1:=by
     rw [mul_sum];refine sC λ j _=>?_
     have he:Q x (B+1)-Q x (j.1+1)=r+(Q x B-Q x (j.1+1)):=by have:=Rm x (show j.1+1<=B from j.isLt);rw [R1];o
     simp only [T0,s3,Fin.val_castSucc,he,pw,Nat.cast_mul];R
    have lt:T0 x (B+1) (Fin.last B).1=((2^b:ℕ):ℤ)-((2^K:ℕ):ℤ):=by dsimp [T0,K,b];simp
    have Ym:((3^Q x (B+1)*J x:ℕ):ℤ)=s3*((3^Q x B*J x:ℕ):ℤ):=by rw [R1,pw];dsimp [s3];R
    have him:=congrArg (s3*·) hih;simp only [mul_zero,mul_sub] at him
    rw [cs,lt,Ym];dsimp only [X0] at him ⊢;rw [show Z^[B+1] x=y' by rw [iS]];L
lemma bW (S:PAdicSubspaceTheorem):∀ (B:ℕ) (η:ℝ),0<η->∃ C:ℝ,0<=C/\∀ x,x%2=1->(Q x (B+1):ℝ)<=(1+η)*lg ((x:ℝ)+1)+C:=by
 intro B;induction B with
 | zero =>
  intro η hη;refine ⟨0,le_rfl,λ x hx=>?_⟩;have ⟨_,_,xc⟩:=sO hx
  have:=lP (show (2:ℝ)^O x<=(x:ℝ)+1 by E (show 2^O x<=x+1 by rw [xc];exact Nat.le_mul_of_pos_right _ (by o)))
  have:=l0 x;simp only [Q,zero_add,add_zero,iterate_zero,id_eq];nlinarith
 | succ B ih =>
  intro η hη;have ⟨Cp,Cn,hp⟩:=ih (η/2) (by L)
  set δ:=lg 3;have δp:0<δ:=logb_pos (by N) (by N);set dn:=1+δ*(1+η/2);have dnp:0<dn:=by P
  set ε:=(η/2)/dn;have εp:0<ε:=div_pos (by L) dnp;have εm:ε*dn=η/2:=div_mul_cancel₀ _ dnp.ne'
  let m:=2*(B+1);let c:Fin (m+2)->ℤ:=λ i=>if i.1=0 then 1 else if i.1=1 then -1 else if i.1<B+3 then -1 else 1
  have ⟨Cx,Cxp,hxy⟩:=xB S (m+1) true c (λ i=>by dsimp [c];IF <;> N) ε εp
  set Cl:=lg Cx+ε*((B+1:ℝ)+δ*Cp)+Cp;refine ⟨max 0 Cl,le_max_left _ _,λ x hx=>?_⟩
  set r0:=O x;set c0:=J x;set yB:=Z^[B+1] x;have yBo:=nD hx (B+1)
  set rL:=O yB;set cL:=J yB;set D:=Q x (B+1);set A:=e0 x (B+1) (B+2);set X:=2^A*cL;set Y:=3^D*c0;set M:=2^(B+1)*Y
  have ⟨_,c0o,xc0⟩:=sO hx;have ⟨_,cLo,yBc⟩:=sO yBo
  have c0p:0<c0:=by dsimp [c0];o
  have cLp:0<cL:=by change 0<J (Z^[B+1] x);o
  have R2:Q x (B+2)=D+rL:=rfl
  have Ar:rL<=A:=by have:=oB x (t:=B+1) (by o);dsimp [A,e0];rw [R2];o
  have XM:X<=M:=by
   have:=oB x (t:=B+1) (by o)
   have h1:2^r0*X=2^(V x (B+1)+D)*(yB+1):=by change 2^r0*(2^A*cL)=_;rw [<- mul_assoc,<- pw,show r0+A=V x (B+1)+D+rL by dsimp [A,e0];rw [R2];o,pw,mul_assoc];exact congrArg _ yBc.symm
   exact Nat.le_of_mul_le_mul_left (by rw [h1,show 2^r0*M=2^(B+1)*3^D*(x+1) by rw [xc0];dsimp [M,Y];R];exact bG hx (B+1)) (by P)
  have YM:Y<=M:=Nat.le_mul_of_pos_left Y (by P);have Mp:1<=M:=(Nat.mul_pos (by P) c0p).trans_le YM
  let F:ℕ->ℕ:=λ j=>3^(D-Q x (j+1))*2^(e0 x (j+1) (j+1))
  let Gf:ℕ->ℕ:=λ j=>3^(D-Q x (j+1))*2^(e0 x j (j+1))
  have bj:∀ j<B+1,F j<=M:=λ j hj=>by
   set d:=Q x (j+1);have:=oB x (t:=j+1) (by o)
   have h1:2^r0*2^(e0 x (j+1) (j+1))<=2^(j+1)*3^d*(2^r0*c0):=by rw [<- pw,show r0+e0 x (j+1) (j+1)=V x (j+1)+d by dsimp [e0];o,<- xc0];exact (Nat.le_mul_of_pos_right _ (by o)).trans (bG hx (j+1))
   have h2:2^(e0 x (j+1) (j+1))<=2^(j+1)*3^d*c0:=Nat.le_of_mul_le_mul_left (h1.trans_eq (by R)) (by P:0<2^r0)
   exact (nL _ h2).trans ((by R:3^(D-d)*(2^(j+1)*3^d*c0)=2^(j+1)*(3^(D-d)*3^d)*c0).trans_le (by rw [<- pw,Nat.sub_add_cancel (Rm x hj)];exact (nR c0 (nR _ (pR (by D) hj))).trans_eq (by dsimp [M,Y];R)))
  let xv:Fin (m+2)->ℕ:=λ i=>if i.1=0 then X else if i.1=1 then Y else if i.1<B+3 then F (i.1-2) else Gf (i.1-B-3)
  have lin:∑ i,c i*↑(xv i)=0:=by
   rw [sU,sU]
   have sp:∑ i:Fin m,c i.succ.succ*↑(xv i.succ.succ)=-∑ j:Fin (B+1),T0 x (B+1) j.1:=by
    rw [(Equiv.sum_comp (finCongr (by o:(B+1)+(B+1)=m)) _).symm,Fin.sum_univ_add,<- sum_add_distrib,<- sum_neg_distrib]
    refine sC λ j _=>?_
    have h1:j.1+1+1<B+3:=by o
    have h2:¬(B+1+j.1+1+1<B+3):=by o
    have h3:B+1+j.1+1+1-B-3=j.1:=by o
    simp only [c,xv,F,Gf,T0,finCongr_apply,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,Fin.val_succ,Nat.succ_ne_zero,h1,h2,h3,↓reduceIte];C;R
   have id:=bI hx (B+1) (by o);rw [sp];simp only [c,xv,Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,zero_add,↓reduceIte];dsimp only [X0] at id;L
  have lgM:lg (M:ℝ)<=(B+1:ℝ)+δ*(D:ℝ)+lg ((x:ℝ)+1):=by
   have:(c0:ℝ)<=(x:ℝ)+1:=by E (show c0<=x+1 by rw [xc0];exact Nat.le_mul_of_pos_left _ (by P))
   have h1:=lL (by N) (by E Mp) (show (M:ℝ)<=(2:ℝ)^(B+1)*(3:ℝ)^D*((x:ℝ)+1) by rw [show (M:ℝ)=(2:ℝ)^(B+1)*(3:ℝ)^D*↑c0 by dsimp [M,Y];C;R];G)
   rw [logb_mul (by P) (by P),logb_mul (by P) (by P),logb_pow,logb_pow,l1 (by N),mul_one] at h1;push_cast at h1 ⊢;L
  have Dp:=hp x hx
  have εM:ε*lg (M:ℝ)<=(η/2)*lg ((x:ℝ)+1)+ε*((B+1:ℝ)+δ*Cp):=by
   have:=mL lgM εp.le;have:=mL Dp (mul_nonneg εp.le δp.le);have h3:ε*dn=η/2:=εm;dsimp [dn] at h3;nlinarith
  have xp:∀ i,0<xv i:=λ i=>by dsimp [xv];IF <;> (dsimp [X,Y,F,Gf];P)
  have xL:∀ i,xv i<=M:=λ i=>by
   dsimp [xv];split_ifs with h0 h1 h2
   · exact XM
   · exact YM
   · exact bj (i.1-2) (by o)
   · set j:=i.1-B-3;have:=Em x (show j<=j+1 by o);exact (nL _ (pR (by D) (by dsimp [e0];o))).trans (bj j (by o))
  have uJ (j k:ℕ) (hj:j<B+1) (hk:k<=B+1):e0 x k (j+1)+rL<=A:=by have:=Em x hk;have:=Rm x (show j+1<=B+1 by o);have:=oB x (t:=j+1) (by o);dsimp [A,e0];rw [R2];o
  have xu:∀ i:Fin (m+2),i.1≠0->(true=true->i.1≠1)->U A rL (xv i):=λ i h0 h1=>by
   dsimp [xv];simp only [h0,h1 rfl,↓reduceIte];split_ifs with h2
   · set j:=i.1-2;exact ⟨e0 x (j+1) (j+1),D-Q x (j+1),by dsimp [F];R,uJ j (j+1) (by o) (by o)⟩
   · set j:=i.1-B-3;exact ⟨e0 x j (j+1),D-Q x (j+1),by dsimp [Gf];R,uJ j j (by o) (by o)⟩
  rcases hxy ⟨xv,c0,A,D,rL,M,xp,Mp,xL,by dsimp [xv,X];exact dvd_mul_right _ _,λ _ _=>by simp [xv,Y],c0p,Ar,xu⟩ lin with h1 | h2
  · have:=lM Cxp Mp h1;rw [show (Q x (B+2):ℝ)=↑D+↑rL by E R2];linarith [le_max_right (0:ℝ) Cl]
  · have h2R:(2:ℝ)^Q x (B+2)<=Cx*((x:ℝ)+1)*(M:ℝ)^ε:=
     (qR (by N) (by have:=oB x (t:=B+1) (by o);dsimp [A,e0];rw [R2];o)).trans
      ((by rw [pw];R:(2:ℝ)^(A+r0)=(2:ℝ)^r0*(2:ℝ)^A).trans_le ((mL h2 (by P)).trans_eq (by rw [<- show (2:ℝ)^r0*↑c0=(x:ℝ)+1 by E xc0.symm];R)))
    have:=lM (show 0<Cx*((x:ℝ)+1) by P) Mp h2R;rw [logb_mul Cxp.ne' (by P)] at this
    change (Q x (B+2):ℝ)<=_;linarith [le_max_right (0:ℝ) Cl,Cn,mul_nonneg (show 0<=η/2 by L) (l0 x)]
def W (x k:ℕ):ℕ:=((range k).filter λ i=>T^[i] x%2=0/\T^[i+1] x%2=1).card
lemma tO {x:ℕ} (hx:x%2=1):∀ j≤O x,T^[j] x+1=3^j*(2^(O x-j)*J x):=by
 have ⟨_,_,xc⟩:=sO hx;intro j hj;induction j with | zero=>simp [xc] | succ j ih =>
  have hp:=ih (by o);have e:2^(O x-j)=2*2^(O x-(j+1)):=by rw [show O x-j=O x-(j+1)+1 by o,pow_succ']
  have ho:T^[j] x%2=1:=by
   have:2∣T^[j] x+1:=by rw [hp,e];exact ⟨3^j*2^(O x-(j+1))*J x,by R⟩
   o
  have:2*T (T^[j] x)=3*T^[j] x+1:=by simp [T,show T^[j] x%2≠0 by o];o
  rw [iS];have:2*(T (T^[j] x)+1)=2*(3^(j+1)*(2^(O x-(j+1))*J x)):=by rw [show 2*(T (T^[j] x)+1)=3*(T^[j] x+1) by o,hp,e,pow_succ'];R
  o
lemma tE {x:ℕ} (hx:x%2=1):∀ j≤I x,T^[O x+j] x=2^(I x-j)*Z x:=by
 have ⟨_,_,es⟩:=sE hx;intro j hj;induction j with
 | zero=>have h:=tO hx (O x) le_rfl;simp at h ⊢;o
 | succ j ih =>
  have hp:=ih (by o);have e:2^(I x-j)=2*2^(I x-(j+1)):=by rw [show I x-j=I x-(j+1)+1 by o,pow_succ']
  have ev:T^[O x+j] x%2=0:=by rw [hp,e,mul_assoc];exact Nat.mul_mod_right 2 _
  rw [<- Nat.add_assoc,iS];simp [T,ev];rw [hp,e,mul_assoc,Nat.mul_div_cancel_left _ (by D)]
lemma oA (x a b:ℕ):oC T x (a+b)=oC T x a+oC T (T^[a] x) b:=by
 induction b with | zero=>simp [oddCount] | succ b ih=>rw [<- Nat.add_assoc,oddCount,oddCount,ih,Nat.add_comm a b,iterate_add_apply];R
lemma wA (x a b:ℕ):W x (a+b)=W x a+W (T^[a] x) b:=by
 induction b with | zero=>simp only [W,range_zero,filter_empty,card_empty,add_zero] | succ b ih =>
  rw [<- Nat.add_assoc];simp only [W,range_add_one,filter_insert]
  rw [show T^[a+b] x=T^[b] (T^[a] x) by rw [Nat.add_comm a b,iterate_add_apply],show T^[a+b+1] x=T^[b+1] (T^[a] x) by rw [show a+b+1=(b+1)+a by o,iterate_add_apply]]
  IF
  · rw [card_insert_of_notMem (λ m=>Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp m).1)),card_insert_of_notMem (λ m=>Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp m).1))];unfold W at ih;o
  · exact ih
lemma bS {x:ℕ} (hx:x%2=1):T^[O x+I x] x=Z x/\oC T x (O x+I x)=O x/\W x (O x+I x)=1:=by
 have ⟨r1,_,_⟩:=sO hx;have ⟨e1,yo,_⟩:=sE hx;set m:=O x+I x
 have he:T^[m] x=Z x:=by simpa [m] using tE hx (I x) le_rfl
 have ho:∀ j<O x,T^[j] x%2=1:=λ j hj=>by
  have:2∣T^[j] x+1:=by rw [tO hx j hj.le,show O x-j=O x-j-1+1 by o,pow_succ'];exact ⟨3^j*2^(O x-j-1)*J x,by R⟩
  o
 have hp:∀ j<I x,T^[O x+j] x%2=0:=λ j hj=>by rw [tE hx j hj.le,show I x-j=I x-j-1+1 by o,pow_succ',mul_assoc];exact Nat.mul_mod_right 2 _
 refine ⟨he,?_,?_⟩
 · have h1:∀ t≤O x,oC T x t=t:=λ t ht=>by induction t with | zero=>simp [oddCount] | succ t ih=>rw [oddCount,ih (by o),ho t (by o)]
   have h2:∀ t≤I x,oC T x (O x+t)=O x:=λ t ht=>by induction t with | zero=>simpa using h1 (O x) le_rfl | succ t ih=>rw [<- Nat.add_assoc,oddCount,ih (by o),hp t (by o),add_zero]
   exact h2 (I x) le_rfl
 · unfold W;rw [show (range m).filter (λ i=>T^[i] x%2=0/\T^[i+1] x%2=1)={m-1} by
    ext i;simp only [mem_filter,mem_range,mem_singleton];constructor
    · rintro ⟨hi,h0,h1⟩;by_contra hn;by_cases g:i<O x
      · have:=ho i g;o
      · have:=hp (i+1-O x) (by o);rw [show O x+(i+1-O x)=i+1 by o] at this;o
    · rintro rfl;refine ⟨by o,by have:=hp (I x-1) (by o);rwa [show O x+(I x-1)=m-1 by o] at this,by rw [show m-1+1=m by o,he];exact yo⟩,card_singleton]
lemma oL {x:ℕ} (hx:x%2=1):∀ k,oC T x k<=Q x (W x k+1):=by
 intro k;induction k using Nat.strong_induction_on generalizing x with
 | _ k ih =>
  set r:=O x;set e:=I x;have ⟨r1,_,_⟩:=sO hx;have ⟨e1,yo,_⟩:=sE hx
  by_cases g:k<r+e
  · exact (by rw [show r+e=k+(r+e-k) by o,oA];o:oC T x k<=oC T x (r+e)).trans (by rw [(bS hx).2.1];exact (show r=Q x 1 by simp [Q,r]).trans_le (Rm x (by o)))
  · have ⟨he,hc,hw⟩:=bS hx;set k':=k-(r+e);have sp:k=(r+e)+k':=by o
    have h1:oC T x k=r+oC T (Z x) k':=by conv_lhs=>rw [sp];rw [oA,hc,he]
    have h2:W x k=1+W (Z x) k':=by conv_lhs=>rw [sp];rw [wA,hw,he]
    have:=ih k' (by o) yo
    have sh:∀ t,Q x (t+1)=r+Q (Z x) t:=λ t=>by induction t with | zero=>simp [Q,r] | succ t ih'=>rw [Q,ih',Q,iterate_succ_apply];R
    rw [h1,h2,show 1+W (Z x) k'+1=(W (Z x) k'+1)+1 by o,sh];o
lemma oE:∀ k x,0<x->oC T x k=0\/∃ x' k',x'%2=1/\x'<=x/\oC T x k=oC T x' k'/\W x' k'<=W x k:=by
 intro k;induction k with | zero=>intro x _;left;simp [oddCount] | succ k ih =>
  intro x hx;rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · have hT:0<T x/\T x<=x:=by unfold T;simp [he];o
    have hc:oC T x (k+1)=oC T (T x) k:=by rw [show k+1=1+k by o,oA];simp [oddCount,he]
    have hw:W (T x) k<=W x (k+1):=by rw [show k+1=1+k by o,wA];simp
    rcases ih (T x) hT.1 with h0 | ⟨x',k',h1,h2,h3,h4⟩
    · left;o
    · right;exact ⟨x',k',h1,h2.trans hT.2,hc.trans h3,h4.trans hw⟩
  · right;exact ⟨x,k+1,ho,le_rfl,rfl,le_rfl⟩
theorem S0334_of_PAdicSubspaceTheorem (S:PAdicSubspaceTheorem):Collatz.S.S0334:=by
 intro β hβ;set δ:=lg 3;have hδ:1<δ:=by have:lg 2<lg 3:=logb_lt_logb (by N) (by N) (by N);rwa [l1 (by N)] at this
 have lβ:=log_pos hβ;have ⟨B0,hB0⟩:=exists_nat_gt (log (2*δ)/log β);set B:=max 1 B0;have B1:=le_max_left 1 B0
 have βB:2*δ<β^B:=by have h:log (2*δ)<(B:ℝ)*log β:=(div_lt_iff₀ lβ).mp (lt_of_lt_of_le hB0 (by E le_max_right 1 B0));rw [<- log_pow] at h;exact (log_lt_log_iff (by P) (by P)).mp h
 set l:ℝ:=2*δ-1;have l1':1<l:=by dsimp [l];L
 have lβ':l<=β^B:=by dsimp [l];L
 have ⟨CB,Cn,hCB⟩:=bW S (B-1) 1 (by N)
 let L0:ℕ->ℝ:=λ y=>lg ((y:ℝ)+1)
 have chk:∀ y,y%2=1->(Q y B:ℝ)<=2*L0 y+CB:=λ y hy=>by have h:=hCB y hy;rw [Nat.sub_add_cancel B1] at h;dsimp [L0];L
 have st:∀ y,y%2=1->L0 (Z^[B] y)<=l*L0 y+(δ-1)*CB:=λ y hy=>by
  have hp:∀ t,((Z^[t] y:ℝ)+1)<=(3/2:ℝ)^Q y t*((y:ℝ)+1):=λ t=>by
   induction t with | zero=>simp [Q] | succ t ih=>rw [iS,Q,pw];exact (nL' (nD hy t)).trans ((mL ih (by P)).trans_eq (by R))
  have h:=lL (by N) (by P) (hp B);rw [logb_mul (by P) (by P),logb_pow,logb_div (by N) (by N),l1 (by N)] at h
  have:=chk y hy;dsimp [l,L0] at *;nlinarith
 have rc:∀ q x,x%2=1->L0 (Z^[q*B] x)<=(1+CB/2)*l^q*L0 x:=by
  have r0:∀ q x,x%2=1->L0 (Z^[q*B] x)<=l^q*L0 x+(CB/2)*(l^q-1):=by
   intro q;induction q with | zero=>intro x _;simp | succ q ih =>
    intro x hx;rw [show (q+1)*B=B+q*B by R,iterate_add_apply]
    have:=st _ (nD hx (q*B));have:=mL (ih x hx) (by L:0<=l)
    have:l*(l^q*L0 x+CB/2*(l^q-1))+(δ-1)*CB=l^(q+1)*L0 x+CB/2*(l^(q+1)-1):=by rw [pow_succ'];dsimp [l];R
    L
  intro q x hx;have:=r0 q x hx;have:=mL (lG hx) (show 0<=(CB/2)*l^q by P);dsimp [L0] at *;nlinarith
 set Ks:=2+2*CB;have Kp:0<Ks:=by dsimp [Ks];L
 set Kt:=Ks*(l/(l-1));have Ktp:0<Kt:=mul_pos Kp (div_pos (by L) (by L))
 have hsc:∀ u x,x%2=1->(Q x ((u+1)*B):ℝ)<=Kt*l^u*L0 x:=by
  have bRa:∀ y a b,Q y (a+b)=Q y a+Q (Z^[a] y) b:=λ y a b=>by induction b with | zero=>simp [Q] | succ b ih=>rw [<- Nat.add_assoc,Q,Q,ih,Nat.add_comm a b,iterate_add_apply];R
  intro u x hx
  have se:(Q x ((u+1)*B):ℝ)=∑ q∈range (u+1),(Q (Z^[q*B] x) B:ℝ):=by induction u with | zero=>simp | succ u ih=>rw [sum_range_succ,<- ih,show (u+1+1)*B=(u+1)*B+B by R,bRa,Nat.cast_add]
  rw [se];have hx1:1<=L0 x:=lG hx
  have ht:∀ q∈range (u+1),(Q (Z^[q*B] x) B:ℝ)<=Ks*L0 x*l^q:=λ q _=>by
   have:=chk (Z^[q*B] x) (nD hx (q*B));have:=rc q x hx;have:(1:ℝ)<=l^q:=one_le_pow₀ l1'.le
   have:CB<=CB*l^q*L0 x:=by calc CB=CB*1*1:=by R
    _<=CB*l^q*L0 x:=by G
   dsimp [Ks];nlinarith
  have gm:∑ q∈range (u+1),l^q<=(l/(l-1))*l^u:=by rw [div_mul_eq_mul_div,le_div_iff₀ (by L:0<l-1),geom_sum_mul,pow_succ'];L
  exact (sum_le_sum ht).trans (by rw [<- mul_sum];exact (mL gm (by P)).trans_eq (by dsimp [Kt];R))
 refine ⟨Kt*β,λ x k hx=>?_⟩
 rcases oE k x hx with h0 | ⟨x',k',xo,xl,hc,hw⟩
 · rw [h0,Nat.cast_zero];have:=l0 x;have:0<β:=by L
   P
 · set s:=W x k;set s':=W x' k';set u:=s'/B
   have QB:s'+1<=(u+1)*B:=by have:=Nat.div_add_mod s' B;have:=Nat.mod_lt s' (by o:0<B);dsimp [u];nlinarith
   have h1:oC T x k<=Q x' ((u+1)*B):=by rw [hc];exact (oL xo k').trans (Rm x' QB)
   have lQ:l^u<=β^s:=((pow_le_pow_left₀ (by L) lβ' u).trans_eq (by rw [<- pow_mul,mul_comm])).trans (qR hβ.le ((Nat.div_mul_le_self s' B).trans hw))
   have:L0 x'<=L0 x:=lL (by N) (by P) (by E Nat.add_le_add_right xl 1)
   have hn:0<=L0 x:=l0 x;have:0<=L0 x':=l0 x'
   calc (oC T x k:ℝ)<=(Q x' ((u+1)*B):ℝ):=by E h1
    _<=Kt*l^u*L0 x':=hsc u x' xo
    _<=Kt*β^s*L0 x:=by G
    _<=Kt*β*β^s*L0 x:=mR (by nlinarith [mL hβ.le Ktp.le,show (0:ℝ)<=β^s by P]) hn
end Collatz.P.S0334Reduction
end
section
namespace SubspaceND
open Finset BigOperators MvPolynomial Matrix MeasureTheory
local macro "dP" : term => `(dotProduct)
local macro "Sp" : term => `(Submodule.span)
local macro "Nf" : term => `(Nat.factorial)
local macro "Rg" : term => `(Set.range)
local macro "Fr" : term => `(Module.finrank)
local macro "LI" : term => `(LinearIndependent)
local macro "MvP" : term => `(MvPolynomial)
local macro "Fcf" : term => `(Fintype.card_fin)
local macro "Ffp" : term => `(Module.finrank_pi)
local macro "Fli" : term => `(Fintype.linearIndependent_iff.mp)
local macro "Mml" : term => `(mul_le_mul_of_nonneg_left)
local macro "Mmr" : term => `(mul_le_mul_of_nonneg_right)
local macro "Lmr" : term => `(LinearMap.range)
local macro "Lmk" : term => `(LinearMap.ker)
local macro "Inj" : term => `(Function.Injective)
local macro "Fef" : term => `(Finsupp.equivFunOnFinite.symm)
local macro "Fms" : term => `(Finsupp.mem_support_iff)
local macro "Fnms" : term => `(Finsupp.notMem_support_iff.mp)
local macro "Ncp" : term => `(Nat.cast_pos.mpr)
local macro "Rlg" : term => `(Real.log)
local macro "Mmv" : term => `(Matrix.mulVec_mulVec)
local macro "Icq" : term => `(Int.castRingHom)
local macro "mU" : term => `(mem_univ)
local macro "sC" : term => `(sum_congr)
local macro "fR" : term => `(Fin.rev)
local macro "mI" : term => `(mem_insert_of_mem)
local macro "sMs" : term => `(Submodule.mem_span_range_iff_exists_fun)
local macro "sp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$xs,*])
local macro "pp" : tactic => `(tactic| positivity)
local macro "ll" : tactic => `(tactic| linarith)
local macro "nl" : tactic => `(tactic| nlinarith)
local macro "cs" : tactic => `(tactic| constructor)
local macro "ex" t:term : tactic => `(tactic| exact $t)
local macro "rf" t:term : tactic => `(tactic| refine $t)
local macro "ap" t:term : tactic => `(tactic| apply $t)
local macro "em" t:term : tactic => `(tactic| exact_mod_cast $t)
local macro "bc" i:ident : tactic => `(tactic| by_contra $i)
local macro "bo" : term => `(by omega)
local macro "om" : tactic => `(tactic| omega)
local macro "rg" : tactic => `(tactic| ring)
local macro "si" : tactic => `(tactic| split_ifs)
local macro "sm" : tactic => `(tactic| simp)
def intToReal {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun j => (z j : ℝ)
local macro "iR" : term => `(intToReal)
lemma q0 {n : ℕ} {z : Fin n→ℤ}:iR z=0↔z=0:=by
 cs
 · intro h;ext j;have a:(z j : ℝ)=0:=congr_fun h j;ex Int.cast_eq_zero.mp a
 · intro h;subst h;ext j;simp [intToReal]
noncomputable def supNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) : ℝ := if h : 0 < n then univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i : Fin n => |(M.mulVec (intToReal z)) i|) else 0
local macro "sN" : term => `(supNorm)
lemma q1 {n : ℕ} (M:Matrix (Fin n) (Fin n) ℝ) (z:Fin n→ℤ) (i:Fin n) :
 |(M.mulVec (iR z)) i|≤sN M z:=by
 have a:0 < n:=Fin.pos i;unfold supNorm;sp [a,↓reduceDIte];ex le_sup' (f:=fun j:Fin n=>|(M.mulVec (iR z)) j|) (mU i)
lemma q2 {n : ℕ} (hn:0 < n) (M:Matrix (Fin n) (Fin n) ℝ) (z:Fin n→ℤ):∃ i:Fin n,|(M.mulVec (iR z)) i| = sN M z:=by
 unfold supNorm;sp [hn,↓reduceDIte];obtain ⟨i,_,a⟩:=exists_mem_eq_sup' (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩) (fun j:Fin n=>|(M.mulVec (iR z)) j|);ex ⟨i,a.symm⟩
lemma q3 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM:M.det≠0) {z : Fin n→ℤ} (hz:z≠0):0 < sN M z:=by
 have b:M.mulVec (iR z)≠0:=by
  intro e;have a:M⁻¹ * M=1:=Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have c:iR z=0:=by have:=congr_arg M⁻¹.mulVec e;rw [Matrix.mulVec_mulVec,a,Matrix.one_mulVec,Matrix.mulVec_zero] at this;ex this
  ex hz (q0.mp c)
 obtain ⟨i,d⟩:∃ i:Fin n,(M.mulVec (iR z)) i≠0:=by
  bc h
  push Not at h;ex b (funext h)
 ex lt_of_lt_of_le (abs_pos.mpr d) (q1 M z i)
lemma q4 {n : ℕ} (hn:0 < n) (M:Matrix (Fin n) (Fin n) ℝ) (z:Fin n→ℤ):(sN M z)^2≤∑ i:Fin n,((M.mulVec (iR z)) i)^2:=by
 obtain ⟨i,a⟩:=q2 hn M z;rw [← a,sq_abs];ex single_le_sum (f:=fun j:Fin n=>((M.mulVec (iR z)) j)^2) (fun _ _=>sq_nonneg _) (mU i)
lemma q5 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM:M.det≠0) (R : ℝ) : {z : Fin n→ℤ | sN M z≤R}.Finite:=by
 let C : ℝ := ∑ i,∑ j,|(M⁻¹) i j|;let B : ℤ := ⌈C*max R 0⌉ + 1
 rf (Set.Finite.pi fun _=>Set.finite_Icc (-B) B).subset fun z hz i _=>abs_le.mp <| by
  have a:(z i : ℝ)=(M⁻¹.mulVec (M.mulVec (iR z))) i:=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),Matrix.one_mulVec];rfl
  have b : |(z i : ℝ)|≤C*max R 0:=by
   rw [a,Matrix.mulVec,dotProduct]
   calc |∑ j,M⁻¹ i j*(M.mulVec (iR z)) j|
    _≤∑ j,|M⁻¹ i j*(M.mulVec (iR z)) j| := abs_sum_le_sum_abs _ _
    _≤∑ j,|M⁻¹ i j| * max R 0:=sum_le_sum fun j _=>by rw [abs_mul];ex Mml ((q1 M z j).trans (hz.trans (le_max_left _ _))) (abs_nonneg _)
    _ = (∑ j,|M⁻¹ i j|)*max R 0:=(sum_mul _ _ _).symm
    _≤C*max R 0:=Mmr (single_le_sum (f:=fun i'=>∑ j,|M⁻¹ i' j|) (fun _ _=>sum_nonneg fun _ _=>abs_nonneg _) (mU i)) (le_max_right _ _)
  em (b.trans ((Int.le_ceil _).trans (by simp [B])) : |(z i : ℝ)|≤(B : ℝ))
lemma q6 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM:M.det≠0) {S : Set (Fin n→ℤ)} (hS:S.Nonempty):∃ v∈S,∀ z∈S,sN M v≤sN M z:=by
 rcases hS with ⟨v0,hv0⟩;have b:(S ∩ {z | sN M z≤sN M v0}).Finite:=(q5 hM (sN M v0)).subset Set.inter_subset_right;obtain ⟨v,c,d⟩:=b.toFinset.exists_min_image (sN M) ⟨v0,b.mem_toFinset.mpr ⟨hv0,show sN M v0≤sN M v0 from le_rfl⟩⟩;rw [Set.Finite.mem_toFinset] at c;rf ⟨v,c.1,fun z hz=>?_⟩
 by_cases a:sN M z≤sN M v0
 · ex d z (b.mem_toFinset.mpr ⟨hz,a⟩)
 · push Not at a;ex c.2.trans a.le
theorem minkowski_first_nd {n : ℕ} (_hn : 0 < n) (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.det ≠ 0) (r : ℝ) (hr : 0 < r) (hmin : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, r ≤ |(T.mulVec (intToReal z)) i|) : r ^ n ≤ |T.det| := by
 bc s;push Not at s
 let b:=Pi.basisFun ℝ (Fin n);let h:=Sp ℤ (Rg b);let L:=h.toAddSubgroup;let F:=ZSpan.fundamentalDomain b
 have g:volume F=1:=by
  rw [ZSpan.volume_fundamentalDomain,show (Matrix.of b).det=1 by rw [show Matrix.of b=(1:Matrix (Fin n) (Fin n) ℝ) by ext i j;simp [b,Matrix.one_apply,Pi.single_apply,eq_comm],Matrix.det_one]];sm
 let f:=Matrix.toLin' T;let d:=Set.pi Set.univ fun _ : Fin n=>Set.Ioo (-r) r;let S:=f ⁻¹' d
 have l:∀ x∈S,-x∈S:=fun x hx i _=>by
  have m:=hx i (Set.mem_univ i);simp only [Set.mem_Ioo] at m ⊢;rw [show f (-x) i = -(f x i) by rw [map_neg];rfl];cs <;> linarith
 have a:volume d=ENNReal.ofReal ((2*r)^n):=by
  change (Measure.pi fun _ : Fin n=>(volume:Measure ℝ)) (Set.univ.pi _)=_
  rw [Measure.pi_pi];sp [Real.volume_Ioo,sub_neg_eq_add,← two_mul,prod_const,card_univ,Fintype.card_fin];rw [← ENNReal.ofReal_pow (by pp)]
 have c:volume F*2^Fr ℝ (Fin n→ℝ) < volume S:=by
  rw [g,one_mul,Module.finrank_pi,Fintype.card_fin,Measure.addHaar_preimage_linearMap volume (by rw [LinearMap.det_toLin'];ex hT) d,LinearMap.det_toLin',a,abs_inv,← ENNReal.ofReal_mul (by pp),show (2:ENNReal)^n=ENNReal.ofReal ((2 : ℝ)^n) by rw [ENNReal.ofReal_pow (by norm_num)];norm_num]
  rf (ENNReal.ofReal_lt_ofReal_iff (by pp)).mpr ?_
  rw [inv_mul_eq_div,lt_div_iff₀ (abs_pos.mpr hT),mul_pow];nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
 have:Countable L:=Function.Surjective.countable (f:=fun z:Fin n→ℤ=>(⟨∑ i,z i•b i,Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩:L)) fun ⟨x,hx⟩=>by
  change x∈h at hx;rw [Submodule.mem_span_range_iff_exists_fun] at hx;rcases hx with ⟨z,hz⟩;ex ⟨z,Subtype.ext hz⟩
 obtain ⟨⟨x,e⟩,hxne,hxS⟩:=exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L:=L) (ZSpan.isAddFundamentalDomain b volume) l ((convex_pi fun _ _=>convex_Ioo (-r) r).linear_preimage f) c;change x∈h at e;rw [Submodule.mem_span_range_iff_exists_fun] at e;rcases e with ⟨z,hz⟩
 have o:x=iR z:=by ext j;rw [← hz];simp [b,intToReal,Pi.single_apply]
 subst o
 obtain ⟨i,m⟩:=hmin z fun h0=>hxne (by ext j;simp [intToReal,h0])
 linarith [abs_lt.mpr (Set.mem_Ioo.mp (show (T.mulVec (intToReal z)) i∈Set.Ioo (-r) r from hxS i (Set.mem_univ i)))]
theorem q7 {n : ℕ} (w:Fin n→(Fin n→ℝ)) (hw:LI ℝ w):∃ Q:Matrix (Fin n) (Fin n) ℝ,Q*Qᵀ = 1∧Qᵀ * Q=1∧|Q.det| = 1∧(∀ u:Fin n→ℝ,∑ i:Fin n,(Q.mulVec u i)^2=∑ i:Fin n,(u i)^2)∧(∀ (k j:Fin n),k < j→∀ u:Fin n→ℝ,u∈Sp ℝ (Rg (fun i : {i : Fin n // i≤k}=>w i))→(Q.mulVec u) j=0):=by
 let e:=(EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv;let c:=fun i=>e (w i);have m:LI ℝ c:=hw.map' e.toLinearMap e.ker;let q:=InnerProductSpace.gramSchmidtNormed ℝ c;have g:Orthonormal ℝ q:=InnerProductSpace.gramSchmidtNormed_orthonormal m;let Q:Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j=>q i j
 have a:Q*Qᵀ = 1:=by ext i j;sp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply,Q];have h:=(orthonormal_iff_ite.mp g) j i;rw [EuclideanSpace.inner_eq_star_dotProduct] at h;simp only [dotProduct,star_trivial,eq_comm] at h;ex h.symm
 have b:Qᵀ * Q=1:=mul_eq_one_comm.mp a
 have l : |Q.det| = 1:=by
  have h:=congr_arg Matrix.det a;rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rcases sq_eq_one_iff.mp (show Q.det^2=1 by linarith [sq Q.det]) with h | h <;> simp [h]
 have d:∀ u:Fin n→ℝ,∑ i,(Q.mulVec u i)^2=∑ i,(u i)^2:=fun u=>by
  simpa [dotProduct,sq] using show dP (Q.mulVec u) (Q.mulVec u)=dP u u by
   rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,b,Matrix.one_mulVec]
 rf ⟨Q,a,b,l,d,fun k j hkj u hu=>?_⟩
 rw [show (Q.mulVec u) j = @inner ℝ _ _ (e u) (q j) by rw [EuclideanSpace.inner_eq_star_dotProduct];sp [Q,Matrix.mulVec,dotProduct,Matrix.of_apply,star_trivial];ex sC rfl fun t _=>rfl]
 have o:e u∈Sp ℝ (q '' Set.Iic k):=by
  rw [InnerProductSpace.span_gramSchmidtNormed c (Set.Iic k),InnerProductSpace.span_gramSchmidt_Iic ℝ c k];have r:=Submodule.mem_map_of_mem (f:=e.toLinearMap) hu;rw [Submodule.map_span] at r
  convert r using 2;ext x;sp [Set.mem_image,Set.mem_Iic,Set.mem_range,Subtype.exists]
  ex ⟨fun ⟨i,hi,h⟩=>⟨w i,⟨i,hi,rfl⟩,h⟩,fun ⟨_,⟨i,hi,rfl⟩,h⟩=>⟨i,hi,h⟩⟩
 rf Submodule.span_induction (p:=fun x _=>@inner ℝ _ _ x (q j)=0) ?_ (by sm) (fun _ _ _ _ hx hy=>by rw [inner_add_left,hx,hy,add_zero]) (fun _ _ _ hx=>by rw [inner_smul_left,hx,mul_zero]) o
 rintro x ⟨i,hi,rfl⟩;simpa [(lt_of_le_of_lt hi hkj).ne] using (orthonormal_iff_ite.mp g) i j
noncomputable def q8 {n : ℕ} (M:Matrix (Fin n) (Fin n) ℝ) (hM:M.det≠0):∀ (m : ℕ),m≤n→{v : Fin m→Fin n→ℤ //
 LI ℝ (fun i:Fin m=>iR (v i)) ∧
 ∀ (i:Fin m) (z:Fin n→ℤ),iR z∉Sp ℝ (Rg (fun j : {j : Fin m // j < i}=>iR (v j)))→sN M (v i)≤sN M z }
 | 0,_=>⟨Fin.elim0,linearIndependent_empty_type,fun i=>Fin.elim0 i⟩
 | m+1,hm=>by
  let prev:=q8 M hM m (Nat.le_of_succ_le hm);let vPrev:=prev.1;have hvPrev_li:=prev.2.1;have hvPrev_min:=prev.2.2;let Sprev:=Sp ℝ (Rg fun i:Fin m=>iR (vPrev i))
  have hS_ne : {z : Fin n→ℤ | iR z∉Sprev}.Nonempty:=by
   bc h;rw [Set.not_nonempty_iff_eq_empty] at h
   have o:∀ z:Fin n→ℤ,iR z∈Sprev:=fun z=>by bc c;ex (h ▸ c:z∈(∅ : Set _))
   have r:Sprev = ⊤ := eq_top_iff.mpr <| by
    rw [(Pi.basisFun ℝ (Fin n)).span_eq.symm,Submodule.span_le];rintro _ ⟨j,rfl⟩
    rw [show Pi.basisFun ℝ (Fin n) j=intToReal (Pi.single j (1 : ℤ)) by ext t;simp [intToReal,Pi.single_apply]]
    ex o _
   have h1:Fr ℝ Sprev=n:=by rw [r,finrank_top,Module.finrank_pi,Fintype.card_fin]
   have h2:Fr ℝ Sprev=m:=by rw [finrank_span_eq_card hvPrev_li,Fintype.card_fin]
   om
  let b:Fin n→ℤ := Classical.choose (q6 hM hS_ne);have u:=Classical.choose_spec (q6 hM hS_ne);let a:Fin (m+1)→Fin n→ℤ := Fin.snoc vPrev b
  have f:LI ℝ (fun i=>iR (a i)):=by
   rw [Fintype.linearIndependent_iff];intro g hg
   have y:∑ i:Fin m,g i.castSucc•iR (vPrev i)+g (Fin.last m)•iR b=0:=by rw [Fin.sum_univ_castSucc] at hg;simpa [a,Fin.snoc_castSucc,Fin.snoc_last] using hg
   have d:g (Fin.last m)=0:=by
    bc a0
    have:iR b = -(g (Fin.last m))⁻¹•∑ i:Fin m,g i.castSucc•iR (vPrev i):=by rw [← one_smul ℝ (intToReal b),← inv_mul_cancel₀ a0,mul_smul,eq_neg_of_add_eq_zero_right y,smul_neg,neg_smul]
    ex u.1 (this ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))
   have l:=Fli hvPrev_li (fun i=>g i.castSucc) (by simpa [d] using y)
   ex Fin.lastCases d l
  have e:∀ (i:Fin (m+1)) (z:Fin n→ℤ),iR z∉Sp ℝ (Rg fun j : {j : Fin (m+1) // j < i}=>iR (a j))→sN M (a i)≤sN M z:=fun i z=>Fin.lastCases (fun c=>by
   have s:Sp ℝ (Rg fun j : {j : Fin (m+1) // j < Fin.last m}=>iR (a j))=Sprev:=by
    congr 1;ext x;sp [Set.mem_range,Subtype.exists]
    ex ⟨fun ⟨j,hj,h⟩=>⟨⟨j.1,hj⟩,by rw [← h,show a j=vPrev ⟨j.1,hj⟩ from (congr_arg a (Fin.ext rfl:j=(⟨j.1,hj⟩:Fin m).castSucc)).trans (by sp [a,Fin.snoc_castSucc])]⟩,fun ⟨j,h⟩=>⟨j.castSucc,Fin.castSucc_lt_last j,by simpa [a,Fin.snoc_castSucc] using h⟩⟩
   rw [s] at c;simpa [a,Fin.snoc_last] using u.2 z c)
   (fun k c=>by
    have s:Sp ℝ (Rg fun j : {j : Fin (m+1) // j < k.castSucc}=>iR (a j))=Sp ℝ (Rg fun j : {j : Fin m // j < k}=>iR (vPrev j)):=by
     congr 1;ext x;sp [Set.mem_range,Subtype.exists]
     ex ⟨fun ⟨j,hj,h⟩=>⟨⟨j.1,lt_trans hj k.isLt⟩,hj,by rw [← h,show a j=vPrev ⟨j.1,lt_trans hj k.isLt⟩ from (congr_arg a (Fin.ext rfl:j=(⟨j.1,lt_trans hj k.isLt⟩:Fin m).castSucc)).trans (by sp [a,Fin.snoc_castSucc])]⟩,fun ⟨j,hj,h⟩=>⟨j.castSucc,hj,by simpa [a,Fin.snoc_castSucc] using h⟩⟩
    rw [s] at c;simpa [a,Fin.snoc_castSucc] using hvPrev_min k z c) i
  ex ⟨a,f,e⟩
theorem minkowski_second_nd {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) : ∃ (v : Fin n → Fin n → ℤ) (μ : Fin n → ℝ), (∀ k, 0 < μ k) ∧ Monotone μ ∧ LinearIndependent ℝ (fun k => intToReal (v k)) ∧ (∀ k, supNorm M (v k) = μ k) ∧ (∀ (k : Fin n) (z : Fin n → ℤ), intToReal z ∉ Submodule.span ℝ (Set.range (fun i : {i : Fin n // i < k} => intToReal (v i))) → μ k ≤ supNorm M z) ∧ (∏ k : Fin n, μ k) ≤ ((n : ℝ) ^ ((n : ℝ) / 2)) * |M.det| ∧
 |M.det| ≤ (Nat.factorial n : ℝ) * (∏ k : Fin n, μ k) := by
 let a3:=q8 M hM n le_rfl;let v:Fin n→Fin n→ℤ := a3.1;have d:LI ℝ (fun k=>iR (v k)):=a3.2.1;have f:∀ (k:Fin n) (z:Fin n→ℤ),iR z∉Sp ℝ (Rg fun i : {i : Fin n // i < k}=>iR (v i))→sN M (v k)≤sN M z:=a3.2.2;let μ := fun k=>sN M (v k);let a0:=fun k:Fin n=>Sp ℝ (Rg fun i : {i : Fin n // i≤k}=>iR (v i))
 have hμ_pos:∀ k,0 < μ k:=fun k=>q3 hM fun t=>d.ne_zero k (by rw [t];ex q0.mpr rfl)
 have hμ_mono:Monotone μ := by
  intro a b hab;rcases eq_or_lt_of_le hab with rfl | b4
  · ex le_rfl
  · ap f a (v b);intro hm;rw [Submodule.mem_span_range_iff_exists_fun] at hm;rcases hm with ⟨c,hc⟩;let g:Fin n→ℝ := fun i=>if h:i < a then c ⟨i,h⟩ else if i=b then -1 else 0;have a4:¬ b < a:=not_lt.mpr hab
    have b8:∑ i,g i•iR (v i)=0:=by
     rw [← sum_filter_add_sum_filter_not univ (· < a),sum_subtype (univ.filter (· < a)) (p:=(· < a)) (by sm)]
     rw [show (∑ i : {i : Fin n // i < a},g i•intToReal (v i))=∑ i : {i : Fin n // i < a},c i•intToReal (v i) from sum_congr rfl fun i _=>by simp [g,i.2]]
     rw [sum_eq_single b (fun i hm hne=>by simp [g,(mem_filter.mp hm).2,hne]) (fun hb=>absurd (mem_filter.mpr ⟨mU b,a4⟩) hb)]
     simp [g,a4,hc]
    have:=Fli d g b8 b;simp [g,a4] at this
 let w:=fun k=>M.mulVec (iR (v k))
 have b5:LI ℝ w:=d.map' (Matrix.toLin' M) <| by
  rw [LinearMap.ker_eq_bot'];intro x hx;change M.mulVec x=0 at hx;have:=congr_arg M⁻¹.mulVec hx;rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),Matrix.one_mulVec,Matrix.mulVec_zero] at this
 obtain ⟨Q,_,_,b2,a2,b3⟩:=q7 w b5;let D:=Matrix.diagonal fun k=>(μ k)⁻¹;let T:=D*Q*M;have e:0 < ∏ k,μ k:=prod_pos fun k _=>hμ_pos k
 have o : |T.det| = |M.det| / ∏ k,μ k:=by
  have hD : |D.det| = (∏ k,μ k)⁻¹ := by rw [Matrix.det_diagonal,abs_prod,← prod_inv_distrib];ex prod_congr rfl fun k _=>by rw [abs_inv,abs_of_pos (hμ_pos k)]
  rw [show T.det=D.det*Q.det*M.det by simp [T,Matrix.det_mul],abs_mul,abs_mul,hD,b2,mul_one,inv_mul_eq_div]
 have a5:T.det≠0:=fun t=>by rw [t,abs_zero] at o;linarith [div_pos (abs_pos.mpr hM) e]
 have r:Sp ℝ (Rg fun k=>iR (v k)) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card d,Module.finrank_pi])
 have a6:∀ z:Fin n→ℤ,z≠0→∃ i,1/Real.sqrt n≤|(T.mulVec (iR z)) i| := by
  intro z hz;let u:=M.mulVec (iR z);let y:=Q.mulVec u
  have b6:∀ i,(T.mulVec (iR z)) i=(μ i)⁻¹ * y i:=fun i=>by rw [show T.mulVec (intToReal z)=D.mulVec y by simp [T,y,u,Matrix.mul_assoc,← Matrix.mulVec_mulVec],Matrix.mulVec_diagonal]
  classical
  let S:=univ.filter fun k=>iR z∈a0 k
  have a1:S.Nonempty:=⟨⟨n - 1,Nat.sub_lt hn one_pos⟩,mem_filter.mpr ⟨mU _,by
   have:Rg (fun i : {i : Fin n // i≤(⟨n - 1,Nat.sub_lt hn one_pos⟩:Fin n)}=>iR (v i))=Rg fun i=>iR (v i):=by ext x;sp [Set.mem_range,Subtype.exists];ex ⟨fun ⟨i,_,h⟩=>⟨i,h⟩,fun ⟨i,h⟩=>⟨i,Nat.le_sub_one_of_lt i.isLt,h⟩⟩
   simp [a0,this,r]⟩⟩
  let k:=S.min' a1;have b7:iR z∈a0 k:=(mem_filter.mp (min'_mem S a1)).2
  have a7:iR z∉Sp ℝ (Rg fun i : {i : Fin n // i < k}=>iR (v i)):=by
   intro hm;by_cases c5:k.1=0
   · have t:Rg (fun i : {i : Fin n // i < k}=>iR (v i)) = ∅ := by ext x;sp [Set.mem_range,Subtype.exists,Set.mem_empty_iff_false,iff_false,not_exists];intro i hi;om
     rw [t,Submodule.span_empty,Submodule.mem_bot] at hm;ex hz (q0.mp hm)
   · let k':Fin n:=⟨k.1 - 1,bo⟩
     have a8:k'∈S:=mem_filter.mpr ⟨mU k',Submodule.span_mono (by rintro x ⟨⟨i,hi⟩,rfl⟩;ex ⟨⟨i,show i.1≤k.1 - 1 by have:i.1 < k.1:=hi;om⟩,rfl⟩) hm⟩
     ex not_lt.mpr (min'_le S k' a8) (show k' < k by show k.1 - 1 < k.1;om)
  have c1:∀ j,k < j→y j=0:=fun j hkj=>b3 k j hkj u <| by
   have hc:u∈Submodule.map (Matrix.toLin' M) (a0 k):=Submodule.mem_map_of_mem b7;rw [Submodule.map_span] at hc;convert hc using 2;ext x;sp [Set.mem_image,Set.mem_range,Subtype.exists];ex ⟨fun ⟨i,hi,h⟩=>⟨iR (v i),⟨i,hi,rfl⟩,h⟩,fun ⟨_,⟨i,hi,rfl⟩,h⟩=>⟨i,hi,h⟩⟩
  have c2:1≤∑ j,((T.mulVec (iR z)) j)^2:=by
   have b9:∑ j,(y j)^2=∑ j∈univ.filter (·≤k),(y j)^2:=by
    rw [← sum_filter_add_sum_filter_not univ (·≤k),show (∑ j∈univ.filter (fun j=>¬ j≤k),(y j)^2)=0 from sum_eq_zero fun j hj=>by rw [c1 j (not_le.mp (mem_filter.mp hj).2),zero_pow two_ne_zero],add_zero]
   have h1:1≤((μ k)^2)⁻¹ * ∑ j∈univ.filter (·≤k),(y j)^2:=by rw [inv_mul_eq_div,one_le_div (sq_pos_of_pos (hμ_pos k)),← b9,a2 u];ex (pow_le_pow_left₀ (hμ_pos k).le (f k z a7) 2).trans (q4 hn M z)
   calc (1 : ℝ)≤((μ k)^2)⁻¹ * ∑ j∈univ.filter (·≤k),(y j)^2:=h1
    _ = ∑ j∈univ.filter (·≤k),((μ k)^2)⁻¹ * (y j)^2:=mul_sum _ _ _
    _≤∑ j∈univ.filter (·≤k),((μ j)^2)⁻¹ * (y j)^2:=sum_le_sum fun j hj=>Mmr (inv_anti₀ (sq_pos_of_pos (hμ_pos j)) (pow_le_pow_left₀ (hμ_pos j).le (hμ_mono (mem_filter.mp hj).2) 2)) (sq_nonneg _)
    _≤∑ j,((μ j)^2)⁻¹ * (y j)^2:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>by pp
    _ = ∑ j,((T.mulVec (iR z)) j)^2:=sC rfl fun j _=>by rw [b6 j,mul_pow,inv_pow]
  bc b4;push Not at b4
  have c0:∀ i,((T.mulVec (iR z)) i)^2 < 1/(n : ℝ):=fun i=>by
   have h:=sq_lt_sq' (by linarith [abs_nonneg ((T.mulVec (intToReal z)) i),show (0 : ℝ) < 1/Real.sqrt n by pp]) (b4 i)
   rwa [sq_abs,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at h
  have:∑ i,((T.mulVec (iR z)) i)^2 < 1:=by
   calc ∑ i,((T.mulVec (iR z)) i)^2 < ∑ _ : Fin n,(1/(n : ℝ)):=sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩) fun i _=>c0 i
    _ = (n : ℝ)*(1/(n : ℝ)):=by sm
    _ = 1:=mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')
  ll
 have a9:(∏ k,μ k)≤((n : ℝ)^((n : ℝ)/2))*|M.det| := by
  have h1:=minkowski_first_nd hn T a5 (1/Real.sqrt n) (by pp) a6
  rw [o,show (1/Real.sqrt n)^n=((n : ℝ)^((n : ℝ)/2))⁻¹ by rw [div_pow,one_pow,one_div,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)];congr 2;rg,inv_le_iff_one_le_mul₀' (by pp),mul_div_assoc',one_le_div e] at h1
  ex h1
 have b0 : |M.det|≤(Nf n : ℝ)*∏ k,μ k:=by
  let V:Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j=>v j i;let s:Matrix (Fin n) (Fin n) ℝ := V.map Int.cast;have l:s.det=(V.det : ℝ):=(RingHom.map_det (Icq ℝ) V).symm
  have b1:V.det≠0:=fun t=>by
   obtain ⟨c,c3,c4⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr (show s.det=0 by rw [l,t,Int.cast_zero])
   ex c3 (funext (Fli d c <| by ext i;have m:=congr_fun c4 i;simp only [Matrix.mulVec,dotProduct,s,V,Matrix.map_apply,Matrix.of_apply,Pi.zero_apply] at m;simpa [intToReal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using m))
  calc |M.det| = |M.det| * 1:=(mul_one _).symm
   _≤|M.det| * |s.det| := Mml (by rw [l];em Int.one_le_abs b1) (abs_nonneg _)
   _ = |(M*s).det| := by rw [← abs_mul,← Matrix.det_mul]
   _≤∑ σ : Equiv.Perm (Fin n),|Equiv.Perm.sign σ•∏ i,(M*s) (σ i) i| := by rw [Matrix.det_apply];ex abs_sum_le_sum_abs _ _
   _≤∑ _ : Equiv.Perm (Fin n),∏ i,μ i:=sum_le_sum fun σ _=>by
    rw [Units.smul_def,zsmul_eq_mul,abs_mul,show |(Equiv.Perm.sign σ : ℝ)| = 1 by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],one_mul,abs_prod]
    gcongr with i _
    rw [show (M*s) (σ i) i=(M.mulVec (intToReal (v i))) (σ i) by simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,s,V,intToReal]]
    ex q1 M (v i) (σ i)
   _ = (Nf n : ℝ)*∏ i,μ i:=by rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
 ex ⟨v,μ,hμ_pos,hμ_mono,d,fun _=>rfl,f,a9,b0⟩
local macro "cE" : term => `(combEmb)
local macro "cM" : term => `(compoundMatrix)
local macro "pV" : term => `(pluckerVec)
local macro "pF" : term => `(pluckerFunctional)
lemma k0 {ι : Type*} [DecidableEq ι] (s:Finset ι) (hs:s.Nonempty) (f g : ι→ℝ) (hf:∀ i∈s,0 < f i) (d:∀ i∈s,f i < g i):∏ i∈s,f i < ∏ i∈s,g i:=by
 induction s using Finset.induction_on with
 | empty=>exact absurd hs not_nonempty_empty
 | insert a s ha ih =>
  rw [prod_insert ha,prod_insert ha];have e:0 < f a:=hf a (mem_insert_self a s);have b:f a < g a:=d a (mem_insert_self a s)
  by_cases c:s.Nonempty
  · have h:0 < ∏ i∈s,f i:=prod_pos (fun i hi=>hf i (mI hi));have j:∏ i∈s,f i < ∏ i∈s,g i:=ih c (fun i hi=>hf i (mI hi)) (fun i hi=>d i (mI hi));ex mul_lt_mul'' b j e.le h.le
  · rw [not_nonempty_iff_eq_empty.mp c];simpa using b
theorem k4 {n : ℕ} (hn:2≤n) (lam:Fin n→ℝ) (e:∀ i,0 < lam i) (z:Monotone lam) (δ_val : ℝ) (hδ_pos:0 < δ_val) (a6:lam ⟨0,bo⟩≤δ_val) (a0 : δ_val < lam ⟨n - 1,bo⟩):∃ (k : ℕ) (a8:1≤k) (a1:k < n),δ_val < lam ⟨k,a1⟩∧(lam ⟨k - 1,bo⟩/lam ⟨k,a1⟩)^(n - 1)≤δ_val/lam ⟨n - 1,bo⟩:=by
 let a:Fin n→ℝ := fun i=>max (lam i) δ_val;have f:∀ i,0 < a i:=fun i=>lt_of_lt_of_le hδ_pos (le_max_right _ _)
 have a3:a ⟨0,bo⟩ = δ_val:=max_eq_right a6
 have a4:a ⟨n - 1,bo⟩=lam ⟨n - 1,bo⟩:=max_eq_left a0.le
 have v:∀ m : ℕ,(hm:m < n)→∏ j:Fin m,(a ⟨j.1,bo⟩/a ⟨j.1+1,bo⟩)=a ⟨0,bo⟩/a ⟨m,hm⟩:=by
  intro m
  induction m with
  | zero =>
   intro _
   simp [(f ⟨0,bo⟩).ne']
  | succ m ih =>
   intro hm;rw [Fin.prod_univ_castSucc];sp [Fin.val_castSucc,Fin.val_last]
   rw [ih (bo)]
   have a7:a ⟨m,bo⟩≠0:=(f ⟨m,bo⟩).ne'
   field_simp
 have c:=v (n - 1) (bo)
 rw [a3,a4] at c
 bc s
 push Not at s
 have a2:∀ j:Fin (n - 1),δ_val/lam ⟨n - 1,bo⟩ < (a ⟨j.1,bo⟩/a ⟨j.1+1,bo⟩)^(n - 1):=by
  intro j
  by_cases l : δ_val < lam ⟨j.1+1,bo⟩
  · have x:=s (j.1+1) (bo) (bo) l
    have o:a ⟨j.1+1,bo⟩=lam ⟨j.1+1,bo⟩:=max_eq_left l.le
    have u:lam ⟨j.1,bo⟩≤a ⟨j.1,bo⟩:=le_max_left _ _
    have g:lam ⟨j.1,bo⟩/lam ⟨j.1+1,bo⟩≤a ⟨j.1,bo⟩/a ⟨j.1+1,bo⟩:=by rw [o];ex div_le_div_of_nonneg_right u (e _).le
    have b:0≤lam ⟨j.1,bo⟩/lam ⟨j.1+1,bo⟩:=div_nonneg (e _).le (e _).le
    have t:(lam ⟨j.1,bo⟩/lam ⟨j.1+1,bo⟩)^(n - 1)≤(a ⟨j.1,bo⟩/a ⟨j.1+1,bo⟩)^(n - 1):=pow_le_pow_left₀ b g (n - 1)
    ex lt_of_lt_of_le x t
  · push Not at l
    have y:lam ⟨j.1,bo⟩≤δ_val:=(z (show (⟨j.1,bo⟩:Fin n)≤⟨j.1+1,bo⟩ by simp [Fin.le_def])).trans l
    have a5:a ⟨j.1,bo⟩ = δ_val:=max_eq_right y
    have o:a ⟨j.1+1,bo⟩ = δ_val:=max_eq_right l
    rw [a5,o,div_self hδ_pos.ne',one_pow];ex (div_lt_one (e _)).mpr a0
 have r:(univ:Finset (Fin (n - 1))).Nonempty:=⟨⟨0,bo⟩,mU _⟩
 have d:∏ _j:Fin (n - 1),(δ_val/lam ⟨n - 1,bo⟩) < ∏ j:Fin (n - 1),(a ⟨j.1,bo⟩/a ⟨j.1+1,bo⟩)^(n - 1):=k0 univ r _ _ (fun _ _=>div_pos hδ_pos (e _)) (fun j _=>a2 j)
 rw [prod_const,card_univ,Fintype.card_fin,prod_pow,c] at d;ex lt_irrefl _ d
def intToRat {n : ℕ} (z : Fin n → ℤ) : Fin n → ℚ := fun j => (z j : ℚ)
theorem k7 {n : ℕ} (hn:2≤n) (M:Matrix (Fin n) (Fin n) ℝ) (hM:M.det≠0) (μ : Fin n→ℝ) (hμ_pos:∀ k,0 < μ k) (hμ_mono:Monotone μ) (hμ_lower : |M.det|≤(Nf n : ℝ)*∏ k:Fin n,μ k) (H δ : ℝ) (hH:1 < H) (hδ : 0 < δ) (hμ0 : μ ⟨0,bo⟩≤|M.det| ^ ((1 : ℝ)/(n : ℝ))*H^(-δ)) (e:(Nf n : ℝ) < H^((n : ℝ) * δ)):∃ (k : ℕ) (s:1≤k) (c:k < n),
 |M.det| ^ ((1 : ℝ)/(n : ℝ))*H^(-δ) < μ ⟨k,c⟩ ∧
 (μ ⟨k - 1,bo⟩ / μ ⟨k,c⟩)^(n - 1)≤(Nf n : ℝ)^((1 : ℝ)/(n : ℝ))*H^(-δ) ∧
 μ ⟨k - 1,bo⟩ / μ ⟨k,c⟩≤(Nf n : ℝ)^((1 : ℝ)/((n : ℝ)*((n - 1 : ℕ) : ℝ)))*H^(-δ / ((n - 1 : ℕ) : ℝ)):=by
 have f:0 < H:=by ll
 have b:0 < |M.det| := abs_pos.mpr hM
 have r:(0 : ℝ) < n:=by pp
 have x:(0 : ℝ) < ((n - 1 : ℕ) : ℝ):=Ncp (bo)
 have a:(0 : ℝ) < Nf n:=Ncp (Nat.factorial_pos n)
 let δv:=|M.det| ^ ((1 : ℝ)/n)*H^(-δ);have hδv:0 < δv:=by pp
 have d:∏ k:Fin n,μ k≤(μ ⟨n - 1,bo⟩)^n:=by
  have t:∏ k:Fin n,μ k≤∏ _ : Fin n,μ ⟨n - 1,bo⟩:=by
   gcongr
   · ex fun i _=>(hμ_pos i).le
   · ex hμ_mono (Nat.le_sub_one_of_lt (Fin.isLt _))
  simpa [prod_const,card_univ,Fintype.card_fin] using t
 have hμn_ge : |M.det| ^ ((1 : ℝ)/n)*(Nf n : ℝ)^(-(1 : ℝ)/n)≤μ ⟨n - 1,bo⟩:=by
  have g:=Real.rpow_le_rpow (by pp) (show |M.det| / Nf n≤(μ ⟨n - 1,bo⟩)^(n : ℝ) by simpa [Real.rpow_natCast] using (div_le_iff₀ a).mpr (by linarith [hμ_lower.trans (mul_le_mul_of_nonneg_left d a.le)])) (show (0 : ℝ)≤1/n by pp)
  rw [← Real.rpow_mul (hμ_pos _).le,mul_one_div_cancel r.ne',Real.rpow_one,div_eq_mul_inv,Real.mul_rpow b.le (inv_nonneg.mpr a.le),Real.inv_rpow a.le,← Real.rpow_neg a.le,← neg_div] at g;ex g
 have m:H^(-δ) < (Nf n : ℝ)^(-(1 : ℝ)/n):=by
  have g:=Real.rpow_lt_rpow a.le e (show (0 : ℝ) < 1/n by pp)
  rw [← Real.rpow_mul f.le,show (n : ℝ) * δ * (1/n) = δ by field_simp [r.ne']] at g
  have h2:(H ^ δ)⁻¹ < ((Nf n : ℝ)^((1 : ℝ)/n))⁻¹ := inv_strictAnti₀ (by pp) g
  rwa [← Real.rpow_neg f.le,← Real.rpow_neg a.le,← neg_div] at h2
 obtain ⟨k,s,c,z,u⟩:=k4 hn μ hμ_pos hμ_mono δv hδv hμ0 ((mul_lt_mul_of_pos_left m (Real.rpow_pos_of_pos b _)).trans_le hμn_ge)
 have j : δv / μ ⟨n - 1,bo⟩≤(Nf n : ℝ)^((1 : ℝ)/n)*H^(-δ):=by
  calc δv / μ ⟨n - 1,bo⟩≤δv/(|M.det| ^ ((1 : ℝ)/n)*(Nf n : ℝ)^(-(1 : ℝ)/n)):=div_le_div_of_nonneg_left hδv.le (mul_pos (Real.rpow_pos_of_pos b _) (Real.rpow_pos_of_pos a _)) hμn_ge
   _ = ((|M.det| ^ ((1 : ℝ)/n)/|M.det| ^ ((1 : ℝ)/n))*((Nf n : ℝ)^(-(1 : ℝ)/n))⁻¹)*H^(-δ):=by sp [δv];rg
   _ = (Nf n : ℝ)^((1 : ℝ)/n)*H^(-δ):=by rw [div_self (Real.rpow_pos_of_pos b _).ne',one_mul,← Real.rpow_neg a.le,neg_div,neg_neg]
 have l:=u.trans j
 have o : μ ⟨k - 1,bo⟩ / μ ⟨k,c⟩≤(Nf n : ℝ)^((1 : ℝ)/((n : ℝ)*((n - 1 : ℕ) : ℝ)))*H^(-δ / ((n - 1 : ℕ) : ℝ)):=by
  have y:=Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hμ_pos _) (hμ_pos _)).le _) (show (μ ⟨k - 1,bo⟩ / μ ⟨k,c⟩)^(((n - 1 : ℕ) : ℝ))≤(Nf n : ℝ)^((1 : ℝ)/n)*H^(-δ) by simpa [Real.rpow_natCast] using l) (show (0 : ℝ)≤1/((n - 1 : ℕ) : ℝ) by pp)
  rw [← Real.rpow_mul (div_pos (hμ_pos _) (hμ_pos _)).le,mul_one_div_cancel x.ne',Real.rpow_one,Real.mul_rpow (Real.rpow_nonneg a.le _) (Real.rpow_nonneg f.le _),← Real.rpow_mul a.le,← Real.rpow_mul f.le] at y
  convert y using 2 <;> (congr 1;rg)
 ex ⟨k,s,c,z,l,o⟩
theorem k8 {n : ℕ} (hn:2≤n) (M:Matrix (Fin n) (Fin n) ℝ) (hM:M.det≠0) (x:Fin n→ℤ) (hx:x≠0) (H δ : ℝ) (hH:1 < H) (hδ : 0 < δ) (b:sN M x≤|M.det| ^ ((1 : ℝ)/(n : ℝ))*H^(-δ)) (c:(Nf n : ℝ) < H^((n : ℝ) * δ)):∃ (v:Fin n→Fin n→ℤ) (μ : Fin n→ℝ) (k : ℕ) (e:1≤k) (a:k < n),(∀ i,0 < μ i)∧Monotone μ∧LI ℝ (fun i=>iR (v i))∧(∀ i,sN M (v i) = μ i)∧(∏ i:Fin n,μ i)≤((n : ℝ)^((n : ℝ)/2))*|M.det| ∧
 |M.det|≤(Nf n : ℝ)*(∏ i:Fin n,μ i) ∧
 iR x∈Sp ℝ (Rg (fun i : {i : Fin n // i < ⟨k,a⟩}=>iR (v i))) ∧
 |M.det| ^ ((1 : ℝ)/(n : ℝ))*H^(-δ) < μ ⟨k,a⟩ ∧
 μ ⟨k - 1,bo⟩ / μ ⟨k,a⟩≤(Nf n : ℝ)^((1 : ℝ)/((n : ℝ)*((n - 1 : ℕ) : ℝ)))*H^(-δ / ((n - 1 : ℕ) : ℝ)):=by
 obtain ⟨v,μ,g,j,r,s,l,t,m⟩:=minkowski_second_nd (bo) M hM
 have hμ0 : μ ⟨0,bo⟩≤|M.det| ^ ((1 : ℝ)/(n : ℝ))*H^(-δ):=(l ⟨0,bo⟩ x fun hm=>by
  rw [show Set.range (fun i : {i : Fin n // i < ⟨0,bo⟩}=>intToReal (v i)) = ∅ by ext y;sp [Set.mem_range,Subtype.exists,Set.mem_empty_iff_false,iff_false,not_exists];intro i hi;ex False.elim (Nat.not_lt_zero i.1 hi),Submodule.span_empty,Submodule.mem_bot] at hm
  ex hx (q0.mp hm)).trans b
 obtain ⟨k,e,a,o,_,d⟩:=k7 hn M hM μ g j m H δ hH hδ hμ0 c
 ex ⟨v,μ,k,e,a,g,j,r,s,t,m,by bc f;linarith [l ⟨k,a⟩ x f],o,d⟩
end SubspaceND
end
section
local macro "sp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$xs,*])
local macro "sp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [$xs,*] $loc)
local macro "om" : tactic => `(tactic| omega)
local macro "ll" : tactic => `(tactic| linarith)
local macro "nl" : tactic => `(tactic| nlinarith)
local macro "rg" : tactic => `(tactic| ring)
local macro "pp" : tactic => `(tactic| positivity)
local macro "nn" : tactic => `(tactic| norm_num)
local macro "pc" : tactic => `(tactic| push_cast)
local macro "cs" : tactic => `(tactic| constructor)
local macro "sm" : tactic => `(tactic| simp)
local macro "bo" : term => `(by omega)
local macro "bl" : term => `(by linarith)
local macro "bp" : term => `(by positivity)
local macro "br" : term => `(by ring)
local macro "ex" t:term : tactic => `(tactic| exact $t)
local macro "rf" t:term : tactic => `(tactic| refine $t)
local macro "ap" t:term : tactic => `(tactic| apply $t)
local macro "Mx" : term => `(Matrix)
local macro "Fs" : term => `(Finset)
local macro "uFl" p:term : term => `(Finset.univ.filter $p)
namespace S0334IntermediateBranch
open Matrix Finset BigOperators
abbrev Comb (n r:ℕ):={ s:Fs (Fin n) // s.card=r }
def combEmb {n r:ℕ} (I:Comb n r):Fin r ↪o Fin n :=
  I.1.orderEmbOfFin I.2
private lemma z0 {n r:ℕ} (I:Comb n r) {x:Fin n} (hx:x ∈ I.1) :
    combEmb I ((I.1.orderIsoOfFin I.2).symm ⟨x,hx⟩)=x :=
  congrArg Subtype.val ((I.1.orderIsoOfFin I.2).apply_symm_apply ⟨x,hx⟩)
def compoundMatrix {R:Type*} [CommRing R] {n:ℕ} (r:ℕ)
    (A:Mx (Fin n) (Fin n) R):Mx (Comb n r) (Comb n r) R :=
  fun I J=>(A.submatrix (combEmb I) (combEmb J)).det
def pluckerVec {R:Type*} [CommRing R] {n r:ℕ}
    (B:Mx (Fin n) (Fin r) R) (I:Comb n r):R :=
  (B.submatrix (combEmb I) id).det
lemma z1 {R:Type*} [CommRing R] {n r:ℕ}
    (A:Mx (Fin r) (Fin n) R) (B:Mx (Fin n) (Fin r) R) :
    (A * B).det =
      ∑ J:Comb n r,
        (A.submatrix id (combEmb J)).det * (B.submatrix (combEmb J) id).det:=by
  rw[det_apply]
  simp_rw[Units.smul_def,zsmul_eq_mul,Matrix.mul_apply,Fintype.prod_sum]
  have h1 :
      ∑ σ:Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ:ℤ):R) *
          ∑ f:Fin r->Fin n,∏ i:Fin r,(A (σ i) (f i) * B (f i) i) =
      ∑ f:Fin r->Fin n,
        (Matrix.of (fun i j=>A i (f j))).det * ∏ i:Fin r,B (f i) i:=by
    simp_rw[mul_sum]
    rw[sum_comm]
    rf sum_congr rfl (fun f _=>?_)
    rw[det_apply,sum_mul]
    simp_rw[Units.smul_def,zsmul_eq_mul]
    rf sum_congr rfl (fun σ _=>?_)
    rw[prod_mul_distrib,mul_assoc]
    rfl
  rw[h1]
  rw[← Finset.sum_filter_of_ne (p:=fun f:Fin r->Fin n=>Function.Injective f)]
  swap
  · intro f _ hne
    by_contra hni
    sp[Function.Injective,not_forall] at hni
    obtain ⟨j1,j2,hfeq,hjne⟩:=hni
    have hdet0:(Matrix.of (fun i j=>A i (f j))).det=0 :=
      Matrix.det_zero_of_column_eq hjne (fun i=>by simp[hfeq])
    ex hne (by rw[hdet0,zero_mul])
  have hbij :
      ∑ J:Comb n r,∑ τ:Equiv.Perm (Fin r),
        (Matrix.of (fun i j=>A i (combEmb J (τ j)))).det *
          ∏ i:Fin r,B (combEmb J (τ i)) i =
      ∑ f ∈ uFl (fun f:Fin r->Fin n=>Function.Injective f),
        (Matrix.of (fun i j=>A i (f j))).det * ∏ i:Fin r,B (f i) i:=by
    rw[← Finset.sum_product']
    rf Finset.sum_bij
      (fun (p:Comb n r × Equiv.Perm (Fin r)) _=>fun i=>combEmb p.1 (p.2 i))
      ?_ ?_ ?_ ?_
    · intro p _
      sp[mem_filter,mem_univ,true_and]
      ex (combEmb p.1).injective.comp p.2.injective
    · intro p1 _ p2 _ hfeq
      have himg:p1.1.1=p2.1.1:=by
        ext x
        cs
        · intro hx
          let y:Fin r:=(p1.1.1.orderIsoOfFin p1.1.2).symm ⟨x,hx⟩
          have hy:combEmb p1.1 y=x:=z0 p1.1 hx
          have hfx:=congrFun hfeq (p1.2.symm y)
          sp[Equiv.apply_symm_apply] at hfx
          rw[← hy,hfx]
          ex orderEmbOfFin_mem p2.1.1 p2.1.2 (p2.2 (p1.2.symm y))
        · intro hx
          let y:Fin r:=(p2.1.1.orderIsoOfFin p2.1.2).symm ⟨x,hx⟩
          have hy:combEmb p2.1 y=x:=z0 p2.1 hx
          have hfx:=congrFun hfeq (p2.2.symm y)
          sp[Equiv.apply_symm_apply] at hfx
          rw[← hy,← hfx]
          ex orderEmbOfFin_mem p1.1.1 p1.1.2 (p1.2 (p2.2.symm y))
      have hJ:p1.1=p2.1:=Subtype.ext himg
      cases p1; cases p2
      simp only at hJ
      subst hJ
      rf Prod.ext rfl ?_
      ap Equiv.ext
      intro i
      ex (combEmb _).injective (congrFun hfeq i)
    · intro f hf
      sp[mem_filter,mem_univ,true_and] at hf
      let J:Comb n r:=⟨univ.image f,by
        rw[Finset.card_image_of_injective _ hf,Finset.card_fin]⟩
      let g:Fin r->Fin r:=fun i =>
        (J.1.orderIsoOfFin J.2).symm ⟨f i,Finset.mem_image_of_mem f (mem_univ i)⟩
      have hg_inj:Function.Injective g:=by
        intro a b hab
        have h1:combEmb J (g a)=combEmb J (g b):=congrArg (combEmb J) hab
        rw[z0 J _,z0 J _] at h1
        ex hf h1
      let τ:Equiv.Perm (Fin r):=Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      rf ⟨(J,τ),mem_univ _,?_⟩
      funext i
      ex z0 J (Finset.mem_image_of_mem f (mem_univ i))
    · intro p _
      rfl
  rw[← hbij]
  rf sum_congr rfl (fun J _=>?_)
  have hperm:∀ τ:Equiv.Perm (Fin r),
      (Matrix.of (fun i j=>A i (combEmb J (τ j)))).det =
        ((Equiv.Perm.sign τ:ℤ):R) * (A.submatrix id (combEmb J)).det:=by
    intro τ
    have hsub:Matrix.of (fun i j=>A i (combEmb J (τ j))) =
        (A.submatrix id (combEmb J)).submatrix id τ:=by
      ext i j; rfl
    rw[hsub,Matrix.det_permute']
  simp_rw[hperm]
  rw[det_apply (B.submatrix (combEmb J) id),mul_sum]
  simp_rw[Units.smul_def,zsmul_eq_mul,submatrix_apply,id_eq]
  rf sum_congr rfl (fun τ _=>?_)
  rg
lemma compoundMatrix_mul {R:Type*} [CommRing R] {n:ℕ} (r:ℕ)
    (A B:Mx (Fin n) (Fin n) R) :
    compoundMatrix r (A * B)=compoundMatrix r A * compoundMatrix r B:=by
  ext I J
  sp[compoundMatrix,Matrix.mul_apply]
  have hsub:(A * B).submatrix (combEmb I) (combEmb J) =
      (A.submatrix (combEmb I) id) * (B.submatrix id (combEmb J)):=by
    ext i j
    simp[Matrix.mul_apply]
  rw[hsub,z1]
  rfl
lemma pluckerVec_mul {R:Type*} [CommRing R] {n r:ℕ}
    (A:Mx (Fin n) (Fin n) R) (B:Mx (Fin n) (Fin r) R) :
    pluckerVec (A * B)=(compoundMatrix r A).mulVec (pluckerVec B):=by
  ext I
  sp[pluckerVec,compoundMatrix,Matrix.mulVec,dotProduct]
  have hsub:(A * B).submatrix (combEmb I) id =
      (A.submatrix (combEmb I) id) * B:=by
    ext i j
    simp[Matrix.mul_apply]
  rw[hsub,z1]
  rfl
lemma z2 {R:Type*} [CommRing R] {n:ℕ} (r:ℕ) :
    compoundMatrix r (1:Mx (Fin n) (Fin n) R)=1:=by
  ext I J
  by_cases hIJ:I=J
  · subst hIJ
    sp[compoundMatrix,Matrix.one_apply_eq]
    have hsub:(1:Mx (Fin n) (Fin n) R).submatrix (combEmb I) (combEmb I)=1:=by
      ext i j
      simp[Matrix.one_apply,(combEmb I).injective.eq_iff]
    rw[hsub,det_one]
  · sp[compoundMatrix,Matrix.one_apply_ne hIJ]
    have hne:I.1 ≠ J.1:=fun h=>hIJ (Subtype.ext h)
    have hnot_sub:¬ I.1 ⊆ J.1:=fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw[I.2,J.2]))
    obtain ⟨x,hxI,hxJ⟩:=Finset.not_subset.mp hnot_sub
    let i0:Fin r:=(I.1.orderIsoOfFin I.2).symm ⟨x,hxI⟩
    have hi0:combEmb I i0=x:=z0 I hxI
    rf Matrix.det_eq_zero_of_row_eq_zero i0 (fun j=>?_)
    sp[submatrix_apply,hi0,Matrix.one_apply]
    have hj:combEmb J j ∈ J.1:=orderEmbOfFin_mem J.1 J.2 j
    have hne_xj:x ≠ combEmb J j:=fun h=>hxJ (h ▸ hj)
    simp[hne_xj]
lemma compoundMatrix_diagonal {R:Type*} [CommRing R] {n:ℕ} (r:ℕ) (d:Fin n->R) :
    compoundMatrix r (Matrix.diagonal d)=Matrix.diagonal (fun I=>∏ i ∈ I.1,d i):=by
  ext I J
  by_cases hIJ:I=J
  · subst hIJ
    sp[compoundMatrix,Matrix.diagonal_apply_eq]
    have hsub:(Matrix.diagonal d).submatrix (combEmb I) (combEmb I) =
        Matrix.diagonal (d ∘ combEmb I):=by
      ext i j
      simp[diagonal_apply,(combEmb I).injective.eq_iff]
    rw[hsub,det_diagonal]
    symm
    rf Finset.prod_bij (fun (x:Fin n) (hx:x ∈ I.1)=>(I.1.orderIsoOfFin I.2).symm ⟨x,hx⟩)
      (fun _ _=>mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      have h1:combEmb I ((I.1.orderIsoOfFin I.2).symm ⟨a,ha⟩) =
          combEmb I ((I.1.orderIsoOfFin I.2).symm ⟨b,hb⟩):=congrArg (combEmb I) hab
      rw[z0 I ha,z0 I hb] at h1
      ex h1
    · intro k _
      rf ⟨combEmb I k,orderEmbOfFin_mem I.1 I.2 k,?_⟩
      ap (I.1.orderIsoOfFin I.2).injective
      ext
      simp[combEmb]
    · intro a ha
      sp[Function.comp_apply]
      rw[z0 I ha]
  · sp[compoundMatrix,Matrix.diagonal_apply_ne _ hIJ]
    have hne:I.1 ≠ J.1:=fun h=>hIJ (Subtype.ext h)
    have hnot_sub:¬ I.1 ⊆ J.1:=fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw[I.2,J.2]))
    obtain ⟨x,hxI,hxJ⟩:=Finset.not_subset.mp hnot_sub
    let i0:Fin r:=(I.1.orderIsoOfFin I.2).symm ⟨x,hxI⟩
    have hi0:combEmb I i0=x:=z0 I hxI
    rf Matrix.det_eq_zero_of_row_eq_zero i0 (fun j=>?_)
    sp[submatrix_apply,hi0,diagonal_apply]
    have hj:combEmb J j ∈ J.1:=orderEmbOfFin_mem J.1 J.2 j
    have hne_xj:x ≠ combEmb J j:=fun h=>hxJ (h ▸ hj)
    simp[hne_xj]
lemma compoundMatrix_map {R S:Type*} [CommRing R] [CommRing S] {n:ℕ} (r:ℕ)
    (f:R →+* S) (A:Mx (Fin n) (Fin n) R) :
    compoundMatrix r (A.map f)=(compoundMatrix r A).map f:=by
  ext I J
  sp[compoundMatrix,map_apply]
  have hsub:(A.map f).submatrix (combEmb I) (combEmb J) =
      (A.submatrix (combEmb I) (combEmb J)).map f:=by
    ext i j; rfl
  rw[hsub]
  ex (RingHom.map_det f (A.submatrix (combEmb I) (combEmb J))).symm
lemma card_comb_mem {n r:ℕ} (hr:1<=r) (x:Fin n) :
    (uFl (fun I:Comb n r=>x ∈ I.1)).card=Nat.choose (n - 1) (r - 1):=by
  have hbij :
      (uFl (fun I:Comb n r=>x ∈ I.1)).card =
        ((univ.erase x).powersetCard (r - 1)).card:=by
    rf Finset.card_bij (fun (I:Comb n r) _=>I.1.erase x) ?_ ?_ ?_
    · intro I hI
      sp[mem_filter,mem_univ,true_and] at hI
      rw[Finset.mem_powersetCard]
      rf ⟨?_,?_⟩
      · intro y hy
        ex mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ y⟩
      · rw[card_erase_of_mem hI,I.2]
    · intro I1 hI1 I2 hI2 heq
      sp[mem_filter,mem_univ,true_and] at hI1 hI2
      ap Subtype.ext
      rw[← Finset.insert_erase hI1,← Finset.insert_erase hI2,heq]
    · intro s hs
      rw[Finset.mem_powersetCard] at hs
      have hx_not:x ∉ s:=fun hx=>(Finset.notMem_erase x univ) (hs.1 hx)
      let I:Comb n r:=⟨insert x s,by
        rw[Finset.card_insert_of_notMem hx_not,hs.2]; om⟩
      rf ⟨I,?_,?_⟩
      · simp[I]
      · simp[I,Finset.erase_insert hx_not]
  rw[hbij,Finset.card_powersetCard,card_erase_of_mem (mem_univ x),
    card_univ,Fintype.card_fin]
lemma z3 {R:Type*} [CommRing R] {n r:ℕ} (hr:1<=r)
    (d:Fin n->R) :
    (compoundMatrix r (Matrix.diagonal d)).det =
      (Matrix.diagonal d).det ^ (Nat.choose (n - 1) (r - 1)):=by
  rw[compoundMatrix_diagonal,det_diagonal,det_diagonal,← Finset.prod_pow]
  have hswap :
      ∏ I:Comb n r,∏ x ∈ I.1,d x =
        ∏ x:Fin n,∏ _I ∈ uFl (fun I:Comb n r=>x ∈ I.1),d x:=by
    calc ∏ I:Comb n r,∏ x ∈ I.1,d x
        = ∏ I:Comb n r,∏ x:Fin n,(if x ∈ I.1 then d x else 1):=by
            rf prod_congr rfl (fun I _=>?_)
            rw[← Finset.prod_filter]
            congr 1
            ext x
            sm
      _=∏ x:Fin n,∏ I:Comb n r,(if x ∈ I.1 then d x else 1):=Finset.prod_comm
      _=∏ x:Fin n,∏ _I ∈ uFl (fun I:Comb n r=>x ∈ I.1),d x:=by
            rf prod_congr rfl (fun x _=>?_)
            rw[← Finset.prod_filter]
  rw[hswap]
  rf prod_congr rfl (fun x _=>?_)
  rw[prod_const,card_comb_mem hr x]
lemma z4 {R:Type*} [CommRing R] {n:ℕ} (r:ℕ)
    (a b:Fin n) (hab:a ≠ b) (c:R) :
    (compoundMatrix r (transvection a b c)).det=1:=by
  have hdiag:∀ I:Comb n r,
      compoundMatrix r (transvection a b c) I I=1:=by
    intro I
    sp[compoundMatrix]
    by_cases hmem:a ∈ I.1/\b ∈ I.1
    · rcases hmem with ⟨ha,hb⟩
      let i0:Fin r:=(I.1.orderIsoOfFin I.2).symm ⟨a,ha⟩
      let j0:Fin r:=(I.1.orderIsoOfFin I.2).symm ⟨b,hb⟩
      have hi0:combEmb I i0=a:=z0 I ha
      have hj0:combEmb I j0=b:=z0 I hb
      have hij0:i0 ≠ j0:=fun h=>hab (by rw[← hi0,← hj0,h])
      have hsub:(transvection a b c).submatrix (combEmb I) (combEmb I) =
          transvection i0 j0 c:=by
        ext i j
        sp[submatrix_apply,transvection,Matrix.add_apply,
          Matrix.one_apply,Matrix.single,of_apply]
        have h1:(combEmb I i=combEmb I j) ↔ (i=j):=(combEmb I).injective.eq_iff
        have h2:(a=combEmb I i) ↔ (i0=i):=by rw[← hi0,(combEmb I).injective.eq_iff]
        have h3:(b=combEmb I j) ↔ (j0=j):=by rw[← hj0,(combEmb I).injective.eq_iff]
        sp[h1,h2,h3]
      rw[hsub,det_transvection_of_ne i0 j0 hij0 c]
    · have hsub:(transvection a b c).submatrix (combEmb I) (combEmb I)=1:=by
        ext i j
        sp[submatrix_apply,transvection,Matrix.add_apply,
          Matrix.one_apply,Matrix.single,of_apply]
        have hnot:¬ (a=combEmb I i/\b=combEmb I j):=by
          rintro ⟨hi,hj⟩
          ex hmem ⟨hi ▸ orderEmbOfFin_mem I.1 I.2 i,
                      hj ▸ orderEmbOfFin_mem I.1 I.2 j⟩
        sp[(combEmb I).injective.eq_iff,hnot,↓reduceIte,add_zero]
      rw[hsub,det_one]
  have hoff:∀ I J:Comb n r,I ≠ J->¬ (a ∈ I.1/\a ∉ J.1) →
      compoundMatrix r (transvection a b c) I J=0:=by
    intro I J hIJ hcond
    sp[compoundMatrix]
    have hne:I.1 ≠ J.1:=fun h=>hIJ (Subtype.ext h)
    have hnot_sub:¬ I.1 ⊆ J.1:=fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw[I.2,J.2]))
    obtain ⟨x,hxI,hxJ⟩:=Finset.not_subset.mp hnot_sub
    have hax:a ≠ x:=by
      intro hax
      subst hax
      ex hcond ⟨hxI,hxJ⟩
    let i0:Fin r:=(I.1.orderIsoOfFin I.2).symm ⟨x,hxI⟩
    have hi0:combEmb I i0=x:=z0 I hxI
    rf Matrix.det_eq_zero_of_row_eq_zero i0 (fun j=>?_)
    sp[submatrix_apply,hi0,transvection,Matrix.add_apply,
      Matrix.one_apply,Matrix.single,of_apply]
    have hxj:x ≠ combEmb J j:=fun h=>hxJ (h ▸ orderEmbOfFin_mem J.1 J.2 j)
    simp[hxj,hax]
  let M:Mx (Comb n r) (Comb n r) R:=compoundMatrix r (transvection a b c)
  let B:Mx {I:Comb n r // a ∈ I.1} {I:Comb n r // a ∉ I.1} R :=
    Matrix.of (fun I J=>M I.1 J.1)
  let e:Comb n r ≃ {I:Comb n r // a ∈ I.1} ⊕ {I:Comb n r // a ∉ I.1} :=
    (Equiv.sumCompl (fun I:Comb n r=>a ∈ I.1)).symm
  change M.det=1
  rw[← Matrix.det_reindex_self e M]
  have hblk:M.reindex e e =
      Matrix.fromBlocks (1:Mx {I:Comb n r // a ∈ I.1} {I:Comb n r // a ∈ I.1} R)
        B 0 (1:Mx {I:Comb n r // a ∉ I.1} {I:Comb n r // a ∉ I.1} R):=by
    ext x y
    cases x with
    | inl I =>
      cases y with
      | inl J =>
        sp[Matrix.reindex_apply,submatrix_apply,Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply,e,Equiv.symm_symm,Equiv.sumCompl_apply_inl]
        by_cases hIJ:I=J
        · subst hIJ; simp[M,hdiag I.1]
        · have hne:I.1 ≠ J.1:=fun h=>hIJ (Subtype.ext h)
          sp[hIJ,↓reduceIte]
          ex hoff I.1 J.1 hne (fun ⟨_,hnot⟩=>hnot J.2)
      | inr J =>
        sp[Matrix.reindex_apply,submatrix_apply,Matrix.fromBlocks_apply₁₂,
          B,of_apply,e,Equiv.symm_symm,Equiv.sumCompl_apply_inl,
          Equiv.sumCompl_apply_inr]
    | inr I =>
      cases y with
      | inl J =>
        sp[Matrix.reindex_apply,submatrix_apply,Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply,e,Equiv.symm_symm,Equiv.sumCompl_apply_inl,
          Equiv.sumCompl_apply_inr]
        have hne:I.1 ≠ J.1:=fun h=>I.2 (h ▸ J.2)
        ex hoff I.1 J.1 hne (fun ⟨hin,_⟩=>I.2 hin)
      | inr J =>
        sp[Matrix.reindex_apply,submatrix_apply,Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply,e,Equiv.symm_symm,Equiv.sumCompl_apply_inr]
        by_cases hIJ:I=J
        · subst hIJ; simp[M,hdiag I.1]
        · have hne:I.1 ≠ J.1:=fun h=>hIJ (Subtype.ext h)
          sp[hIJ,↓reduceIte]
          ex hoff I.1 J.1 hne (fun ⟨hin,_⟩=>I.2 hin)
  rw[hblk,Matrix.det_fromBlocks_zero₂₁,det_one,det_one,mul_one]
lemma z5 {R:Type*} [CommRing R] {n:ℕ} (r:ℕ)
    (L:List (Matrix.TransvectionStruct (Fin n) R)) :
    (compoundMatrix r (L.map Matrix.TransvectionStruct.toMatrix).prod).det=1:=by
  induction L with
  | nil=>simp[z2]
  | cons t ts ih =>
    sp[List.map_cons,List.prod_cons,compoundMatrix_mul,det_mul]
    rw[show t.toMatrix=transvection t.i t.j t.c from rfl,
      z4 r t.i t.j t.hij t.c,ih,one_mul]
private lemma z6 {R:Type*} [CommRing R] {n:ℕ}
    (L:List (Matrix.TransvectionStruct (Fin n) R)) :
    (L.map Matrix.TransvectionStruct.toMatrix).prod.det=1:=by
  induction L with
  | nil=>sm
  | cons t ts ih =>
    sp[List.map_cons,List.prod_cons,det_mul]
    rw[show t.toMatrix=transvection t.i t.j t.c from rfl,
      det_transvection_of_ne t.i t.j t.hij t.c,ih,one_mul]
lemma det_compoundMatrix {K:Type*} [Field K] {n r:ℕ} (hr:1<=r)
    (A:Mx (Fin n) (Fin n) K) :
    (compoundMatrix r A).det=A.det ^ (Nat.choose (n - 1) (r - 1)):=by
  obtain ⟨L,L',D,hA⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw[hA]
  sp[compoundMatrix_mul,det_mul,z5,
    z3 hr,z6,one_mul,mul_one]
lemma abs_det_compoundMatrix {n r:ℕ} (hr:1<=r) (A:Mx (Fin n) (Fin n) ℝ) :
    |(compoundMatrix r A).det|=|A.det| ^ (Nat.choose (n - 1) (r - 1)):=by
  rw[det_compoundMatrix hr A,abs_pow]
def z7 {n r:ℕ} (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1)
    (x:Fin n->ℚ):Mx (Fin n) (Fin r) ℚ :=
  let restEmb:Fin (r - 1) ↪o Fin n :=
    (J0.1.erase jstar).orderEmbOfFin (by simp[card_erase_of_mem hj,J0.2])
  fun i col =>
    if h0:col.1=0 then x i
    else if i=restEmb ⟨col.1 - 1,by om⟩ then 1 else 0
def z8 {n r:ℕ} (a:Comb n r->ℚ) (J0:Comb n r) (jstar:Fin n)
    (hj:jstar ∈ J0.1) (x:Fin n->ℚ):ℚ :=
  ∑ I:Comb n r,a I * pluckerVec (z7 J0 jstar hj x) I
private lemma z9 {n r:ℕ} (hr:0 < r)
    (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1) (I:Comb n r) (x y:Fin n->ℚ) :
    (z7 J0 jstar hj x).submatrix (combEmb I) id =
      ((z7 J0 jstar hj y).submatrix (combEmb I) id).updateCol ⟨0,hr⟩ (x ∘ combEmb I):=by
  ext i c
  by_cases hc:c=⟨0,hr⟩
  · subst hc
    rw[updateCol_self]
    change z7 J0 jstar hj x (combEmb I i) ⟨0,hr⟩=x (combEmb I i)
    simp[z7]
  · have hc0:c.1 ≠ 0:=fun h=>hc (Fin.ext h)
    rw[updateCol_ne hc]
    change z7 J0 jstar hj x (combEmb I i) c=z7 J0 jstar hj y (combEmb I i) c
    simp[z7,hc0]
lemma za {n r:ℕ} (hr:0 < r)
    (a:Comb n r->ℚ) (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1)
    (x y:Fin n->ℚ) :
    z8 a J0 jstar hj (x + y) =
      z8 a J0 jstar hj x + z8 a J0 jstar hj y:=by
  unfold z8 pluckerVec
  rw[← sum_add_distrib]
  rf sum_congr rfl (fun I _=>?_)
  rw[← mul_add]
  congr 1
  rw[z9 hr J0 jstar hj I (x + y) 0]
  have hcomp:(x + y) ∘ combEmb I=(x ∘ combEmb I) + (y ∘ combEmb I):=rfl
  rw[hcomp,Matrix.det_updateCol_add]
  rw[← z9 hr J0 jstar hj I x 0,
      ← z9 hr J0 jstar hj I y 0]
lemma zb {n r:ℕ} (hr:0 < r)
    (a:Comb n r->ℚ) (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1)
    (c:ℚ) (x:Fin n->ℚ) :
    z8 a J0 jstar hj (c • x) =
      c * z8 a J0 jstar hj x:=by
  unfold z8 pluckerVec
  rw[mul_sum]
  rf sum_congr rfl (fun I _=>?_)
  rw[z9 hr J0 jstar hj I (c • x) 0]
  have hcomp:(c • x) ∘ combEmb I=c • (x ∘ combEmb I):=rfl
  rw[hcomp,Matrix.det_updateCol_smul,← z9 hr J0 jstar hj I x 0]
  rg
def pluckerFunctional {n r:ℕ} (hr:0 < r)
    (a:Comb n r->ℚ) (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1) :
    (Fin n->ℚ) →ₗ[ℚ] ℚ where
  toFun:=z8 a J0 jstar hj
  map_add':=za hr a J0 jstar hj
  map_smul' c x:=by simpa using zb hr a J0 jstar hj c x
lemma pluckerFunctional_apply_single_ne_zero {n r:ℕ} (hr:0 < r)
    (a:Comb n r->ℚ) (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1)
    (ha:a J0 ≠ 0) :
    pluckerFunctional hr a J0 jstar hj (Pi.single jstar 1) ≠ 0:=by
  sp[pluckerFunctional,LinearMap.coe_mk,AddHom.coe_mk,z8]
  have hne_zero:∀ I:Comb n r,I ≠ J0 →
      a I * pluckerVec (z7 J0 jstar hj (Pi.single jstar 1)) I=0:=by
    intro I hIJ
    have hne:I.1 ≠ J0.1:=fun h=>hIJ (Subtype.ext h)
    have hnot_sub:¬ I.1 ⊆ J0.1:=fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw[I.2,J0.2]))
    obtain ⟨p,hpI,hpJ0⟩:=Finset.not_subset.mp hnot_sub
    let i0:Fin r:=(I.1.orderIsoOfFin I.2).symm ⟨p,hpI⟩
    have hi0:combEmb I i0=p:=z0 I hpI
    have hdet0:pluckerVec (z7 J0 jstar hj (Pi.single jstar 1)) I=0:=by
      unfold pluckerVec
      rf Matrix.det_eq_zero_of_row_eq_zero i0 (fun c=>?_)
      change z7 J0 jstar hj (Pi.single jstar 1) (combEmb I i0) c=0
      rw[hi0]
      unfold z7
      split_ifs with h0 h1
      · have hp_ne:p ≠ jstar:=fun h=>hpJ0 (h ▸ hj)
        simp[hp_ne]
      · exfalso
        have hmem:p ∈ J0.1.erase jstar:=by
          rw[h1]; exact orderEmbOfFin_mem _ _ _
        ex hpJ0 (Finset.mem_of_mem_erase hmem)
      · rfl
    rw[hdet0,mul_zero]
  rw[sum_eq_single J0 (fun I _ hIJ=>hne_zero I hIJ) (fun h=>absurd (mem_univ J0) h)]
  rf mul_ne_zero ha ?_
  unfold pluckerVec
  set restEmb:Fin (r - 1) ↪o Fin n :=
    (J0.1.erase jstar).orderEmbOfFin (by simp[card_erase_of_mem hj,J0.2]) with hrest_def
  have hrest_mem:∀ k:Fin (r - 1),restEmb k ∈ J0.1.erase jstar :=
    fun k=>orderEmbOfFin_mem _ _ k
  let target:Fin r->Fin n:=fun c =>
    if h0:c.1=0 then jstar else restEmb ⟨c.1 - 1,by om⟩
  have htarget_mem:∀ c:Fin r,target c ∈ J0.1:=by
    intro c
    dsimp only [target]
    split_ifs with h0
    · exact hj
    · exact Finset.mem_of_mem_erase (hrest_mem _)
  have htarget_inj:Function.Injective target:=by
    intro c1 c2 h
    dsimp only [target] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext bo
    · have hm:=hrest_mem ⟨c2.1 - 1,by om⟩
      rw[← h] at hm
      ex absurd hm (Finset.notMem_erase jstar J0.1)
    · have hm:=hrest_mem ⟨c1.1 - 1,by om⟩
      rw[h] at hm
      ex absurd hm (Finset.notMem_erase jstar J0.1)
    · have hidx:=restEmb.injective h
      have hval:c1.1 - 1=c2.1 - 1:=congrArg Fin.val hidx
      ex Fin.ext bo
  let σFun:Fin r->Fin r:=fun c =>
    (J0.1.orderIsoOfFin J0.2).symm ⟨target c,htarget_mem c⟩
  have hσ_inj:Function.Injective σFun:=by
    intro c1 c2 h
    have h1:combEmb J0 (σFun c1)=combEmb J0 (σFun c2):=congrArg (combEmb J0) h
    rw[z0 J0 (htarget_mem c1),z0 J0 (htarget_mem c2)] at h1
    ex htarget_inj h1
  let σ:Equiv.Perm (Fin r):=Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hmat:(z7 J0 jstar hj (Pi.single jstar 1)).submatrix (combEmb J0) id =
      (1:Mx (Fin r) (Fin r) ℚ).submatrix id σ:=by
    ext i c
    have hσc:combEmb J0 (σ c)=target c:=z0 J0 (htarget_mem c)
    have heq_iff:(i=σ c) ↔ (combEmb J0 i=target c):=by
      rw[← hσc,(combEmb J0).injective.eq_iff]
    change z7 J0 jstar hj (Pi.single jstar 1) (combEmb J0 i) c =
      (1:Mx (Fin r) (Fin r) ℚ) i (σ c)
    rw[Matrix.one_apply,z7]
    dsimp only
    rw[← hrest_def]
    by_cases h0:c.1=0
    · sp[h0,↓reduceDIte,Pi.single_apply]
      have ht0:target c=jstar:=by simp[target,h0]
      rw[ht0] at heq_iff
      sp[← heq_iff]
    · sp[h0,↓reduceDIte]
      have ht1:target c=restEmb ⟨c.1 - 1,by om⟩:=by simp[target,h0]
      rw[ht1] at heq_iff
      sp[← heq_iff]
  rw[hmat,Matrix.det_permute',det_one,mul_one]
  ex Int.cast_ne_zero.mpr (Units.ne_zero _)
lemma pluckerFunctional_eq_zero_of_mem_span {n r k:ℕ} (hr:0 < r)
    (V Vinv:Mx (Fin n) (Fin n) ℚ) (hV:V * Vinv=1) (hV':Vinv * V=1)
    (a:Comb n r->ℚ) (J0:Comb n r) (jstar:Fin n) (hj:jstar ∈ J0.1)
    (ha_orth:∀ J:Comb n r,(∃ j ∈ J.1,j.1 < k) →
      ∑ I:Comb n r,a I * (V.submatrix (combEmb I) (combEmb J)).det=0)
    (x c:Fin n->ℚ) (hc:∀ j:Fin n,k<=j.1->c j=0) (hx:x=V.mulVec c) :
    pluckerFunctional hr a J0 jstar hj x=0:=by
  sp[pluckerFunctional,LinearMap.coe_mk,AddHom.coe_mk,z8]
  let B:Mx (Fin n) (Fin r) ℚ:=Vinv * z7 J0 jstar hj x
  have hVB:z7 J0 jstar hj x=V * B:=by
    dsimp only [B]
    rw[← Matrix.mul_assoc,hV,Matrix.one_mul]
  have hpmul:∀ I:Comb n r,pluckerVec (V * B) I =
      ∑ J:Comb n r,(V.submatrix (combEmb I) (combEmb J)).det * pluckerVec B J :=
    fun I=>by simpa[compoundMatrix,Matrix.mulVec,dotProduct] using congrFun (pluckerVec_mul V B) I
  simp_rw[hVB,hpmul,mul_sum]
  rw[sum_comm]
  rf sum_eq_zero (fun J _=>?_)
  have hfactor :
      ∑ I:Comb n r,a I * ((V.submatrix (combEmb I) (combEmb J)).det * pluckerVec B J) =
      (∑ I:Comb n r,a I * (V.submatrix (combEmb I) (combEmb J)).det) * pluckerVec B J:=by
    rw[sum_mul]
    rf sum_congr rfl (fun I _=>by rg)
  rw[hfactor]
  by_cases hJ:∃ j ∈ J.1,j.1 < k
  · rw[ha_orth J hJ,zero_mul]
  · push Not at hJ
    have hB0:pluckerVec B J=0:=by
      unfold pluckerVec
      rf Matrix.det_eq_zero_of_column_eq_zero ⟨0,hr⟩ (fun i=>?_)
      sp[submatrix_apply,id_eq,B,Matrix.mul_apply]
      have hcol0:∀ m:Fin n,z7 J0 jstar hj x m ⟨0,hr⟩=x m:=fun m=>by
        simp[z7]
      simp_rw[hcol0]
      have hmv:∑ m:Fin n,Vinv (combEmb J i) m * x m=(Vinv.mulVec x) (combEmb J i):=rfl
      rw[hmv,hx,mulVec_mulVec,hV',one_mulVec]
      ex hc (combEmb J i) (hJ (combEmb J i) (orderEmbOfFin_mem J.1 J.2 i))
    rw[hB0,mul_zero]
private lemma zc {ι:Type*} [DecidableEq ι] (s:Fs ι) (f g:ι->ℝ)
    (hf:∀ i ∈ s,0<=f i) (hfg:∀ i ∈ s,f i<=g i) :
    ∏ i ∈ s,f i<=∏ i ∈ s,g i:=by
  induction s using Finset.induction_on with
  | empty=>sm
  | insert a s ha ih =>
    rw[prod_insert ha,prod_insert ha]
    have hfa:0<=f a:=hf a (Finset.mem_insert_self a s)
    have hga:f a<=g a:=hfg a (Finset.mem_insert_self a s)
    have hfs:0<=∏ i ∈ s,f i :=
      prod_nonneg (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
    have hgs:∏ i ∈ s,f i<=∏ i ∈ s,g i :=
      ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
         (fun i hi=>hfg i (Finset.mem_insert_of_mem hi))
    ex mul_le_mul hga hgs hfs (hfa.trans hga)
lemma zd {r:ℕ} (A:Mx (Fin r) (Fin r) ℝ)
    (c:Fin r->ℝ) (hA:∀ i j,|A i j|<=c j) :
    |A.det|<=(r.factorial:ℝ) * ∏ j:Fin r,c j:=by
  rw[det_apply]
  simp_rw[Units.smul_def,zsmul_eq_mul]
  calc |∑ σ:Equiv.Perm (Fin r),((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i:Fin r,A (σ i) i|
      ≤ ∑ σ:Equiv.Perm (Fin r),|((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i:Fin r,A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _<=∑ _σ:Equiv.Perm (Fin r),∏ j:Fin r,c j:=by
        rf sum_le_sum (fun σ _=>?_)
        rw[abs_mul,Finset.abs_prod]
        have hsign:|((Equiv.Perm.sign σ:ℤ):ℝ)|=1:=by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp[h]
        rw[hsign,one_mul]
        ex zc univ _ _ (fun j _=>abs_nonneg _) (fun j _=>hA (σ j) j)
    _=(Fintype.card (Equiv.Perm (Fin r)):ℝ) * ∏ j:Fin r,c j:=by
        rw[sum_const,card_univ,nsmul_eq_mul]
    _=(r.factorial:ℝ) * ∏ j:Fin r,c j:=by
        rw[Fintype.card_perm,Fintype.card_fin]
lemma second_largest_subset_prod_le {n k:ℕ} (hk1:1<=k) (hkn:k < n)
    (lam:Fin n->ℝ) (hpos:∀ i,0 < lam i) (hmono:Monotone lam)
    (I:Fs (Fin n)) (hI:I.card=n - k)
    (hne:I ≠ uFl (fun j:Fin n=>k<=j.1)) :
    ∏ j ∈ I,lam j ≤
      (lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩) *
        ∏ j ∈ uFl (fun j:Fin n=>k<=j.1),lam j:=by
  let Itop:Fs (Fin n):=uFl (fun j:Fin n=>k<=j.1)
  have hItop_card:Itop.card=n - k:=by
    have hbij:Itop.card=(univ:Fs (Fin (n - k))).card:=by
      rf Finset.card_bij (fun (j:Fin n) hj=>⟨j.1 - k,by
        sp[Itop,mem_filter,mem_univ,true_and] at hj
        om⟩) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a ha b hb hab
        sp[Itop,mem_filter,mem_univ,true_and] at ha hb
        have hval:a.1 - k=b.1 - k:=congrArg Fin.val hab
        ex Fin.ext bo
      · intro t _
        rf ⟨⟨k + t.1,by om⟩,?_,?_⟩
        · simp[Itop]
        · ext; sm
    rw[hbij,card_univ,Fintype.card_fin]
  let A:Fs (Fin n):=I \ Itop
  let B:Fs (Fin n):=Itop \ I
  have hcard_eq:A.card=B.card:=by
    have h1:(I ∩ Itop).card + A.card=I.card:=Finset.card_inter_add_card_sdiff I Itop
    have h2:(Itop ∩ I).card + B.card=Itop.card:=Finset.card_inter_add_card_sdiff Itop I
    rw[Finset.inter_comm] at h2
    om
  have hA_pos:0 < A.card:=by
    by_contra h0
    have hA0:A=∅:=Finset.card_eq_zero.mp bo
    have hsub:I ⊆ Itop:=Finset.sdiff_eq_empty_iff_subset.mp hA0
    ex hne (Finset.eq_of_subset_of_card_le hsub (by rw[hI,hItop_card]))
  set m:ℕ:=A.card with hm_def
  have hA_le:∏ j ∈ A,lam j<=lam ⟨k - 1,by om⟩ ^ m:=by
    calc ∏ j ∈ A,lam j
        ≤ ∏ _j ∈ A,lam ⟨k - 1,by om⟩ :=
          zc A _ _ (fun j _=>(hpos j).le) (fun j hj=>by
            have hnot:j ∉ Itop:=(mem_sdiff.mp hj).2
            sp[Itop,mem_filter,mem_univ,true_and,not_le] at hnot
            exact hmono (show j<=⟨k - 1,by om⟩ by change j.1<=k - 1; om))
      _=lam ⟨k - 1,by om⟩ ^ m:=by rw[prod_const,hm_def]
  have hB_ge:lam ⟨k,hkn⟩ ^ m<=∏ j ∈ B,lam j:=by
    calc lam ⟨k,hkn⟩ ^ m
        = ∏ _j ∈ B,lam ⟨k,hkn⟩:=by rw[prod_const,← hcard_eq,hm_def]
      _<=∏ j ∈ B,lam j :=
          zc B _ _ (fun _ _=>(hpos _).le) (fun j hj=>by
            have hmem:j ∈ Itop:=(mem_sdiff.mp hj).1
            sp[Itop,mem_filter,mem_univ,true_and] at hmem
            exact hmono (show ⟨k,hkn⟩<=j by change k<=j.1; om))
  have hratio_le1:lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩<=1:=by
    rw[div_le_one (hpos _)]
    exact hmono (show (⟨k - 1,by om⟩:Fin n)<=⟨k,hkn⟩ by change k - 1<=k; om)
  have hratio_pos:0 < lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩:=div_pos (hpos _) (hpos _)
  have hpow_le:(lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩) ^ m ≤
      lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩:=by
    have hm1:m=(m - 1) + 1:=by om
    rw[hm1,pow_succ]
    have h1:(lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩) ^ (m - 1)<=1 :=
      pow_le_one₀ hratio_pos.le hratio_le1
    nl
  have hAB:∏ j ∈ A,lam j<=(lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩) * ∏ j ∈ B,lam j:=by
    have h1:lam ⟨k - 1,by om⟩ ^ m ≤
        (lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩) * lam ⟨k,hkn⟩ ^ m:=by
      have hdiv:(lam ⟨k - 1,by om⟩ / lam ⟨k,hkn⟩) ^ m * lam ⟨k,hkn⟩ ^ m =
          lam ⟨k - 1,by om⟩ ^ m:=by
        rw[div_pow,div_mul_cancel₀ _ (pow_pos (hpos _) _).ne']
      rw[← hdiv]
      ex mul_le_mul_of_nonneg_right hpow_le (pow_pos (hpos _) _).le
    ex hA_le.trans (h1.trans (mul_le_mul_of_nonneg_left hB_ge hratio_pos.le))
  have hI_split:∏ j ∈ I,lam j=(∏ j ∈ A,lam j) * ∏ j ∈ I ∩ Itop,lam j:=by
    have h1:=Finset.prod_sdiff (f:=lam) (Finset.inter_subset_left (s₁:=I) (s₂:=Itop))
    have hsdiff:I \ (I ∩ Itop)=A:=by ext x; simp[A]
    rw[hsdiff] at h1
    ex h1.symm
  have hItop_split:∏ j ∈ Itop,lam j=(∏ j ∈ B,lam j) * ∏ j ∈ I ∩ Itop,lam j:=by
    have h1:=Finset.prod_sdiff (f:=lam) (Finset.inter_subset_right (s₁:=I) (s₂:=Itop))
    have hsdiff:Itop \ (I ∩ Itop)=B:=by ext x; simp[B]
    rw[hsdiff] at h1
    ex h1.symm
  have hinter_nonneg:0<=∏ j ∈ I ∩ Itop,lam j:=prod_nonneg (fun j _=>(hpos j).le)
  rw[hI_split,hItop_split,← mul_assoc]
  ex mul_le_mul_of_nonneg_right hAB hinter_nonneg
lemma ze {n r:ℕ}
    (L_inf V:Mx (Fin n) (Fin n) ℝ)
    (I J:Fs (Fin n)) (hI:I.card=r) (hJ:J.card=r)
    (c:Fin n->ℝ) (hLV:∀ i j,|(L_inf * V) i j|<=c j) :
    |((L_inf * V).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det| ≤
      (r.factorial:ℝ) * ∏ j ∈ J,c j:=by
  have h1:=zd
    ((L_inf * V).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ))
    (fun m=>c (J.orderEmbOfFin hJ m))
    (fun i m=>hLV (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ m))
  have hprod:∏ m:Fin r,c (J.orderEmbOfFin hJ m)=∏ j ∈ J,c j:=by
    rf Finset.prod_bij (fun (m:Fin r) _=>J.orderEmbOfFin hJ m)
      (fun m _=>orderEmbOfFin_mem J hJ m) ?_ ?_ ?_
    · intro a _ b _ hab; exact (J.orderEmbOfFin hJ).injective hab
    · intro x hx
      rf ⟨(J.orderIsoOfFin hJ).symm ⟨x,hx⟩,mem_univ _,?_⟩
      ex congrArg Subtype.val ((J.orderIsoOfFin hJ).apply_symm_apply ⟨x,hx⟩)
    · intro _ _; rfl
  rw[hprod] at h1
  ex h1
lemma plucker_cols_linearIndependent {K:Type*} [Field K] {ι:Type*} [Fintype ι] [DecidableEq ι]
    (C:Mx ι ι K) (hdet:C.det ≠ 0) :
    LinearIndependent K (fun j:ι=>fun i:ι=>C i j):=by
  rw[Fintype.linearIndependent_iff]
  intro g hg
  have hmul:C.mulVec g=0:=by
    ext i
    have hi:=congrFun hg i
    simpa[Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hi
  have hunit:IsUnit C.det:=isUnit_iff_ne_zero.mpr hdet
  have hinv:C⁻¹ * C=1:=Matrix.nonsing_inv_mul C hunit
  have hg0:g=0:=by
    calc g=(1:Mx ι ι K).mulVec g:=by sm
      _=(C⁻¹ * C).mulVec g:=by rw[hinv]
      _=C⁻¹.mulVec (C.mulVec g):=by rw[mulVec_mulVec]
      _=0:=by rw[hmul,mulVec_zero]
  intro i
  ex congrFun hg0 i
lemma zf:∀ j:ℕ,
    (2:ℝ) ^ j + (1 / 2:ℝ) * ∑ s ∈ Finset.range j,(3:ℝ) ^ s<=(3:ℝ) ^ j
  | 0=>by nn
  | j + 1=>by
    have ih:=zf j
    rw[Finset.sum_range_succ]
    have h2:(2:ℝ) ^ j<=(3:ℝ) ^ j:=pow_le_pow_left₀ (by nn) (by nn) j
    have h3:(0:ℝ)<=(3:ℝ) ^ j:=by pp
    have hpow2:(2:ℝ) ^ (j + 1)=2 * (2:ℝ) ^ j:=by rg
    have hpow3:(3:ℝ) ^ (j + 1)=3 * (3:ℝ) ^ j:=by rg
    ll
lemma davenport_round_bound {N:ℕ}
    (ρ μ:Fin N->ℝ) (hρ_pos:∀ i,0 < ρ i) (hμ_pos:∀ i,0 < μ i)
    (hρ_anti:Antitone ρ) (hρμ_mono:Monotone (fun i=>ρ i * μ i))
    (τ:Equiv.Perm (Fin N))
    (w u:Fin N->Fin N->ℝ)
    (hw_zero:∀ j r:Fin N,r < j->w j (τ r)=0)
    (hw_bound:∀ j r:Fin N,j<=r->|w j (τ r)|<=(2:ℝ) ^ (j:ℕ) * μ j)
    (ε:Fin N->Fin N->ℝ) (hε:∀ j s:Fin N,|ε j s|<=1 / 2)
    (hu_rec:∀ j r:Fin N,
      u j (τ r)=w j (τ r) + ∑ s ∈ uFl (· < j),ε j s * u s (τ r)) :
    ∀ j r:Fin N,ρ r * |u j (τ r)|<=(3:ℝ) ^ (j:ℕ) * (ρ j * μ j):=by
  suffices h:∀ m:ℕ,∀ (j:Fin N),j.1=m →
      ∀ r:Fin N,ρ r * |u j (τ r)|<=(3:ℝ) ^ m * (ρ j * μ j) by
    intro j r
    ex h j.1 j rfl r
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm r
    rw[hu_rec j r]
    have hρr:0 < ρ r:=hρ_pos r
    have htri:ρ r * |w j (τ r) + ∑ s ∈ uFl (· < j),ε j s * u s (τ r)| ≤
        ρ r * |w j (τ r)| +
          ∑ s ∈ uFl (· < j),
            |ε j s| * (ρ r * |u s (τ r)|):=by
      have h1:|w j (τ r) + ∑ s ∈ uFl (· < j),ε j s * u s (τ r)| ≤
          |w j (τ r)| + ∑ s ∈ uFl (· < j),|ε j s * u s (τ r)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      calc ρ r * |w j (τ r) + ∑ s ∈ uFl (· < j),ε j s * u s (τ r)|
          ≤ ρ r * (|w j (τ r)| + ∑ s ∈ uFl (· < j),|ε j s * u s (τ r)|) :=
            mul_le_mul_of_nonneg_left h1 hρr.le
        _=ρ r * |w j (τ r)| + ∑ s ∈ uFl (· < j),|ε j s| * (ρ r * |u s (τ r)|):=by
            rw[mul_add,mul_sum]
            congr 1
            rf sum_congr rfl (fun s _=>?_)
            rw[abs_mul]
            rg
    have hterm1:ρ r * |w j (τ r)|<=(2:ℝ) ^ m * (ρ j * μ j):=by
      by_cases hrj:r < j
      · rw[hw_zero j r hrj,abs_zero,mul_zero]
        have:0 < ρ j * μ j:=mul_pos (hρ_pos j) (hμ_pos j)
        pp
      · push Not at hrj
        have hρ_le:ρ r<=ρ j:=hρ_anti hrj
        have hw_le:|w j (τ r)|<=(2:ℝ) ^ m * μ j:=by
          rw[← hjm]; exact hw_bound j r hrj
        calc ρ r * |w j (τ r)|
            ≤ ρ j * ((2:ℝ) ^ m * μ j) :=
              mul_le_mul hρ_le hw_le (abs_nonneg _) (hρ_pos j).le
          _=(2:ℝ) ^ m * (ρ j * μ j):=by rg
    have hterm2 :
        ∑ s ∈ uFl (· < j),|ε j s| * (ρ r * |u s (τ r)|) ≤
        ((1 / 2:ℝ) * ∑ s ∈ Finset.range m,(3:ℝ) ^ s) * (ρ j * μ j):=by
      have hsum_le :
          ∑ s ∈ uFl (· < j),|ε j s| * (ρ r * |u s (τ r)|) ≤
          ∑ s ∈ uFl (· < j),
            ((1 / 2:ℝ) * (3:ℝ) ^ (s:ℕ)) * (ρ j * μ j):=by
        rf sum_le_sum (fun s hs=>?_)
        sp[mem_filter,mem_univ,true_and] at hs
        have hsm:s.1 < m:=by om
        have hih:=ih s.1 hsm s rfl r
        have hρμ_le:ρ s * μ s<=ρ j * μ j:=hρμ_mono hs.le
        have h1:ρ r * |u s (τ r)|<=(3:ℝ) ^ (s:ℕ) * (ρ j * μ j) :=
          hih.trans (mul_le_mul_of_nonneg_left hρμ_le bp)
        calc |ε j s| * (ρ r * |u s (τ r)|)
            ≤ (1 / 2:ℝ) * ((3:ℝ) ^ (s:ℕ) * (ρ j * μ j)) :=
              mul_le_mul (hε j s) h1 (mul_nonneg hρr.le (abs_nonneg _)) (by nn)
          _=((1 / 2:ℝ) * (3:ℝ) ^ (s:ℕ)) * (ρ j * μ j):=by rg
      rf hsum_le.trans ?_
      rw[← sum_mul,← mul_sum]
      rf mul_le_mul_of_nonneg_right ?_ (mul_pos (hρ_pos j) (hμ_pos j)).le
      rf mul_le_mul_of_nonneg_left ?_ (by nn)
      have hbij :
          ∑ s ∈ uFl (· < j),(3:ℝ) ^ (s:ℕ) =
          ∑ k ∈ Finset.range m,(3:ℝ) ^ k:=by
        rf Finset.sum_bij (fun (s:Fin N) _=>s.1) ?_ ?_ ?_ ?_
        · intro s hs
          sp[mem_filter,mem_univ,true_and] at hs
          ex Finset.mem_range.mpr bo
        · intro s1 _ s2 _ h; exact Fin.ext h
        · intro k hk
          have hkm:k < m:=Finset.mem_range.mp hk
          have hkN:k < N:=lt_trans hkm (hjm ▸ j.2)
          rf ⟨⟨k,hkN⟩,?_,rfl⟩
          sp[mem_filter,mem_univ,true_and,Fin.lt_def]
          om
        · intro _ _; rfl
      rw[hbij]
    have hgeom:=zf m
    have hρμ_pos:0 < ρ j * μ j:=mul_pos (hρ_pos j) (hμ_pos j)
    calc ρ r * |w j (τ r) + ∑ s ∈ uFl (· < j),ε j s * u s (τ r)|
        ≤ (2:ℝ) ^ m * (ρ j * μ j) +
            ((1 / 2:ℝ) * ∑ s ∈ Finset.range m,(3:ℝ) ^ s) * (ρ j * μ j) :=
          htri.trans (add_le_add hterm1 hterm2)
      _=((2:ℝ) ^ m + (1 / 2:ℝ) * ∑ s ∈ Finset.range m,(3:ℝ) ^ s) * (ρ j * μ j):=by rg
      _<=(3:ℝ) ^ m * (ρ j * μ j):=mul_le_mul_of_nonneg_right hgeom hρμ_pos.le
lemma penultimate_davenport_weights {N:ℕ} (hN:2<=N)
    (μ:Fin N->ℝ) (hμ_pos:∀ i,0 < μ i) (hμ_mono:Monotone μ) :
    ∃ ρ:Fin N->ℝ,
      (∀ i,0 < ρ i) ∧
      Antitone ρ ∧
      Monotone (fun i=>ρ i * μ i) ∧
      (∏ i:Fin N,ρ i=1) ∧
      (∀ i:Fin N,i.1 < N - 1 →
        ρ i * μ i =
          ((∏ j:Fin N,μ j) * (μ ⟨N - 2,by om⟩ / μ ⟨N - 1,by om⟩)) ^ ((1:ℝ) / N)):=by
  let last:Fin N:=⟨N - 1,by om⟩
  let pen:Fin N:=⟨N - 2,by om⟩
  let P:ℝ:=∏ j ∈ univ.erase last,μ j
  have hP_pos:0 < P:=prod_pos (fun j _=>hμ_pos j)
  have hprod_split:∏ j:Fin N,μ j=μ last * P :=
    (mul_prod_erase univ μ (mem_univ last)).symm
  let t:ℝ:=(P * μ pen) ^ ((1:ℝ) / N)
  have ht_pos:0 < t:=Real.rpow_pos_of_pos (mul_pos hP_pos (hμ_pos pen)) _
  have hN_pos:(0:ℝ) < (N:ℝ):=by exact_mod_cast (show 0 < N by om)
  have ht_pow:t ^ N=P * μ pen:=by
    dsimp only [t]
    rw[← Real.rpow_natCast,← Real.rpow_mul (mul_pos hP_pos (hμ_pos pen)).le]
    have h1:((1:ℝ) / (N:ℝ)) * (N:ℝ)=1:=one_div_mul_cancel hN_pos.ne'
    rw[h1,Real.rpow_one]
  let ρ:Fin N->ℝ:=fun i=>if i=last then P / t ^ (N - 1) else t / μ i
  have hρ_last:ρ last=P / t ^ (N - 1):=by simp[ρ]
  have hρ_ne:∀ i:Fin N,i ≠ last->ρ i=t / μ i:=fun i hi=>by simp[ρ,hi]
  have hρ_last_eq:ρ last=t / μ pen:=by
    rw[hρ_last]
    have hpow:t ^ N=t * t ^ (N - 1):=by
      have hN':N=(N - 1) + 1:=by om
      conv_lhs=>rw[hN',pow_succ']
    have ht1:t ^ (N - 1) ≠ 0:=(pow_pos ht_pos _).ne'
    have hμp:μ pen ≠ 0:=(hμ_pos pen).ne'
    rw[div_eq_div_iff ht1 hμp]
    ll
  have hne_of_le_ne:∀ i j:Fin N,i<=j->j ≠ last->i ≠ last:=by
    intro i j hij hj hi
    have h1:i.1<=j.1:=hij
    have h2:i.1=N - 1:=congrArg Fin.val hi
    have h3:j.1 < N:=j.2
    ex hj (Fin.ext bo)
  rf ⟨ρ,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi:i=last
    · rw[hi,hρ_last_eq]; exact div_pos ht_pos (hμ_pos pen)
    · rw[hρ_ne i hi]; exact div_pos ht_pos (hμ_pos i)
  · intro i j hij
    by_cases hj:j=last
    · rw[hj,hρ_last_eq]
      by_cases hi:i=last
      · rw[hi,hρ_last_eq]
      · rw[hρ_ne i hi]
        have hipen:i<=pen:=by
          have:i.1 ≠ N - 1:=fun h=>hi (Fin.ext h)
          change i.1<=N - 2; om
        ex div_le_div_of_nonneg_left ht_pos.le (hμ_pos i) (hμ_mono hipen)
    · have hi:i ≠ last:=hne_of_le_ne i j hij hj
      rw[hρ_ne i hi,hρ_ne j hj]
      ex div_le_div_of_nonneg_left ht_pos.le (hμ_pos i) (hμ_mono hij)
  · intro i j hij
    dsimp only
    by_cases hj:j=last
    · rw[hj,hρ_last_eq]
      have hpen_le:μ pen<=μ last:=hμ_mono (by change N - 2<=N - 1; om)
      have ht_le:t<=(t / μ pen) * μ last:=by
        rw[div_mul_eq_mul_div,le_div_iff₀ (hμ_pos pen)]
        ex mul_le_mul_of_nonneg_left hpen_le ht_pos.le
      by_cases hi:i=last
      · rw[hi,hρ_last_eq]
      · rw[hρ_ne i hi,div_mul_cancel₀ t (hμ_pos i).ne']
        ex ht_le
    · have hi:i ≠ last:=hne_of_le_ne i j hij hj
      rw[hρ_ne i hi,hρ_ne j hj,div_mul_cancel₀ t (hμ_pos i).ne',div_mul_cancel₀ t (hμ_pos j).ne']
  · rw[← mul_prod_erase univ ρ (mem_univ last),hρ_last]
    have hrest:∏ i ∈ univ.erase last,ρ i=t ^ (N - 1) / P:=by
      have hcongr:∏ i ∈ univ.erase last,ρ i =
          ∏ i ∈ univ.erase last,(t / μ i) :=
        prod_congr rfl (fun i hi=>hρ_ne i (Finset.ne_of_mem_erase hi))
      rw[hcongr,Finset.prod_div_distrib,prod_const]
      have hcard:(univ.erase last).card=N - 1:=by
        rw[card_erase_of_mem (mem_univ last),card_univ,Fintype.card_fin]
      rw[hcard]
    rw[hrest]
    have hPne:P ≠ 0:=hP_pos.ne'
    have htne:t ^ (N - 1) ≠ 0:=(pow_pos ht_pos _).ne'
    field_simp
  · intro i hi
    have hne:i ≠ last:=fun h=>by
      have:i.1=N - 1:=congrArg Fin.val h
      om
    rw[hρ_ne i hne,div_mul_cancel₀ t (hμ_pos i).ne']
    dsimp only [t]
    congr 1
    rw[hprod_split]
    have hlast_ne:μ last ≠ 0:=(hμ_pos last).ne'
    change P * μ pen=μ last * P * (μ pen / μ last)
    field_simp
lemma pivoted_triangularization {N:ℕ}
    (y:Fin N->(Fin N->ℝ)) (hli:LinearIndependent ℝ y)
    (μ:Fin N->ℝ) (hy:∀ j i:Fin N,|y j i|<=μ j) :
    ∃ (τ:Equiv.Perm (Fin N)) (w:Fin N->(Fin N->ℝ)),
      (∀ j r:Fin N,r < j->w j (τ r)=0) ∧
      (∀ j i:Fin N,|w j i|<=(2:ℝ) ^ (j:ℕ) * μ j) ∧
      (∀ j:Fin N,y j - w j ∈ Submodule.span ℝ (y '' {s:Fin N | s < j})):=by
  have hstep:∀ m:ℕ,m<=N →
      ∃ (τ:Fin m->Fin N) (w:Fin N->(Fin N->ℝ)),
        Function.Injective τ ∧
        (∀ (j:Fin N) (r:Fin m),r.1 < j.1->w j (τ r)=0) ∧
        (∀ (j i:Fin N),|w j i|<=(2:ℝ) ^ (min m j.1) * μ j) ∧
        (∀ (j:Fin N),y j - w j ∈ Submodule.span ℝ (y '' {s:Fin N | s.1 < min m j.1})):=by
    intro m
    induction m with
    | zero =>
      intro _
      rf ⟨Fin.elim0,y,fun a=>Fin.elim0 a,fun _ r=>Fin.elim0 r,?_,?_⟩
      · intro j i; simpa using hy j i
      · intro j; sm
    | succ m ih =>
      intro hm1
      obtain ⟨τ,w,hτ_inj,hw_zero,hw_bd,hw_span⟩:=ih bo
      let j0:Fin N:=⟨m,by om⟩
      have hw0_ne:w j0 ≠ 0:=by
        intro h0
        have hmem:=hw_span j0
        rw[h0,sub_zero] at hmem
        have hmin:min m j0.1=m:=by simp[j0]
        rw[hmin] at hmem
        have hnot:j0 ∉ ({s:Fin N | s.1 < m}:Set (Fin N)):=by simp[j0]
        ex hli.notMem_span_image hnot hmem
      let S:Fs (Fin N):=univ \ (univ.image τ)
      have hS_ne:S.Nonempty:=by
        obtain ⟨i_nz,hi_nz⟩:∃ i,w j0 i ≠ 0:=by
          by_contra hall
          push Not at hall
          ex hw0_ne (funext hall)
        rf ⟨i_nz,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
        intro himg
        obtain ⟨r,_,hr⟩:=mem_image.mp himg
        ex hi_nz (hr ▸ hw_zero j0 r r.2)
      obtain ⟨p,hpS,hp_max⟩:=Finset.exists_max_image S (fun i=>|w j0 i|) hS_ne
      have hp_not_img:∀ r:Fin m,τ r ≠ p:=by
        intro r hr
        ex (mem_sdiff.mp hpS).2 (mem_image.mpr ⟨r,mem_univ r,hr⟩)
      have hp_ge_all:∀ i:Fin N,|w j0 i|<=|w j0 p|:=by
        intro i
        by_cases hi:i ∈ S
        · exact hp_max i hi
        · have himg:i ∈ univ.image τ:=by
            by_contra hnot
            ex hi (mem_sdiff.mpr ⟨mem_univ _,hnot⟩)
          obtain ⟨r,_,hr⟩:=mem_image.mp himg
          rw[← hr,hw_zero j0 r r.2,abs_zero]
          ex abs_nonneg _
      have hp_ne:w j0 p ≠ 0:=by
        intro hp0
        ap hw0_ne
        ext i
        have hle:=hp_ge_all i
        rw[hp0,abs_zero] at hle
        ex abs_nonpos_iff.mp hle
      let τ':Fin (m + 1)->Fin N:=fun r =>
        if hr:r.1 < m then τ ⟨r.1,hr⟩ else p
      have hτ'_inj:Function.Injective τ':=by
        intro r1 r2 heq
        dsimp only [τ'] at heq
        split_ifs at heq with h1 h2 h2
        · have h:=hτ_inj heq
          have hv:(⟨r1.1,h1⟩:Fin m).1=(⟨r2.1,h2⟩:Fin m).1:=congrArg Fin.val h
          ex Fin.ext hv
        · exact absurd heq (hp_not_img ⟨r1.1,h1⟩)
        · exact absurd heq.symm (hp_not_img ⟨r2.1,h2⟩)
        · exact Fin.ext bo
      let w':Fin N->(Fin N->ℝ):=fun j =>
        if m < j.1 then w j - (w j p / w j0 p) • w j0 else w j
      rf ⟨τ',w',hτ'_inj,?_,?_,?_⟩
      · intro j r hrj
        dsimp only [τ',w']
        by_cases hmj:m < j.1 <;> by_cases hrm:r.1 < m
        · sp[hmj,hrm,↓reduceIte,↓reduceDIte,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
          rw[hw_zero j ⟨r.1,hrm⟩ bo,hw_zero j0 ⟨r.1,hrm⟩ hrm,mul_zero,sub_zero]
        · sp[hmj,hrm,↓reduceIte,↓reduceDIte,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
          rw[div_mul_cancel₀ _ hp_ne,sub_self]
        · sp[hmj,hrm,↓reduceIte,↓reduceDIte]
          ex hw_zero j ⟨r.1,hrm⟩ hrj
        · om
      · intro j i
        dsimp only [w']
        split_ifs with hmj
        · have hmin1:min (m + 1) j.1=m + 1:=by om
          have hmin0:min m j.1=m:=by om
          rw[hmin1]
          sp[Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
          have hji:|w j i|<=(2:ℝ) ^ m * μ j:=by simpa[hmin0] using hw_bd j i
          have hjp:|w j p|<=(2:ℝ) ^ m * μ j:=by simpa[hmin0] using hw_bd j p
          have hratio:|w j0 i| / |w j0 p|<=1 :=
            (div_le_one (abs_pos.mpr hp_ne)).mpr (hp_ge_all i)
          have hterm:|w j p / w j0 p * w j0 i|<=|w j p|:=by
            rw[abs_mul,abs_div]
            calc |w j p| / |w j0 p| * |w j0 i|
                = |w j p| * (|w j0 i| / |w j0 p|):=by rg
              _<=|w j p| * 1:=mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
              _=|w j p|:=mul_one _
          calc |w j i - w j p / w j0 p * w j0 i|
              ≤ |w j i| + |w j p / w j0 p * w j0 i|:=abs_sub _ _
            _<=(2:ℝ) ^ m * μ j + (2:ℝ) ^ m * μ j:=add_le_add hji (hterm.trans hjp)
            _=(2:ℝ) ^ (m + 1) * μ j:=by rg
        · have hmin_eq:min (m + 1) j.1=min m j.1:=by om
          rw[hmin_eq]
          ex hw_bd j i
      · intro j
        dsimp only [w']
        split_ifs with hmj
        · have hmin1:min (m + 1) j.1=m + 1:=by om
          have hmin0:min m j.1=m:=by om
          rw[hmin1]
          have hsub_set:y '' {s:Fin N | s.1 < m} ⊆ y '' {s:Fin N | s.1 < m + 1} :=
            Set.image_mono (show ({s:Fin N | s.1 < m}:Set (Fin N)) ⊆ {s:Fin N | s.1 < m + 1}
              from fun s hs=>Nat.lt_succ_of_lt hs)
          have h1:y j - w j ∈ Submodule.span ℝ (y '' {s:Fin N | s.1 < m + 1}) :=
            Submodule.span_mono hsub_set (by simpa[hmin0] using hw_span j)
          have h2:y j0 ∈ Submodule.span ℝ (y '' {s:Fin N | s.1 < m + 1}) :=
            Submodule.subset_span ⟨j0,by simp[j0],rfl⟩
          have h3:y j0 - w j0 ∈ Submodule.span ℝ (y '' {s:Fin N | s.1 < m + 1}) :=
            Submodule.span_mono hsub_set (by simpa[j0] using hw_span j0)
          have hwj0:w j0 ∈ Submodule.span ℝ (y '' {s:Fin N | s.1 < m + 1}):=by
            have heq:w j0=y j0 - (y j0 - w j0):=by abel
            rw[heq]
            ex Submodule.sub_mem _ h2 h3
          have heq:y j - (w j - (w j p / w j0 p) • w j0) =
              (y j - w j) + (w j p / w j0 p) • w j0:=by abel
          rw[heq]
          ex Submodule.add_mem _ h1 (Submodule.smul_mem _ _ hwj0)
        · have hmin_eq:min (m + 1) j.1=min m j.1:=by om
          rw[hmin_eq]
          ex hw_span j
  obtain ⟨τ0,w,hτ0_inj,hw_zero,hw_bd,hw_span⟩:=hstep N le_rfl
  let τ:Equiv.Perm (Fin N):=Equiv.ofBijective τ0 (Finite.injective_iff_bijective.mp hτ0_inj)
  rf ⟨τ,w,?_,?_,?_⟩
  · intro j r hrj
    ex hw_zero j r hrj
  · intro j i
    have hmin:min N j.1=j.1:=Nat.min_eq_right j.2.le
    simpa[hmin] using hw_bd j i
  · intro j
    have hmin:min N j.1=j.1:=Nat.min_eq_right j.2.le
    have hset:({s:Fin N | s.1 < min N j.1}:Set (Fin N))={s:Fin N | s < j}:=by
      ext s
      sp[Set.mem_ofPred_eq,hmin,Fin.lt_def]
    rw[← hset]
    ex hw_span j
lemma finite_grid_approx (M step:ℝ) (_hM:0<=M) (hstep:0 < step)
    (y:ℝ) (hlo:-M<=y) (hhi:y<=M) :
    ∃ q:ℤ,
      |q|<=⌈M / step⌉ ∧
      |y - (q:ℝ) * step|<=step:=by
  let q:ℤ:=⌊y / step⌋
  rf ⟨q,?_,?_⟩
  · have h1:-(M / step)<=y / step:=by
      rw[← neg_div]; exact div_le_div_of_nonneg_right hlo hstep.le
    have h2:y / step<=M / step:=div_le_div_of_nonneg_right hhi hstep.le
    have hq_le:(q:ℝ)<=M / step:=(Int.floor_le (y / step)).trans h2
    have hceil_ge:M / step<=(⌈M / step⌉:ℝ):=Int.le_ceil (M / step)
    have hq_upper:q<=⌈M / step⌉:=by
      exact_mod_cast hq_le.trans hceil_ge
    have hq_lower:-⌈M / step⌉<=q:=by
      have hfloor_ge:-(M / step) - 1 < (q:ℝ):=by
        linarith [Int.sub_one_lt_floor (y / step)]
      have hneg_ceil:(-(⌈M / step⌉:ℤ):ℝ) - 1 < (q:ℝ):=by
        ll
      have hint:-⌈M / step⌉ - 1 < q:=by exact_mod_cast hneg_ceil
      om
    ex abs_le.mpr ⟨hq_lower,hq_upper⟩
  · have hfl1:(q:ℝ)<=y / step:=Int.floor_le (y / step)
    have hfl2:y / step < (q:ℝ) + 1:=Int.lt_floor_add_one (y / step)
    have hmul1:(q:ℝ) * step<=y:=(le_div_iff₀ hstep).mp hfl1
    have hmul2:y < ((q:ℝ) + 1) * step:=(div_lt_iff₀ hstep).mp hfl2
    rw[abs_le]
    cs <;> ll
lemma compound_mulVec_coord_bound {n r:ℕ}
    (L_inf V:Mx (Fin n) (Fin n) ℝ)
    (I J:Comb n r) (c:Fin n->ℝ) (hLV:∀ i j,|(L_inf * V) i j|<=c j) :
    |((compoundMatrix r L_inf).mulVec (pluckerVec (V.submatrix id (combEmb J)))) I| ≤
      (r.factorial:ℝ) * ∏ j ∈ J.1,c j:=by
  have h1:=congrFun (pluckerVec_mul L_inf (V.submatrix id (combEmb J))) I
  rw[← h1]
  have hsub:(L_inf * V.submatrix id (combEmb J)).submatrix (combEmb I) id =
      (L_inf * V).submatrix (combEmb I) (combEmb J):=by
    ext a b; simp[Matrix.mul_apply]
  change |((L_inf * V.submatrix id (combEmb J)).submatrix (combEmb I) id).det| ≤
    (r.factorial:ℝ) * ∏ j ∈ J.1,c j
  rw[hsub]
  ex ze L_inf V I.1 J.1 I.2 J.2 c hLV
end S0334IntermediateBranch
end
section
section
open MvPolynomial
local syntax "mN"(ident"="term),+:command
local macro_rules|`(mN $[$a=$b],*)=>do return Lean.mkNullNode (←(a.zip b).mapM fun (x,t)=>`(local notation $(Lean.Syntax.mkStrLit x.getId.toString):str=>$t))
mN T=MvPolynomial,I=Real.log,O=Fin,Z=ℤ,U=ℕ,V=ℚ,J=ℝ,Ar=Submodule.mem_span_range_iff_exists_fun,Au=support_nonempty.mpr,Av=Real.rpow_le_rpow_of_exponent_le,Aw=mem_support_iff.mp,Ax=Finsupp.prod_of_support_subset,Ay=eval₂Hom_monomial,Az=one_le_mul_of_one_le_of_one_le,AA=Finsupp.equivFunOnFinite.symm,AB=Finsupp.notMem_support_iff.mp,AC=mem_support_iff,AD=AddMonoidAlgebra.coeff_zero,AE=C_mul_monomial,AF=coeff_monomial,AG=Submodule.coe_smul_of_tower,AH=Finset.card_image_le.trans,AI=Finset.mem_antidiagonal.mp,F=mul_le_mul_of_nonneg_right,AK=Finset.abs_sum_le_sum_abs,AL=map_monomial,N=mul_le_mul_of_nonneg_left,AN=Finset.disjoint_left.mpr,AO=Fintype.equivFinOfCardEq,AP=coeff_C_mul,AQ=eval₂Hom_X',AR=monomial_eq,AS=ringHom_ext,AU=Finset.exists_max_image,AV=Finset.mem_image_of_mem,AW=Finset.sum_erase_eq_sub,AX=Finsupp.mem_support_iff,AY=Finsupp.single_eq_of_ne,AZ=eval₂Hom_C,B0=Nat.gcd_pos_of_pos_left,B1=Real.one_lt_exp_iff.mpr,B2=mul_lt_mul_of_pos_right,B3=Equiv.apply_symm_apply,B4=Finset.sum_add_distrib,B5=Finset.sum_sub_distrib,B6=Fintype.prod_prod_type,B7=Matrix.transpose_apply,B8=coeff_sum,B9=le_mul_of_one_le_right,Ba=le_of_mul_le_mul_right,Bb=Classical.choose_spec,Bc=Finset.mem_filter.mpr,Bd=Finset.mul_prod_erase,Be=Fintype.sum_prod_type,Bf=Matrix.transpose_smul,Bg=eval₂Hom,Bh=le_mul_of_one_le_left,Bi=Finset.add_sum_erase,Bj=Finset.filter_subset,Bk=Finset.mem_erase.mpr,K=Finset.mem_filter.mp,Bm=Finset.sum_eq_single,Bn=Int.cast_ne_zero.mpr,Bo=Int.mul_ediv_cancel',Bp=Matrix.mulVec_mulVec,Bq=Matrix.transpose_mul,Br=Matrix.transpose_one,Bs=Nat.cast_ne_zero.mpr,Bt=Nat.mul_dvd_mul_left,Bu=Nat.mul_le_mul_right,Bv=Nat.pow_le_pow_right,Bw=Real.rpow_pos_of_pos,Bx=Real.rpow_sum_of_pos,Bz=Finset.mem_erase.mp,BA=Finset.mem_image.mp,BB=Finset.mem_union.mp,BC=Finset.prod_eq_zero,BD=Int.cast_eq_zero.mp,BE=Int.natCast_dvd.mpr,BF=Matrix.adjugate_mul,BG=as_sum,BH=eval_C,BI=eval_X,BJ=Nat.mul_div_cancel',BK=Nat.pow_le_pow_left,BL=Finset.prod_nonneg,BM=Finset.prod_subset,BN=Finset.subset_univ,BO=Finset.sum_eq_zero,BP=Finsupp.tsub_apply,BQ=Int.natAbs_pos.mpr,BR=Int.natCast_dvd.mp,BS=Int.natCast_natAbs,BT=Matrix.mulVec_zero,BU=Matrix.smul_mulVec,BV=RingHom.comp_apply,BW=one_div_mul_eq_div,BX=Classical.decPred,BY=Finset.mem_filter,BZ=Finset.prod_const,C4=Finset.prod_union,C5=Finset.sum_insert,P=Finset.sum_le_sum,C7=Finset.sum_nonneg,C8=Finset.sum_subset,C9=Finset.univ.erase,Ca=Finsupp.add_apply,Cb=Int.abs_eq_natAbs,Cc=Matrix.det_apply',Cd=Matrix.one_mulVec,Ce=eval,Cf=Nat.gcd_dvd_right,Cg=Nat.le_succ_of_le,Ch=RingHom.congr_fun,Cj=pow_le_pow_right₀,Ck=Classical.choose,Cl=Finset.card_univ,Cm=Finset.mem_erase,Cn=Finset.prod_cons,Co=Finset.sum_apply,Cp=Finset.sum_const,Cq=Fintype.card_coe,Cr=Fintype.card_fin,Cs=Int.cast_natCast,Ct=Matrix.mul_apply,Cu=Matrix.updateRow,Cv=map,Cw=Nat.cast_pos.mpr,Cx=Nat.gcd_dvd_left,Cy=mul_left_cancel₀,B=Finset.mem_univ,CA=Finset.prod_bij,CB=Finset.prod_pos,CC=Finset.sum_comm,CD=Finset.univ.sup,CE=Int.castRingHom,CF=Int.natAbs_zero,CG=Matrix.of_apply,CH=Module.finBasis,CI=Nat.prime_three,CJ=Pi.single_apply,CK=Rat.num_div_den,CL=Real.log_le_log,CM=Real.log_nonneg,CN=div_mul_cancel₀,CO=Finset.le_sup',CP=Finset.mul_sum,CQ=Finset.sum_mul,CR=Int.one_le_abs,CS=Module.finrank,CT=C,CU=lt_of_lt_of_le,CV=Finset.sup_le,CW=Int.cast_prod,CX=Nat.cast_prod,CY=Nat.factorial,CZ=Nat.le_of_dvd,D0=Nat.prime_two,D3=Pi.smul_apply,D4=Pi.zero_apply,D5=Real.rpow_add,D6=abs_of_nonneg,D7=Int.cast_abs,D8=Int.cast_mul,D9=Int.cast_pow,Da=Int.cast_sum,Db=Nat.succ_pos,Dc=Pi.add_apply,Dd=Real.exp_add,De=Real.exp_pos,Df=Real.log_exp,Dg=Real.log_mul,Dh=Real.log_pos,Di=Real.log_pow,Q=le_max_right,Dk=Fin.le_last,Dl=Finset.univ,Dm=Nat.dvd_gcd,Dn=Nat.le_ceil,Dp=Nat.mul_pos,Dq=Nat.zero_le,Dr=Subtype.ext,Ds=div_le_iff₀,Dt=div_lt_iff₀,Du=le_div_iff₀,R=le_max_left,Dw=smul_eq_mul,Dx=zero_lt_one,Dy=Nat.choose,Dz=abs_nonneg,DA=div_nonneg,DB=mul_le_mul,DC=pow_nonneg,DD=Submodule,DE=congr_arg,DF=mul_assoc,DG=Fin.last,DH=Prod.ext,G=Real.exp,DJ=add_zero,DK=congrArg,W=congrFun,DM=le_trans,DN=map_prod,DO=map_zero,H=monomial,Y=mul_comm,DR=mul_zero,DS=pow_zero,DT=Fin.ext,DU=Nat.gcd,DV=abs_mul,DW=map_add,DX=map_mul,DY=map_pow,DZ=map_sum,E0=mul_one,E1=mul_pos,E3=mul_sub,E4=one_mul,E5=pow_mul,E=Finset,D=Matrix,L=absurd,Ea=A.X4,Eb=A.Z0,Ec=A.Zd,Ed=A.X6,Ee=A.Z1,Eg=A.YU,Ei=A.Z4,Ej=A.YA,Ek=A.ZY,Em=A.Yo,Eu=Pi.single,Ev=Nat.cast_nonneg,S9=Finset.sum_congr rfl,P9=Finset.prod_congr rfl
local macro "tp":tactic=>`(tactic|positivity)
local macro "tl":tactic=>`(tactic|linarith)
local macro "tn":tactic=>`(tactic|nlinarith)
local macro "to":tactic=>`(tactic|omega)
local macro "rg":tactic=>`(tactic|ring)
local macro "nn":tactic=>`(tactic|norm_num)
local macro "p0":tactic=>`(tactic|push_cast)
local macro "n0":tactic=>`(tactic|norm_cast)
local macro "f0":tactic=>`(tactic|field_simp)
local macro "g0":tactic=>`(tactic|gcongr)
local macro "l0":tactic=>`(tactic|constructor)
local macro "si":tactic=>`(tactic|split_ifs)
local macro "s0":tactic=>`(tactic|simp)
local macro "c1":tactic=>`(tactic|congr 1)
local macro "c2":tactic=>`(tactic|congr 2)
local macro "tm" t:term:tactic=>`(tactic|exact_mod_cast $t)
local macro "te" t:term:tactic=>`(tactic|exact $t)
local macro "tr" t:term:tactic=>`(tactic|refine $t)
local macro "ta" t:term:tactic=>`(tactic|apply $t)
local macro "bk" h:ident:tactic=>`(tactic|by_contra $h)
local macro "bc" h:ident ":" t:term:tactic=>`(tactic|by_cases $h : $t)
local macro "ti" x:ident:tactic=>`(tactic|intro $x:term)
local macro "i2" a:ident b:ident:tactic=>`(tactic|intro $a:term $b:term)
local macro "i3" a:ident b:ident c:ident:tactic=>`(tactic|intro $a:term $b:term $c:term)
local macro "ds" "[" ts:Lean.Parser.Tactic.simpLemma,* "]":tactic=>`(tactic|dsimp only[$ts,*])
local macro "so" "[" ts:Lean.Parser.Tactic.simpLemma,* "]":tactic=>`(tactic|simp only[$ts,*])
local macro "sp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]":tactic=>`(tactic|simp[$ts,*])
local macro "sa" "[" ts:Lean.Parser.Tactic.simpLemma,* "]":tactic=>`(tactic|simpa[$ts,*])
local macro "su" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" t:term:tactic=>`(tactic|simpa[$ts,*] using $t)
local macro "tl" "[" ts:term,* "]":tactic=>`(tactic|linarith[$ts,*])
local macro "tn" "[" ts:term,* "]":tactic=>`(tactic|nlinarith[$ts,*])
local macro "ob" p:rcasesPat ":=" t:term:tactic=>`(tactic|obtain $p := $t)
local macro "v" h:ident ":" t:term ":=" p:term:tactic=>`(tactic|have $h : $t := $p)
local macro "v" h:ident ":=" p:term:tactic=>`(tactic|have $h := $p)
local macro "fx" xs:ident+:tactic=>`(tactic|funext $xs*)
local macro "p1":term=>`(by tp)
local macro "o1":term=>`(by to)
local macro "l1":term=>`(by tl)
local macro "r1":term=>`(by rg)
local macro "n1":term=>`(by nn)
local macro "s1":term=>`(by s0)
local macro "E2" m:term:max n:term:max : term=>`((O ($m+1)×O $n)→₀U)
local macro "I2" m:term:max n:term:max : term=>`(O ($m+1)×O $n)
local macro "M2" n:term:max : term=>`(Matrix (O $n) (O $n) Z)
local macro "F1" m:term:max : term=>`(O ($m+1))
local macro "F0" n:term:max : term=>`(O ($n-1))
local macro "Z1" n:term:max : term=>`((O $n->Z))
namespace SubspaceNDCore
open Finset BigOperators MvPolynomial
lemma A0 {n:U} (hn:2<=n) {u:Z1 n} (hu:Ei u) :
  ∃(a7 ab:O n) (v:O 2->Z),a7≠ab/\u a7≠0/\Ei v/\v 0≠0 /\(-(u ab:V)/(u a7:V)=-(v 1:V)/(v 0:V)) /\Eb u<=(Eb v)^(n-1):=by
 ob ⟨q,_,l⟩:=AU Dl (λ i:O n=>(u i).natAbs) ⟨⟨0,by to⟩,B _⟩;v a8:Eb u=(u q).natAbs:=le_antisymm
  (CV λ i _=>l i (B i))
  (Finset.le_sup (f:=λ i=>(u i).natAbs) (B q))
 v o:u q≠0:=λ h0=>by
  ob ⟨i,hi⟩:=hu 2 D0;v af:=l i (B i);rw[h0,CF] at af;te hi (by rw[Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero af)];te dvd_zero _)
 v j:=BQ o;let a:=C9 q;v a2:a.card=n-1:=(by rw[Finset.card_erase_of_mem (B q),Finset.card_fin]);let b:=λ k:O n=>(u q).natAbs/DU (u q).natAbs (u k).natAbs
 v t:(u q).natAbs∣∏ k∈a,b k:=by
  rw[Nat.dvd_iff_prime_pow_dvd_dvd];intro p e hp ac;rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · s0
  · ob ⟨k,s⟩:=hu p hp;v aj:k≠q:=λ heq=>s (BE ((heq▸(dvd_pow_self p he_pos.ne').trans ac)));v y:¬ p∣DU (u q).natAbs (u k).natAbs:=λ h=>s (BE (h.trans (Cf _ _)))
    v a1:p^e∣b k:=by rw[<-BJ (Cx (u q).natAbs (u k).natAbs)] at ac;te ((hp.coprime_iff_not_dvd.mpr y).pow_left e).dvd_of_dvd_mul_left ac
    te a1.trans (Finset.dvd_prod_of_mem b (Bk ⟨aj,B k⟩))
 v a0:(u q).natAbs<=∏ k∈a,b k:=CZ
  (CB λ k _=>Nat.div_pos (CZ j (Cx _ _)) (B0 _ j)) t
 ob ⟨c,a9,w⟩:=AU a b (Finset.card_pos.mp o1);set g:=DU (u q).natAbs (u c).natAbs;v r:=B0 (u c).natAbs j;v z:=Cx (u q).natAbs (u c).natAbs;v a4:=Cf (u q).natAbs (u c).natAbs;let v:O 2->Z:=![u q/(g:Z),u c/(g:Z)]
 v m:∀(x:Z) (hx:g∣x.natAbs),(x/(g:Z)).natAbs=x.natAbs/g:=λ x hx=>by
  v h2:=DE Int.natAbs (Bo (BE hx));rw[Int.natAbs_mul,Int.natAbs_natCast] at h2;te Nat.eq_of_mul_eq_mul_left r (h2.trans (BJ hx).symm)
 v d:(v 0).natAbs=(u q).natAbs/g:=m (u q) z;v a5:(v 1).natAbs=(u c).natAbs/g:=m (u c) a4
 v aa:v 0≠0:=λ h0=>by
  rw[h0,CF] at d;have:=BJ z;rw[<-d,DR] at this;to
 v a6:Ei v:=λ p hp=>by
  bk a3;push Not at a3;v ad:g*p∣(u q).natAbs:=BJ z▸Bt g (d▸BR (a3 0));v ae:g*p∣(u c).natAbs:=BJ a4▸Bt g (a5▸BR (a3 1))
  have:=CZ r (Dm ad ae);have:=hp.two_le;tn
 v ag:-(u c:V)/(u q:V)=-(v 1:V)/(v 0:V):=by v ak:(u q:V)=(g:V)*(v 0:V):=(by tm (Bo (BE z)).symm);v ai:(u c:V)=(g:V)*(v 1:V):=(by tm (Bo (BE a4)).symm);rw[ak,ai,<-mul_neg,mul_div_mul_left _ _ (Bs r.ne')]
 v ah:b c<=Eb v:=(by rw[show b c=(v 0).natAbs from d.symm];te Finset.le_sup (f:=λ i=>(v i).natAbs) (B (0:O 2)));tr ⟨q,c,v,(Bz a9).1.symm,o,a6,aa,ag,?_⟩;rw[a8]
 te a0.trans ((show ∏ k∈a,b k<=∏ _k∈a,b c by gcongr with k hk;te w k hk).trans
  (by rw[BZ,a2];te BK ah (n-1)))
lemma A1 {d b c:Type*} [CommRing b] (q:d→₀U) (s:E c) (f:c->T d b) :
  Ec q (∑ i∈s,f i)=∑ i∈s,Ec q (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[A.Zf]
 | @insert a s ha ih=>rw[C5 ha,A.Zg,ih,C5 ha]
lemma A2 {h a:Type*} [DecidableEq h] [CommRing a] (q e:h→₀U) (c:a) :
   Ec q (H e c) =if q<=e then H (e-q) (c*∏ i∈q.support,(Dy (e i) (q i):a)) else 0:=by
 ext m;rw[A.Ze,AF]
 bc b:q<=e
 · so[b,↓reduceIte,AF]
   bc d:e=m+q
   · subst d;so[↓reduceIte,add_tsub_cancel_right,Y];c1;p0;te P9 λ i _=>by s0
   · v g:e-q≠m:=λ hw=>d (by ext i;have:=DE (λ f:h→₀U=>f i) hw;have:=b i;simp only[BP,Ca] at *;to);so[d,g,↓reduceIte,DR]
 · sp[b,show e≠m+q from λ hw=>b (hw▸le_add_self)]
theorem A3 (m n:U) (hn:2<=n) (σ:J) (c6:0<σ) (c7:σ<=1/2) (d:F1 m->U) (hd:∀ h,0<d h) (u:F1 m->Z1 n) (hu:∀ h,Ei (u h)) (l:T (I2 m n) Z) (hP:l≠0) (ay:∀ e∈l.support,∀ h:F1 m,∑ i:O n,e (h,i)=d h) (bf:∀ i:O m,(d i.succ:J)<=A.ZZ m σ*(d i.castSucc:J)) (hH:∀ h:F1 m,I (Ee l:J)+(3*((m+1)^2:U):J)*(d 0:J) < (Ek m σ/((n-1:U):J))*(d h:J)*I (Eb (u h):J)) :
   ∃ β:E2 m n,(∑ h:F1 m,((∑ i:O n,β (h,i):U):J)/(d h:J))<σ /\¬ A.Y7 u (Ec β (Cv (CE V) l)):=by
 classical
 choose a0 aa v aj c4 b7 cj c3 ba using λ h=>A0 hn (hu h);v an:(0:J)<(n-1:U):=Cw o1
 v b2:∀ h,I (Eb (u h):J)<=(n-1:U)*I (Eb (v h):J):=λ h=>by
   v bg:0<Eb (u h):=CU (BQ (c4 h)) (Finset.le_sup (f:=λ i=>(u h i).natAbs) (B (a0 h)));te (CL (Cw bg) (by tm ba h)).trans_eq (Di _ _)
 let o:E (I2 m n):=Finset.univ.filter λ p=>p.2≠a0 p.1/\p.2≠aa p.1
 let a6:O o.card ≃ o:=o.equivFin.symm
 let step:U->E (E2 m n)->E (E2 m n):=λ k S =>if hk:k<o.card then
     if ar:S.Nonempty then
       let p:=(a6 ⟨k,hk⟩).1;let rv:=(S.image (λ e=>e p)).min' (ar.image _)
       S.filter (λ e=>e p=rv)
     else ∅
   else S
 let a5:U->E (E2 m n):=Nat.rec l.support λ k S=>step k S
 v a8:∀ k,(a5 k).Nonempty:=λ k=>by
   induction k with
   | zero=>exact Au hP
   | succ k ih =>
     ds[a5,step];split_ifs with hk
     · ob ⟨e,he,ce⟩:=BA (Finset.min'_mem _ (ih.image λ e=>e (a6 ⟨k,hk⟩).1));te ⟨e,Bc ⟨he,ce⟩⟩
     · te ih
 v aq:∀ k,a5 (k+1)⊆a5 k:=λ k=>by
   ds[a5,step];si
   · te Bj _ _
   · te Finset.empty_subset _
   · te Subset.rfl
 v ae:∀ {a b},a<=b->a5 b⊆a5 a:=λ hab=>by
   induction hab with
   | refl=>exact Subset.rfl
   | @step k _ ih=>exact (aq k).trans ih
 let r:E2 m n:=AA λ p =>if hp:p∈o then ((a5 (a6.symm ⟨p,hp⟩).1).image λ e=>e p).min' ((a8 _).image _) else 0
 v au:∀ p (hp:p∈o),r p=((a5 (a6.symm ⟨p,hp⟩).1).image λ e=>e p).min' ((a8 _).image _):=λ p hp=>(by sp[r,hp]);v be:∀ p,p∉o->r p=0:=λ p hp=>(by sp[r,hp]);let a4:=a5 o.card;v ad:=a8 o.card;v a1:a4⊆l.support:=ae (Dq o.card)
 v a7:∀ e∈a4,∀ p∈o,e p=r p:=by
   intro e he p hp;let k:=a6.symm ⟨p,hp⟩;v bm:e∈a5 (k.1+1):=ae (Nat.succ_le_of_lt k.2) he;dsimp only[a5,step] at bm;split_ifs at bm with h1 h2
   · rw[au p hp];simpa only[show (a6 ⟨k.1,k.2⟩).1=p from DE Subtype.val (a6.apply_symm_apply ⟨p,hp⟩)] using (K bm).2
   · te L (a8 k.1) h2
   · te L k.2 h1
 v ak:∀ e∈l.support,e∉a4->∃ p∈o,r p<e p:=by
   i3 e he b4;v bn:∃ k≤ o.card,e∉a5 k:=⟨o.card,le_rfl,b4⟩;let k1:=@Nat.find (λ k=>k<=o.card/\e∉a5 k) (BX _) bn;v bw:k1<=o.card/\e∉a5 k1:=@Nat.find_spec _ (BX _) bn;v ck:0<k1:=by bk h0;te bw.2 (by rwa[show k1=0 by to])
   let k:=k1-1;v b0:k<o.card:=o1;v az:e∈a5 k:=Classical.byContradiction λ h=>@Nat.find_min (λ k=>k<=o.card/\e∉a5 k) (BX _) bn k o1 ⟨by to,h⟩
   let p:=(a6 ⟨k,b0⟩).1;v hp:p∈o:=(a6 ⟨k,b0⟩).2;v bx:a6.symm ⟨p,hp⟩=⟨k,b0⟩:=a6.symm_apply_apply ⟨k,b0⟩;tr ⟨p,hp,lt_of_le_of_ne ?_ ?_⟩
   · rw[au p hp,bx];te Finset.min'_le _ _ (AV _ az)
   · ti bb;ta (show e∉a5 (k+1) from (show k+1=k1 by to)▸bw.2);change e∈step k (a5 k);ds[step];so[b0,a8 k,↓reduceDIte];tr Bc ⟨az,?_⟩;rw[au p hp,bx] at bb;te bb.symm
 let Jh:F1 m->E (O n):=λ h=>Finset.univ.filter λ j=>j≠a0 h/\j≠aa h
 v a9:∀ {α:Type} [AddCommMonoid α] (h:F1 m) (f:O n->α),∑ j,f j=f (a0 h)+(f (aa h)+∑ j∈Jh h,f j):=λ h f=>by
   rw[<-Bi _ _ (B (a0 h)),
     <-Bi _ _ (Bk ⟨(aj h).symm,B _⟩)]
   c2;te Finset.sum_congr (by ext j;sp[Jh,Cm,BY,and_comm]) λ _ _=>rfl
 v bv:∀ z∈a4,∀ g∈a4,(∀ h,z (h,a0 h)=g (h,a0 h))->z=g:=by
   intro z hz g hg h0;ext ⟨h,i⟩
   bc bt:i=a0 h
   · subst bt;te h0 h
   · bc bu:i=aa h
     · subst bu;v ci:=ay z (a1 hz) h;v ch:=ay g (a1 hg) h;rw[a9 h (λ j=>z (h,j))] at ci;rw[a9 h (λ j=>g (h,j))] at ch
       v c8:∑ j∈Jh h,z (h,j)=∑ j∈Jh h,g (h,j):=S9 λ j hj=>by
         v hp:(h,j)∈o:=(by su[o,Jh] hj);te (a7 z hz _ hp).trans (a7 g hg _ hp).symm
       have:=h0 h;to
     · v hp:(h,i)∈o:=Bc ⟨B _,bt,bu⟩;te (a7 z hz _ hp).trans (a7 g hg _ hp).symm
 let q1:(E2 m n)->(F1 m→₀U):=λ e=>AA λ h=>e (h,a0 h)
 v b5:∀ z∈a4,∀ g∈a4,q1 z=q1 g->z=g:=λ z hz g hg hEq =>bv z hz g hg λ h=>DE (λ f:F1 m→₀U=>f h) hEq;let a2:T (F1 m) Z:=∑ e∈a4,H (q1 e) (l.coeff e);v ai:∀ k,a2.coeff k=∑ e∈a4,if q1 e=k then l.coeff e else 0:=λ k=>(by sp[a2,B8,AF])
 v ab:∀ e∈a4,a2.coeff (q1 e)=l.coeff e:=λ e he=>by
   rw[ai,Bm e (λ e' he' ar=>by sp[show q1 e'≠q1 e from λ h=>ar (b5 e' he' e he h)]) (λ h=>L he h)];s0
 v ap:a2≠0:=by ob ⟨av,af⟩:=ad;ti h0;v hc:=ab av af;rw[h0,AD] at hc;te (Aw (a1 af)) hc.symm
 v b6:∀ k∈a2.support,∃ e∈a4,q1 e=k:=λ k hk=>by
   rw[AC,ai] at hk;bk b3;push Not at b3;te hk (BO λ e he=>by sp[b3 e he])
 v am:∀ k∈a2.support,∀ h,k h<=d h:=λ k hk h=>by
   ob ⟨e,he,rfl⟩:=b6 k hk;te (Finset.single_le_sum (f:=λ i=>e (h,i)) (λ _ _=>Dq _) (B _)).trans_eq (ay e (a1 he) h)
 v ao:Ee a2<=Ee l:=CV λ k hk=>by
   ob ⟨e,he,rfl⟩:=b6 k hk;rw[ab e he];te Finset.le_sup (f:=λ m=>(l.coeff m).natAbs) (a1 he)
 v aw:∀ h,I (Ee a2:J)+(3*((m+1)^2:U):J)*(d 0:J) < Ek m σ*(d h:J)*I (Eb (v h):J):=λ h=>by
   v bq:0<Ee a2:=by ob ⟨av,af⟩:=ad;v hc:a2.coeff (q1 av)≠0:=(by rw[ab av af];te Aw (a1 af));te CU (BQ hc) (Finset.le_sup (f:=λ k=>(a2.coeff k).natAbs) (MvPolynomial.mem_support_iff.mpr hc))
   v b1:=CL (Cw bq) (Nat.cast_le.mpr ao);v bz:=N (b2 h) (mul_nonneg (DA (A.Y0 m c6).le an.le) (Ev (d h)));v bb:(Ek m σ/(n-1:U))*(d h:J)*((n-1:U)*I (Eb (v h):J)) =Ek m σ*(d h:J)*I (Eb (v h):J):=(by field_simp[an.ne']);tl[hH h,b1,bz,bb]
 ob ⟨α,b9,bh⟩:=A.Y6 m σ c6 c7 d hd v b7 cj a2 ap am bf aw;let β:E2 m n:=AA λ p=>if p.2=a0 p.1 then α p.1 else 0;v a3:∀ p,β p=if p.2=a0 p.1 then α p.1 else 0:=λ _=>rfl;tr ⟨β,?_,?_⟩
 · convert b9 using 2 with h
   rw[Bm (a0 h) (λ b _ hb=>by sp[a3,hb]) (λ h'=>L (B _) h')];sp[a3]
 · ti c5;ta bh;let a:F1 m->V:=λ h=>-(u h (aa h):V)/(u h (a0 h):V);let b:F1 m->O n->V:=λ h j=>-(u h j:V)/(u h (a0 h):V);let qh:(I2 m n)->T (I2 m n) V:=λ p =>if p.2=a0 p.1 then C (a p.1)+∑ j∈Jh p.1,C (b p.1 j)*X (p.1,j)
     else if p.2=aa p.1 then 1 else X p
   let c:=Bg CT qh (Ec β (Cv (CE V) l))
   v c9:c=0:=by
     ta MvPolynomial.funext;ti t;rw[DO];let x:F1 m->O n->V:=λ h i =>if i=a0 h then a h+∑ j∈Jh h,b h j*t (h,j) else if i=aa h then 1 else t (h,i)
     v b8:∀ h,∑ i,(u h i:V)*x h i=0:=λ h=>by
       v bj:(u h (a0 h):V)≠0:=Bn (c4 h)
       rw[a9 h (λ i=>(u h i:V)*x h i),show x h (a0 h)=a h+∑ j∈Jh h,b h j*t (h,j) by sp[x],show x h (aa h)=1 by sp[x,(aj h).symm],E0,show ∑ j∈Jh h,(u h j:V)*x h j=∑ j∈Jh h,(u h j:V)*t (h,j) by te S9 λ j hj=>by have ⟨h1,h2⟩:=(K hj).2;sp[x,h1,h2],mul_add,CP,show (u h (a0 h):V)*a h=-(u h (aa h):V) by so[a];field_simp[bj],show ∑ j∈Jh h,(u h (a0 h):V)*(b h j*t (h,j))=-∑ j∈Jh h,(u h j:V)*t (h,j) by
           rw[<-Finset.sum_neg_distrib];te S9 λ j _=>by so[b];field_simp[bj]]
       rg
     rw[show Ce t c=Ce (λ p=>x p.1 p.2) (A.Zd β (Cv (CE V) l)) by
       ds[c];rw[MvPolynomial.coe_eval₂Hom,MvPolynomial.hom_eval₂];change MvPolynomial.eval₂ ((Ce t).comp CT) (λ p=>Ce t (qh p)) _=_;rw[show (Ce t).comp CT=RingHom.id V by ext q;s0,MvPolynomial.eval₂_id]
       c2;fx p;so[qh,x];si <;> sp[DW,DZ,DX,BH,BI]]
     te c5 x b8
   rw[<-show c.coeff r=0 by rw[c9];s0]
   v cb:Cv (CE V) l=∑ e∈l.support,H e (l.coeff e:V):=by
     conv_lhs=>rw[l.as_sum]
     rw[DZ];te S9 λ e _=>by rw[AL];rfl
   v bp:Cv (CE V) a2=∑ e∈a4,H (q1 e) (l.coeff e:V):=by ds[a2];rw[DZ];te S9 λ e _=>by rw[AL];rfl
   let ah:=λ e:E2 m n=>AA λ p=>if p∈o then e p else 0
   let ax:=λ e:E2 m n=>∏ h,(C (a h)+∑ j∈Jh h,C (b h j)*X (h,j))^(e (h,a0 h) - α h)
   v ac:∀ e,(e - β).prod (λ p k=>(qh p)^k)=ax e*H (ah e) (1:V):=λ e=>by
     rw[Ax (e - β) (BN _) _ (λ _ _=>DS _)];let S0:=Finset.univ.filter λ p:I2 m n=>p.2=a0 p.1;let S1:=Finset.univ.filter λ p:I2 m n=>p.2=aa p.1;v bo:(Dl:E (I2 m n))=S0∪S1∪o:=(by ext p;so[S0,S1,o,Finset.mem_union,BY,B,true_and];tauto);v cc:Disjoint S0 S1:=AN λ p h1 h2 =>aj p.1 ((K h1).2.symm.trans (K h2).2)
     v cd:Disjoint (S0∪S1) o:=AN λ p h1 h2=>by
       have ⟨h0,h1'⟩:=(K h2).2;rcases BB h1 with h | h
       · te h0 (K h).2
       · te h1' (K h).2
     rw[bo,C4 cd,C4 cc,Finset.prod_eq_one (s:=S1) λ p hp=>by sp[qh,(K hp).2,(aj p.1).symm],E0];c1
     · tr CA (λ p _=>p.1) (λ _ _=>B _)
         (λ q1 h1 q2 h2 h=>DH h ((K h1).2.trans (h▸(K h2).2.symm)))
         (λ h _=>⟨(h,a0 h),Bc ⟨B _,rfl⟩,rfl⟩) λ p hp=>?_
       rw[show p=(p.1,a0 p.1) from DH rfl (K hp).2];sp[qh,a3]
     · rw[AR,map_one,E4,Ax (ah e) (BN _) _ (λ _ _=>DS _)]
       symm;rw[<-BM (BN o)]
       · tr P9 λ p hp=>?_;have ⟨h0,h1⟩:=(K hp).2;v cg:ah e p=e p:=(by change (if p∈o then e p else 0)=e p;so[hp,↓reduceIte]);simp only[qh,h0,h1,↓reduceIte,BP,show β p=0 by sp[a3,h0],Nat.sub_zero,cg]
       · intro p _ hp;rw[show ah e p=0 by change (if p∈o then e p else 0)=0;so[hp,↓reduceIte],DS]
   v bs:∀(y:T (I2 m n) V) (s t:E2 m n),(y*H s (1:V)).coeff t=if s<=t then y.coeff (t-s) else 0:=λ y s t=>by
     rw[MvPolynomial.coeff_mul];split_ifs with ag
     · rw[Bm (t-s,s) (λ ⟨u,w⟩ hm ar=>by
         rw[AF];split_ifs with hws
         · subst hws;exfalso;ta ar;v br:=AI hm;te DH (by ext p;have:=DE (λ f=>f p) br;have:=ag p;simp only[Ca,BP] at *;to) rfl
         · s0) (λ hm=>L (Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le ag)) hm)]
       sp[AF]
     · tr BO λ ⟨u,w⟩ hm=>?_;rw[AF];split_ifs with hws
       · subst hws;te L ((AI hm)▸le_add_self) ag
       · s0
   v ca:∀ e,(ax e).coeff 0=∏ h,(a h)^(e (h,a0 h) - α h):=λ e=>by
     rw[<-MvPolynomial.constantCoeff_eq,<-MvPolynomial.eval_zero];simp only[ax,DN,DY,DW,BH,DZ,DX,BI,D4,DR,Finset.sum_const_zero,DJ]
   so[c,cb,bp,A1,DZ,B8];rw[<-C8 a1]
   · tr S9 λ e he=>?_;rw[A2,A2]
     v bi:α<=q1 e↔β<=e:=⟨λ h ⟨h',i⟩=>by
         rw[a3];split_ifs with hi
         · dsimp only at hi ⊢;rw[hi];te h h'
         · te Dq _,λ h h'=>by change α h'<=e (h',a0 h');have:=h (h',a0 h');su[a3] this⟩
     bc ag:α<=q1 e
     · so[ag,bi.mp ag,↓reduceIte]
       v cf:ah e=r:=by
         ext p;change (if p∈o then e p else 0)=r p
         split_ifs with hp
         · te a7 e he p hp
         · te (be p hp).symm
       rw[MvPolynomial.eval_monomial,Ay,AP,ac,bs,cf];so[le_refl,↓reduceIte,tsub_self,ca];c1
       · c1;tr CA (λ h _=>(h,a0 h)) (λ h hh=>by su[AX,a3] hh)
           (λ _ _ _ _ h=>(Prod.mk.inj h).1) (λ p hp=>by
            rw[AX] at hp;v c0:p.2=a0 p.1:=by bk ar;te hp (by sp[a3,ar])
            te ⟨p.1,by rw[AX];ti h0;te hp (by sp[a3,c0,h0]),DH rfl c0.symm⟩)
           (λ h _=>by sp[a3];rfl)
       · rw[Ax _ (BN _) _ (λ _ _=>DS _)];te P9 λ h _=>by so[BP,a,c3 h];rfl
     · so[ag,show ¬ β<=e from λ h=>ag (bi.mpr h),↓reduceIte,DO];s0
   · i3 e he b4;rw[A2];bc ag:β<=e
     · so[ag,↓reduceIte];rw[Ay,AP,ac,bs];ob ⟨p,hp,cm⟩:=ak e he b4
       v bd:¬ (ah e<=r):=λ h=>by
         have:=h p;v h2:ah e p=e p:=by change (if p∈o then e p else 0)=e p;so[hp,↓reduceIte]
         to
       so[bd,↓reduceIte,DR]
     · so[ag,↓reduceIte,DO];s0
lemma A4 (m n:U) (u:0<n) (d:F1 m->U) (t:∀ h,0<d h) (c:O n->J) (a g:J) (hB:0<=a) (x:∀ i,|c i|<=a) (y:0<g) (hm:32*a^2<=((m+1:U):J)*g^2) :
  8*((A.Yr m n d).filter (λ b=>((m+1:U):J)*g< |∑ h,Em n (d h) c (b h)|)).card<=(A.Yr m n d).card:=by
 set f:=A.Yr m n d;set j:=f.filter (λ b=>((m+1:U):J)*g< |∑ h,Em n (d h) c (b h)|);v p:=A.Yx m n d (λ h e=>Em n (d h) c e) (2*a) p1
  (λ h=>A.Yp n (d h) u (t h) c) (λ h e he=>A.Yq n (d h) u (t h) c a x e he)
 v r:(j.card:J)*(((m+1:U):J)*g)^2<=∑ b∈f,(∑ h,Em n (d h) c (b h))^2:=(by s0:(j.card:J)*(((m+1:U):J)*g)^2=∑ _E∈j,(((m+1:U):J)*g)^2).trans_le
   ((P λ b hE=>by
    rw[<-sq_abs (∑ h,A.Yo n (d h) c (b h))];te (sq_le_sq₀ p1 (Dz _)).mpr (K hE).2.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Bj _ _) λ _ _ _=>sq_nonneg _))
 v q:(j.card:J)*(((m+1:U):J)*g)^2<=((m+1:U):J)*(2*a)^2*f.card:=r.trans p
 v k:(8:J)*j.card<=f.card:=Ba (by
  v s:(((m+1:U):J)*g)^2=((m+1:U):J)*(((m+1:U):J)*g^2):=r1;v z:(0:J)<(m+1:U):=p1;v l:(0:J)<=f.card:=Ev _;v o:(8:J)*((m+1:U):J)*(2*a)^2<=((m+1:U):J)*(((m+1:U):J)*g^2):=(by tn);v w:(8:J)*((j.card:J)*(((m+1:U):J)*g)^2)<=(((m+1:U):J)*(((m+1:U):J)*g^2))*f.card:=(by tn)
  rw[s] at w;tn) (show (0:J)<((m+1:U):J)*g^2 by tp)
 tm k
theorem A5 (m n:U) (hn:0<n) (a3 L2 L3:M2 n) (d:F1 m->U) (hd:∀ h,0<d h) (ap:∀ h,d h<=d 0) (q1 c2 c3:O n->J) (a τ:J) (hB:0<=a) (ak:0<τ) (aw:∀ i,|q1 i|<=a) (au:∀ i,|c2 i|<=a) (av:∀ i,|c3 i|<=a) (hm:32*a^2<=((m+1:U):J)*τ^2) :
  let a6:U:=max (CD (λ p:O n×O n=>(a3.adjugate p.1 p.2).natAbs))
     (max (CD (λ p:O n×O n=>(L2.adjugate p.1 p.2).natAbs))
      (CD (λ p:O n×O n=>(L3.adjugate p.1 p.2).natAbs)))+1
  ∃ t:T (I2 m n) Z,t≠0 /\(∀ e∈t.support,∀ h:F1 m,∑ i:O n,e (h,i)=d h) /\Ee t<=2*(d 0+1)^(n*(m+1))*(n*a6)^((m+1)*d 0) /\(∀ f∈(A.YN (m:=m) a3.adjugate t).support,
     |∑ h:F1 m,Em n (d h) q1 (λ i=>f (h,i))|<=((m+1:U):J)*τ) /\
    (∀ f∈(A.YN (m:=m) L2.adjugate t).support,
     |∑ h:F1 m,Em n (d h) c2 (λ i=>f (h,i))|<=((m+1:U):J)*τ) /\
    (∀ f∈(A.YN (m:=m) L3.adjugate t).support,
     |∑ h:F1 m,Em n (d h) c3 (λ i=>f (h,i))|<=((m+1:U):J)*τ):=by
 classical
 ti a6;let z:=A.Yr m n d;let y:O 3->M2 n:=![a3.adjugate,L2.adjugate,L3.adjugate];let af:O 3->O n->J:=![q1,c2,c3];let an:=λ v:O 3=>z.filter λ b=>((m+1:U):J)*τ< |∑ h,Em n (d h) (af v) (b h)|
 v ao:∀ v:O 3,8*(an v).card<=z.card:=λ v=>by
  fin_cases v
  · te A4 m n hn d hd q1 a τ hB aw ak hm
  · te A4 m n hn d hd c2 a τ hB au ak hm
  · te A4 m n hn d hd c3 a τ hB av ak hm
 v a7:=Finset.Nonempty.card_pos (A.Yu m n hn d);let w:=Finset.univ.sigma an
 v ae:2*w.card<=z.card:=by
  have:8*w.card<=3*z.card:=by rw[Finset.card_sigma,CP];te (P λ v _=>ao v).trans_eq s1
  to
 let q:=z.card;let ac:=w.card;let eM:=(AO (Cq z)).symm;let a4:=(AO (Cq w)).symm;let a2:D (O ac) (O q) Z:=λ i j=>(A.YN (m:=m) (y (a4 i).1.1) (H (Eg (eM j).1) 1)).coeff (Eg (a4 i).1.2)
 let o:=(n*a6)^((m+1)*d 0)
 v a5:∀ v:O 3,∀ r s:O n,(y v r s).natAbs<=a6:=λ v r s=>by
  fin_cases v
  · te Cg ((Finset.le_sup (f:=λ p:O n×O n=>(a3.adjugate p.1 p.2).natAbs) (B (r,s))).trans (R _ _))
  · te Cg ((Finset.le_sup (f:=λ p:O n×O n=>(L2.adjugate p.1 p.2).natAbs) (B (r,s))).trans ((R _ _).trans (Q _ _)))
  · te Cg ((Finset.le_sup (f:=λ p:O n×O n=>(L3.adjugate p.1 p.2).natAbs) (B (r,s))).trans ((Q _ _).trans (Q _ _)))
 v ah:∀ i j,(a2 i j).natAbs<=o:=λ i j =>(A.YB _ _).trans ((A.YT (m:=m) (y (a4 i).1.1) a6 (a5 _) _).trans
    (Bv (Dp hn (Db _)) (by
     rw[C8 (BN _) (λ p _ hp=>AB hp),Be]
     te (S9 λ h _=>A.Ys.mp (eM j).2 h).trans_le ((P λ h _=>ap h).trans_eq s1))))
 let g:U:=2*q*o
 v x:(2*q*o*g+1)^ac<(g+1)^q:=by
  v ax:0<g:=Dp (Dp (by decide) a7) (pow_pos (Dp hn (Db _)) _)
  bc ag:ac=0
  · rw[ag,DS];te Nat.one_lt_pow a7.ne' (show 1<g+1 by to)
  · te (Nat.pow_lt_pow_left (show g*g+1<(g+1)^2 by tn) ag).trans_le ((E5 (g+1) 2 ac).symm▸Bv o1 ae)
 ob ⟨c,aj,ai,ad⟩:=A.Yh a2 o g ah x;let t:T (I2 m n) Z:=∑ j:O q,H (Eg (eM j).1) (c j)
 v l:∀ e,t.coeff e=∑ j:O q,if Eg (eM j).1=e then c j else 0:=λ e=>by
  so[t,B8,AF]
 v a8:∀ j:O q,t.coeff (Eg (eM j).1)=c j:=λ j=>by
  rw[l,Bm j (λ k _ hne=>by sp[show A.YU (eM k).1≠A.YU (eM j).1 from λ heq=>hne (eM.injective (Dr (funext λ h=>funext λ i=>DE (λ f:E2 m n=>f (h,i)) heq)))]) (λ h=>L (B j) h)];s0
 v a1:∀ e∈t.support,∃ j:O q,e=Eg (eM j).1:=λ e he=>by
  rw[AC,l] at he;bk aa;push Not at aa;te he (BO λ j _=>by sp[Ne.symm (aa j)])
 v a9:∀ e∈t.support,∀ h:F1 m,∑ i:O n,e (h,i)=d h:=λ e he h=>by
  ob ⟨j,rfl⟩:=a1 e he;te A.Ys.mp (eM j).2 h
 v u:∀ v:O 3,∀ f∈(A.YN (m:=m) (y v) t).support,
    |∑ h,Em n (d h) (af v) (λ i=>f (h,i))|<=((m+1:U):J)*τ:=λ v f hf=>by
  let a0:F1 m->O n->U:=λ h i=>f (h,i)
  bk aq;push Not at aq;v ab:(⟨v,a0⟩:Σ _:O 3,F1 m->O n->U)∈w:=Finset.mem_sigma.mpr ⟨B v,Bc ⟨A.Ys.mpr (A.YS (y v) d t a9 f hf),aq⟩⟩;let am:=a4.symm ⟨⟨v,a0⟩,ab⟩;v ar:(a4 am).1=⟨v,a0⟩:=DE Subtype.val (a4.apply_symm_apply ⟨⟨v,a0⟩,ab⟩)
  te (Aw hf) ((show (A.YN (m:=m) (y v) t).coeff f=∑ j,a2 am j*c j by
    so[t,DZ,B8];tr S9 λ j _=>?_;rw[show H (A.YU (eM j).1) (c j)=C (c j)*H (A.YU (eM j).1) 1 by rw[AE,E0],DX,A.YP,AP,Y]
    c1;ds[a2];rw[ar,show A.YU a0=f by ext p;rfl]).trans (ad am))
 tr ⟨t,λ hP0=>aj (funext λ j=>by have:=a8 j;rw[hP0,AD] at this;te this.symm),a9,(CV λ e he=>by ob ⟨j,rfl⟩:=a1 e he;rw[a8 j];te ai j).trans
    (Bu o (Nat.mul_le_mul_left 2 (A.Yv m n d ap))),u 0,u 1,u 2⟩
def A6 {a:Type*} [CommSemiring a] {m n k:U} (v:F1 m->O k->O n->a) :
  T (I2 m n) a →+* T (F1 m×O k) a:=Bg CT
  (λ p=>∑ r:O k,C (v p.1 r p.2)*X (p.1,r))
lemma A7 {c:Type*} [CommSemiring c] {m n k:U} (b:D (O n) (O n) c) (v:F1 m->O k->O n->c) : (A6 v).comp (A.YN (m:=m) b) =A6 (λ h r=>b.mulVec (v h r)):=by
 ta AS
 · ti a;sp[A6,A.YN]
 · intro ⟨h,i⟩;so[BV,A.YO,DZ,DX,A6,AZ,AQ,Matrix.mulVec,dotProduct];simp_rw[CP];rw[CC];te S9 λ r _=>by rw[CQ];te S9 λ j _=>by rw[<-DF,<-DX]
lemma A8 {p:U} (b:p.Prime) {m n k:U} (v:F1 m->O k->Z1 n) (M:F1 m->O n->J) (c:∀ h i,0<=M h i) (f:∀ h r i,Ea p (v h r i)<=M h i) (e:E2 m n) (a:Z) (w:(F1 m×O k)→₀U) :
  Ea p ((A6 v (H e a)).coeff w)<=∏ h,∏ i,(M h i)^(e (h,i)):=by
 rw[AR,DX,show A6 v (C a)=C a by sp[A6],AP,A.X9 b];tr (F (A.X7 b.one_lt.le a) (Ed p _)).trans ((E4 _).trans_le ?_);rw[Finsupp.prod,DN];simp_rw[DY]
 tr (A.Xi b e.support (λ q=>A6 v (X q)^e q) (λ q=>(M q.1 q.2)^(e q))
  (λ q _=>DC (c q.1 q.2) _) (λ q _ d=>A.Xh b _ (M q.1 q.2) (c q.1 q.2) (λ l=>by
   so[A6,AQ,B8,AP,MvPolynomial.coeff_X];tr A.Xb b Dl _ _ (c q.1 q.2) λ r _=>?_;si
   · rw[E0];te f q.1 r q.2
   · rw[DR,A.X5];te c q.1 q.2) (e q) d) w).trans_eq ?_
 rw[BM (BN _) λ q _ hq=>by rw[AB hq,DS]];te B6 _
lemma A9 {m n k:U} (v:F1 m->O k->Z1 n) (M:F1 m->O n->J) (_hM:∀ h i,0<=M h i) (d:∀ h r i,|(v h r i:J)|<=M h i) (e:E2 m n) (w:(F1 m×O k)→₀U) :
  |((A6 v (H e 1)).coeff w:J)|<=∏ h,∏ i,((k:J)*M h i)^(e (h,i)):=by
 tr (show |((A6 v (H e 1)).coeff w:J)|<=(Ej (A6 v (H e 1)):J) by
  rw[<-D7,<-BS];tm A.YB _ w).trans ?_
 rw[AR,map_one,E4,Finsupp.prod,DN];simp_rw[DY];v a:(Ej (∏ q∈e.support,A6 v (X q)^e q):J)<=∏ q∈e.support,(Ej (A6 v (X q)):J)^(e q):=by tm (A.YM _ _).trans (by gcongr with q _;te A.YL _ _)
 tr a.trans ((show ∏ q∈e.support,(Ej (A6 v (X q)):J)^(e q)<=∏ q∈e.support,((k:J)*M q.1 q.2)^(e q) by
  gcongr with q _
  v c:Ej (A6 v (X q))<=∑ r:O k,(v q.1 r q.2).natAbs:=by so[A6,AQ];te (A.YI _ _).trans (P λ r _=>(A.YK _ _).trans_eq (by rw[A.YF,A.YG,E0]))
  v b:(Ej (A6 v (X q)):J)<=∑ r:O k,|(v q.1 r q.2:J)|:=by
   rw[<-show (∑ r:O k,(v q.1 r q.2).natAbs:J)=∑ r:O k,|(v q.1 r q.2:J)| from
    S9 λ r _=>by rw[<-D7,<-BS,Cs]]
   tm c
  te b.trans ((P λ r _=>d q.1 r q.2).trans_eq s1)).trans_eq ?_)
 rw[BM (BN _) λ q _ hq=>by rw[AB hq,DS]];te B6 _
lemma Aa {m n k:U} (u:F1 m->Z1 n) (v:F1 m->O k->Z1 n) (d:∀ h (x:O n->V),(∑ i,(u h i:V)*x i=0)->∃ s:O k->V,∀ i,x i=∑ r,s r*(v h r i:V)) (b:T (I2 m n) Z) (f:¬ A.Y7 u (Cv (CE V) b)) :
  A6 v b≠0:=λ h0=>f λ x hx=>by
 choose s g using λ h=>d h (x h) (hx h);let w:T (F1 m×O k) Z →+* V:=Bg (CE V) λ q=>s q.1 q.2
 v c:w.comp (A6 v)=(Ce λ p:I2 m n=>x p.1 p.2).comp (Cv (CE V)):=AS (λ a=>by sp[w,A6]) λ ⟨h,i⟩=>by
   simp only[BV,A6,w,AQ,DZ,DX,AZ,MvPolynomial.map_X,BI,Int.coe_castRingHom];rw[g h i];te S9 λ r _=>by rg
 v e:=Ch c b;simp only[BV] at e;rw[<-e,h0,DO]
lemma Ab {p:U} (g:p.Prime) {m n k:U} (v:F1 m->O k->Z1 n) (b:F1 m->J) (t:∀ h,1<b h) (c:O n->J) (w:∀ h r i,Ea p (v h r i)<=b h^c i) (a:T (I2 m n) Z) (d:E2 m n) (f:J) (s:∀ e∈a.support,d<=e->∏ h,∏ i,(b h^c i)^(e (h,i)-d (h,i))<=G f) (j:(F1 m×O k)→₀U) :
   Ea p ((A6 v (Ec d a)).coeff j)<=G f:=by
 classical
 v u:A6 v (Ec d a)=∑ e∈a.support,if d<=e then
     C (a.coeff e*∏ q∈d.support,(Dy (e q) (d q):Z))*A6 v (H (e-d) 1) else 0:=by
   conv_lhs=>rw[BG a,A.Xm,DZ]
   tr S9 λ e _=>?_;rw[A.Xn];si
   · rw[<-E0 (_*_),<-AE,DX];sp[A6]
   · s0
 rw[u,B8];tr A.Xb g _ _ _ (De _).le λ e he=>?_
 split_ifs with hle
 · rw[AP,A.X9 g];te ((F (A.X7 g.one_le _) (Ed p _)).trans_eq (E4 _)).trans
     ((A8 g v (λ h i=>b h^c i)
      (λ h i=>(Bw (by tl[t h]) _).le) w (e-d) 1 j).trans (s e he hle))
 · sp[A.X5,(De _).le]
lemma Ac {m n k:U} (v:F1 m->O k->Z1 n) (a:F1 m->J) (u:∀ h,1<a h) (c:O n->J) (z:∀ h r i,|(v h r i:J)|<=a h^c i) (d:F1 m->U) (b:T (I2 m n) Z) (p:∀ f∈b.support,∀ h,∑ i,f (h,i)=d h) (e:E2 m n) (g:J) (w:∀ f∈b.support,e<=f->∏ h,∏ i,(a h^c i)^(f (h,i)-e (h,i))<=G g) (t:(F1 m×O k)→₀U) (y:1<=k) :
   |((A6 v (Ec e b)).coeff t:J)| <=
     (Ej b:J)*((2*k:U):J)^(∑ h,d h)*G g:=by
 classical
 v x:A6 v (Ec e b)=∑ f∈b.support,if e<=f then
     C (b.coeff f*∏ q∈e.support,(Dy (f q) (e q):Z))*A6 v (H (f-e) 1) else 0:=by
   conv_lhs=>rw[BG b,A.Xm,DZ]
   tr S9 λ f _=>?_;rw[A.Xn];si
   · rw[<-E0 (_*_),<-AE,DX];sp[A6]
   · s0
 rw[x,B8,Da]
 tr (AK _ _).trans ((P λ f hf=>?_).trans_eq (by
   rw[<-CQ,<-DF];c1;unfold A.YA;p0;rfl))
 split_ifs with hle
 · rw[AP,D8,DV,D8,DV,show |(b.coeff f:J)|=((b.coeff f).natAbs:J) by rw[<-D7,<-BS,Cs],DF];tr N ?_ (Ev _)
   v j:|((∏ q∈e.support,(Dy (f q) (e q):Z):Z):J)|<=(2:J)^(∑ h,d h):=by
     rw[show ((∏ q∈e.support,(Dy (f q) (e q):Z):Z):J)=((∏ q∈e.support,Dy (f q) (e q):U):J) by p0;rfl,D6 (Ev _)]
     tm A.Xq d f e (p f hf)
   v s:|((A6 v (H (f-e) 1)).coeff t:J)|<=(k:J)^(∑ h,d h)*G g:=by
     tr (A9 v (λ h i=>a h^c i)
      (λ h i=>(Bw (by tl[u h]) _).le) z (f-e) t).trans ?_
     simp_rw[mul_pow,Finset.prod_mul_distrib];tr DB ?_ (w f hf hle)
      (BL λ h _=>BL λ i _=>DC (Bw (by tl[u h]) _).le _) p1
     simp_rw[Finset.prod_pow_eq_pow_sum];te Cj (by tm y) (P λ h _=>(P λ i _=>Nat.sub_le _ _).trans_eq (p f hf h))
   te (DB j s (Dz _) p1).trans_eq (by rw[<-DF,<-mul_pow])
 · s0;tp
set_option maxHeartbeats 1200000 in
theorem Xt_nd (n:U) (hn:2<=n) (a0 L2 L3:M2 n) (c4:a0.det≠0) (bx:L2.det≠0) (bz:L3.det≠0) (q1 c2 c3:O n->J) (b η:J) (hB:1<=b) (di:0<η) (cu:∀ i,|q1 i|<=b) (co:∀ i,|c2 i|<=b) (cp:∀ i,|c3 i|<=b) (az:∑ i:O n,(q1 i+c2 i+c3 i)<=-η) (α C0:J) (dh:0<α) (_hC0:0<=C0) :
  ∃(m:U) (bo a:J),1<bo/\1<a /\∀(z:F1 m->J)
    (u:F1 m->Z1 n)
    (v:F1 m->F0 n->Z1 n),(∀ h,bo<=z h)->(∀ i:O m,a*I (z i.castSucc)<=I (z i.succ))->(∀ h,Ei (u h))->(∀ h,α*I (z h)-C0<=I (Eb (u h):J))->(∀ h (x:O n->V),(∑ i:O n,(u h i:V)*x i=0)->∃ s:F0 n->V,∀ i:O n,x i=∑ r:F0 n,s r*(v h r i:V))->(∀ h r i,|((a0.mulVec (v h r)) i:J)|<=z h^q1 i)->(∀ h r i,Ea 2 ((L2.mulVec (v h r)) i)<=z h^c2 i)->(∀ h r i,Ea 3 ((L3.mulVec (v h r)) i)<=z h^c3 i)->False:=by
 v a3:0<n:=o1;v ac:0<n-1:=o1;v bj:(0:J)<n:=Cw a3;v ct:(0:J)<(n-1:U):=Cw ac;v bb:0<b:=l1;let τ:=η/(12*n);let σ:=min (1/2) (η/(12*n*b));v bv:0<τ:=p1;v ad:0<σ:=lt_min n1 p1;v cx:=min_le_left (1/2) (η/(12*n*b));v ce:0<1 - σ:=l1;let m:U:=Nat.ceil (32*b^2/τ^2);v b8:32*b^2<=((m+1:U):J)*τ^2:=(Ds (sq_pos_of_pos bv)).mp ((Dn _).trans (by p0;tl));v bs:(0:J)<(m+1:U):=p1;let a5:U:=max (CD (λ p:O n×O n=>(a0.adjugate p.1 p.2).natAbs))
   (max (CD (λ p:O n×O n=>(L2.adjugate p.1 p.2).natAbs))
      (CD (λ p:O n×O n=>(L3.adjugate p.1 p.2).natAbs)))+1
 let ae:U:=CD (λ p:O n×O n=>(a0 p.1 p.2).natAbs)+1
 v c0:∀ i j,(a0.adjugate i j).natAbs<=a5:=λ i j =>Cg ((Finset.le_sup (f:=λ p:O n×O n=>(a0.adjugate p.1 p.2).natAbs) (B (i,j))).trans (R _ _));v ch:∀ i j,(a0 i j).natAbs<=ae:=λ i j =>Cg (Finset.le_sup (f:=λ p:O n×O n=>(a0 p.1 p.2).natAbs) (B (i,j)));v dm:=A.Y0 m ad;v cm:=A.Y2 m ad;v aa:∀ {lM:M2 n},lM.det≠0->(1:J)<=|(lM.det:J)|:=λ h=>(by tm CR h);let kM:=n*(m+1);let am:J:=I 2+kM*I 2+(m+1:U)*I (n*a5:U)+(3*((m+1)^2:U):J);v br:=Dh (by nn:(1:J)<2);v d7:=CM (by tm Dp a3 (Db _):(1:J)<=(n*a5:U));v cf:0<am:=p1;let af:J:=I 2+3*kM*I 2 +(m+1:U)*(I (n*ae:U)+2*I (n*a5:U) +I (2*(n-1):U)+I |(L2.det:J)|+I |(L3.det:J)|)
 v cg:0<af:=by
  have:=CM (by tm Dp a3 (Db _):(1:J)<=(n*ae:U))
  have:=CM (by tm Dp (by decide:0<2) ac:(1:J)<=(2*(n-1):U))
  have:=CM (aa bx);have:=CM (aa bz);tp
 let a:J:=max 2 (2/((1 - σ)*A.ZZ m σ));v cn:1<a:=(by tl[R 2 (2/((1 - σ)*A.ZZ m σ))]);let ag:J:=max (max 1 (2*C0/α))
  (max (4*(n-1:U)*am/(Ek m σ*α*(1 - σ))+1) (8*n*af/((m+1:U)*η)+1))
 v c5:0<ag:=(by have:(1:J)<=ag:=DM (R _ _) (R _ _);tl);tr ⟨m,G ag,a,B1 c5,cn,?_⟩;intro z u v b6 b5 b9 cb ca bn cv cw;v bf:=λ h=>CU (B1 c5) (b6 h);v a9:∀ h,ag<=I (z h):=λ h=>Df ag▸CL (De _) (b6 h);v o:=λ h=>CU c5 (a9 h)
 v a6:∀ h1 h2:F1 m,h1<=h2->I (z h1)<=I (z h2):=by
  intro ⟨a1,ha1'⟩ ⟨a2,ha2'⟩ ay;v cs:a1<=a2:=ay;clear ay;revert ha2'
  induction cs with
  | refl=>intro _;te le_rfl
  | @step k hk ih=>intro dt;te (ih o1).trans ((Bh (o _).le cn.le).trans (b5 ⟨k,by to⟩))
 let g:=(2/σ)*I (z (DG m));v b1:=E1 (div_pos two_pos ad) (o (DG m));let d:=λ h:F1 m=>Nat.floor (g/I (z h))
 v a8:∀ h,0<d h:=λ h=>Nat.floor_pos.mpr (by
  v h1:2/σ<=g/I (z h):=(by rw[mul_div_assoc];te B9 p1 ((one_le_div (o h)).mpr (a6 h _ (Dk h))));v h2:(2:J)<=2/σ:=(Du ad).mpr l1
  tl)
 v b7:∀ h,d h<=d 0:=λ h =>Nat.floor_mono (div_le_div_of_nonneg_left b1.le (o 0) (a6 0 h (Fin.zero_le h)));v ah:∀ h,(d h:J)*I (z h)<=g:=λ h =>(Du (o h)).mp (Nat.floor_le (DA b1.le (o h).le))
 v ak:∀ h,(1 - σ)*g<=(d h:J)*I (z h):=λ h=>by
  v h1:=B2 (Nat.sub_one_lt_floor (g/I (z h))) (o h);rw[sub_mul,CN _ (o h).ne',E4] at h1;v h2:σ*g=2*I (z (DG m)):=(by ds[g];field_simp[ad.ne']);tl[a6 h _ (Dk h),o (DG m)]
 v bm:∀ i:O m,(d i.succ:J)<=A.ZZ m σ*(d i.castSucc:J):=λ i=>by
  v h4:(d i.succ:J)*(a*I (z i.castSucc))<=g:=(N (b5 i) (Ev _)).trans (ah i.succ);v h5:(d i.succ:J)*(a*(1 - σ))<=d i.castSucc:=Ba (by tn[ak i.castSucc]) (o i.castSucc)
  have:=(Ds (E1 ce cm)).mp (Q (2:J) (2/((1 - σ)*A.ZZ m σ)))
  tn[Nat.cast_nonneg (α:=J) (d i.succ)]
 obtain ⟨y,b4,a7,b2,be,ci,cj⟩:=A5 m n a3 a0 L2 L3 d a8 b7 q1 c2 c3 b τ bb.le bv
   cu co cp b8
 v bq:(1:J)<=d 0:=(by tm a8 0);v dn:((d 0+1:U):J)<=2^d 0:=(by tm Nat.lt_two_pow_self);let kN:=(m+1)*d 0
 v c9:I (Ee y:J)+(3*((m+1)^2:U):J)*(d 0:J)<=am*d 0:=by
  v ck:(0:J)<Ee y:=Cw (by
   ob ⟨e,he⟩:=Au b4;te CU (BQ (Aw he))
    (Finset.le_sup (f:=λ e=>(y.coeff e).natAbs) he))
  v h1:(Ee y:J)<=2*((2:J)^d 0)^kM*(n*a5:U)^kN:=(show (Ee y:J)<=2*((d 0+1:U):J)^kM*(n*a5:U)^kN by tm b2).trans (by g0);v dv:(0:J)<(n*a5:U):=Cw (Dp a3 (Db _))
  v h2:I (Ee y:J)<=I 2+(kM:J)*((d 0:J)*I 2)+((m+1:U):J)*(d 0:J)*I ((n*a5:U):J):=(CL ck h1).trans_eq (by
    rw[Dg p1 p1,Dg p1 p1,Di,Di,Di];ds[kN];p0;rg)
  have:=B9 br.le bq;ds[am];tl
 v c7:∀ h:F1 m,I (Ee y:J)+(3*((m+1)^2:U):J)*(d 0:J) < (Ek m σ/(n-1:U))*(d h:J)*I (Eb (u h):J):=λ h=>by
  v cc:(α/2)*I (z h)<=I (Eb (u h):J):=(by have:=(Ds dh).mp ((DM (Q _ _) (R _ _)).trans (a9 h));tl[cb h]);v c6:4*(n-1:U)*am/(Ek m σ*α*(1 - σ))<I (z 0):=(by have:=a9 0;dsimp only[ag] at this;tl[(R _ _).trans ((Q _ _).trans this)])
  v bd:am/I (z 0)<(Ek m σ/(n-1:U))*(α/2)*((1 - σ)/2):=by
   rw[Dt (o 0)]
   have:=(Dt (show 0<Ek m σ*α*(1 - σ) by tp)).mp c6
   have:(Ek m σ/(n-1:U))*(α/2)*((1 - σ)/2)*I (z 0)*(4*(n-1:U))=I (z 0)*(Ek m σ*α*(1 - σ)):=by field_simp[ct.ne'];rg
   tn
  calc I (Ee y:J)+(3*((m+1)^2:U):J)*(d 0:J)<=am*(g/I (z 0)):=c9.trans (N ((Du (o 0)).mpr (ah 0)) cf.le)
   _=(am/I (z 0))*g:=by rg
   _<((Ek m σ/(n-1:U))*(α/2)*((1 - σ)/2))*g:=B2 bd b1
   _<=((Ek m σ/(n-1:U))*(α/2))*((d h:J)*I (z h)):= by
     have:0<(Ek m σ/(n-1:U))*(α/2)*((1 - σ)*g):=by tp
     te (by tl:_<=((Ek m σ/(n-1:U))*(α/2))*((1 - σ)*g)).trans
       (N (ak h) p1)
   _=(Ek m σ/(n-1:U))*(d h:J)*((α/2)*I (z h)):=by rg
   _<=(Ek m σ/(n-1:U))*(d h:J)*I (Eb (u h):J):=N cc p1
 obtain ⟨l,bi,cr⟩:=A3 m n hn σ ad cx d a8 u b9 y b4 a7 bm c7;v ax:A6 v (Ec l y)≠0:=Aa u v ca _ (by rwa[<-A.Zj]);ob ⟨μ,dj⟩:=Au ax;set a4:Z:=(A6 v (Ec l y)).coeff μ;v bw:a4≠0:=Aw dj;let kR:J:=(m+1:U)/(n:J);let Ef:(O n->J)->J:=λ c=>g*(kR*(∑ i,c i)+(m+1:U)*τ+(m+1:U)*b*σ+b*σ);let Γ:=(A.Yr m n (λ h=>∑ i,l (h,i))).image Eg
 v au:∀ w:M2 n,C (w.det^∑ h,d h)*A6 v (Ec l y) =∑ γ∈Γ,C (A.YY w l γ)*A6 (λ h r=>w.mulVec (v h r)) (Ec γ (A.YN (m:=m) w.adjugate y)):=by
  ti w;let Pt:=A.YN (m:=m) w.adjugate y
  v d6:A.YN (m:=m) w Pt=C (w.det^∑ h,d h)*y:=by v h1:=Ch (A.YQ (m:=m) w w.adjugate) y;simp only[BV] at h1;rw[h1,BF,A.YR w.det d y a7]
  v h2:=A.X3 w l Pt;rw[d6,A.Zh] at h2;v h3:=DK (A6 v) h2;rw[DX,show A6 v (C (w.det^∑ h,d h))=C (w.det^∑ h,d h) by sp[A6],DZ] at h3;rw[h3];tr S9 λ γ _=>?_;rw[DX,show A6 v (C (A.YY w l γ))=C (A.YY w l γ) by sp[A6]];v hc:=Ch (A7 w v) (Ec γ Pt);simp only[BV] at hc;rw[hc]
 v ar:∀ γ∈Γ,∀ h,∑ i,γ (h,i)=∑ i,l (h,i):=by intro γ ap h;ob ⟨t,hE,rfl⟩:=BA ap;su[A.YV] (A.Ys.mp hE) h
 v aq:∀ γ∈Γ,∑ h,((∑ i,γ (h,i):U):J)/(d h:J)<=σ:=λ γ ap =>(S9 λ h _=>by rw[ar γ ap h]).trans_le bi.le;v aw:∑ h,d h<=kN:=(P λ h _=>b7 h).trans_eq (by sp[kN]);v av:∀(p:U) (hp:p.Prime) (w:M2 n) (hL:w.det≠0)
   (c:O n->J) (hc:∀ i,|c i|<=b)
   (bu:∀ h r i,Ea p ((w.mulVec (v h r)) i)<=z h^c i)
   (bp:∀ f∈(A.YN (m:=m) w.adjugate y).support,
    |∑ h,Em n (d h) c (λ i=>f (h,i))|<=(m+1:U)*τ),
   Ea p a4<=|(w.det:J)|^kN*G (Ef c):=by
  intro p hp w hL c hc bu bp;v ab:=DK (λ q=>q.coeff μ) (au w);rw[AP,B8] at ab
  v ai:Ea p (w.det^(∑ h,d h)*a4)<=G (Ef c):=by
   rw[ab];tr A.Xb hp Γ _ _ (De _).le λ γ ap=>?_;rw[AP,A.X9 hp];tr ((F (A.X7 hp.one_le _) (Ed p _)).trans_eq (E4 _)).trans ?_;te Ab hp (λ h r=>w.mulVec (v h r)) z bf c bu
    (A.YN (m:=m) w.adjugate y) γ _
    (λ f hf ay=>A.Xl m n a3 d a8 z bf g σ b1 ad.le
     ak ah c b τ σ bb.le hc f γ ay (A.YS w.adjugate d y a7 f hf)
     (bp f hf) (aq γ ap)) μ
  rw[A.X9 hp] at ai;v cq:1/|(w.det:J)|^∑ h,d h<=Ea p (w.det^∑ h,d h):=(by su[D9,abs_pow] A.Xd hp (pow_ne_zero _ hL));v bt:=(F cq (Ed p _)).trans ai;rw[BW,Ds (pow_pos (CU Dx (aa hL)) _)] at bt;te (bt.trans_eq (Y _ _)).trans
   (F (Cj (aa hL) aw) (De _).le)
 v d0:=av 2 D0 L2 bx c2 co cv ci;v d1:=av 3 CI L3 bz c3 cp cw cj
 v ao:∀ h,∑ i,l (h,i)<=d h:=λ h=>by
  v h1:=Finset.single_le_sum (f:=λ h'=>((∑ i,l (h',i):U):J)/(d h':J))
   (λ h' _=>DA (Ev _) (Ev _)) (B h)
  v d8:((∑ i,l (h,i):U):J)/(d h:J)<1:=l1;te Nat.le_of_lt (by tm (div_lt_one (Cw (a8 h))).mp d8)
 v b0:Γ.card<=(d 0+1)^kM:=AH (by
  rw[A.Yt]
  calc ∏ h:F1 m,_<=∏ _h:F1 m,(d 0+1)^n:=by gcongr with h _;te (A.Yl n _).trans (BK (Nat.succ_le_succ ((ao h).trans (b7 h))) n)
   _=(d 0+1)^kM:=by rw[BZ,Cl,Cr,<-E5])
 v b3:y.support.card<=(d 0+1)^kM:=(Finset.card_le_card λ e he=>Finset.mem_image.mpr ⟨λ h i=>e (h,i),A.Ys.mpr (a7 e he),by ext ⟨h,i⟩;te A.YV _ _⟩).trans
   (AH (A.Yv m n d b7))
 let Pt:=A.YN (m:=m) a0.adjugate y;v an:=A.YS a0.adjugate d y a7
 v dr:(Ej Pt:J)<=2*((2:J)^d 0)^(2*kM)*(n*a5:U)^(2*kN):=by v h2:(Ej Pt:J)<=((d 0+1:U):J)^kM*(2*((d 0+1:U):J)^kM*(n*a5:U)^kN)*(n*a5:U)^kN:=(by tm (A.Xs a0.adjugate a5 (Dp a3 (Db _)) c0 d b7 y a7).trans (Bu _ (Nat.mul_le_mul b3 b2)));tr (show (Ej Pt:J)<=2*(((d 0+1:U):J)^kM)^2*((n*a5:U)^kN)^2 by tl).trans ?_;rw[<-E5,<-E5,Y kM 2,Y kN 2];g0
 v ba:|(a4:J)| *|(L2.det:J)|^kN*|(L3.det:J)|^kN<=G (af*d 0+Ef q1):=by
  v ab:=DK (λ q=>q.coeff μ) (au a0);rw[AP,B8] at ab
  v bg:|(a4:J)|<=|((a0.det^(∑ h,d h)*a4:Z):J)|:=by rw[D8,DV,D9,abs_pow];te Bh (Dz _) (one_le_pow₀ (aa c4))
  v df:|((a0.det^(∑ h,d h)*a4:Z):J)| <=(Γ.card:J)*((n*ae:U)^kN*((Ej Pt:J)*(2*(n-1):U)^kN*G (Ef q1))):=by
   rw[ab,Da];tr (AK _ _).trans ((P λ γ ap=>?_).trans_eq (by rw[Cp,nsmul_eq_mul]));rw[AP,D8,DV]
   v bh:∑ p∈γ.support,γ p<=kN:=by rw[C8 (BN _) (λ p _ hp=>AB hp),Be];te (S9 λ h _=>ar γ ap h).trans_le ((P λ h _=>ao h).trans aw)
   v d3:|((A.YY a0 l γ:Z):J)|<=(n*ae:U)^kN:=(by rw[<-D7,<-BS];tm (A.X0 a0 ae ch l γ).trans (Bv (Dp a3 (Db _)) bh))
   v d4:|((A6 (λ h r=>a0.mulVec (v h r)) (Ec γ Pt)).coeff μ:J)|<=(Ej Pt:J)*(2*(n-1):U)^kN*G (Ef q1):=(Ac (λ h r=>a0.mulVec (v h r)) z bf q1 bn d Pt an γ (Ef q1)
     (λ f hf ay=>A.Xl m n a3 d a8 z bf g σ b1 ad.le ak ah q1 b τ σ bb.le cu f γ ay (an f hf) (be f hf) (aq γ ap))
     μ ac).trans (by g0;tm (by to:1<=2*(n-1)))
   te DB d3 d4 (Dz _) p1
  v cz:(Γ.card:J)<=((2:J)^d 0)^kM:=(show (Γ.card:J)<=((d 0+1:U):J)^kM by tm b0).trans (by g0);let aj:J:=2*((2:J)^d 0)^(3*kM)*(n*ae:U)^kN*(n*a5:U)^(2*kN) *(2*(n-1):U)^kN*|(L2.det:J)|^kN*|(L3.det:J)|^kN
  v c8:|(a4:J)| *|(L2.det:J)|^kN*|(L3.det:J)|^kN<=aj*G (Ef q1):=by
   v h1:|(a4:J)|<=((2:J)^d 0)^kM*((n*ae:U)^kN *((2*((2:J)^d 0)^(2*kM)*(n*a5:U)^(2*kN))*(2*(n-1):U)^kN*G (Ef q1))):=bg.trans (df.trans (by g0));v h2:=F (F h1 (DC (Dz (L2.det:J)) kN)) (DC (Dz (L3.det:J)) kN);tr h2.trans_eq ?_;v d5:((2:J)^d 0)^kM*((2:J)^d 0)^(2*kM)=((2:J)^d 0)^(3*kM):=(by rw[<-pow_add];c1;rg)
   ds[aj];linear_combination (2*(n*ae:U)^kN*(n*a5:U)^(2*kN)*(2*(n-1):U)^kN *
    |(L2.det:J)|^kN*|(L3.det:J)|^kN*G (Ef q1))*d5
  tr c8.trans ?_;rw[Dd];tr F ?_ (De _).le;v da:(0:J)<(n*ae:U):=Cw (Dp a3 (Db _));v db:(0:J)<(n*a5:U):=Cw (Dp a3 (Db _));v dc:(0:J)<(2*(n-1):U):=Cw (Dp (by decide) ac);v dd:=CU Dx (aa bx);v de:=CU Dx (aa bz);rw[<-Real.log_le_iff_le_exp p1]
  rw[show I aj=I 2+3*kM*d 0*I 2+(m+1:U)*d 0*(I (n*ae:U)+2*I (n*a5:U) +I (2*(n-1):U)+I |(L2.det:J)|+I |(L3.det:J)|) by
   ds[aj];rw[Dg p1 p1,Dg p1 p1,Dg p1 p1,Dg p1 p1,Dg p1 p1,Dg p1 p1,Di,Di,Di,Di,Di,Di,Di];ds[kN];p0;rg]
  have:=B9 br.le bq;ds[af];tl
 v cd:(1:J)<=G (af*d 0+Ef q1+Ef c2+Ef c3):=by tr (A.Xc a4 bw).trans ?_;v h1:=(DB (N d0 (Dz (a4:J))) d1 (Ed 3 _) p1).trans_eq (by rg:_=(|(a4:J)| *|(L2.det:J)|^kN*|(L3.det:J)|^kN)*G (Ef c2)*G (Ef c3));tr h1.trans ((F (F ba (De _).le) (De _).le).trans_eq ?_);rw[<-Dd,<-Dd]
 v dg:0<=af*d 0+Ef q1+Ef c2+Ef c3:=Real.exp_le_exp.mp (by rwa[Real.exp_zero])
 v cy:Ef q1+Ef c2+Ef c3<=-g*(kR*(η/4)):=by
  v dq:3*(m+1:U)*τ=kR*(η/4):=(by ds[τ,kR];field_simp[bj.ne'];rg)
  v dp:3*(m+1:U)*b*σ<=kR*(η/4):=by
   have:=N (min_le_right (1/2) (η/(12*n*b))) (show (0:J)<=3*(m+1:U)*b by tp)
   have:3*(m+1:U)*b*(η/(12*n*b))=kR*(η/4):=by ds[kR];field_simp[bj.ne',bb.ne'];rg
   tl
  v dk:3*b*σ<=kR*(η/4):=(Bh p1 (by tm Db m:(1:J)<=(m+1:U))).trans l1;v d9:kR*((∑ i,q1 i)+(∑ i,c2 i)+(∑ i,c3 i))<=-kR*η:=(by simp_rw[<-B4];have:=N az (DA bs.le bj.le);tl);rw[show Ef q1+Ef c2+Ef c3=g*(kR*((∑ i,q1 i)+(∑ i,c2 i)+(∑ i,c3 i))+3*(m+1:U)*τ+3*(m+1:U)*b*σ+3*b*σ) by ds[Ef];rg];tn
 v d2:af*d 0<g*(kR*(η/8)):=by
  v c6:8*n*af/((m+1:U)*η)<I (z 0):=(by have:=a9 0;dsimp only[ag] at this;tl[(Q _ _).trans ((Q _ _).trans this)]);v h1:=(Dt (E1 bs di)).mp c6
  v du:af/I (z 0)<kR*(η/8):=by
   rw[Dt (o 0)]
   have:(n:J)*(kR*(η/8)*I (z 0)*8)=I (z 0)*((m+1:U)*η):=by ds[kR];field_simp[bj.ne']
   tn
  v h2:af*d 0<=(af/I (z 0))*g:=(N ((Du (o 0)).mpr (ah 0)) cg.le).trans_eq r1;tn
 have:0<g*(kR*(η/8)):=by tp
 tl
end SubspaceNDCore
namespace SubspaceNDPenultimate
open Finset BigOperators Matrix SubspaceNDCore
def Ad {n:U} (a:2<=n):O n:=⟨n-1,by to⟩
def Ae {n:U} (_hn:2<=n) (v:F0 n->Z1 n) (w:Z1 n) :
  M2 n:=Matrix.of λ i j=>if hi:i.1<n-1 then v ⟨i.1,hi⟩ j else w j
def wedgeNormal {n:U} (a:2<=n) (v:F0 n->Z1 n):Z1 n:=λ j=>(Ae a v (Eu j (1:Z))).det
local notation "W0"=>wedgeNormal
lemma Af {n:U} (c:2<=n) (v:F0 n->Z1 n) (w:Z1 n) :
   Ae c v w=Cu (Ae c v 0) (Ad c) w:=by
 ext i j;so[Ae,CG,Matrix.updateRow_apply,Ad]
 bc b:i.1<n-1
 · v d:i≠⟨n-1,by to⟩:=λ h=>by rw[h] at b;simp at b
   sp[b,d]
 · v a:i=⟨n-1,by to⟩:=DT (show i.1=n-1 by have:=i.2;to);rw[a];s0
lemma Ag {n:U} (b:2<=n) (v:F0 n->Z1 n) (w:Z1 n) : (Ae b v w).det=∑ j:O n,W0 b v j*w j:=by
 v d:w=∑ j:O n,w j•Eu j (1:Z):=by ext k;sp[Co,CJ]
 v c:∀ s:E (O n),(Cu (Ae b v 0) (Ad b) (∑ j∈s,w j•Eu j (1:Z))).det =∑ j∈s,W0 b v j*w j:=by
  classical
  ti s
  induction s using Finset.induction_on with
  | empty =>
   so[Finset.sum_empty];te Matrix.det_eq_zero_of_row_eq_zero (Ad b) (λ j=>by s0)
  | @insert a s ha ih =>
   rw[C5 ha,Matrix.det_updateRow_add,ih,C5 ha,Matrix.det_updateRow_smul,<-Af];unfold wedgeNormal;rg
 conv_lhs=>rw[Af,d]
 te c Dl
lemma wedgeNormal_orthogonal {n:U} (a:2<=n) (v:F0 n->Z1 n) (r:F0 n) :
   ∑ j:O n,W0 a v j*v r j=0:=by
 rw[<-Ag];tr Matrix.det_zero_of_row_eq (i:=⟨r.1,by to⟩) (j:=Ad a) ?_ ?_
 · ti h
   have:=DK Fin.val h
   simp[Ad] at this;to
 · ext k;sp[Ae,Ad,r.2]
lemma Ah {n:U} (b:2<=n) (a:M2 n) (v:F0 n->Z1 n) (w:Z1 n) :
   Ae b (λ r=>a.mulVec (v r)) (a.mulVec w)=Ae b v w*a.transpose:=by
 ext i j;simp only[Ae,CG,Ct,B7,Matrix.mulVec,dotProduct];si
 · te S9 (λ k _=>Y _ _)
 · te S9 (λ k _=>Y _ _)
lemma wedgeNormal_mulVec {n:U} (d:2<=n) (a:M2 n) (m:a.det≠0) (v:F0 n->Z1 n) :
  W0 d (λ r=>a.mulVec (v r))=a.adjugate.transpose.mulVec (W0 d v):=by
 ext k;let w:Z1 n:=λ j=>a.adjugate j k
 v e:a.mulVec w=a.det•Eu k (1:Z):=by ext i;v g:(a*a.adjugate) i k=(a.det•(1:M2 n)) i k:=(by rw[Matrix.mul_adjugate]);simp only[Matrix.mulVec,dotProduct,w,Ct,Matrix.smul_apply,Matrix.one_apply,D3,Dw,CJ] at g ⊢;su[eq_comm] g
 v b:(Ae d (λ r=>a.mulVec (v r)) (a.mulVec w)).det =a.det*W0 d (λ r=>a.mulVec (v r)) k:=by
  rw[Ag,e];rw[Bm k]
  · sp[Y]
  · intro j _ f;sp[f]
  · ti h;te L (B k) h
 v c:(Ae d (λ r=>a.mulVec (v r)) (a.mulVec w)).det =a.det*(a.adjugate.transpose.mulVec (W0 d v)) k:=by rw[Ah,Matrix.det_mul,Matrix.det_transpose,Ag,Y];c1;so[Matrix.mulVec,dotProduct,B7,w];te S9 (λ j _=>Y _ _)
 te Cy m (b.symm.trans c)
lemma wedgeNormal_arch_bound {n:U} (d:2<=n) (v:F0 n->Z1 n) (a:J) (k:0<a) (c:O n->J) (m:∀ r i,|(v r i:J)|<=a^c i) (j:O n) :
   |(W0 d v j:J)|<=(CY n:J)*a^((∑ i,c i)-c j):=by
 unfold wedgeNormal;rw[Cc,Da]
 tr (AK _ _).trans ((P λ σ _=>?_).trans_eq
   (by rw[Cp,Cl,Fintype.card_perm,Cr,nsmul_eq_mul]))
 tr (show _=∏ i,|(Ae d v (Eu j (1:Z)) (σ i) i:J)| by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> sp[h,CW,Finset.abs_prod]).le.trans ?_
 bc b:σ j=Ad d
 · rw[<-Bd Dl _ (B j),show |(Ae d v (Eu j (1:Z)) (σ j) j:J)|=1 by rw[b];sp[Ae,Ad],E4]
   tr (show ∏ i∈C9 j,|(Ae d v (Eu j (1:Z)) (σ i) i:J)|<=∏ i∈C9 j,a^c i by
    gcongr with i hi
    v f:(σ i).1<n-1:=(by have:(σ i).1≠n-1:=λ h=>(Bz hi).1 (σ.injective ((DT h).trans b.symm));to)
    so[Ae,CG,f,↓reduceDIte];te m ⟨(σ i).1,f⟩ i).trans_eq ?_
   rw[<-Bx k,AW (B j)]
 · let g:=σ.symm (Ad d);v e:g≠j:=λ heq=>b (by rw[<-heq];sp[g])
   rw[BC (B g) (by rw[B3];sp[Ae,Ad,CJ,e])];te (Bw k _).le
lemma wedgeNormal_padic_bound {n p:U} (m:2<=n) (q:p.Prime) (v:F0 n->Z1 n) (b:J) (t:0<b) (c:O n->J) (w:∀ r i,Ea p (v r i)<=b^c i) (j:O n) :
   Ea p (W0 m v j)<=b^((∑ i,c i)-c j):=by
 unfold wedgeNormal;rw[Cc];tr A.Xb q Dl _ _ (Bw t _).le λ σ _=>?_;rw[A.X9 q];tr ((F (A.X7 q.one_le _) (Ed p _)).trans_eq (E4 _)).trans ?_
 v d:∀(s:E (O n)) (f:Z1 n),Ea p (∏ i∈s,f i)=∏ i∈s,Ea p (f i):=λ s f=>by
   induction s using Finset.cons_induction with
   | empty=>unfold A.X4;s0
   | cons a s ha ih=>rw[Cn,Cn,A.X9 q,ih]
 rw[d]
 bc e:σ j=Ad m
 · rw[<-Bd Dl _ (B j),show A.X4 p (Ae m v (Eu j (1:Z)) (σ j) j)=1 by rw[e];sp[Ae,Ad,A.X4],E4]
   tr (show ∏ i∈C9 j,Ea p (Ae m v (Eu j (1:Z)) (σ i) i)<=∏ i∈C9 j,b^c i by
    gcongr with i hi
    · intro _ _;te Ed p _
    · v k:(σ i).1<n-1:=by have:(σ i).1≠n-1:=λ h=>(Bz hi).1 (σ.injective ((DT h).trans e.symm));to
      so[Ae,CG,k,↓reduceDIte];te w ⟨(σ i).1,k⟩ i).trans_eq ?_
   rw[<-Bx t,AW (B j)]
 · let u:=σ.symm (Ad m);v g:u≠j:=λ heq=>e (by rw[<-heq];sp[u])
   rw[BC (B u) (by rw[B3];sp[Ae,Ad,CJ,g,A.X4])];te (Bw t _).le
lemma Ai {n:U} (m:2<=n) {u:Z1 n} {v:F0 n->Z1 n} (l:u≠0) (y:O n) (M:D (O n) (O n) V) (a:M.det≠0) (g:M.mulVec (λ i=>(u i:V))=(u y:V)•Eu (Ad m) (1:V)) (f:∀(r:F0 n) (i:O n),M ⟨r.1,by to⟩ i=(v r i:V)) :
  ∀ x:O n->V,(∑ i,(u i:V)*x i=0)->∃ s:F0 n->V,∀ i,x i=∑ r,s r*(v r i:V):=by
 v w:(u y:V)≠0:=λ h0=>by
  rw[h0,zero_smul] at g;v z:=DK M.adjugate.mulVec g;rw[Bp,BF,BU,Cd,BT] at z;te l (funext λ i=>BD ((mul_eq_zero.mp (by simpa using W z i)).resolve_left a))
 i2 x o;let c:=M.det⁻¹•M.adjugate.transpose.mulVec x;v p:M.transpose.mulVec c=x:=(by ds[c];rw[Matrix.mulVec_smul,Bp,<-Bq,BF,Bf,Br,BU,Cd,smul_smul,inv_mul_cancel₀ a,one_smul])
 v d:c (Ad m)=0:=by
  v b:dotProduct (λ i=>(u i:V)) x=dotProduct (M.mulVec (λ i=>(u i:V))) c:=(by rw[<-p,Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,Matrix.transpose_transpose]);rw[show dotProduct (λ i=>(u i:V)) x=0 from o,g] at b
  v t:dotProduct ((u y:V)•Eu (Ad m) (1:V)) c=(u y:V)*c (Ad m):=by so[dotProduct,D3,Dw,CJ];rw[Bm (Ad m) (λ j _ hj=>by sp[hj]) (λ h=>L (B _) h)];s0
  rw[t] at b;te (mul_eq_zero.mp b.symm).resolve_left w
 let e:F0 n ↪ O n:=⟨λ r=>⟨r.1,by to⟩,λ _ _ h=>DT (by simpa using h)⟩
 v q:Finset.univ.map e=C9 (Ad m):=by ext k;so[Finset.mem_map,B,true_and,Cm,and_true,e,Ad];te ⟨λ ⟨r,hr⟩ h=>(ne_of_lt r.2) (DK Fin.val (hr.trans h)),λ hk=>⟨⟨k.1,by have:k.1≠n-1:=λ h=>hk (DT h);to⟩,rfl⟩⟩
 tr ⟨λ r=>c (e r),λ i=>?_⟩;rw[<-W p i];so[Matrix.mulVec,dotProduct,B7];rw[<-Bi _ _ (B (Ad m)),d,DR,zero_add,<-q,Finset.sum_map];te S9 λ r _=>by rw[show e r=⟨r.1,by to⟩ from rfl,f r i,Y]
lemma wedgeNormal_span_hyperplane {n:U} (c:2<=n) {u:Z1 n} {v:F0 n->Z1 n} (k:u≠0) (f:∀ r:F0 n,∑ i:O n,u i*v r i=0) (m:W0 c v≠0) :
  ∀ x:O n->V,(∑ i,(u i:V)*x i=0)->∃ s:F0 n->V,∀ i,x i=∑ r,s r*(v r i:V):=by
 obtain ⟨a,e⟩:∃ a,W0 c v a≠0:=by bk h;te m (funext λ j=>by_contra λ hj=>h ⟨j,hj⟩)
 let M:D (O n) (O n) V:=(Ae c v (Eu a (1:Z))).map (Int.cast:Z->V);tr Ai c k a M
  (by rw[show M.det=((Ae c v (Eu a (1:Z))).det:V) by su[M] (RingHom.map_det (CE V) _).symm];te Bn e)
  (funext λ i=>by
   so[M,Matrix.mulVec,dotProduct,Matrix.map_apply,Ae,CG,D3,Dw,CJ,Ad]
   bc b:i.1<n-1
   · simp only[b,↓reduceDIte,show i≠⟨n-1,by to⟩ from λ h=>by rw[h] at b;simp at b,↓reduceIte,DR];v g:((∑ j,u j*v ⟨i.1,b⟩ j:Z):V)=0:=(by sp[f ⟨i.1,b⟩]);push_cast at g;rw[<-g];te S9 λ j _=>Y _ _
   · v d:i=⟨n-1,by to⟩:=DT (show i.1=n-1 by have:=i.2;to);rw[d];so[lt_self_iff_false,↓reduceDIte,↓reduceIte,E0]
     rw[Bm a (λ j _ h=>by sp[h]) (λ h=>L (B _) h)];s0)
  (λ r i=>by sp[M,Ae,r.2])
lemma wedgeNormal_eq_smul_primitive {n:U} (e:2<=n) {u:Z1 n} {v:F0 n->Z1 n} (hu:Ei u) (a3:∀ r:F0 n,∑ i:O n,u i*v r i=0) (hw:W0 e v≠0) :
  ∃ k:Z,k≠0/\W0 e v=λ i=>k*u i:=by
 v y:u≠0:=λ h0=>by ob ⟨i,l⟩:=hu 2 D0;te l (by rw[h0];s0)
 obtain ⟨c,o⟩:∃ c,W0 e v c≠0:=by bk h;te hw (funext λ j=>by_contra λ hj=>h ⟨j,hj⟩)
 v w:=wedgeNormal_span_hyperplane e y a3 hw
 v a:∀(f:O n->V) (j:O n),∑ i,f i*Pi.single (M:=λ _=>V) j (1:V) i=f j:=λ f j=>by
  rw[Bm j (λ i _ l=>by sp[l]) (λ h=>L (B _) h)];s0
 v q:∀ x:O n->V,(∑ i,(u i:V)*x i=0)->∑ i,(W0 e v i:V)*x i=0:=λ x hx=>by
  ob ⟨s,hs⟩:=w x hx
  rw[show ∑ i,(W0 e v i:V)*x i=∑ r,s r*∑ i,(W0 e v i:V)*(v r i:V) by
   simp_rw[hs,CP];rw[CC]
   te S9 λ r _=>S9 λ i _=>by rg]
  tr BO λ r _=>?_;v hq:((∑ i,W0 e v i*v r i:Z):V)=0:=(by sp[wedgeNormal_orthogonal e v r]);push_cast at hq;rw[hq,DR]
 v a2:u c≠0:=λ h0=>o (BD (by
  rw[<-a (λ i=>(W0 e v i:V)) c]
  te q (Eu c 1) (by rw[a (λ i=>(u i:V)) c,h0,Int.cast_zero])))
 let d:V:=(W0 e v c:V)/(u c:V)
 v t:∀ j:O n,(W0 e v j:V)=d*(u j:V):=λ j=>by
  let x:O n->V:=λ i=>(u c:V)*Pi.single (M:=λ _=>V) j (1:V) i-(u j:V)*Pi.single (M:=λ _=>V) c (1:V) i
  v m:∀ f:O n->V,∑ i,f i*x i=(u c:V)*f j-(u j:V)*f c:=λ f=>by
   so[x,E3,B5];v h1:=a (λ i=>f i*(u c:V)) j;v h2:=a (λ i=>f i*(u j:V)) c
   rw[show ∑ i,f i*((u c:V)*Pi.single (M:=λ _=>V) j (1:V) i)=f j*(u c:V) by
    su[DF] h1,show ∑ i,f i*((u j:V)*Pi.single (M:=λ _=>V) c (1:V) i)=f c*(u j:V) by
    su[DF] h2];rg
  v a4:=q x (by rw[m];rg);rw[m] at a4;ds[d];field_simp[Bn a2];tl
 v b:∀ j,(d.den:Z)*W0 e v j=d.num*u j:=λ j=>by
  v hq:(((d.den:Z)*W0 e v j:Z):V)=((d.num*u j:Z):V):=by
   v h1:(d.den:V)*d=d.num:=by
    conv_lhs=>arg 2;rw[<-CK d]
    te mul_div_cancel₀ _ (Bs d.den_nz)
   p0;rw[t j,<-DF,h1]
  tm hq
 v g:d.den=1:=by bk a0;ob ⟨p,hp,a1⟩:=Nat.exists_prime_and_dvd a0;ob ⟨i,l⟩:=hu p hp;v z:(p:Z)∣d.num*u i:=b i▸dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr a1) _;te l (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd z).resolve_left λ hpn =>hp.not_dvd_one (d.reduced▸Dm (BR hpn) a1))
 te ⟨d.num,λ h0=>o (by have:=b c;rw[g,h0] at this;simpa using this),funext λ i=>by have:=b i;rw[g] at this;simpa using this⟩
def Aj {n:U} (a:M2 n) (b:E (O n)) :
  DD V (O n->V):=Submodule.span V (Set.range (λ i:{i:O n // i∉b}=>λ j=>(a i.1 j:V)))
def Ak {n:U} (b L2 L3:M2 n) (a:E (O n)×E (O n)×E (O n)) :
  DD V (O n->V):=Aj b a.1 ⊓ Aj L2 a.2.1 ⊓ Aj L3 a.2.2
lemma Al {n:U} (q:O n->V) (f:q≠0) :
  ∃(a:Z1 n) (b:U),a≠0/\0<b/\∀ i,(a i:V)=(b:V)*q i:=by
 let b:=∏ i,(q i).den;v d:0<b:=CB λ i _=>(q i).den_pos
 let a:Z1 n:=λ i=>(q i).num*∏ j∈C9 i,((q j).den:Z)
 v c:∀ i,(a i:V)=(b:V)*q i:=λ i=>by
  v e:(b:V)=((q i).den:V)*∏ j∈C9 i,((q j).den:V):=(by so[b,CX];rw[<-Bd Dl (λ j=>((q j).den:V)) (B i)]);so[a,D8,CW,Cs];rw[e];v g:=CK (q i);field_simp[Bs (q i).den_nz] at g ⊢;tn
 te ⟨a,b,λ h0=>f (funext λ i=>(mul_eq_zero.mp (by su[W h0 i] (c i).symm)).resolve_left (Bs d.ne')),d,c⟩
lemma Am {n:U} (d:M2 n) (f:E (O n)) (a:Z1 n) (z:(λ j=>(a j:V))∈Aj d f) :
   ∃ C:J,1<=C /\(∀(e:J),1<e->∀(q:O n->J) (b:O n) (v:Z1 n),(∀ i,i∉f->q i<=q b)->(∀ i,|((d.mulVec v) i:J)|<=e^q i)->
     |((∑ j,a j*v j:Z):J)|<=C*e^q b) /\
    (∀(p:U),p.Prime->∀(e:J),1<e->∀(c:O n->J) (b:O n) (v:Z1 n),(∀ i,i∉f->c i<=c b)->(∀ i,Ea p ((d.mulVec v) i)<=e^c i)->Ea p (∑ j,a j*v j)<=C*e^c b):=by
 classical
 rw[Aj,Ar] at z;ob ⟨α,y⟩:=z;let M:U:=∏ i:{i:O n // i∉f},(α i).den;v m:0<M:=CB λ i _=>(α i).den_pos;let g:{i:O n // i∉f}->Z:=λ i=>(α i).num*∏ j∈C9 i,((α j).den:Z)
 v s:∀ i,(g i:V)=(M:V)*α i:=λ i=>by
   v r:(M:V)=((α i).den:V)*∏ j∈C9 i,((α j).den:V):=(by so[M,CX];rw[<-Bd Dl (λ j=>((α j).den:V)) (B i)]);so[g,D8,CW,Cs];rw[r];v hr:=CK (α i);field_simp[Bs (α i).den_nz] at hr ⊢;tn
 v x:∀ j,(M:Z)*a j=∑ i:{i:O n // i∉f},g i*d i.1 j:=λ j=>by
   v o:(((M:Z)*a j:Z):V)=((∑ i:{i:O n // i∉f},g i*d i.1 j:Z):V):=by
    p0;v l:=W y j;simp only[Co,D3,Dw] at l
    rw[<-l,CP];te S9 λ i _=>by rw[s i];rg
   tm o
 v t:∀ v:Z1 n,(M:Z)*(∑ j,a j*v j)=∑ i:{i:O n // i∉f},g i*(d.mulVec v) i.1:=λ v=>by
   rw[CP,show ∑ j,(M:Z)*(a j*v j)=∑ j,(∑ i:{i:O n // i∉f},g i*d i.1 j)*v j from
    S9 λ j _=>by rw[<-DF,x j]]
   simp_rw[CQ];rw[CC];te S9 λ i _=>by rw[Matrix.mulVec,dotProduct,CP];te S9 λ j _=>by rg
 let C:J:=max (M:J) (max 1 (∑ i:{i:O n // i∉f},|(g i:J)|));tr ⟨C,DM (R _ _) (Q _ _),λ e hQ q b v hqb hv=>?_,λ p hp e hQ c b v hcb hv=>?_⟩
 · v h:0<e:=by tl
   tr (Bh (Dz _) (show (1:J)<=M by tm m)).trans ?_;rw[<-D6 (Nat.cast_nonneg (α:=J) M),<-DV,<-Cs,<-D8,t v,Da];simp_rw[D8]
   te (AK _ _).trans ((P λ i _=>by
    rw[DV];te N ((hv i.1).trans (Av hQ.le (hqb i.1 i.2))) (Dz _)).trans
    ((CQ _ _ _).symm.trans_le (F (DM (Q _ _) (Q _ _)) (Bw h _).le)))
 · v h:0<e:=by tl
   v k:Ea p ((M:Z)*∑ j,a j*v j)<=e^c b:=by
    rw[t v];tr A.Xb hp Dl _ _ (Bw h _).le λ i _=>?_;rw[A.X9 hp];te ((F (A.X7 hp.one_le _) (Ed p _)).trans_eq (E4 _)).trans
     ((hv i.1).trans (Av hQ.le (hcb i.1 i.2)))
   rw[A.X9 hp] at k;v w:1/(M:J)<=Ea p (M:Z):=(by su[Cs,D6 (Nat.cast_nonneg (α:=J) M)] A.Xd hp (Int.natCast_ne_zero.mpr m.ne'));v u:=(F w (Ed p _)).trans k;rw[BW,Ds (Cw m)] at u;te (u.trans_eq (Y _ _)).trans (F (R _ _) (Bw h _).le)
lemma An {n:U} (a:M2 n) (e:a.det≠0) (u:Z1 n) : (λ j=>(u j:V))∈Aj a (Finset.univ.filter λ i=>(a.adjugate.transpose.mulVec u) i=0):=by
 classical
 let b:=Finset.univ.filter λ i:O n=>(a.adjugate.transpose.mulVec u) i=0
 rw[Aj,Ar];let w:=a.adjugate.transpose.mulVec u;tr ⟨λ i=>(w i.1:V)/(a.det:V),funext λ j=>?_⟩;so[Co,D3,Dw];v d:a.transpose.mulVec w=a.det•u:=(by ds[w];rw[Bp,<-Bq,BF,Bf,Br,BU,Cd]);v c:∑ i,a i j*w i=a.det*u j:=(by su[Matrix.mulVec,dotProduct,B7] W d j)
 rw[show ∑ i:{i:O n // i∉b},((w i.1:V)/(a.det:V))*(a i.1 j:V)=∑ i,((w i:V)/(a.det:V))*(a i j:V) from
  (Finset.sum_subtype (Finset.univ.filter λ i:O n=>i∉b) (λ _=>by s0) (λ i=>((w i:V)/(a.det:V))*(a i j:V))).symm.trans
   (C8 (Bj _ _) λ i _ hi=>by simp only[BY,B,true_and,not_not,b] at hi;sp[w,hi])]
 rw[show ∑ i,((w i:V)/(a.det:V))*(a i j:V)=((∑ i,a i j*w i:Z):V)/(a.det:V) by
  p0;rw[Finset.sum_div];te S9 λ i _=>by rg,c,D8,mul_div_cancel_left₀ _ (Bn e)]
set_option maxHeartbeats 1200000 in
theorem XF_nd (n:U) (hn:2<=n) (a3 L2 L3:M2 n) (an:a3.det≠0) (c0:L2.det≠0) (c4:L3.det≠0) (q1 c2 c3:O n->J) (η:J) (dj:0<η) (ci:∑ i:O n,(q1 i+c2 i+c3 i)<=-η) :
   ∃(ae:E (Z1 n)) (Q0 C0:J),(∀ a∈ae,a≠0)/\1<Q0/\0<=C0 /\∀(g:J) (x u:Z1 n) (v:F0 n->Z1 n),Q0<=g->Ei u->(∑ i:O n,u i*x i=0)->(∀ r:F0 n,∑ i:O n,u i*v r i=0)->W0 hn v≠0->(∀ r i,|((a3.mulVec (v r)) i:J)|<=g^q1 i)->(∀ r i,Ea 2 ((L2.mulVec (v r)) i)<=g^c2 i)->(∀ r i,Ea 3 ((L3.mulVec (v r)) i)<=g^c3 i)->(∃ a∈ae,∑ i:O n,a i*x i=0) \/(η/12)*I g-C0<=I (Eb u:J):=by
 classical
 let z:=E (O n)×E (O n)×E (O n);let m:z->DD V (O n->V):=Ak a3 L2 L3
 v ab:∀ q:z,CS V (m q)=1->∃ a:Z1 n,a≠0/\(λ i=>(a i:V))∈m q:=by i2 q h1;let b:=CH V (m q);let v0:m q:=b ⟨0,by to⟩;ob ⟨a,d,c7,_,b0⟩:=Al v0.1 (λ h0=>b.ne_zero ⟨0,by to⟩ (Dr h0));te ⟨a,c7,(funext b0:(λ i=>(a i:V))=(d:V)•v0.1)▸(m q).smul_mem (d:V) v0.2⟩
 let bd (q:z) (a:Z1 n) (C:J):Prop:=∀(g:J),1<g->∀(b1 b2 b3:O n) (v:Z1 n),(∀ i,i∉q.1->q1 i<=q1 b1)->(∀ i,i∉q.2.1->c2 i<=c2 b2)->(∀ i,i∉q.2.2->c3 i<=c3 b3)->(∀ i,|((a3.mulVec v) i:J)|<=g^q1 i)->(∀ i,Ea 2 ((L2.mulVec v) i)<=g^c2 i)->(∀ i,Ea 3 ((L3.mulVec v) i)<=g^c3 i)->
     |((∑ j,a j*v j:Z):J)| *Ea 2 (∑ j,a j*v j)*Ea 3 (∑ j,a j*v j) <=
      C*g^(q1 b1+c2 b2+c3 b3)
 v au:∀(q:z) (a:Z1 n),(λ i=>(a i:V))∈m q->∃ C:J,1<=C/\bd q a C:=by
   i3 q a ha;ob ⟨Ci,d8,hi,_⟩:=Am a3 q.1 a ha.1.1;ob ⟨C2,cj,_,h2⟩:=Am L2 q.2.1 a ha.1.2;ob ⟨C3,d7,_,h3⟩:=Am L3 q.2.2 a ha.2;tr ⟨Ci*C2*C3,Az (Az d8 cj) d7,?_⟩;intro g hQ b1 b2 b3 v c8 c9 d9 bb be bf;v a8:0<g:=l1
   tr (DB (DB (hi g hQ q1 b1 v c8 bb) (h2 2 D0 g hQ c2 b2 v c9 be) (Ed 2 _) p1)
     (h3 3 CI g hQ c3 b3 v d9 bf) (Ed 3 _) p1).trans_eq ?_
   rw[D5 a8,D5 a8];rg
 v o:∀ q:z,2<=CS V (m q)->∃(a1 a2:Z1 n) (ad:J),1<=ad /\(∀ c1 c2:V,(∀ i,c1*(a1 i:V)+c2*(a2 i:V)=0)->c1=0/\c2=0) /\bd q a1 ad/\bd q a2 ad:=by
   i2 q h2;let b:=CH V (m q);let i0:O (CS V (m q)):=⟨0,by to⟩;let i1:O (CS V (m q)):=⟨1,by to⟩;v bt:i0≠i1:=λ h=>(by have:=DK Fin.val h;simp[i0,i1] at this);ob ⟨a1,D1,_,ck,br⟩:=Al (b i0).1 (λ h0=>b.ne_zero i0 (Dr h0));ob ⟨a2,D2,_,cm,bs⟩:=Al (b i1).1 (λ h0=>b.ne_zero i1 (Dr h0));ob ⟨C1,d6,c8⟩:=au q a1 ((funext br:(λ i=>(a1 i:V))=(D1:V)•(b i0).1)▸(m q).smul_mem _ (b i0).2);ob ⟨C2,cj,c9⟩:=au q a2 ((funext bs:(λ i=>(a2 i:V))=(D2:V)•(b i1).1)▸(m q).smul_mem _ (b i1).2);tr ⟨a1,a2,max C1 C2,d6.trans (R _ _),?_,?_⟩
   · i3 k1 k2 cb
     v bz:(k1*(D1:V))•b i0+(k2*(D2:V))•b i1=0:=by ta Dr;ext j;v hj:=cb j;rw[br j,bs j] at hj;so[Submodule.coe_add,AG,Dc,D3,Dw,Submodule.coe_zero,D4];tl
     v cv:=DK (λ x=>b.repr x i0) bz;v cw:=DK (λ x=>b.repr x i1) bz;simp only[DW,map_smul,Finsupp.coe_add,Finsupp.coe_smul,Dc,D3,Dw,Module.Basis.repr_self,Finsupp.single_eq_same,AY bt,AY bt.symm,E0,DR,DJ,zero_add,DO,Finsupp.coe_zero,D4] at cv cw;te ⟨(mul_eq_zero.mp cv).resolve_right (Bs ck.ne'),(mul_eq_zero.mp cw).resolve_right (Bs cm.ne')⟩
   · te ⟨λ g hQ b1 b2 b3 v h1 h2' h3 bb be bf =>(c8 g hQ b1 b2 b3 v h1 h2' h3 bb be bf).trans (F (R _ _) (Bw l1 _).le),λ g hQ b1 b2 b3 v h1 h2' h3 bb be bf =>(c9 g hQ b1 b2 b3 v h1 h2' h3 bb be bf).trans (F (Q _ _) (Bw l1 _).le)⟩
 let S1:E z:=Finset.univ.filter (λ q=>CS V (m q)=1)
 let aq:=λ q:{q:z // q∈S1}=>Ck (ab q.1 (K q.2).2)
 v a6:=λ q:{q:z // q∈S1}=>Bb (ab q.1 (K q.2).2);let ae:=S1.attach.image aq;let t:z->J:=λ q =>if h2:2<=CS V (m q) then Ck (Bb (Bb (o q h2))) else 1;let a4:J:=Finset.univ.sup' ⟨(∅,∅,∅),B _⟩ t
 v d5:1<=a4:=by
   tr (?_:1<=t (∅,∅,∅)).trans (CO t (B _));ds[t];split_ifs with h2
   · te (Bb (Bb (Bb (o _ h2)))).1
   · te le_rfl
 let a0 (e:M2 n):J:=(∑ i,∑ j,|(e.adjugate i j:J)|)+1
 v af:∀ e,1<=a0 e:=λ e=>by
   have:0<=∑ i,∑ j,|(e.adjugate i j:J)|:=C7 λ _ _=>C7 λ _ _=>Dz _
   ds[a0];tl
 let a5:J:=(CY n:J)*a0 L2*a0 L3;v ay:1<=a5:=Az (Az (by tm Nat.factorial_pos n) (af L2)) (af L3);let C0:J:=I a5/2;let Q0:J:=G (6*I (a4+1)/(5*η)+1);v bp:1<Q0:=B1 (by have:=Dh (by tl:1<a4+1);tp);tr ⟨ae,Q0,C0,λ a ha=>by ob ⟨q,_,rfl⟩:=BA ha;te (a6 q).1,bp,DA (CM ay) n1,?_⟩
 intro g x u v cn hu de d0 hw av bv bw;v c5:1<g:=CU bp cn;v a8:0<g:=l1;v a7:u≠0:=λ h0=>by ob ⟨i,hi⟩:=hu 2 D0;te hi (by rw[h0];s0)
 let ah:=a3.adjugate.transpose.mulVec u;let d2:=L2.adjugate.transpose.mulVec u;let d3:=L3.adjugate.transpose.mulVec u
 v ap:∀(e:M2 n),e.det≠0->e.adjugate.transpose.mulVec u≠0:=by i3 e hL h0;v h1:e.transpose.mulVec (e.adjugate.transpose.mulVec u)=0:=(by rw[h0,BT]);rw[Bp,<-Bq,BF,Bf,Br,BU,Cd] at h1;te a7 (funext λ i=>(mul_eq_zero.mp (by simpa using W h1 i)).resolve_left hL)
 v aa:∀(w:Z1 n) (c:O n->J),w≠0->∃ b:O n,w b≠0/\∀ j,w j≠0->c j<=c b:=λ w c hw0=>by
   obtain ⟨j,hj⟩:∃ j,w j≠0:=by bk h;te hw0 (funext λ j=>by_contra λ hj=>h ⟨j,hj⟩)
   ob ⟨b,da,ca⟩:=AU (Finset.univ.filter λ j=>w j≠0) c ⟨j,Bc ⟨B j,hj⟩⟩;te ⟨b,(K da).2,λ j hj=>ca j (Bc ⟨B j,hj⟩)⟩
 ob ⟨l,bm,b6⟩:=aa ah q1 (ap a3 an);ob ⟨ak,bi,b4⟩:=aa d2 c2 (ap L2 c0);ob ⟨am,bj,b5⟩:=aa d3 c3 (ap L3 c4)
 bc db:η/6<=η+q1 l+c2 ak+c3 am
 · right;ob ⟨k,cd,df⟩:=wedgeNormal_eq_smul_primitive hn hu d0 hw
   v bq:(0:J)<Eb u:=Cw (by
     obtain ⟨j,hj⟩:∃ j,u j≠0:=by bk h;te a7 (funext λ j=>by_contra λ hj=>h ⟨j,hj⟩)
     te CU (BQ hj) (Finset.le_sup (f:=λ i=>(u i).natAbs) (B j)))
   v bg:∀(e:M2 n),e.det≠0->W0 hn (λ r=>e.mulVec (v r))=λ i=>k*(e.adjugate.transpose.mulVec u) i:=by i2 e hL;rw[wedgeNormal_mulVec hn e hL v,df];ext i;so[Matrix.mulVec,dotProduct,CP];te S9 λ j _=>by rg
   v bn:|(k:J)|<=(CY n:J)*g^((∑ i,q1 i)-q1 l):=by
     v h1:(1:J)<=|(ah l:J)|:=(by tm CR bm)
     calc |(k:J)|<=|(k:J)| *|(ah l:J)|:=B9 (Dz _) h1
      _=|(W0 hn (λ r=>a3.mulVec (v r)) l:J)|:=by rw[<-DV,<-D8,<-W (bg a3 an) l]
      _<=_:=wedgeNormal_arch_bound hn (λ r=>a3.mulVec (v r)) g a8 q1 av l
   v ac:∀(p:U) (hp:p.Prime) (e:M2 n) (hL:e.det≠0)
      (c:O n->J) (b:O n),(e.adjugate.transpose.mulVec u) b≠0->(∀ r i,Ea p ((e.mulVec (v r)) i)<=g^c i)->Ea p k<=(a0 e*(Eb u:J))*g^((∑ i,c i)-c b):=by
     intro p hp e hL c b aw d1
     v bo:|((e.adjugate.transpose.mulVec u) b:J)|<=a0 e*(Eb u:J):=by
      so[Matrix.mulVec,dotProduct,B7,Da,D8]
      v b9:∑ j,|(e.adjugate j b:J)*(u j:J)|<=(∑ j,|(e.adjugate j b:J)|)*(Eb u:J):=by rw[CQ];tr P λ j _=>?_;rw[DV];tr N ?_ (Dz _);rw[<-D7,Cb];tm Finset.le_sup (f:=λ i=>(u i).natAbs) (B j)
      tr (AK _ _).trans (b9.trans (F ?_ bq.le))
      have:∑ j:O n,|(e.adjugate j b:J)|<=∑ j:O n,∑ i:O n,|(e.adjugate j i:J)|:=P λ j _=>Finset.single_le_sum (f:=λ i=>|(e.adjugate j i:J)|) (λ _ _=>Dz _) (B b)
      ds[a0];tl
     v co:0<a0 e*Eb u:=E1 (CU Dx (af e)) bq;v h1:=((one_div_le_one_div co (abs_pos.mpr (Bn aw))).mpr bo).trans (A.Xd hp aw)
     v h2:Ea p k*(1/(a0 e*Eb u))<=g^((∑ i,c i)-c b):=by tr ((N h1 (Ed p _)).trans_eq (A.X9 hp _ _).symm).trans ?_;rw[<-W (bg e hL) b];te wedgeNormal_padic_bound hn hp (λ r=>e.mulVec (v r)) g a8 c d1 b
     rw[mul_one_div,Ds co] at h2;tl
   v cq:=ac 2 D0 L2 c0 c2 ak bi bv;v cr:=ac 3 CI L3 c4 c3 am bj bw
   v cp:((∑ i,q1 i)-q1 l)+((∑ i,c2 i)-c2 ak)+((∑ i,c3 i)-c3 am)<=-(η/6):=by
     have:(∑ i,q1 i)+(∑ i,c2 i)+(∑ i,c3 i)=∑ i,(q1 i+c2 i+c3 i):=by simp_rw[B4]
     tl
   v cu:(1:J)<=a5*(Eb u:J)^2*g^(-(η/6)):=(A.Xc k cd).trans ((DB (DB bn cq (Ed 2 _) p1) cr (Ed 3 _) p1).trans (by
      rw[show ((CY n:J)*g^((∑ i,q1 i)-q1 l))*((a0 L2*A.Z0 u)*g^((∑ i,c2 i)-c2 ak)) *((a0 L3*A.Z0 u)*g^((∑ i,c3 i)-c3 am))=a5*(A.Z0 u:J)^2*(g^((∑ i,q1 i)-q1 l)*g^((∑ i,c2 i)-c2 ak)*g^((∑ i,c3 i)-c3 am)) by ds[a5];rg,
       <-D5 a8,<-D5 a8]
      te N (Av c5.le cp) p1))
   v cs:=CL Dx cu;rw[Real.log_one,Dg p1 p1,Dg p1 p1,Di,Real.log_rpow a8] at cs;push_cast at cs;ds[C0];tl
 · v b7:q1 l+c2 ak+c3 am < -(5*η/6):=by tl
   let q:z:=(Finset.univ.filter (λ i=>ah i=0),Finset.univ.filter (λ i=>d2 i=0),Finset.univ.filter (λ i=>d3 i=0))
   v cg:(λ i=>(u i:V))∈m q:=⟨⟨An a3 an u,An L2 c0 u⟩,An L3 c4 u⟩
   v ch:0<CS V (m q):=by bk h0;rw[Submodule.finrank_eq_zero.mp (by to:CS V (m q)=0),Submodule.mem_bot] at cg;te a7 (funext λ i=>BD (W cg i))
   bc cc:CS V (m q)=1
   · left;v ao:q∈S1:=Bc ⟨B q,cc⟩
     let aZ:=aq ⟨q,ao⟩;tr ⟨aZ,AV aq (Finset.mem_attach S1 ⟨q,ao⟩),?_⟩;let b:=CH V (m q)
     v b8:∀ w:m q,w=(b.repr w ⟨0,by to⟩)•b ⟨0,by to⟩:=λ w=>by
      v h1:=(b.sum_repr w).symm;rw[Bm ⟨0,by to⟩ (λ idx _ ce=>L (DT o1) ce) (λ h=>L (B _) h)] at h1;te h1
     let uW:m q:=⟨λ i=>(u i:V),cg⟩
     let aW:m q:=⟨λ i=>(aZ i:V),(a6 ⟨q,ao⟩).2⟩
     v cz:b.repr uW ⟨0,by to⟩≠0:=λ h0=>by
      v cy:=b8 uW;rw[h0,zero_smul] at cy;te a7 (funext λ i=>BD (W (DK Subtype.val cy) i))
     v c6:aW=((b.repr aW ⟨0,by to⟩)/(b.repr uW ⟨0,by to⟩))•uW:=by
      conv_lhs=>rw[b8 aW]
      conv_rhs=>arg 2;rw[b8 uW]
      rw[smul_smul,CN _ cz]
     v hq:((∑ i,aZ i*x i:Z):V)=0:=by
      p0
      v cx:∑ i,(aZ i:V)*(x i:V)=((b.repr aW ⟨0,by to⟩)/(b.repr uW ⟨0,by to⟩))*∑ i,(u i:V)*(x i:V):=by rw[CP];tr S9 λ i _=>?_;v hi:=W (DK Subtype.val c6) i;simp only[aW,uW,AG,D3,Dw] at hi;rw[hi];rg
      v bu:((∑ i,u i*x i:Z):V)=0:=(by sp[de]);push_cast at bu;rw[cx,bu,DR]
     tm hq
   · exfalso;v a9:2<=CS V (m q):=o1
     let a1:=Ck (o q a9);let a2:=Ck (Bb (o q a9));let ad:=Ck (Bb (Bb (o q a9)));v ag:=Bb (Bb (Bb (o q a9)))
     v d4:ad<=a4:=by v h1:ad=t q:=(by ds[t,ad];so[a9,↓reduceDIte]);te h1▸CO t (B q)
     v ax:ad*g^(-(5*η/6))<1:=by
      v h1:=(Dt (show (0:J)<5*η by tp)).mp (by have:=CL (De _) cn;rw[Df] at this;tl:6*I (a4+1)/(5*η)<I g);v h2:a4+1<g^(5*η/6):=by rw[Real.rpow_def_of_pos a8,<-Real.exp_log (show (0:J)<a4+1 by tp)];te Real.exp_lt_exp.mpr l1
      rw[Real.rpow_neg a8.le,mul_inv_lt_iff₀ (Bw a8 _)];tl
     v bx:∀ r:F0 n,(∑ j,a1 j*v r j=0)/\(∑ j,a2 j*v r j=0):=λ r=>by
      v bh:∀ a:Z1 n,bd q a ad->∑ j,a j*v r j=0:=λ a hbd=>by
       bk ce;v hs:=hbd g c5 l ak am (v r)
        (λ i hi=>b6 i λ h0=>hi (Bc ⟨B i,h0⟩))
        (λ i hi=>b4 i λ h0=>hi (Bc ⟨B i,h0⟩))
        (λ i hi=>b5 i λ h0=>hi (Bc ⟨B i,h0⟩)) (av r) (bv r) (bw r)
       linarith[A.Xc _ ce,hs.trans_lt ((N (Av c5.le b7.le) (by tl[ag.1])).trans_lt ax)]
      te ⟨bh a1 ag.2.2.1,bh a2 ag.2.2.2⟩
     v cf:=wedgeNormal_span_hyperplane hn a7 d0 hw;obtain ⟨j0,dc⟩:∃ j0,u j0≠0:=by bk h;te a7 (funext λ j=>by_contra λ hj=>h ⟨j,hj⟩)
     v aj:∀(f:O n->V) (c:V) (k:O n),∑ i,f i*(c*Pi.single (M:=λ _=>V) k (1:V) i)=c*f k:=λ f c k=>by
      rw[Bm k (λ i _ hi=>by sp[hi]) (λ h=>L (B k) h)];sp[Y]
     v ai:∀(a:Z1 n),(∀ r,∑ j,a j*v r j=0)->∀ j,(u j0:V)*(a j:V)=(a j0:V)*(u j:V):=λ a ha j=>by
      let y:O n->V:=λ i=>(u j0:V)*Pi.single (M:=λ _=>V) j 1 i-(u j:V)*Pi.single (M:=λ _=>V) j0 1 i
      ob ⟨s,hs⟩:=cf y (by so[y,E3,B5,aj];rg)
      v di:∑ i,(a i:V)*y i=0:=by
       calc ∑ i,(a i:V)*y i=∑ i,(a i:V)*∑ r,s r*(v r i:V):=S9 λ i _=>by rw[hs i]
        _=∑ r,s r*∑ i,(a i:V)*(v r i:V):= by
          simp_rw[CP];rw[CC];te S9 λ r _=>S9 λ i _=>by rg
        _=0:=BO λ r _=>by
          v hq:((∑ i,a i*v r i:Z):V)=0:=(by sp[ha r]);push_cast at hq;rw[hq,DR]
      v dh:∑ i,(a i:V)*y i=(u j0:V)*(a j:V)-(a j0:V)*(u j:V):=(by so[y,E3,B5,aj];rg);tl
     v ct:=ai a1 λ r=>(bx r).1;v dd:=ai a2 λ r=>(bx r).2;v ba:(u j0:V)≠0:=Bn dc;v ar:∀ k1 k2:V,(∀ i,k1*(a1 i:V)+k2*(a2 i:V)=0)->k1=0/\k2=0:=ag.2.1;ob ⟨_,dg⟩:=ar (a2 j0:V) (-(a1 j0:V)) λ i =>Cy ba (by rw[DR];linear_combination (a2 j0:V)*ct i-(a1 j0:V)*dd i)
     v az:∀ i,(a1 i:V)=0:=λ i=>by
      have:=ct i;rw[show (a1 j0:V)=0 by tl,zero_mul] at this;te (mul_eq_zero.mp this).resolve_left ba
     te one_ne_zero (ar 1 0 λ i=>by sp[az i]).1
theorem penultimate_gap_finiteness_nd (n:U) (hn:2<=n) (g L2 L3:M2 n) (k:g.det≠0) (a5:L2.det≠0) (a6:L3.det≠0) (q1 c2 c3:O n->J) (b η:J) (hB:1<=b) (a8:0<η) (ad:∀ i,|q1 i|<=b) (ab:∀ i,|c2 i|<=b) (ac:∀ i,|c3 i|<=b) (f:∑ i:O n,(q1 i+c2 i+c3 i)<=-η) :
   ∃(e:E (Z1 n)) (a3:J),(∀ a∈e,a≠0) /\∀(d:J) (x u:Z1 n) (v:F0 n->Z1 n),Ei u->(∑ i:O n,u i*x i=0)->(∀ r:F0 n,∑ i:O n,u i*v r i=0)->W0 hn v≠0->(∀ r i,|((g.mulVec (v r)) i:J)|<=d^q1 i)->(∀ r i,Ea 2 ((L2.mulVec (v r)) i)<=d^c2 i)->(∀ r i,Ea 3 ((L3.mulVec (v r)) i)<=d^c3 i)->(∃ a∈e,∑ i:O n,a i*x i=0)\/d<=a3:=by
 classical
 ob ⟨e,Q0,C0,o,p,j,a9⟩:=XF_nd n hn g L2 L3 k a5 a6 q1 c2 c3 η a8 f;ob ⟨m,a4,a,a0,s,aa⟩:=Xt_nd n hn g L2 L3 k a5 a6 q1 c2 c3 b η hB a8 ad ab ac f (η/12) C0 p1 j;let c:J->Prop:=λ d=>Q0<=d/\∃(x u:Z1 n) (v:F0 n->Z1 n),Ei u/\(∑ i,u i*x i=0)/\(∀ r,∑ i,u i*v r i=0)/\W0 hn v≠0 /\(∀ r i,|((g.mulVec (v r)) i:J)|<=d^q1 i)/\(∀ r i,Ea 2 ((L2.mulVec (v r)) i)<=d^c2 i) /\(∀ r i,Ea 3 ((L3.mulVec (v r)) i)<=d^c3 i)/\¬ (∃ aH∈e,∑ i,aH i*x i=0)
 ob ⟨l,q⟩:=A.XU c a s m (max Q0 a4) (CU p (R _ _)) (λ d hP hQge hQgap=>by
   choose x u v hu a2 t hw w y z a1 using λ h=>(hP h).2;te aa d u v (λ h=>DM (Q _ _) (hQge h)) hQgap hu
     (λ h=>(a9 (d h) (x h) (u h) (v h) (hP h).1 (hu h) (a2 h) (t h) (hw h) (w h) (y h) (z h)).resolve_left (a1 h))
     (λ h=>wedgeNormal_span_hyperplane hn (λ h0=>by ob ⟨i,hi⟩:=hu h 2 D0;te hi (by rw[h0];s0)) (t h) (hw h))
     w y z)
 tr ⟨e,max Q0 l,o,λ d x u v hu a2 t hw w y z=>?_⟩
 bc hH:∃ aH∈e,∑ i,aH i*x i=0
 · te Or.inl hH
 · right;bc a7:d<=Q0
   · te a7.trans (R _ _)
   · te (q d ⟨le_of_not_ge a7,x,u,v,hu,a2,t,hw,w,y,z,hH⟩).trans (Q _ _)
def Ao {n:U} (c:2<=n) (x:Z1 n):Z1 n:=let a:O n:=⟨0,by to⟩;let b:O n:=⟨1,by to⟩
 if x a=0 then Eu a 1 else if x b=0 then Eu b 1 else λ i=>if i=a then x b else if i=b then -x a else 0
lemma Ap {n:U} (a:2<=n) (x:Z1 n):Ao a x≠0:=by
 unfold Ao;dsimp only;split_ifs with h0 h1
 · ti h;have:=W h ⟨0,by to⟩;simp at this
 · ti h;have:=W h ⟨1,by to⟩;simp at this
 · ti h;have:=W h ⟨0,by to⟩;simp at this;te h1 this
lemma Aq {n:U} (f:2<=n) (x:Z1 n):∑ i:O n,Ao f x i*x i=0:=by
 let a:O n:=⟨0,by to⟩;let b:O n:=⟨1,by to⟩;v c:a≠b:=λ h=>(by have:=DK Fin.val h;simp[a,b] at this)
 unfold Ao;split_ifs with d e
 · rw[Bm a (λ _ _ hb=>by sp[a,hb]) (λ h=>L (B _) h)];sp[a,d]
 · rw[Bm b (λ _ _ hb=>by sp[b,hb]) (λ h=>L (B _) h)];sp[b,e]
 · rw[<-Bi _ _ (B a),<-Bi _ _ (Bk ⟨c.symm,B b⟩),BO λ i hi=>by
    v e:i≠b:=(Bz hi).1;v d:i≠a:=(Bz (Bz hi).2).1
    simp[a,b] at d e ⊢;sp[d,e],DJ];sp[a,b,c.symm];rg
theorem penultimate_gap_hyperplanes_nd (n:U) (s:2<=n) (g L2 L3:M2 n) (p:g.det≠0) (l:L2.det≠0) (o:L3.det≠0) (y c2 w:O n->J) (b η:J) (hB:1<=b) (a3:0<η) (a2:∀ i,|y i|<=b) (a0:∀ i,|c2 i|<=b) (a1:∀ i,|w i|<=b) (d:∑ i:O n,(y i+c2 i+w i)<=-η) :
   ∃ c:E (Z1 n),(∀ a∈c,a≠0) /\∀(x u:Z1 n) (v:F0 n->Z1 n),x≠0->Ei u->(∑ i:O n,u i*x i=0)->(∀ r:F0 n,∑ i:O n,u i*v r i=0)->W0 s v≠0->(∀ r i,|((g.mulVec (v r)) i:J)|<=(Eb x:J)^y i)->(∀ r i,Ea 2 ((L2.mulVec (v r)) i)<=(Eb x:J)^c2 i)->(∀ r i,Ea 3 ((L3.mulVec (v r)) i)<=(Eb x:J)^w i)->∃ a∈c,∑ i:O n,a i*x i=0:=by
 classical
 ob ⟨k,h,m,t⟩:=penultimate_gap_finiteness_nd n s g L2 L3 p l o y c2 w b η hB a3 a2 a0 a1 d;let e:U:=Nat.ceil (max 0 h);let z:E (Z1 n):=Fintype.piFinset λ _=>Finset.Icc (-(e:Z)) (e:Z)
 tr ⟨k∪z.image (Ao s),λ a ha=>by
   rcases BB ha with he | hs
   · te m a he
   · ob ⟨x,_,rfl⟩:=BA hs;te Ap s x,λ x u v _ hu hux huv hw hv1 hv2 hv3=>?_⟩
 rcases t (Eb x:J) x u v hu hux huv hw hv1 hv2 hv3 with ⟨a,ha,hax⟩ | hle
 · te ⟨a,Finset.mem_union_left _ ha,hax⟩
 · v q:Eb x<=e:=by tm (hle.trans (Q 0 h)).trans (Dn _)
   tr ⟨Ao s x,Finset.mem_union_right _ (AV _ (Fintype.mem_piFinset.mpr λ i=>Finset.mem_Icc.mpr (abs_le.mp (by
     rw[Cb];tm (Finset.le_sup (f:=λ j=>(x j).natAbs) (B i)).trans q)))),Aq s x⟩
end SubspaceNDPenultimate
end
end
section
namespace Mod7ND
open Finset BigOperators Matrix
def vecHeight {n:ℕ} (x:Fin n->ℤ):ℕ:=univ.sup fun i=>(x i).natAbs
def padicAbs (p:ℕ) (z:ℤ):ℝ:=if z=0 then 0 else (p:ℝ)^(-((z.natAbs.factorization p:ℕ):ℤ))
def PAdicSubspaceTheoremAt (n:ℕ):Prop:=
 ∀ (Linf L2 L3:Matrix (Fin n) (Fin n) ℤ),Linf.det≠0->L2.det≠0->L3.det≠0->
 ∀ (ε:ℝ),0<ε->∃ (H:Finset (Fin n->ℤ)),(∀ a∈H,a≠0)/\
 ∀ (x:Fin n->ℤ),x≠0->(∀ i,Linf.mulVec x i≠0)->(∀ i,L2.mulVec x i≠0)->(∀ i,L3.mulVec x i≠0)->
 (∏ i:Fin n,|(Linf.mulVec x i:ℝ)| * padicAbs 2 (L2.mulVec x i)*padicAbs 3 (L3.mulVec x i))<(vecHeight x:ℝ)^(-ε)->
 ∃ a∈H,∑ i:Fin n,a i*x i=0
def PAdicSubspaceTheorem:Prop:=∀ (n:ℕ),2≤n->PAdicSubspaceTheoremAt n
def SubspaceND:Prop:=
 ∀ (n:ℕ),2≤n->∀ (Linf L2 L3:Matrix (Fin n) (Fin n) ℤ),Linf.det≠0->L2.det≠0->L3.det≠0->
 ∀ ε:ℝ,0<ε->∃ H:Finset (Fin n->ℤ),(∀ a∈H,a≠0)/\
 ∀ v:Fin n->ℤ,v≠0->(∀ i,Linf.mulVec v i≠0)->(∀ i,L2.mulVec v i≠0)->(∀ i,L3.mulVec v i≠0)->
 (∏ i:Fin n,(|(Linf.mulVec v i:ℝ)| * (2:ℝ)^(-((L2.mulVec v i).natAbs.factorization 2:ℤ))*(3:ℝ)^(-((L3.mulVec v i).natAbs.factorization 3:ℤ))))<((univ.sup (fun i=>(v i).natAbs):ℕ):ℝ)^(-ε)->
 ∃ a∈H,dotProduct a v=0
theorem padicSubspace_iff_subspaceND:PAdicSubspaceTheorem ↔ SubspaceND:=by
 refine ⟨fun h n hn L1 L2 L3 h1 h2 h3 ε hε=>?_,fun h n hn L1 L2 L3 h1 h2 h3 ε hε=>?_⟩
 . obtain ⟨H,hHne,hH⟩:=h n hn L1 L2 L3 h1 h2 h3 ε hε
   refine ⟨H,hHne,fun v hv hL1 hL2 hL3 hi=>hH v hv hL1 hL2 hL3 ?_⟩
   simpa [vecHeight,padicAbs,hL2,hL3] using hi
 . obtain ⟨H,hHne,hH⟩:=h n hn L1 L2 L3 h1 h2 h3 ε hε
   refine ⟨H,hHne,fun x hx hL1 hL2 hL3 hi=>hH x hx hL1 hL2 hL3 ?_⟩
   simpa [vecHeight,padicAbs,hL2,hL3] using hi
lemma le_vecHeight {n:ℕ} (x:Fin n->ℤ) (i:Fin n):(x i).natAbs≤vecHeight x:=
 le_sup (f:=fun j=>(x j).natAbs) (mem_univ i)
theorem exists_intVec_of_linearFunctional {n:ℕ} (φ:(Fin n->ℚ) →ₗ[ℚ] ℚ) (hφ:φ≠0):
 ∃ a:Fin n->ℤ,a≠0/\∀ x:Fin n->ℤ,φ (fun i=>(x i:ℚ))=0->∑ i:Fin n,a i*x i=0:=by
 let c:Fin n->ℚ:=fun i=>φ (Pi.single i 1)
 let D:ℕ:=∏ i:Fin n,(c i).den
 have hD:0<D:=prod_pos fun i _=>(c i).den_pos
 let a:Fin n->ℤ:=fun i=>(c i).num*∏ j∈univ.erase i,((c j).den:ℤ)
 have ha:∀ i:Fin n,(a i:ℚ)=(D:ℚ)*c i:=fun i=>by
  have h1:(D:ℚ)=((c i).den:ℚ)*∏ j∈univ.erase i,((c j).den:ℚ):=by
   simp only [D,Nat.cast_prod];rw [← mul_prod_erase univ (fun j=>((c j).den:ℚ)) (mem_univ i)]
  have h2:((c i).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (c i).den_nz
  simp only [a,Int.cast_mul,Int.cast_prod,Int.cast_natCast];rw [h1]
  have hq:((c i).num:ℚ)=((c i).den:ℚ)*c i:=by have:=Rat.num_div_den (c i);field_simp [h2] at this ⊢;linarith
  rw [hq];ring
 refine ⟨a,fun ha0=>hφ <| LinearMap.ext fun v=>?_,fun x hx=>?_⟩
 . have hv:v=∑ i:Fin n,v i • Pi.single i (1:ℚ):=by ext j;simp [Pi.single_apply]
   rw [hv,map_sum];simp only [map_smul,smul_eq_mul,LinearMap.zero_apply]
   refine sum_eq_zero fun i _=>?_
   have h0:(a i:ℚ)=0:=by simp [congrFun ha0 i]
   rw [ha i] at h0
   have hci:c i=0:=(mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD.ne')
   simp [c] at hci;rw [hci,mul_zero]
 . have hq:((∑ i:Fin n,a i*x i:ℤ):ℚ)=0:=by
    push_cast
    have h1:∑ i:Fin n,(a i:ℚ)*(x i:ℚ)=(D:ℚ)*∑ i:Fin n,(x i:ℚ)*c i:=by
     rw [mul_sum];exact sum_congr rfl fun i _=>by rw [ha i];ring
    have h2:φ (fun i=>(x i:ℚ))=∑ i:Fin n,(x i:ℚ)*c i:=by
     have hv:(fun i=>(x i:ℚ))=∑ i:Fin n,(x i:ℚ) • Pi.single i (1:ℚ):=by ext j;simp [Pi.single_apply]
     conv_lhs => rw [hv];rw [map_sum];simp [c]
    rw [h1,← h2,hx,mul_zero]
   exact_mod_cast hq
private def M7Q0 {n:ℕ} (hn:2≤n) (x:Fin n->ℤ):Fin n->ℤ:=
 let i0:Fin n:=⟨0,by omega⟩;let i1:Fin n:=⟨1,by omega⟩
 if x i0=0 then Pi.single i0 1 else if x i1=0 then Pi.single i1 1
 else fun i=>if i=i0 then x i1 else if i=i1 then -x i0 else 0
theorem finite_hyperplanes_of_bounded_height {n:ℕ} (hn:2≤n) (B:ℕ):
 ∃ H:Finset (Fin n->ℤ),(∀ a∈H,a≠0)/\∀ x:Fin n->ℤ,x≠0->vecHeight x≤B->∃ a∈H,∑ i:Fin n,a i*x i=0:=by
 let box:Finset (Fin n->ℤ):=Fintype.piFinset fun _=>Icc (-(B:ℤ)) (B:ℤ)
 refine ⟨box.image (M7Q0 hn),fun a ha=>?_,fun x _ hxB=>?_⟩
 . obtain ⟨x,_,rfl⟩:=mem_image.mp ha
   unfold M7Q0;dsimp only;split_ifs with h0 h1
   . intro h;have:=congrFun h ⟨0,by omega⟩;simp at this
   . intro h;have:=congrFun h ⟨1,by omega⟩;simp at this
   . intro h;have:=congrFun h ⟨0,by omega⟩;simp at this;exact h1 this
 . have hx:x∈box:=Fintype.mem_piFinset.mpr fun i=>mem_Icc.mpr <| abs_le.mp <| by
    rw [Int.abs_eq_natAbs];exact_mod_cast (le_vecHeight x i).trans hxB
   refine ⟨M7Q0 hn x,mem_image_of_mem _ hx,?_⟩
   let i0:Fin n:=⟨0,by omega⟩;let i1:Fin n:=⟨1,by omega⟩
   have hne:i0≠i1:=fun h=>by have:=congrArg Fin.val h;simp [i0,i1] at this
   unfold M7Q0;split_ifs with h0 h1
   . rw [sum_eq_single i0];· simp [i0,h0]
     · intro b _ hb;simp [i0,hb]
     · intro h;exact absurd (mem_univ i0) h
   . rw [sum_eq_single i1];· simp [i1,h1]
     · intro b _ hb;simp [i1,hb]
     · intro h;exact absurd (mem_univ i1) h
   . rw [← add_sum_erase _ _ (mem_univ i0),← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ i1⟩)]
     have hr:∑ i∈(univ.erase i0).erase i1,(if i=i0 then x i1 else if i=i1 then -x i0 else 0)*x i=0:=
      sum_eq_zero fun i hi=>by
       have hi1:i≠i1:=(mem_erase.mp hi).1;have hi0:i≠i0:=(mem_erase.mp (mem_erase.mp hi).2).1
       simp [hi0,hi1]
     rw [hr,add_zero];simp [i0,i1];ring
theorem exists_finite_exponent_grid (n:ℕ) (M step:ℝ) (_hM:0≤M) (hstep:0<step):
 ∃ G:Finset (Fin n->ℤ),∀ y:Fin n->ℝ,(∀ i,-M≤y i/\y i≤M)->∃ q∈G,∀ i,|y i-(q i:ℝ)*step|≤step:=by
 let K:ℤ:=⌈M/step⌉
 refine ⟨Fintype.piFinset fun _=>Icc (-K) K,fun y hy=>?_⟩
 let q:Fin n->ℤ:=fun i=>⌊y i/step⌋
 refine ⟨q,Fintype.mem_piFinset.mpr fun i=>mem_Icc.mpr ?_,fun i=>?_⟩
 . have h1:(q i:ℝ)≤y i/step:=Int.floor_le _
   have h2:y i/step<(q i:ℝ)+1:=Int.lt_floor_add_one _
   have h3:y i/step≤M/step:=div_le_div_of_nonneg_right (hy i).2 hstep.le
   have h4:-(M/step)≤y i/step:=by rw [← neg_div];exact div_le_div_of_nonneg_right (hy i).1 hstep.le
   have hK:M/step≤(K:ℝ):=Int.le_ceil _
   have hq_ub:q i≤K:=by exact_mod_cast (h1.trans h3).trans hK
   have hq_lb:-K≤q i:=by
    have:(-(K:ℝ))<(q i:ℝ)+1:=by linarith
    have:(-K:ℤ)<q i+1:=by exact_mod_cast this
    omega
   exact ⟨hq_lb,hq_ub⟩
 . have h1:(q i:ℝ)≤y i/step:=Int.floor_le _
   have h2:y i/step<(q i:ℝ)+1:=Int.lt_floor_add_one _
   have h3:(q i:ℝ)*step≤y i:=(le_div_iff₀ hstep).mp h1
   have h4:y i<((q i:ℝ)+1)*step:=(div_lt_iff₀ hstep).mp h2
   rw [abs_le];constructor <;> linarith
end Mod7ND
end
section
local macro "sp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$xs,*])
local macro "sp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [$xs,*] $loc)
local macro "pp" : tactic => `(tactic| positivity)
local macro "om" : tactic => `(tactic| omega)
local macro "ll" : tactic => `(tactic| linarith)
local macro "nl" : tactic => `(tactic| nlinarith)
local macro "rg" : tactic => `(tactic| ring)
local macro "nn" : tactic => `(tactic| norm_num)
local macro "fs" : tactic => `(tactic| field_simp)
local macro "pc" : tactic => `(tactic| push_cast)
local macro "cs" : tactic => `(tactic| constructor)
local macro "sm" : tactic => `(tactic| simp)
local macro "si" : tactic => `(tactic| split_ifs)
local macro "bo" : term => `(by omega)
local macro "bp" : term => `(by positivity)
local macro "bl" : term => `(by linarith)
local macro "br" : term => `(by ring)
local macro "ex" t:term : tactic => `(tactic| exact $t)
local macro "em" t:term : tactic => `(tactic| exact_mod_cast $t)
local macro "rf" t:term : tactic => `(tactic| refine $t)
local macro "ap" t:term : tactic => `(tactic| apply $t)
local macro "bc" i:ident : tactic => `(tactic| by_contra $i)
local macro "D" : term => `(Fin)
local macro "Fcf" : term => `(Fintype.card_fin)
local macro "Ic" : term => `(Int.cast)
local macro "Ic0" : term => `(Int.cast_zero)
local macro "IcR" : term => `(Int.castRingHom)
local macro "Icz" : term => `(Int.cast_ne_zero.mpr)
local macro "Inn" : term => `(Int.natCast_natAbs)
local macro "LIn" : term => `(LinearIndependent)
local macro "Mdg" : term => `(Matrix.diagonal)
local macro "Mdm" : term => `(Matrix.det_mul)
local macro "Mds" : term => `(Matrix.det_submatrix_equiv_self)
local macro "Mlm" : term => `(mul_le_mul)
local macro "Mma" : term => `(Matrix.mul_apply)
local macro "Mml" : term => `(mul_le_mul_of_nonneg_left)
local macro "Mmr" : term => `(mul_le_mul_of_nonneg_right)
local macro "Mmv" : term => `(Matrix.mulVec_mulVec)
local macro "Msa" : term => `(Matrix.submatrix_apply)
local macro "Msm" : term => `(Matrix.mulVec_smul)
local macro "Mvs" : term => `(Matrix.mulVec_sub)
local macro "Nch" : term => `(Nat.choose)
local macro "Ncn" : term => `(Nat.cast_nonneg)
local macro "Ncp" : term => `(Nat.cast_pos.mpr)
local macro "Nfc" : term => `(Nat.factorial)
local macro "O" : term => `(Finset)
local macro "Psa" : term => `(Pi.sub_apply)
local macro "Rlg" : term => `(Real.log)
local macro "Spn" : term => `(Submodule.span)
local macro "U" : term => `(ℝ)
local macro "V" : term => `(Matrix)
local macro "W" : term => `(ℕ)
local macro "Z" : term => `(ℤ)
local macro "aLm" : term => `(abs_le.mp)
local macro "aNn" : term => `(abs_nonneg)
local macro "aPm" : term => `(abs_pos.mpr)
local macro "cE" : term => `(S0334IntermediateBranch.combEmb)
local macro "cM" : term => `(S0334IntermediateBranch.compoundMatrix)
local macro "cUv" : term => `(Finset.card_univ)
local macro "dLi" : term => `(div_le_iff₀)
local macro "dMl" : term => `(dvd_mul_of_dvd_left)
local macro "dMr" : term => `(dvd_mul_of_dvd_right)
local macro "eAs" : term => `(Equiv.apply_symm_apply)
local macro "iQ" : term => `(SubspaceND.intToRat)
local macro "iR" : term => `(SubspaceND.intToReal)
local macro "iUm" : term => `(isUnit_iff_ne_zero.mpr)
local macro "lL" : term => `(Real.log_le_log)
local macro "lMl" : term => `(le_max_left)
local macro "lMr" : term => `(le_max_right)
local macro "lOl" : term => `(lt_of_le_of_lt)
local macro "lP" : term => `(Real.log_pos)
local macro "lR" : term => `(Real.log_rpow)
local macro "lW" : term => `(Real.log_pow)
local macro "mAt" : term => `(Finset.mem_attach)
local macro "mFl" : term => `(Finset.mem_filter)
local macro "mN" : term => `(mul_nonneg)
local macro "mP" : term => `(mul_pos)
local macro "mUv" : term => `(Finset.mem_univ)
local macro "pA" : term => `(Mod7ND.padicAbs)
local macro "pCn" : term => `(Finset.prod_const)
local macro "pLp" : term => `(pow_le_pow_left₀)
local macro "pMd" : term => `(Finset.prod_mul_distrib)
local macro "pNn" : term => `(Finset.prod_nonneg)
local macro "pPq" : term => `(Finset.prod_pow_eq_pow_sum)
local macro "pSa" : term => `(Pi.smul_apply)
local macro "r1" : term => `(Real.rpow_one)
local macro "rAd" : term => `(Real.rpow_add)
local macro "rDf" : term => `(Real.rpow_def_of_pos)
local macro "rLe" : term => `(Real.rpow_le_rpow_of_exponent_le)
local macro "rLp" : term => `(Real.rpow_le_rpow)
local macro "rMl" : term => `(Real.rpow_mul)
local macro "rNc" : term => `(Real.rpow_natCast)
local macro "rNg" : term => `(Real.rpow_neg)
local macro "rPs" : term => `(Real.rpow_pos_of_pos)
local macro "sAd" : term => `(Finset.sum_add_distrib)
local macro "sCg" : term => `(Finset.sum_congr)
local macro "sCn" : term => `(Finset.sum_const)
local macro "sEm" : term => `(smul_eq_mul)
local macro "sLl" : term => `(Finset.sum_le_sum)
local macro "sN" : term => `(SubspaceND.supNorm)
local macro "sNg" : term => `(Finset.sum_neg_distrib)
local macro "sSp" : term => `(Submodule.subset_span)
local macro "vH" : term => `(Mod7ND.vecHeight)
local macro "zNg" : term => `(_root_.zpow_neg)
local macro "la" "[" xs:term,* "]" : tactic => `(tactic| linarith [$xs,*])
local macro "uFl" p:term : term => `(Finset.univ.filter $p)
local macro "FnC" : term => `(Fin.cons)
local macro "Rc" : term => `(Rat.cast)
local macro "Nc" : term => `(Nat.cast)
local macro "mFm" : term => `(Finset.mem_filter.mp)
local macro "iPm" : term => `(inv_pos.mpr)
local macro "dPr" : term => `(dotProduct)
local macro "MmV" : term => `(Matrix.mulVec)
private abbrev pE (z : ℤ) (p : ℕ) := z.natAbs.factorization p
local macro "cB" : term => `(S0334IntermediateBranch.Comb)
local macro "pFn" : term => `(S0334IntermediateBranch.pluckerFunctional)
local macro "spM" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [Matrix.mulVec,dotProduct,$xs,*])
local macro "spM" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [Matrix.mulVec,dotProduct,$xs,*] $loc)
local macro "spR" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [SubspaceND.intToReal,$xs,*])
local macro "c1" : tactic => `(tactic| congr 1)
local macro "ds" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| dsimp [$xs,*])
local macro "ds" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic => `(tactic| dsimp [$xs,*] $loc)
local macro "pVc" : term => `(S0334IntermediateBranch.pluckerVec)
open BigOperators Finset Matrix Submodule Real
open _root_.Polynomial hiding C X
namespace SubspaceND.GeometryOfNumbers
export SubspaceND (intToReal supNorm minkowski_second_nd)
abbrev Q47:=@SubspaceND.q1
end SubspaceND.GeometryOfNumbers
namespace SubspaceND.BranchDispatcher
export SubspaceND (intToRat)
abbrev Q41:=@SubspaceND.k8
end SubspaceND.BranchDispatcher
namespace SubspaceND
open Mod7ND Real
open GeometryOfNumbers in
def Q6 {n:ℕ} (L2 L3:Matrix (Fin n) (Fin n) ℤ) (a b:Fin n->ℕ) :
 Submodule Z (D n->Z) where
 carrier:={z:D n->Z |
  ∀ i:D n,((2:Z)^(a i) ∣ (MmV L2 z) i)/\((3:Z)^(b i) ∣ (MmV L3 z) i)}
 zero_mem':=fun i=>by sm
 add_mem':=fun {x y} hx hy i=>by
  rw[mulVec_add,mulVec_add,Pi.add_apply,Pi.add_apply];ex ⟨dvd_add (hx i).1 (hy i).1,dvd_add (hx i).2 (hy i).2⟩
 smul_mem':=fun c {x} hx i=>by
  rw[Msm,Msm,pSa,pSa,sEm,
   sEm]
  ex ⟨dMr (hx i).1 c,dMr (hx i).2 c⟩
lemma Q25 {n:W} (L2 L3:V (D n) (D n) Z) (a b:D n->W) (z:D n->Z):(((2^(∑ i:D n,a i)*3^(∑ i:D n,b i):W):Z)) • z ∈ Q6 L2 L3 a b:=by
 intro i;rw[Msm,Msm,pSa,pSa,sEm,
  sEm]
 have ha:a i<=∑ j:D n,a j:=
  single_le_sum (fun _ _=>Nat.zero_le _) (mUv i)
 have hb:b i<=∑ j:D n,b j:=
  single_le_sum (fun _ _=>Nat.zero_le _) (mUv i)
 have h2:(2:Z)^(a i) ∣ ((2^(∑ j:D n,a j)*3^(∑ j:D n,b j):W):Z):=by
  pc;ex dMl (pow_dvd_pow (2:Z) ha) _
 have h3:(3:Z)^(b i) ∣ ((2^(∑ j:D n,a j)*3^(∑ j:D n,b j):W):Z):=by
  pc;ex dMr (pow_dvd_pow (3:Z) hb) _
 ex ⟨dMl h2 _,dMl h3 _⟩
lemma Q54 {n:W} (B:V (D n) (D n) Z) (hB:∀ i j:D n,i<j->B i j=0):B.det=∏ i:D n,B i i:=by
 rw[<- det_transpose];ex det_of_isUpperTriangular (fun i j hij=>hB j i hij)
theorem Q30:∀ (n:W) (Λ:Submodule Z (D n->Z)),(∃ M:W,0<M/\∀ z:D n->Z,(M:Z) • z∈Λ)->∃ B:V (D n) (D n) Z,(∀ i j:D n,i<j->B i j=0)/\(∀ i:D n,0<B i i)/\(∀ z:D n->Z,z∈Λ ↔ ∃ y:D n->Z,MmV B y=z)/\(∀ r₁ r₂:D n->Z,(∀ i:D n,0<=r₁ i/\r₁ i<B i i)->(∀ i:D n,0<=r₂ i/\r₂ i<B i i)->r₁ - r₂∈Λ->r₁=r₂):=by
 intro n;induction n with
 | zero=>intro Λ _;ex ⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
  fun z=>by have:z=0:=funext fun i=>Fin.elim0 i;subst this;ex ⟨fun _=>⟨0,by sm⟩,fun _=>Λ.zero_mem⟩,
  fun _ _ _ _ _=>funext fun i=>Fin.elim0 i⟩
 | succ n ih=>
  intro Λ ⟨M,hMpos,hMmem⟩;have h1:∃ k:W,0<k/\∃ z∈Λ,z 0=(k:Z):=⟨M,hMpos,(M:Z) • Pi.single 0 (1:Z),hMmem _,by sm⟩
  classical
  let a2:W:=Nat.find h1;have h2:=Nat.find_spec h1;have hd_pos:0<a2:=h2.1;obtain ⟨b0,a1,a0⟩:=h2.2;have h3:∀ z∈Λ,(a2:Z) ∣ z 0:=fun z hz=>by
   let q:Z:=z 0/(a2:Z);let a7:Z:=z 0 % (a2:Z);have h8:0<=a7:=Int.emod_nonneg (z 0) bo;have h7:a7<(a2:Z):=Int.emod_lt_of_pos (z 0) bo;have h5:(z-q • b0) 0=a7:=by sp[Psa,pSa,sEm,a0,q,a7];la[Int.mul_ediv_add_emod (z 0) (a2:Z)]
   ex Int.dvd_of_emod_eq_zero (by bc hne;ex Nat.find_min h1 (show a7.toNat<a2 by om) ⟨by om,z-q • b0,Λ.sub_mem hz (Λ.smul_mem q a1),by rw[h5];om⟩)
  let Λ':Submodule Z (D n->Z):=
   { carrier:={w:D n->Z | FnC 0 w∈Λ}
     zero_mem':=by rw[Set.mem_ofPred_eq,show (FnC 0 (0:D n->Z):D (n+1)->Z)=0 by ext i;rf Fin.cases ?_ ?_ i <;> sm];ex Λ.zero_mem
     add_mem':=fun {x y} hx hy=>by change FnC 0 (x+y)∈Λ;rw[show (FnC 0 (x+y):D (n+1)->Z)=FnC 0 x+FnC 0 y by ext i;rf Fin.cases ?_ ?_ i <;> sm];ex Λ.add_mem hx hy
     smul_mem':=fun c {x} hx=>by change FnC 0 (c • x)∈Λ;rw[show (FnC 0 (c • x):D (n+1)->Z)=c • FnC 0 x by ext i;rf Fin.cases ?_ ?_ i <;> sm];ex Λ.smul_mem c hx }
  obtain ⟨B',a6,a5,a3,a4⟩:=ih Λ' ⟨M,hMpos,fun w=>by
   change FnC 0 ((M:Z) • w)∈Λ;rw[show (FnC 0 ((M:Z) • w):D (n+1)->Z)=(M:Z) • FnC 0 w by ext i;rf Fin.cases ?_ ?_ i <;> sm];ex hMmem _⟩
  let B:V (D (n+1)) (D (n+1)) Z:=Matrix.of (fun i j=>Fin.cases (b0 i) (fun j'=>Fin.cases 0 (fun i'=>B' i' j') i) j);have h0:∀ (y0:Z) (y':D n->Z),MmV B (FnC y0 y')=y0 • b0+FnC 0 (B'.mulVec y'):=fun y0 y'=>by
   ext i;spM[Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.add_apply,pSa,sEm];rw[show B i 0=b0 i by simp[B],mul_comm (b0 i) y0];c1
   rf Fin.cases (by simp[B]) (fun i'=>by simp[Matrix.mulVec,dotProduct,B]) i
  rf ⟨B,fun i j=>Fin.cases (fun h=>absurd h (Fin.not_lt_zero i)) (fun j'=>Fin.cases (fun _=>by simp[B]) (fun i' h=>by sp[B,of_apply,Fin.cases_succ];ex a6 i' j' (Fin.succ_lt_succ_iff.mp h)) i) j,
   fun i=>Fin.cases (by sp[B,of_apply,Fin.cases_zero,a0];om) (fun i'=>by sp[B,of_apply,Fin.cases_succ];ex a5 i') i,
   fun z=>⟨fun hz=>by
    obtain ⟨y0,b1⟩:=h3 z hz;let w:D n->Z:=fun i'=>(z-y0 • b0) i'.succ;have a9:FnC 0 w=z-y0 • b0:=by ext i;rf Fin.cases (by sp[Fin.cons_zero,Psa,pSa,sEm,a0,b1];rg) (fun _=>rfl) i
    obtain ⟨y',hy'⟩:=(a3 w).mp (show FnC 0 w∈Λ by rw[a9];ex Λ.sub_mem hz (Λ.smul_mem y0 a1))
    ex ⟨FnC y0 y',by rw[h0,hy',a9,add_sub_cancel]⟩,
   fun ⟨y,hy⟩=>by
    rw[<- hy,show y=FnC (y 0) (fun j'=>y j'.succ) by ext i;rf Fin.cases ?_ ?_ i <;> sm,h0]
    ex Λ.add_mem (Λ.smul_mem (y 0) a1) ((a3 _).mpr ⟨fun j'=>y j'.succ,rfl⟩)⟩,
   fun r₁ r₂ hr₁ hr₂ hdiff=>by
    have h9:=hr₁ 0;have a8:=hr₂ 0;sp[B,of_apply,Fin.cases_zero,a0] at h9 a8;have h4:r₁ 0=r₂ 0:=by obtain ⟨k,hk⟩:=h3 (r₁ - r₂) hdiff;sp[Psa] at hk;have b2:k=0:=(by nl);rw[b2,mul_zero,sub_eq_zero] at hk;ex hk
    have h6:=a4 (fun i'=>r₁ i'.succ) (fun i'=>r₂ i'.succ)
     (fun i'=>by simpa[B] using hr₁ i'.succ) (fun i'=>by simpa[B] using hr₂ i'.succ)
     (show FnC 0 ((fun i'=>r₁ i'.succ)-(fun i'=>r₂ i'.succ))∈Λ by
      rw[show FnC 0 ((fun i'=>r₁ i'.succ)-(fun i'=>r₂ i'.succ))=r₁ - r₂ by ext i;rf Fin.cases (by simp[h4]) (fun _=>rfl) i];ex hdiff)
    ext i;ex Fin.cases h4 (fun i'=>congr_fun h6 i') i⟩
lemma Q14 {n:W} (p:Z) (e:D n->W) (L B:V (D n) (D n) Z) (a0:∀ i j:D n,p^(e i) ∣ (L*B) i j):p^(∑ i:D n,e i) ∣ L.det*B.det:=by
 classical
 let Q:V (D n) (D n) Z:=Matrix.of (fun i j=>(L*B) i j/p^(e i));have h2:L*B=Mdg (fun i=>p^(e i))*Q:=by
  ext i j;sp[Mma,diagonal_apply,ite_mul,zero_mul,sum_ite_eq,
   mUv,↓reduceIte,Q,of_apply]
  ex (Int.mul_ediv_cancel' (a0 i j)).symm
 have h0:=congr_arg Matrix.det h2;rw[Mdm,Mdm,det_diagonal] at h0;have h1:(∏ i:D n,p^(e i))=p^(∑ i:D n,e i):=
  pPq univ e p
 rw[h1] at h0;ex ⟨Q.det,h0⟩
theorem Q39 {n:W} (L2 L3:V (D n) (D n) Z) (a b:D n->W):∃ B:V (D n) (D n) Z,0<B.det/\(∀ z:D n->Z,z∈Q6 L2 L3 a b↔∃ y:D n->Z,MmV B y=z)/\B.det.natAbs<=2^(∑ i:D n,a i)*3^(∑ i:D n,b i)/\(L2.det≠0->L3.det≠0->2^(∑ i:D n,a i)*3^(∑ i:D n,b i)<=L2.det.natAbs*L3.det.natAbs*B.det.natAbs):=by
 let Λ:=Q6 L2 L3 a b;obtain ⟨B,a3,a0,a1,a2⟩:=Q30 n Λ
  ⟨2^(∑ i:D n,a i)*3^(∑ i:D n,b i),bp,Q25 L2 L3 a b⟩
 have h1:B.det=∏ i:D n,B i i:=Q54 B a3;have h0:0<B.det:=by rw[h1];ex prod_pos fun i _=>a0 i
 have h5:B.det.natAbs<=2^(∑ i:D n,a i)*3^(∑ i:D n,b i):=by
  let a4:=Fintype.piFinset (fun i:D n=>Finset.Ico (0:Z) (B i i));have h8:a4.card=B.det.natAbs:=by
   rw[Fintype.card_piFinset,h1,Int.natAbs_prod];ex prod_congr rfl fun i _=>by rw[Int.card_Ico,sub_zero];have:=a0 i;om
  let G:=((i:D n)->ZMod (2^a i)) × ((i:D n)->ZMod (3^b i))
  have:∀ i:D n,NeZero (2^a i):=fun i=>⟨by pp⟩
  have:∀ i:D n,NeZero (3^b i):=fun i=>⟨by pp⟩
  let φ:(D n->Z)->G:=fun z=>(fun i=>((MmV L2 z) i:ZMod (2^a i)),fun i=>((MmV L3 z) i:ZMod (3^b i)));have hφ_inj:Set.InjOn φ (a4:Set (D n->Z)):=fun r₁ hr₁ r₂ hr₂ heq=>
   a2 r₁ r₂ (fun i=>Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hr₁) i)) (fun i=>Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hr₂) i)) fun i=>by
    have h9:=congr_fun (congr_arg Prod.fst heq) i;dsimp[φ] at h9;have a5:=congr_fun (congr_arg Prod.snd heq) i;dsimp[φ] at a5;have h2:(((MmV L2 (r₁ - r₂)) i:Z):ZMod (2^a i))=0:=by rw[Mvs,Psa,Int.cast_sub,h9,sub_self]
    have h3:(((MmV L3 (r₁ - r₂)) i:Z):ZMod (3^b i))=0:=by rw[Mvs,Psa,Int.cast_sub,a5,sub_self]
    rw[ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 h3;ex ⟨by simpa using h2,by simpa using h3⟩
  have hle:a4.card<=Fintype.card G:=by rw[<- card_image_of_injOn hφ_inj,<- cUv];ex card_le_card (subset_univ _)
  have hGc:Fintype.card G=2^(∑ i:D n,a i)*3^(∑ i:D n,b i):=by
   sp[G,Fintype.card_prod,Fintype.card_pi,ZMod.card,pPq]
  om
 have h4:∀ j:D n,(fun i=>B i j)∈Λ:=fun j=>by
  rw[show (fun i=>B i j)=MmV B (Pi.single j (1:Z)) by ext i;simp[Matrix.mulVec,dotProduct,Pi.single_apply]]
  ex (a1 _).mpr ⟨Pi.single j 1,rfl⟩
 have h6:(2:Z)^(∑ i:D n,a i) ∣ L2.det*B.det:=
  Q14 2 a L2 B fun i j=>by rw[show (L2*B) i j=(MmV L2 (fun k=>B k j)) i by spM[Mma]];ex (h4 j i).1
 have h7:(3:Z)^(∑ i:D n,b i) ∣ L3.det*B.det:=
  Q14 3 b L3 B fun i j=>by rw[show (L3*B) i j=(MmV L3 (fun k=>B k j)) i by spM[Mma]];ex (h4 j i).2
 rf ⟨B,h0,a1,h5,fun hL2 hL3=>Nat.le_of_dvd (mP (mP (Int.natAbs_pos.mpr hL2) (Int.natAbs_pos.mpr hL3)) (Int.natAbs_pos.mpr h0.ne')) ?_⟩;rf (Nat.Coprime.pow _ _ (by decide)).mul_dvd_of_dvd_of_dvd ?_ ?_
 . rw[show L2.det.natAbs*L3.det.natAbs*B.det.natAbs=(L2.det.natAbs*B.det.natAbs)*L3.det.natAbs by rg]
   ex dMl (by simpa[Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h6) _
 . rw[show L2.det.natAbs*L3.det.natAbs*B.det.natAbs=L2.det.natAbs*(L3.det.natAbs*B.det.natAbs) by rg]
   ex dMr (by simpa[Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h7) _
end SubspaceND
namespace GridToBranch
open BigOperators Finset Matrix Submodule Real
open SubspaceND SubspaceND.GeometryOfNumbers SubspaceND.BranchDispatcher
open S0334IntermediateBranch
open Mod7ND
theorem Q28 {n:W} (hn:0<n)
 (Linf L2 L3:V (D n) (D n) Z) (hLinf:Linf.det≠0) (hL2:L2.det≠0) (hL3:L3.det≠0)
 (a b:D n->W) (w:D n->U) (hw:∀ i:D n,0<w i) :
 ∃ B:V (D n) (D n) Z,
  let M:V (D n) (D n) U:=Mdg w*Linf.map (Ic:Z->U)*B.map (Ic:Z->U)
  0<B.det/\M.det≠0/\|M.det|=(∏ i:D n,w i)*|(Linf.det:U)| * |(B.det:U)|/\True /\
  (∏ i:D n,w i)*(|(Linf.det:U)|/(|(L2.det:U)| * |(L3.det:U)|))*((2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i))<=|M.det| /\
  (∀ z:D n->Z,z∈Q6 L2 L3 a b↔∃ v:D n->Z,MmV B v=z) /\
  |(B.det:U)|<=(2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i) /\
  ((2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i))/(|(L2.det:U)| * |(L3.det:U)|)<=|(B.det:U)| /\
  (∀ x:D n->Z,x∈Q6 L2 L3 a b ->
   ∃ y:D n->Z,(MmV B y=x/\sN M y=univ.sup' ⟨⟨0,hn⟩,mUv _⟩ (fun i=>w i*|((MmV Linf x) i:U)|))/\True):=by
 obtain ⟨B,a3,a4,a2,a0⟩:=Q39 L2 L3 a b;rf ⟨B,?_⟩;dsimp only;let a1:=Linf.map (Ic:Z->U);let BR:=B.map (Ic:Z->U);let M:=Mdg w*a1*BR;have a5:0<∏ i:D n,w i:=prod_pos fun i _=>hw i;have a6:M.det=(∏ i:D n,w i)*(Linf.det:U)*(B.det:U):=by
  sp[M,Mdm,det_diagonal,show a1.det=(Linf.det:U) from ((Int.castRingHom U).map_det Linf).symm,show BR.det=(B.det:U) from ((Int.castRingHom U).map_det B).symm]
 have a7:|M.det|=(∏ i:D n,w i)*|(Linf.det:U)| * |(B.det:U)|:=by rw[a6,abs_mul,abs_mul,abs_of_pos a5]
 have h0:∀ z:Z,|(z:U)|=(z.natAbs:U):=fun z=>by rw[<- Int.cast_abs,<- Inn,Int.cast_natCast]
 have h2:((2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i))/(|(L2.det:U)| * |(L3.det:U)|)<=|(B.det:U)|:=by
  rw[dLi (mP (aPm (Icz hL2)) (aPm (Icz hL3)))];have h1:(2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i)<=|(L2.det:U)| * |(L3.det:U)| * |(B.det:U)|:=by
   rw[h0,h0,h0];em (a0 hL2 hL3)
  ll
 rf ⟨a3,by rw[a6];ex mul_ne_zero (mul_ne_zero a5.ne' (Icz hLinf)) (Icz a3.ne'),
  a7,trivial,by rw[a7,show (∏ i:D n,w i)*(|(Linf.det:U)|/(|(L2.det:U)| * |(L3.det:U)|))*((2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i))=(∏ i:D n,w i)*|(Linf.det:U)| * (((2:U)^(∑ i:D n,a i)*(3:U)^(∑ i:D n,b i))/(|(L2.det:U)| * |(L3.det:U)|)) by rg];ex Mml h2 (mN a5.le (aNn _)),
  a4,by rw[h0];em a2,h2,fun x hx=>by
   obtain ⟨y,hy⟩:=(a4 x).mp hx;rf ⟨y,⟨hy,?_⟩,trivial⟩;unfold supNorm;sp[hn,↓reduceDIte];rf sup'_congr ⟨⟨0,hn⟩,mUv _⟩ rfl fun i _=>?_;have h3:BR.mulVec (iR y)=iR x:=by ext j;rw[<- hy];simp[BR,Matrix.mulVec,dotProduct,SubspaceND.intToReal]
   have a8:(MmV M (iR y)) i=w i*((MmV Linf x) i:U):=by
    rw[show MmV M (iR y)=(Matrix.diagonal w).mulVec (a1.mulVec (BR.mulVec (iR y))) by simp[M,Matrix.mul_assoc,Mmv],
     h3,Matrix.mulVec_diagonal];c1;simp[a1,Matrix.mulVec,dotProduct,SubspaceND.intToReal]
   rw[a8,abs_mul,abs_of_pos (hw i)]⟩
def Q1 {n:ℕ} (L:Matrix (Fin n) (Fin n) ℤ):ℕ:=
 univ.sup (fun i=>∑ j:D n,(L i j).natAbs)
lemma Q18 {n:W} (L:V (D n) (D n) Z) (x:D n->Z) (i:D n):(MmV L x i).natAbs<=Q1 L*vH x:=by
 have a0:|(MmV L x i:Z)|<=∑ j:D n,|L i j*x j|:=by
  simpa[Matrix.mulVec,dotProduct] using
   abs_sum_le_sum_abs (fun j:D n=>L i j*x j) univ
 have h1:(MmV L x i).natAbs<=∑ j:D n,(L i j*x j).natAbs:=by
  have h0:((MmV L x i).natAbs:Z)<=∑ j:D n,((L i j*x j).natAbs:Z):=by
   simpa[Inn] using a0
  em h0
 have h2:∑ j:D n,(L i j*x j).natAbs<=∑ j:D n,(L i j).natAbs*vH x:=by
  rf sLl fun j _=>?_;rw[Int.natAbs_mul];ex Nat.mul_le_mul_left _ (le_vecHeight x j)
 have h3:∑ j:D n,(L i j).natAbs*vH x =
  (∑ j:D n,(L i j).natAbs)*vH x:=by
  rw[sum_mul]
 have h4:(∑ j:D n,(L i j).natAbs)*vH x<=Q1 L*vH x:=
  Nat.mul_le_mul_right _
   (le_sup (f:=fun i=>∑ j:D n,(L i j).natAbs) (mUv i))
 ex h1.trans (h2.trans (h3 ▸ h4))
lemma Q13 {n:W} (L:V (D n) (D n) Z) (x:D n->Z) (i:D n) (a0:(Q1 L:U)<=(vH x:U)):|((MmV L x i:Z):U)|<=(vH x:U)^2:=by
 have h1:((MmV L x i).natAbs:U)<=(Q1 L:U)*(vH x:U):=by
  em Q18 L x i
 have h0:|((MmV L x i:Z):U)|=((MmV L x i).natAbs:U):=by
  rw[<- Int.cast_abs,<- Inn,Int.cast_natCast]
 rw[h0,sq];ex h1.trans (Mmr a0 (Ncn _))
noncomputable def Q4 {n:ℕ} (Linf:Matrix (Fin n) (Fin n) ℤ)
 (x:D n->Z) (i:D n):U:=
 Rlg |((MmV Linf x i:Z):U)|/Rlg (vH x:U)
noncomputable def Q0 {n:ℕ} (p:ℕ) (L:Matrix (Fin n) (Fin n) ℤ)
 (x:D n->Z) (i:D n):U:=
 (((pE (MmV L x i) p):W):U)*Rlg (p:U) /
  Rlg (vH x:U)
lemma Q56 {n:W} (Linf:V (D n) (D n) Z) (x:D n->Z) (i:D n) (hH2:(2:U)<=(vH x:U)) (a0:(Q1 Linf:U)<=(vH x:U)) (hLx:MmV Linf x i≠0):0<=Q4 Linf x i/\Q4 Linf x i<=2:=by
 have a1:(1:U)<(vH x:U):=by ll
 have h0:0<Rlg (vH x:U):=lP a1;have h2:(1:U)<=|((MmV Linf x i:Z):U)|:=by
  have a2:(1:Z)<=|MmV Linf x i|:=Int.one_le_abs hLx;em a2
 have h3:|((MmV Linf x i:Z):U)|<=(vH x:U)^2:=
  Q13 Linf x i a0
 cs
 . ex div_nonneg (log_nonneg h2) h0.le
 . rw[Q4,dLi h0]
   have h1:Rlg |((MmV Linf x i:Z):U)|<=Rlg ((vH x:U)^2):=
    lL bl h3
   rw[lW] at h1;simpa using h1
lemma Q10 {n:W} (p:W) (hp:2<=p) (L:V (D n) (D n) Z) (x:D n->Z) (i:D n) (hH2:(2:U)<=(vH x:U)) (a0:(Q1 L:U)<=(vH x:U)) (hLx:MmV L x i≠0):0<=Q0 p L x i/\Q0 p L x i<=2:=by
 have a2:(1:U)<(vH x:U):=by ll
 have h0:0<Rlg (vH x:U):=lP a2;have a1:(1:U)<(p:U):=by
  have:(1:W)<p:=by om
  em this
 have h5:0<Rlg (p:U):=lP a1;cs
 . unfold Q0
   ex div_nonneg (mN (Ncn _) h5.le) h0.le
 . rw[Q0,dLi h0]
   have h7:p^((pE (MmV L x i) p)) ∣ (MmV L x i).natAbs:=
    Nat.ordProj_dvd (MmV L x i).natAbs p
   have h8:0<(MmV L x i).natAbs:=Int.natAbs_pos.mpr hLx;have h2:p^((pE (MmV L x i) p))<=(MmV L x i).natAbs:=
    Nat.le_of_dvd h8 h7
   have h1:(p:U)^((pE (MmV L x i) p)) <=
    |((MmV L x i:Z):U)|:=by
    have h6:|((MmV L x i:Z):U)|=((MmV L x i).natAbs:U):=by
     rw[<- Int.cast_abs,<- Inn,Int.cast_natCast]
    rw[h6];em h2
   have h3:(p:U)^((pE (MmV L x i) p))<=(vH x:U)^2:=
    h1.trans (Q13 L x i a0)
   have h4:Rlg ((p:U)^((pE (MmV L x i) p))) <=
    Rlg ((vH x:U)^2):=
    lL bp h3
   rw[lW,lW] at h4;simpa using h4
lemma Q16 (p:W) (z:Z) (hz:z≠0):pA p z=((p:U)^((pE z p)))⁻¹:=by
 unfold padicAbs
 sp[hz,↓reduceIte,zNg,zpow_natCast]
lemma Q26 {n:W} (Linf L2 L3:V (D n) (D n) Z) (x:D n->Z) (ε:U) (hH2:(2:U)<=(vH x:U)) (hL1:∀ i,MmV Linf x i≠0) (hL2:∀ i,MmV L2 x i≠0) (hL3:∀ i,MmV L3 x i≠0) (a0:(∏ i:D n,|((MmV Linf x i:Z):U)| * pA 2 (MmV L2 x i)*pA 3 (MmV L3 x i))<(vH x:U)^(-ε)):ε < ∑ i:D n,(-Q4 Linf x i+Q0 2 L2 x i+Q0 3 L3 x i):=by
 have a1:(1:U)<(vH x:U):=by ll
 have h9:(0:U)<(vH x:U):=by ll
 have h5:0<Rlg (vH x:U):=lP a1;have h0:∀ i:D n,
  0 < |((MmV Linf x i:Z):U)| *
   pA 2 (MmV L2 x i) *
   pA 3 (MmV L3 x i):=by
  intro i;rw[Q16 2 _ (hL2 i),Q16 3 _ (hL3 i)];have h1:0 < |((MmV Linf x i:Z):U)|:=aPm (Icz (hL1 i));pp
 have h6:0<∏ i:D n,|((MmV Linf x i:Z):U)| *
  pA 2 (MmV L2 x i)*pA 3 (MmV L3 x i):=
  prod_pos (fun i _=>h0 i)
 have h4:=Real.log_lt_log h6 a0;rw[log_prod (fun i _=>(h0 i).ne'),lR h9] at h4;have h7:∀ i:D n,
  Rlg (|((MmV Linf x i:Z):U)| *
   pA 2 (MmV L2 x i) *
   pA 3 (MmV L3 x i)) =
   (Q4 Linf x i-Q0 2 L2 x i-Q0 3 L3 x i) *
    Rlg (vH x:U):=by
  intro i;rw[Q16 2 _ (hL2 i),Q16 3 _ (hL3 i)]
  sp[Nat.cast_ofNat]
  have h1:|((MmV Linf x i:Z):U)|≠0:=abs_ne_zero.mpr (Icz (hL1 i));have h2:((2:U)^((pE (MmV L2 x i) 2)))⁻¹≠0:=by pp
  have h3:((3:U)^((pE (MmV L3 x i) 3)))⁻¹≠0:=by pp
  rw[log_mul (mul_ne_zero h1 h2) h3,log_mul h1 h2,
   log_inv,log_inv,lW,lW]
  unfold Q4 Q0
  sp[Nat.cast_ofNat]
  field_simp[h5.ne'];rg
 have h8:∑ i:D n,Rlg (|((MmV Linf x i:Z):U)| *
  pA 2 (MmV L2 x i)*pA 3 (MmV L3 x i)) =
  (∑ i:D n,(Q4 Linf x i-Q0 2 L2 x i-Q0 3 L3 x i)) *
   Rlg (vH x:U):=by
  rw[sum_mul];ex sCg rfl (fun i _=>h7 i)
 rw[h8] at h4;have hlt:∑ i:D n,
  (Q4 Linf x i-Q0 2 L2 x i-Q0 3 L3 x i) < -ε:=by
  nl
 have h10:∑ i:D n,
  (-Q4 Linf x i+Q0 2 L2 x i+Q0 3 L3 x i) =
  -(∑ i:D n,
   (Q4 Linf x i-Q0 2 L2 x i-Q0 3 L3 x i)):=by
  rw[<- sNg];rf sCg rfl fun i _=>by rg
 ll
noncomputable def Q50 {n:ℕ}
 (Linf L2 L3:V (D n) (D n) Z) (ε:U):W:=
 let Cdet:U:=|(Linf.det:U)|/(|(L2.det:U)| * |(L3.det:U)|);let K:U:=max 2 (max (Q1 Linf:U)
  (max (Q1 L2:U) (max (Q1 L3:U)
   (max ((Cdet⁻¹)^(4/ε)) ((Nfc n:U)^(4/ε))))))
 Nat.ceil K
structure PG where
 n:W
 hn:2<=n
 Linf:V (D n) (D n) Z
 L2:V (D n) (D n) Z
 L3:V (D n) (D n) Z
 hLinf:Linf.det≠0
 hL2:L2.det≠0
 hL3:L3.det≠0
 ε:U
 hε:0 < ε
 qInf:D n->Z
 q2:D n->Z
 q3:D n->Z
noncomputable def PG.step (C:PG):ℝ:=
 C.ε/(4*(C.n:U))
noncomputable def PG.delta (C:PG):ℝ:=
 C.ε/(4*(C.n:U))
lemma PG.step_pos (C:PG):0<C.step:=by
 unfold PG.step;have hn:(0:U)<(C.n:U):=by
  have:0<C.n:=by have:=C.hn;om
  ex Ncp this
 have hε:=C.hε;pp
lemma PG.delta_pos (C:PG):0<C.delta:=C.step_pos
def Q2 (C:PG):Type:=
 { x:D C.n->Z //
   x≠0 /\
   Q50 C.Linf C.L2 C.L3 C.ε < vH x /\
   (∀ i,C.Linf.mulVec x i≠0) /\
   (∀ i,C.L2.mulVec x i≠0) /\
   (∀ i,C.L3.mulVec x i≠0) /\
   (∏ i:D C.n,|((C.Linf.mulVec x i:Z):U)| *
    pA 2 (C.L2.mulVec x i) *
    pA 3 (C.L3.mulVec x i))<(vH x:U)^(-C.ε) /\
   (∀ i,|Q4 C.Linf x i-(C.qInf i:U)*C.step|<=C.step) /\
   (∀ i,|Q0 2 C.L2 x i-(C.q2 i:U)*C.step|<=C.step) /\
   (∀ i,|Q0 3 C.L3 x i-(C.q3 i:U)*C.step|<=C.step) }
def Q53 (C:PG) (s:Q2 C) (i:Fin C.n):ℕ:=
 (pE (C.L2.mulVec s.1 i) 2)
def Q15 (C:PG) (s:Q2 C) (i:Fin C.n):ℕ:=
 (pE (C.L3.mulVec s.1 i) 3)
noncomputable def Q32 (C:PG) (s:Q2 C) (i:Fin C.n):ℝ:=
 (vH s.1:U)^(-((C.qInf i:U)*C.step+C.step))
theorem Q3 (C:PG) (s:Q2 C):∃ (B:V (D C.n) (D C.n) Z) (y:D C.n->Z) (M:V (D C.n) (D C.n) U),0<B.det/\MmV B y=s.1/\y≠0/\M.det≠0/\1<(vH s.1:U)/\sN M y<=|M.det| ^ ((1:U)/(C.n:U))*(vH s.1:U)^(-C.delta)/\(Nfc C.n:U)<(vH s.1:U)^((C.n:U)*C.delta)/\M=Mdg (Q32 C s)*(C.Linf.map (Ic:Z->U))*(B.map (Ic:Z->U))/\(∀ z:D C.n->Z,z∈Q6 C.L2 C.L3 (Q53 C s) (Q15 C s)↔∃ v:D C.n->Z,MmV B v=z) /\ |M.det|=(∏ i:D C.n,Q32 C s i)*|(C.Linf.det:U)| * |(B.det:U)| /\ |(B.det:U)|<=(2:U)^(∑ i:D C.n,Q53 C s i)*(3:U)^(∑ i:D C.n,Q15 C s i)/\((2:U)^(∑ i:D C.n,Q53 C s i)*(3:U)^(∑ i:D C.n,Q15 C s i))/(|(C.L2.det:U)| * |(C.L3.det:U)|)<=|(B.det:U)| /\ (2:U)<=(vH s.1:U)/\(Q1 C.Linf:U)<=(vH s.1:U)/\(Q1 C.L2:U)<=(vH s.1:U)/\(Q1 C.L3:U)<=(vH s.1:U):=by
 rcases s with ⟨x,hx_ne,hx_H0,hL1,hL2,hL3,hineq,hqInf,_,_⟩;have b9:0<C.n:=by have:=C.hn;om
 have b3:(0:U)<(C.n:U):=Ncp b9;have hε:=C.hε;let H:U:=(vH x:U);let a0:U:=|(C.Linf.det:U)|/(|(C.L2.det:U)| * |(C.L3.det:U)|);have h3:0<a0:=div_pos (aPm (Icz C.hLinf))
  (mP (aPm (Icz C.hL2)) (aPm (Icz C.hL3)))
 let K:U:=max 2 (max (Q1 C.Linf:U) (max (Q1 C.L2:U) (max (Q1 C.L3:U)
  (max ((a0⁻¹)^(4/C.ε)) ((Nfc C.n:U)^(4/C.ε))))))
 have h4:K<H:=lOl (Nat.le_ceil K) (Nat.cast_lt.mpr hx_H0);have b4:(2:U)<=H:=(lMl _ _).trans h4.le;have b2:(1:U)<H:=by ll
 have a3:0<H:=by ll
 have h9:0<Rlg H:=lP b2;have c6:(Q1 C.Linf:U)<=H:=((lMl _ _).trans (lMr _ _)).trans h4.le;have c2:(Q1 C.L2:U)<=H:=((lMl _ _).trans ((lMr _ _).trans (lMr _ _))).trans h4.le;have c1:(Q1 C.L3:U)<=H:=((lMl _ _).trans ((lMr _ _).trans ((lMr _ _).trans (lMr _ _)))).trans h4.le;have b7:∀ c:U,0<c->c^(4/C.ε)<H->c<H^(C.ε/4):=fun c hc hlt=>by
  have h1:=rpow_lt_rpow bp hlt (show (0:U)<C.ε/4 by pp)
  rwa [<- rMl hc.le,show (4/C.ε)*(C.ε/4)=1 by field_simp[hε.ne'],r1] at h1
 have c9:1<=a0*H^(C.ε/4):=by
  have h1:=b7 a0⁻¹ (iPm h3) (lOl ((lMl _ _).trans ((lMr _ _).trans ((lMr _ _).trans ((lMr _ _).trans (lMr _ _))))) h4);have h2:=mul_lt_mul_of_pos_left h1 h3;rw[mul_inv_cancel₀ h3.ne'] at h2;ex h2.le
 have h6:(C.n:U)*C.delta=C.ε/4:=by unfold PG.delta;field_simp[b3.ne']
 have c5:(Nfc C.n:U)<H^((C.n:U)*C.delta):=by
  rw[h6];ex b7 _ (Ncp (Nat.factorial_pos C.n))
   (lOl ((lMr _ _).trans ((lMr _ _).trans ((lMr _ _).trans ((lMr _ _).trans (lMr _ _))))) h4)
 let a:D C.n->W:=fun i=>(pE (C.L2.mulVec x i) 2);let b:D C.n->W:=fun i=>(pE (C.L3.mulVec x i) 3);let w:D C.n->U:=fun i=>H^(-((C.qInf i:U)*C.step+C.step));have c3:x∈Q6 C.L2 C.L3 a b:=fun i=>
  ⟨by simpa using Int.natCast_dvd.mpr (Nat.ordProj_dvd (C.L2.mulVec x i).natAbs 2),
   by simpa using Int.natCast_dvd.mpr (Nat.ordProj_dvd (C.L3.mulVec x i).natAbs 3)⟩
 obtain ⟨B,a7,b0,a6,_,a2,a8,a1,b1,a9⟩:=
  Q28 b9 C.Linf C.L2 C.L3 C.hLinf C.hL2 C.hL3 a b w (fun _=>rPs a3 _)
 let M:V (D C.n) (D C.n) U:=Mdg w*(C.Linf.map (Ic:Z->U))*(B.map (Ic:Z->U));obtain ⟨y,⟨a4,a5⟩,_⟩:=a9 x c3;have c0:y≠0:=fun h0=>hx_ne (by rw[<- a4,h0,mulVec_zero])
 have d0:sN M y<=1:=by
  rw[a5];rf sup'_le _ _ fun i _=>?_;have h8:0 < |((C.Linf.mulVec x i:Z):U)|:=aPm (Icz (hL1 i));have c8:|((C.Linf.mulVec x i:Z):U)|=H^(Q4 C.Linf x i):=by
   rw[rDf a3,Q4,mul_div_cancel₀ _ h9.ne',exp_log h8]
  rw[c8];ds[w];rw[<- rAd a3];ex Real.rpow_le_one_of_one_le_of_nonpos b2.le (by la[(aLm (hqInf i)).2])
 have b8:∀ (p:W) (L:V (D C.n) (D C.n) Z),2<=p ->
  (p:U)^(∑ i:D C.n,(pE (MmV L x i) p)) =
  H^(∑ i:D C.n,Q0 p L x i):=fun p L hp=>by
  rw[rDf a3];have h1:Rlg H*∑ i:D C.n,Q0 p L x i =
   ((∑ i:D C.n,(pE (MmV L x i) p):W):U)*Rlg (p:U):=by
   rw[mul_sum,Nat.cast_sum,sum_mul];ex sCg rfl fun i _=>by unfold Q0;ds[H] at h9 ⊢;field_simp[h9.ne']
  have h29:(0:U)<(p:U):=by em (show 0<p by om)
  rw[h1,<- lW,exp_log bp]
 have h7:H^((C.n:U)*C.delta)<=|M.det|:=by
  have d1:=Q26 C.Linf C.L2 C.L3 x C.ε b4 hL1 hL2 hL3 hineq;have h30:∑ i:D C.n,((C.qInf i:U)*C.step+C.step) <=
   (∑ i:D C.n,Q4 C.Linf x i)+C.ε/2:=by
   have h1:∑ i:D C.n,((C.qInf i:U)*C.step+C.step)<=∑ i:D C.n,(Q4 C.Linf x i+2*C.step):=
    sLl fun i _=>by la[(aLm (hqInf i)).1]
   sp[sAd,sCn,cUv,Fcf,nsmul_eq_mul] at h1 ⊢
   have h2n:(C.n:U)*(2*C.step)=C.ε/2:=by unfold PG.step;field_simp[b3.ne'];rg
   ll
  have c7:C.ε/2<=-(∑ i:D C.n,((C.qInf i:U)*C.step+C.step)) +
   (∑ i:D C.n,Q0 2 C.L2 x i)+(∑ i:D C.n,Q0 3 C.L3 x i):=by
   sp[sAd,sNg] at d1;ll
  have d2:H^(C.ε/2)<=(∏ i:D C.n,w i)*((2:U)^(∑ i:D C.n,a i)*(3:U)^(∑ i:D C.n,b i)):=by
   rw[show (∏ i:D C.n,w i)=H^(-(∑ i:D C.n,((C.qInf i:U)*C.step+C.step))) by
    sp[w,<- rpow_sum_of_pos a3,sNg],
    show (2:U)^(∑ i:D C.n,a i)=H^(∑ i:D C.n,Q0 2 C.L2 x i) by simpa[a] using b8 2 C.L2 bo,
    show (3:U)^(∑ i:D C.n,b i)=H^(∑ i:D C.n,Q0 3 C.L3 x i) by simpa[b] using b8 3 C.L3 bo,
    <- rAd a3,<- rAd a3,<- add_assoc]
   ex rLe b2.le c7
  have c4:a0*H^(C.ε/2)<=|M.det|:=by
   have h1:=Mml d2 h3.le;rw[show a0*((∏ i:D C.n,w i)*((2:U)^(∑ i:D C.n,a i)*(3:U)^(∑ i:D C.n,b i))) =
    (∏ i:D C.n,w i)*a0*((2:U)^(∑ i:D C.n,a i)*(3:U)^(∑ i:D C.n,b i)) by rg] at h1
   ex h1.trans a2
  rw[h6];have h2:H^(C.ε/4)<=a0*H^(C.ε/2):=by
   rw[show H^(C.ε/2)=H^(C.ε/4)*H^(C.ε/4) by rw[<- rAd a3];c1;rg,<- mul_assoc]
   simpa using Mmr c9 bp
  ex h2.trans c4
 have h5:sN M y<=|M.det| ^ ((1:U)/(C.n:U))*H^(-C.delta):=by
  have b6:=rLp bp h7 (show (0:U)<=(1:U)/(C.n:U) by pp)
  rw[<- rMl a3.le,show (C.n:U)*C.delta*((1:U)/(C.n:U))=C.delta by field_simp[b3.ne']] at b6
  have b5:=Mmr b6 (show (0:U)<=H^(-C.delta) by pp)
  rw[<- rAd a3,add_neg_cancel,Real.rpow_zero] at b5;ex d0.trans b5
 ex ⟨B,y,M,a7,a4,c0,b0,b2,h5,c5,rfl,a8,a6,a1,b1,b4,c6,c2,c1⟩
noncomputable def Q27 (C:PG) (s:Q2 C):Matrix (Fin C.n) (Fin C.n) ℤ:=
 (Q3 C s).choose
noncomputable def Q61 (C:PG) (s:Q2 C):Fin C.n->ℤ:=
 (Q3 C s).choose_spec.choose
noncomputable def Q38 (C:PG) (s:Q2 C):Matrix (Fin C.n) (Fin C.n) ℝ:=
 (Q3 C s).choose_spec.choose_spec.choose
lemma Q12 (C:PG) (s:Q2 C) :
 0<(Q27 C s).det /\
 (Q27 C s).mulVec (Q61 C s)=s.1 /\
 Q61 C s≠0 /\
 (Q38 C s).det≠0 /\
 1<(vH s.1:U) /\
 sN (Q38 C s) (Q61 C s) <=
  |(Q38 C s).det| ^ ((1:U)/(C.n:U))*(vH s.1:U)^(-C.delta) /\
 (Nfc C.n:U)<(vH s.1:U)^((C.n:U)*C.delta) /\
 Q38 C s=Mdg (Q32 C s)*(C.Linf.map (Ic:Z->U)) *
  ((Q27 C s).map (Ic:Z->U)) /\
 (∀ z:D C.n->Z,z∈Q6 C.L2 C.L3 (Q53 C s) (Q15 C s) ↔
  ∃ v:D C.n->Z,(Q27 C s).mulVec v=z) /\
 |(Q38 C s).det|=(∏ i:D C.n,Q32 C s i)*|(C.Linf.det:U)| * |((Q27 C s).det:U)| /\
 |((Q27 C s).det:U)|<=(2:U)^(∑ i:D C.n,Q53 C s i)*(3:U)^(∑ i:D C.n,Q15 C s i) /\
 ((2:U)^(∑ i:D C.n,Q53 C s i)*(3:U)^(∑ i:D C.n,Q15 C s i)) /
  (|(C.L2.det:U)| * |(C.L3.det:U)|)<=|((Q27 C s).det:U)| /\
 (2:U)<=(vH s.1:U) /\
 (Q1 C.Linf:U)<=(vH s.1:U) /\
 (Q1 C.L2:U)<=(vH s.1:U) /\
 (Q1 C.L3:U)<=(vH s.1:U):=
 (Q3 C s).choose_spec.choose_spec.choose_spec
end GridToBranch
namespace DavenportCore
open BigOperators Finset Matrix Submodule Real
open SubspaceND SubspaceND.GeometryOfNumbers
open S0334IntermediateBranch
open SubspaceNDPenultimate
lemma Q22 {N:W} (v v':D N->D N->Z) (a:D N->D N->Z) (a0:∀ j:D N,v' j=v j-∑ s∈uFl (· < j),a j s • v' s):∀ k:W,Spn U ((fun j=>iR (v' j)) '' {s:D N | s.1<k})=Spn U ((fun j=>iR (v j)) '' {s:D N | s.1<k}):=by
 intro k;have h2:∀ j:D N,iR (v' j)=iR (v j) -
  ∑ s∈uFl (· < j),(a j s:U) • iR (v' s):=by
  intro j;ext i;have h:=congrFun (a0 j) i;simp[SubspaceND.intToReal,h]
 induction k with
 | zero=>sm
 | succ k ih=>
  have h0:({s:D N | s.1<k}:Set (D N)) ⊆ {s:D N | s.1<k+1}:=
   fun s hs=>Nat.lt_succ_of_lt hs
  ap le_antisymm
  . rw[span_le]
    rintro _ ⟨j,hj,rfl⟩
    have hj':j.1<k+1:=hj
    by_cases hjk:j.1<k
    . have h1:iR (v' j) ∈
       Spn U ((fun j=>iR (v' j)) '' {s:D N | s.1<k}):=
       sSp ⟨j,hjk,rfl⟩
      rw[ih] at h1;ex span_mono (Set.image_mono h0) h1
    . dsimp only;rw[h2 j]
      have a1:iR (v j) ∈
       Spn U ((fun j=>iR (v j)) '' {s:D N | s.1<k+1}):=
       sSp ⟨j,hj',rfl⟩
      have h3:∑ s∈uFl (· < j),(a j s:U) • iR (v' s) ∈
       Spn U ((fun j=>iR (v j)) '' {s:D N | s.1<k+1}):=by
       rf Submodule.sum_mem _ fun s hs=>?_;sp[mFl,mUv,true_and,Fin.lt_def] at hs;have a2:s.1<k:=by om
       have h1:iR (v' s) ∈
        Spn U ((fun j=>iR (v' j)) '' {t:D N | t.1<k}):=
        sSp ⟨s,a2,rfl⟩
       rw[ih] at h1;ex smul_mem _ _ (span_mono (Set.image_mono h0) h1)
      ex Submodule.sub_mem _ a1 h3
  . rw[span_le]
    rintro _ ⟨j,hj,rfl⟩
    have hj':j.1<k+1:=hj
    by_cases hjk:j.1<k
    . have h1:iR (v j) ∈
       Spn U ((fun j=>iR (v j)) '' {s:D N | s.1<k}):=
       sSp ⟨j,hjk,rfl⟩
      rw[<- ih] at h1;ex span_mono (Set.image_mono h0) h1
    . have a3:iR (v j)=iR (v' j) +
       ∑ s∈uFl (· < j),(a j s:U) • iR (v' s):=by
       rw[h2 j];abel
      dsimp only;rw[a3];have h4:iR (v' j) ∈
       Spn U ((fun j=>iR (v' j)) '' {s:D N | s.1<k+1}):=
       sSp ⟨j,hj',rfl⟩
      have h3:∑ s∈uFl (· < j),(a j s:U) • iR (v' s) ∈
       Spn U ((fun j=>iR (v' j)) '' {s:D N | s.1<k+1}):=by
       rf Submodule.sum_mem _ fun s hs=>?_;sp[mFl,mUv,true_and,Fin.lt_def] at hs;ex smul_mem _ _ (sSp ⟨s,show s.1<_ by om,rfl⟩)
      ex Submodule.add_mem _ h4 h3
theorem Q35 {N:W} (M:V (D N) (D N) U) (v:D N->D N->Z) (hli:LIn U (fun j=>MmV M (iR (v j)))) (μ ρ:D N->U) (hμ_pos:∀ i,0 < μ i) (hρ_pos:∀ i,0 < ρ i) (hρ_anti:Antitone ρ) (hρμ_mono:Monotone (fun i=>ρ i*μ i)) (hMv:∀ j i:D N,|MmV M (iR (v j)) i|<=μ j):∃ (τ:Equiv.Perm (D N)) (v':D N->D N->Z),(∀ m:W,Spn U ((fun j=>iR (v' j)) '' {s:D N | s.1<m})=Spn U ((fun j=>iR (v j)) '' {s:D N | s.1<m}))/\(∀ j r:D N,ρ r*|MmV M (iR (v' j)) (τ r)|<=(3:U)^(j:W)*(ρ j*μ j)):=by
 let y:D N->(D N->U):=fun j=>MmV M (iR (v j));obtain ⟨τ,w,a3,a7,a4⟩:=pivoted_triangularization y hli μ hMv;have h5:∀ m:W,m<=N ->
  ∃ (a:D N->D N->Z) (ε:D N->D N->U) (v':D N->D N->Z),
   (∀ j:D N,j.1<m->v' j=v j-∑ s∈uFl (· < j),a j s • v' s) /\
   (∀ j s:D N,|ε j s|<=1/2) /\
   (∀ j:D N,j.1<m->MmV M (iR (v' j))=w j +
    ∑ s∈uFl (· < j),ε j s • MmV M (iR (v' s))):=by
  intro m;induction m with
  | zero=>intro _;ex ⟨fun _ _=>0,fun _ _=>0,v,fun _ h=>by om,fun _ _=>by nn,fun _ h=>by om⟩
  | succ m ih=>
   intro hm1;obtain ⟨a,ε,v',a1,hε_bd,a2⟩:=ih bo;let j0:D N:=⟨m,bo⟩;have h3:Spn U ((fun j=>MmV M (iR (v' j))) '' {s:D N | s.1<m}) =
    Spn U (y '' {s:D N | s.1<m}):=by
    let a0:D N->D N->Z:=fun j s=>if j.1<m then a j s else 0;let v0:D N->D N->Z:=fun j=>if j.1<m then v' j else v j;have a9:∀ j:D N,v0 j=v j-∑ s∈uFl (· < j),a0 j s • v0 s:=fun j=>by
     by_cases hj:j.1<m
     . sp[v0,a0,hj,↓reduceIte];rw[a1 j hj]
       c1;rf sCg rfl fun s hs=>?_;have b0:s.1<m:=lt_trans (mFm hs).2 hj;simp[b0]
     . simp[v0,a0,hj]
    have b1:=Q22 v v0 a0 a9 m;have h6:∀ (f:D N->D N->Z),(fun j=>MmV M (iR (f j))) '' {s:D N | s.1<m} =
     M.mulVecLin '' ((fun j=>iR (f j)) '' {s:D N | s.1<m}):=fun f=>by ext z;simp[Set.mem_image]
    have h7:(fun j=>iR (v0 j)) '' {s:D N | s.1<m}=(fun j=>iR (v' j)) '' {s:D N | s.1<m}:=by
     ext z;sp[Set.mem_image,Set.mem_setOf_eq];cs
     . rintro ⟨s,hs,rfl⟩;ex ⟨s,hs,by simp[v0,hs]⟩
     . rintro ⟨s,hs,rfl⟩;ex ⟨s,hs,by simp[v0,hs]⟩
    rw[h6 v',<- h7,<- map_span,b1,map_span,<- h6 v]
   have h1:y j0-w j0∈Spn U ((fun j=>MmV M (iR (v' j))) '' {s:D N | s.1<m}):=by
    rw[h3];convert a4 j0 using 2
   rw[Finsupp.mem_span_image_iff_linearCombination] at h1;obtain ⟨l,a5,a8⟩:=h1;have h4:∑ s∈uFl (· < j0),l s • MmV M (iR (v' s))=y j0-w j0:=by
    rw[<- a8,Finsupp.linearCombination_apply,Finsupp.sum_fintype _ _ (fun _=>by sm)]
    rf sum_subset (filter_subset _ _) fun s _ hs=>?_;have h8:s ∉ l.support:=fun hm=>hs (mem_filter.mpr ⟨mUv _,(Finsupp.mem_supported U l).mp a5 hm⟩);rw[Finsupp.notMem_support_iff.mp h8,zero_smul]
   let a':D N->D N->Z:=fun j s=>if j=j0 then round (l s) else a j s;let ε':D N->D N->U:=fun j s=>if j=j0 then l s-(round (l s):U) else ε j s;let v'':D N->D N->Z:=fun j=>if j=j0 then v j0-∑ s∈uFl (· < j0),round (l s) • v' s else v' j;have h0:∀ s:D N,s<j0->v'' s=v' s:=fun s hs=>by simp[v'',ne_of_lt hs]
   rf ⟨a',ε',v'',fun j hj=>?_,fun j s=>by dsimp[ε'];si;ex abs_sub_round _;ex hε_bd j s,fun j hj=>?_⟩
   . by_cases hjeq:j=j0
     . subst hjeq;sp[v'',↓reduceIte];c1
       ex sCg rfl fun s hs=>by simp[a',ne_of_lt (mFm hs).2,h0 s (mFm hs).2]
     . have a6:j.1<m:=by have:j.1≠m:=fun h=>hjeq (Fin.ext h);om
       rw[show v'' j=v' j by simp[v'',hjeq],a1 j a6];c1
       ex sCg rfl fun s hs=>by simp[a',hjeq,h0 s (lt_trans (mFm hs).2 (show j<j0 from a6))]
   . by_cases hjeq:j=j0
     . subst hjeq
       have h2:iR (v'' j0)=iR (v j0)-∑ s∈uFl (· < j0),(round (l s):U) • iR (v' s):=by
        ext i;simp[v'',↓reduceIte,SubspaceND.intToReal]
       rw[h2,Mvs,show MmV M (∑ s∈uFl (· < j0),(round (l s):U) • iR (v' s)) =
        ∑ s∈uFl (· < j0),(round (l s):U) • MmV M (iR (v' s)) by
        change M.mulVecLin _=_;rw[map_sum];ex sCg rfl fun s _=>Msm M _ _]
       have h9:∑ s∈uFl (· < j0),ε' j0 s • MmV M (iR (v'' s)) =
        (∑ s∈uFl (· < j0),l s • MmV M (iR (v' s))) -
        (∑ s∈uFl (· < j0),(round (l s):U) • MmV M (iR (v' s))):=by
        rw[<- sum_sub_distrib];rf sCg rfl fun s hs=>?_
        sp[ε',↓reduceIte,h0 s (mFm hs).2,sub_smul]
       rw[h9,h4];change y j0-_=w j0+((y j0-w j0)-_);abel
     . have a6:j.1<m:=by have:j.1≠m:=fun h=>hjeq (Fin.ext h);om
       rw[h0 j a6,a2 j a6];c1;ex sCg rfl fun s hs=>by simp[ε',hjeq,h0 s (lt_trans (mFm hs).2 (show j<j0 from a6))]
 obtain ⟨a,ε,v',a1,hε_bd,a2⟩:=h5 N le_rfl;ex ⟨τ,v',Q22 v v' a (fun j=>a1 j j.2),
  davenport_round_bound ρ μ hρ_pos hμ_pos hρ_anti hρμ_mono τ w (fun j=>MmV M (iR (v' j)))
   a3 (fun j r _=>a7 j (τ r)) ε hε_bd
   (fun j r=>by simpa[Pi.add_apply,sum_apply,pSa,sEm] using congrFun (a2 j j.2) (τ r))⟩
lemma Q33 {N:W} (w:D N->Z) (hw:w≠0):∃ (u:D N->Z) (g:W),0<g/\A.Z4 u/\∀ i:D N,w i=(g:Z)*u i:=by
 let g:W:=univ.gcd (fun i:D N=>(w i).natAbs);have h1:0<g:=by
  bc h0;have a3:g=0:=by om
  ap hw;ext i;have h2:g ∣ (w i).natAbs:=Finset.gcd_dvd (mUv i);rw[a3,zero_dvd_iff,Int.natAbs_eq_zero] at h2;ex h2
 let u:D N->Z:=fun i=>w i/(g:Z);have h5:∀ i:D N,w i=(g:Z)*u i:=by
  intro i;have h2:(g:Z) ∣ w i:=Int.natCast_dvd.mpr (Finset.gcd_dvd (mUv i));ex (Int.mul_ediv_cancel' h2).symm
 have h4:A.Z4 u:=by
  intro p hp;bc hall;push Not at hall;have a2:∀ i:D N,g*p ∣ (w i).natAbs:=by
   intro i;have a1:p ∣ (u i).natAbs:=Int.natCast_dvd.mp (hall i);have a0:(w i).natAbs=g*(u i).natAbs:=by
    rw[h5 i,Int.natAbs_mul,Int.natAbs_natCast]
   rw[a0];ex Nat.mul_dvd_mul_left g a1
  have h3:g*p ∣ g:=Finset.dvd_gcd (fun i _=>a2 i);have hle:g*p<=g:=Nat.le_of_dvd h1 h3;have hp2:2<=p:=hp.two_le;nl
 ex ⟨u,g,h1,h4,h5⟩
lemma Q19 {N:W} (hn:2<=N) (v:D N->D N->Z) (hli:LIn U (fun j=>iR (v j))):wedgeNormal hn (fun r:D (N-1)=>v ⟨r.1,bo⟩)≠0:=by
 intro hzero;have h6:(Ae hn (fun r:D (N-1)=>v ⟨r.1,bo⟩) (v ⟨N-1,bo⟩)).det=0:=by
  rw[Ag,hzero];sm
 let a1:V (D N) (D N) Z:=
  Ae hn (fun r:D (N-1)=>v ⟨r.1,bo⟩) (v ⟨N-1,bo⟩)
 let a0:V (D N) (D N) U:=a1.map (Ic:Z->U);have h3:∀ i:D N,a0 i=iR (v i):=by
  intro i;ext j
  spR[a0,a1,Ae,map_apply,of_apply]
  by_cases hi:i.1<N-1
  . simp[hi]
  . have a4:i=⟨N-1,bo⟩:=Fin.ext (show i.1=N-1 by have:=i.2;om)
    simp[a4]
 have h2:a0.det=0:=by
  have:a0.det=(a1.det:U):=((IcR U).map_det a1).symm
  rw[this,h6,Ic0]
 have h1:LIn U (fun i=>a0 i):=by
  have h8:(fun i=>a0 i)=fun i=>iR (v i):=funext h3;rw[h8];ex hli
 have h4:a0.det≠0:=by
  intro h0;have h7:(Matrix.transpose a0).det=0:=by rwa [det_transpose]
  obtain ⟨c,a3,a2⟩:=exists_mulVec_eq_zero_iff.mpr h7;have h9:∑ i:D N,c i • a0 i=0:=by
   ext j;have hj:=congrFun a2 j;spM[Matrix.transpose_apply,Pi.zero_apply] at hj
   sp[sum_apply,pSa,sEm,Pi.zero_apply]
   simpa[mul_comm] using hj
  have h5:=Fintype.linearIndependent_iff.mp h1 c h9;ex a3 (funext h5)
 ex h4 h2
theorem Q21 (n:W) (hn:2<=n) (Linf L2 L3:V (D n) (D n) Z) (a0:Linf.det≠0) (hL2:L2.det≠0) (hL3:L3.det≠0) (q1 c2 c3:D n->U) (B η:U) (hB:1<=B) (hη:0 < η) (hq1:∀ i,|q1 i|<=B) (hc2:∀ i,|c2 i|<=B) (hc3:∀ i,|c3 i|<=B) (hsum_neg:∑ i:D n,(q1 i+c2 i+c3 i)<=-η):∃ (H_exc:O (D n->Z)) (Qmax:U),(∀ a∈H_exc,a≠0)/\∀ (Q:U) (u:D n->Z) (v:D (n-1)->D n->Z),A.Z4 u->(∀ r:D (n-1),∑ i:D n,u i*v r i=0)->wedgeNormal hn v≠0->(∀ r i,|((MmV Linf (v r)) i:U)|<=Q^q1 i)->(∀ r i,A.X4 2 ((MmV L2 (v r)) i)<=Q^c2 i)->(∀ r i,A.X4 3 ((MmV L3 (v r)) i)<=Q^c3 i)->(∃ a∈H_exc,∀ r:D (n-1),∑ i:D n,a i*v r i=0)\/Q<=Qmax:=by
 classical
 obtain ⟨H_exc,Qmax,a2,a3⟩:=penultimate_gap_finiteness_nd n hn Linf L2 L3 a0 hL2 hL3 q1 c2 c3 B η hB hη hq1 hc2 hc3 hsum_neg;rf ⟨H_exc,Qmax,a2,fun Q u v hu huv hw hv1 hv2 hv3=>?_⟩
 by_cases hQ:Q<=Qmax
 . ex Or.inr hQ
 . left
   let f:(D n->Z)->Polynomial ℚ:=fun a=>∑ r:D (n-1),Polynomial.C ((∑ i:D n,a i*v r i:Z):ℚ)*Polynomial.X^(r:W);let P:Polynomial ℚ:=∏ a∈H_exc,f a;have h0:P=0:=Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P ((Finset.range (P.natDegree+1)).image (Nc:W->ℚ))
    (fun q hq=>by
     obtain ⟨t,_,rfl⟩:=mem_image.mp hq;let xt:D n->Z:=fun i=>∑ r:D (n-1),(t:Z)^(r:W)*v r i;have h1:∑ i:D n,u i*xt i=0:=by
      sp[xt,mul_sum];rw[sum_comm]
      ex sum_eq_zero fun r _=>by rw[show ∑ i:D n,u i*((t:Z)^(r:W)*v r i)=(t:Z)^(r:W)*∑ i:D n,u i*v r i by rw[mul_sum];ex sCg rfl fun _ _=>by rg,huv r,mul_zero]
     obtain ⟨a,a1,a5⟩:=(a3 Q xt u v hu h1 huv hw hv1 hv2 hv3).resolve_right hQ;rw[show P.eval (t:ℚ)=∏ b∈H_exc,(f b).eval (t:ℚ) by simp[P,eval_prod]]
     rf prod_eq_zero a1 ?_;have a6:(f a).eval (t:ℚ)=∑ r:D (n-1),((∑ i:D n,a i*v r i:Z):ℚ)*(t:ℚ)^(r:W):=by
      ds[f];change (evalRingHom (t:ℚ)) _=_;rw[map_sum];ex sCg rfl fun r _=>by change Polynomial.eval (t:ℚ) (Polynomial.C ((∑ i:D n,a i*v r i:Z):ℚ)*Polynomial.X^(r:W))=_;rw[eval_mul,eval_C,eval_pow,eval_X]
     rw[a6,show ∑ r:D (n-1),((∑ i:D n,a i*v r i:Z):ℚ)*(t:ℚ)^(r:W)=((∑ i:D n,a i*xt i:Z):ℚ) by
      push_cast[xt];simp_rw[mul_sum,sum_mul];rw[sum_comm];ex sCg rfl fun _ _=>sCg rfl fun _ _=>by rg,a5,Ic0])
    (by rw[card_image_of_injective _ Nat.cast_injective,card_range];om)
   obtain ⟨a,a1,a4⟩:=prod_eq_zero_iff.mp h0;rf ⟨a,a1,fun r=>(Int.cast_eq_zero (α:=ℚ)).mp ?_⟩;have hc:(f a).coeff (r:W)=0:=by rw[a4,coeff_zero]
   rw[show (f a).coeff (r:W)=∑ r':D (n-1),(Polynomial.C ((∑ i:D n,a i*v r' i:Z):ℚ)*Polynomial.X^(r':W)).coeff (r:W) by
    change (lcoeff ℚ (r:W)) _=_;rw[map_sum];rfl,sum_eq_single r] at hc
   . rwa [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at hc
   . intro r' _ hr';rw[coeff_C_mul,coeff_X_pow,if_neg (fun h=>hr' (Fin.ext h.symm)),mul_zero]
   . ex fun h=>absurd (mUv r) h
theorem Q29 (N:W) (hN:2<=N) (Linf L2 L3:V (D N) (D N) Z) (a9:Linf.det≠0) (hL2:L2.det≠0) (hL3:L3.det≠0) (a2 a5 a3 γ a4 a1 a0 E_p:U) (a6:0<a2) (a8:0<a5) (_hCcancel:0<a3) (hγ:0 < γ) (hEmin:0<=a4) (hEscale:0<=a1) (a7:0<=a0) (hEp:0<=E_p):∃ (H_exc:O (D N->Z)) (H_max:U),(∀ a∈H_exc,a≠0)/\∀ (H:U),(2:U)<=H->∀ (B_br:V (D N) (D N) Z) (M_br:V (D N) (D N) U) (scale c2 c3:D N->U) (v:D N->D N->Z) (μ:D N->U),B_br.det≠0->M_br.det≠0->(∀ i,0<scale i/\H^(-a1)<=scale i/\scale i<=H^a1)->(∀ (z:D N->Z) (i:D N),|((MmV Linf (B_br.mulVec z)) i:U)|=scale i*|(M_br.mulVec (iR z)) i|)->(∀ i,|c2 i|<=E_p)->(∀ i,|c3 i|<=E_p)->(∀ (z:D N->Z) (i:D N),A.X4 2 ((MmV L2 (B_br.mulVec z)) i)<=H^(c2 i))->(∀ (z:D N->Z) (i:D N),A.X4 3 ((MmV L3 (B_br.mulVec z)) i)<=H^(c3 i))->H^(-a0)<=|M_br.det|->|M_br.det|<=H^a0->(∏ i:D N,scale i)*|M_br.det| * H^(∑ i:D N,(c2 i+c3 i))<=a3->(∀ j,0 < μ j)->Monotone μ->H^(-a4)<=μ ⟨0,bo⟩->LIn U (fun j=>iR (v j))->(∀ j i,|(M_br.mulVec (iR (v j))) i|<=μ j)->(∏ j:D N,μ j)<=a2*|M_br.det| -> μ ⟨N-2,bo⟩/μ ⟨N-1,bo⟩<=a5*H^(-γ)->(∃ a∈H_exc,∀ j:D (N-1),∑ i:D N,a i*(B_br.mulVec (v ⟨j.1,bo⟩)) i=0)\/H<=H_max:=by
 classical
 have h8:(0:U)<(N:U):=by em (show 0<N by om)
 have e5:(1:U)<=(N:U):=by em (show 1<=N by om)
 let b8:U:=γ/(24*(N:U));have e7:0<b8:=by pp
 let b3:U:=(N:U)*(a4+a0+1);let b1:U:=a1+b3+a0+γ+E_p+2;have h7:0<=b1:=by pp
 let b4:U:=b1+2*b8+1;let f5:Z:=⌈b1/b8⌉;let c7:O (D N->Z):=Fintype.piFinset (fun _:D N=>Icc (-f5) f5);let b0:(D N->Z)->(D N->U):=fun q i=>(q i:U)*b8+b8;let b6:=(c7 ×ˢ (c7 ×ˢ c7)).filter fun g=>
  (∀ i,|b0 g.1 i|<=b4)/\(∀ i,|b0 g.2.1 i|<=b4) /\
  (∀ i,|b0 g.2.2 i|<=b4)/\∑ i:D N,(b0 g.1 i+b0 g.2.1 i+b0 g.2.2 i)<=-(γ/4)
 choose k5 e6 d9 c9 using fun g:{ g // g∈b6 }=>
  let hg:=(mFm g.2).2
  Q21 N hN Linf L2 L3 a9 hL2 hL3
   (b0 g.1.1) (b0 g.1.2.1) (b0 g.1.2.2) b4 (γ/4) (by ds[b4];ll) bp
   hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
 let c0:U:=(3:U)^N*(a2*a5)^((1:U)/(N:U));let e1:U:=(max 1 c0)^(4*(N:U)/γ);let e0:U:=(max 1 a3)^(4/γ);let b9:U:=∑ g∈b6.attach,max 0 (e6 g);let H_max:U:=max (max e1 e0) (max (max 2 a2) b9);rf ⟨b6.attach.biUnion k5,H_max,fun a ha=>by obtain ⟨g,_,g2⟩:=mem_biUnion.mp ha;ex d9 g a g2,?_⟩
 intro H hH2 B_br M_br scale c2 c3 v μ hB_det hM_det hscale hM_scale
  hc2 hc3 h2_bd h3_bd hdet_lo hdet_hi hcancel hμ_pos hμ_mono hμ0_lb hv_li hv_bd hμ_prod hμ_gap
 by_cases hH_le:H<=H_max
 . ex Or.inr hH_le
 . left
   have e4:H_max<H:=lt_of_not_ge hH_le;have d0:(1:U)<H:=by ll
   have b7:0<H:=by ll
   have h9:0<Rlg H:=lP d0;have f2:∀ c a:U,0<a->(max 1 c)^(1/a)<H->c<=H^a:=fun c a ha hlt=>by
    have h1:=rpow_lt_rpow bp hlt ha;rw[<- rMl bp,one_div_mul_cancel ha.ne',r1] at h1;ex (lMr 1 c).trans h1.le
   have k2:c0<=H^(γ/(4*(N:U))):=f2 c0 (γ/(4*(N:U))) bp
    (by convert lOl ((lMl _ _).trans (lMl _ _)) e4 using 2;field_simp[hγ.ne',h8.ne'])
   have k4:a3<=H^(γ/4):=f2 a3 (γ/4) bp
    (by convert lOl ((lMr _ _).trans (lMl _ _)) e4 using 2;field_simp[hγ.ne'])
   have k3:a2<=H:=(lMr 2 a2).trans (lOl ((lMl _ _).trans (lMr _ _)) e4).le;have h31:b9<H:=lOl ((lMr _ _).trans (lMr _ _)) e4;obtain ⟨ρ,hρ_pos,hρ_anti,hρμ_mono,hρ_prod,hρμ_eq⟩:=penultimate_davenport_weights hN μ hμ_pos hμ_mono;have j5:LIn U (fun j=>M_br.mulVec (iR (v j))):=
    hv_li.map' M_br.mulVecLin (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M_br).mpr (iUm hM_det))))
   obtain ⟨τ,v',c6,d2⟩:=Q35 M_br v j5 μ ρ hμ_pos hρ_pos hρ_anti hρμ_mono hv_bd;have h5:0 < |M_br.det|:=aPm hM_det;let d1:U:=((∏ j:D N,μ j)*(μ ⟨N-2,bo⟩/μ ⟨N-1,bo⟩))^((1:U)/(N:U));have j1:d1<=H^(a0+1):=by
    have g4:μ ⟨N-2,bo⟩/μ ⟨N-1,bo⟩<=1:=(div_le_one (hμ_pos _)).mpr (hμ_mono (show N-2<=N-1 by om))
    have hpr:∏ j:D N,μ j<=H^(a0+1):=
     hμ_prod.trans ((Mlm k3 hdet_hi h5.le b7.le).trans (by rw[rAd b7,r1];ring_nf;rfl))
    have hb:(∏ j:D N,μ j)*(μ ⟨N-2,bo⟩/μ ⟨N-1,bo⟩)<=H^(a0+1):=
     (Mml g4 (pNn fun j _=>(hμ_pos j).le)).trans (by rwa [mul_one])
    have hp:((∏ j:D N,μ j)*(μ ⟨N-2,bo⟩/μ ⟨N-1,bo⟩))^((1:U)/(N:U))<=(H^(a0+1))^((1:U)/(N:U)):=rLp (mN (pNn fun j _=>(hμ_pos j).le) (div_nonneg (hμ_pos _).le (hμ_pos _).le)) hb bp;rw[<- rMl b7.le] at hp;ex hp.trans (rLe d0.le (by rw[mul_one_div];ex div_le_self bl e5))
   have hρ0_le:ρ ⟨0,bo⟩<=H^(a4+a0+1):=by
    rw[show ρ ⟨0,bo⟩=d1/μ ⟨0,bo⟩ by rw[eq_div_iff (hμ_pos _).ne'];ex hρμ_eq ⟨0,bo⟩ (Nat.sub_pos_of_lt (by om:1<N)),dLi (hμ_pos _)]
    ex j1.trans ((show H^(a0+1)=H^(a4+a0+1)*H^(-a4) by rw[<- rAd b7];c1;rg) ▸
     Mml hμ0_lb bp)
   have hρ_hi:∀ r:D N,ρ r<=H^b3:=fun r=>
    (hρ_anti (Nat.zero_le r.1)).trans (hρ0_le.trans (rLe d0.le (by ds[b3];nl)))
   have hρ_lo:∀ r:D N,H^(-b3)<=ρ r:=fun r=>by
    have f7:∏ i∈univ.erase r,ρ i<=(H^(a4+a0+1))^(N-1):=by
     calc ∏ i∈univ.erase r,ρ i<=∏ _i∈univ.erase r,H^(a4+a0+1):=
      (Finset.induction_on (univ.erase r) (by simp) fun i s hi ih=>by rw[prod_insert hi,prod_insert hi];ex Mlm ((hρ_anti (Nat.zero_le i.1)).trans hρ0_le) ih (pNn fun j _=>(hρ_pos j).le) bp)
      _=(H^(a4+a0+1))^(N-1):=by rw[pCn,card_erase_of_mem (mUv r),cUv,Fcf]
    have h1:(1:U)<=ρ r*H^b3:=by
     rw[<- hρ_prod,<- mul_prod_erase univ ρ (mUv r)];rf Mml (f7.trans ?_) (hρ_pos r).le;rw[<- rNc,<- rMl b7.le];ex rLe d0.le (by ds[b3];ex (Mml (by em Nat.sub_le N 1) bl).trans_eq (mul_comm _ _))
    rw[rNg b7.le,inv_le_iff_one_le_mul₀' (rPs b7 _)];ll
   let α_exact:D N->U:=fun i=>
    Rlg (scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)))/Rlg H - γ/(N:U)+γ/(4*(N:U))
   have hα_bd:∀ i:D N,|α_exact i|<=b1:=fun i=>by
    have e2:=hscale i;have hρp:=hρ_pos (τ.symm i);have j8:H^(-b3)<=(ρ (τ.symm i))⁻¹:=by rw[rNg b7.le];ex inv_anti₀ hρp (hρ_hi _)
    have j9:(ρ (τ.symm i))⁻¹<=H^b3:=by
     have h1:=hρ_lo (τ.symm i);rw[rNg b7.le] at h1;simpa using inv_anti₀ bp h1
    have f9:H^(-a0)<=|M_br.det| ^ ((1:U)/(N:U)):=by
     have h0:H^(-a0)<=H^((-a0)*((1:U)/(N:U))):=rLe d0.le (by rw[mul_one_div,neg_div];la[div_le_self a7 e5])
     ex h0.trans (by rw[rMl b7.le];ex rLp bp hdet_lo bp)
    have g1:|M_br.det| ^ ((1:U)/(N:U))<=H^a0:=
     (rLp h5.le hdet_hi bp).trans
      (by rw[<- rMl b7.le];ex rLe d0.le (by rw[mul_one_div];ex div_le_self a7 e5))
    have g5:H^(-(a1+b3+a0))<=scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)):=by
     rw[show -(a1+b3+a0)=-a1+-b3+-a0 by rg,rAd b7,rAd b7]
     ex Mlm (Mlm e2.2.1 j8 bp e2.1.le) f9 bp (mN e2.1.le (inv_nonneg.mpr hρp.le))
    have g6:scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U))<=H^(a1+b3+a0):=by
     rw[rAd b7,rAd b7];ex Mlm (Mlm e2.2.2 j9 (inv_nonneg.mpr hρp.le) bp) g1 bp bp
    have hll:-(a1+b3+a0)<=Rlg (scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)))/Rlg H:=by
     rw[le_div_iff₀ h9];have:=lL bp g5;rw[lR b7] at this;ll
    have hlh:Rlg (scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)))/Rlg H<=a1+b3+a0:=by
     rw[dLi h9];have:=lL (mP (mP e2.1 (iPm hρp)) bp) g6;rw[lR b7] at this;ll
    have h1:0 < γ/(N:U):=div_pos hγ h8;have h2:0 < γ/(4*(N:U)):=div_pos hγ bl;have h3:γ/(N:U)<=γ:=div_le_self hγ.le e5;have h4:γ/(4*(N:U))<=γ:=div_le_self hγ.le bl;rw[abs_le];dsimp[α_exact,b1];cs <;> ll
   choose q1 d6 c5 using fun i=>finite_grid_approx b1 b8 h7 e7 (α_exact i) (aLm (hα_bd i)).1 (aLm (hα_bd i)).2;have h32:0<=b3:=mN (Ncn N) bl;choose q2 d5 c4 using fun i=>finite_grid_approx b1 b8 h7 e7 (c2 i) (by ds[b1];la[(aLm (hc2 i)).1]) (by ds[b1];la[(aLm (hc2 i)).2])
   choose q3 d4 c1 using fun i=>finite_grid_approx b1 b8 h7 e7 (c3 i) (by ds[b1];la[(aLm (hc3 i)).1]) (by ds[b1];la[(aLm (hc3 i)).2])
   let g0:=(q1,q2,q3);have h25:∑ i:D N,(α_exact i+c2 i+c3 i)<=-(γ/2):=by
    have k1:∑ i:D N,Rlg (scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U))) =
     Rlg ((∏ i:D N,scale i)*|M_br.det|):=by
     rw[<- log_prod (fun i _=>(mP (mP (hscale i).1 (iPm (hρ_pos _))) bp).ne')];c1;rw[pMd,pMd,prod_inv_distrib,Equiv.prod_comp τ.symm ρ,hρ_prod,inv_one,
      pCn,cUv,Fcf,<- rNc,<- rMl h5.le,one_div_mul_cancel h8.ne',r1,mul_one]
    have f0:0<(∏ i:D N,scale i)*|M_br.det|:=mP (prod_pos fun i _=>(hscale i).1) h5;have f1:=lL (mP f0 (rPs b7 _)) (hcancel.trans k4);rw[log_mul f0.ne' (rPs b7 _).ne',lR b7,lR b7] at f1;have j0:=div_le_div_of_nonneg_right f1 h9.le;rw[add_div,mul_div_cancel_right₀ _ h9.ne',mul_div_cancel_right₀ _ h9.ne'] at j0;have e8:∑ i:D N,(α_exact i+c2 i+c3 i) =
     Rlg ((∏ i:D N,scale i)*|M_br.det|)/Rlg H+∑ i:D N,(c2 i+c3 i) - γ+γ/4:=by
     have h1:∑ i:D N,(α_exact i+c2 i+c3 i) =
      (∑ i:D N,Rlg (scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)))/Rlg H) -
      (∑ _i:D N,(γ/(N:U)))+(∑ _i:D N,(γ/(4*(N:U))))+∑ i:D N,(c2 i+c3 i):=by
      sp[α_exact,sAd,sum_sub_distrib];rg
     rw[h1,<- sum_div,k1]
     sp[sCn,cUv,Fcf,nsmul_eq_mul]
     rw[mul_div_cancel₀ γ h8.ne',show (N:U)*(γ/(4*(N:U)))=γ/4 by field_simp[h8.ne']];rg
    ll
   have h6:g0∈b6:=by
    rw[mFl];rf ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i=>mem_Icc.mpr (aLm (d6 i)),
     mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i=>mem_Icc.mpr (aLm (d5 i)),
      Fintype.mem_piFinset.mpr fun i=>mem_Icc.mpr (aLm (d4 i))⟩⟩,
     fun i=>by rw[abs_le];ds[g0,b0,b4];cs <;> la[aLm (hα_bd i),aLm (c5 i)],
     fun i=>by rw[abs_le];ds[g0,b0,b4,b1];cs <;> la[aLm (hc2 i),aLm (c4 i)],
     fun i=>by rw[abs_le];ds[g0,b0,b4,b1];cs <;> la[aLm (hc3 i),aLm (c1 i)],?_⟩
    have h1:∑ i:D N,(b0 q1 i+b0 q2 i+b0 q3 i)<=∑ i:D N,((α_exact i+c2 i+c3 i)+6*b8):=
     sLl fun i _=>by ds[b0];la[(aLm (c5 i)).1,(aLm (c4 i)).1,(aLm (c1 i)).1]
    sp[sAd,sCn,cUv,Fcf,nsmul_eq_mul] at h1;have h6N:(N:U)*(6*b8)=γ/4:=by ds[b8];field_simp[h8.ne'];rg
    ds[g0] at *;sp[sAd] at *;ll
   let b2:D N->D N->Z:=fun j=>B_br.mulVec (v' j);let b5:D (N-1)->D N->Z:=fun r=>b2 ⟨r.1,bo⟩
   have:Nonempty (D N):=⟨⟨0,bo⟩⟩
   have j4:LIn U (fun j=>iR (v' j)):=by
    have e8:Spn U (Set.range (fun j=>iR (v' j)))=⊤:=by
     have h1:∀ f:D N->D N->U,Set.range f=f '' {s:D N | s.1<N}:=fun f=>by ext z;simp[Fin.is_lt]
     rw[h1,c6 N,<- h1];ex hv_li.span_eq_top_of_card_eq_finrank (by sm)
    ex linearIndependent_of_top_le_span_of_card_le_finrank e8.ge (by sm)
   have k0:LIn U (fun j=>iR (b2 j)):=by
    let BR:V (D N) (D N) U:=B_br.map (Ic:Z->U);have g3:BR.det≠0:=by rw[show BR.det=(B_br.det:U) from ((Int.castRingHom U).map_det B_br).symm];ex Icz hB_det
    have g7:=j4.map' BR.mulVecLin (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det BR).mpr (iUm g3))));rwa [show (⇑BR.mulVecLin ∘ fun j=>iR (v' j))=(fun j=>iR (b2 j)) by funext j;ext i;simp[Matrix.mulVec,dotProduct,BR,b2,SubspaceND.intToReal]] at g7
   have f3:wedgeNormal hN b5≠0:=Q19 hN b2 k0;obtain ⟨u,e3,d7,c8,d3⟩:=Q33 (wedgeNormal hN b5) f3;have f6:∀ r:D (N-1),∑ i:D N,u i*b5 r i=0:=fun r=>
    (mul_eq_zero.mp (by rw[mul_sum,sCg rfl fun i _=>show (e3:Z)*(u i*b5 r i)=wedgeNormal hN b5 i*b5 r i by rw[d3 i];rg,wedgeNormal_orthogonal hN b5 r])).resolve_left (Nat.cast_ne_zero.mpr d7.ne')
   have j6:∀ (r:D (N-1)) (i:D N),|((MmV Linf (b5 r)) i:U)|<=H^(b0 q1 i):=fun r i=>by
    let j:D N:=⟨r.1,bo⟩;rw[hM_scale (v' j) i];have hρμ:ρ j*μ j<=(a2*a5)^((1:U)/(N:U))*|M_br.det| ^ ((1:U)/(N:U))*H^(-γ/(N:U)):=by
     rw[hρμ_eq j r.2];have hb:(∏ t:D N,μ t)*(μ ⟨N-2,bo⟩/μ ⟨N-1,bo⟩)<=(a2*a5)*|M_br.det| * H^(-γ):=
      (Mlm hμ_prod hμ_gap (div_nonneg (hμ_pos _).le (hμ_pos _).le) bp).trans (by ring_nf;rfl)
     have e9:=rLp (mN (pNn fun t _=>(hμ_pos t).le) (div_nonneg (hμ_pos _).le (hμ_pos _).le)) hb (show (0:U)<=(1:U)/(N:U) by pp)
     rw[mul_rpow (mN (mN a6.le a8.le) h5.le) bp,
      mul_rpow (mN a6.le a8.le) h5.le,<- rMl b7.le,show (-γ)*((1:U)/(N:U))=-γ/(N:U) by rg] at e9
     ex e9
    have j3:|(M_br.mulVec (iR (v' j))) i|<=(ρ (τ.symm i))⁻¹*(c0*|M_br.det| ^ ((1:U)/(N:U))*H^(-γ/(N:U))):=by
     rw[<- div_eq_inv_mul,le_div_iff₀' (hρ_pos (τ.symm i))];ex (by simpa using d2 j (τ.symm i):ρ (τ.symm i)*|(M_br.mulVec (iR (v' j))) i|<=(3:U)^(j:W)*(ρ j*μ j)).trans
      ((Mlm (pow_le_pow_right₀ (by nn) (le_of_lt j.2)) hρμ (mP (hρ_pos j) (hμ_pos j)).le bp).trans (by ds[c0];ring_nf;rfl))
    have f8:0<scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)):=mP (mP (hscale i).1 (iPm (hρ_pos _))) bp;have g9:scale i*|(M_br.mulVec (iR (v' j))) i|<=H^(α_exact i):=by
     rw[show H^(α_exact i)=(scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)))*H^(-γ/(N:U))*H^(γ/(4*(N:U))) by
      dsimp[α_exact];rw[rAd b7,Real.rpow_sub b7,rDf b7,mul_div_cancel₀ _ h9.ne',exp_log f8,div_eq_mul_inv,<- rNg b7.le,neg_div]]
     ex (Mml j3 (hscale i).1.le).trans (by
      rw[show scale i*((ρ (τ.symm i))⁻¹*(c0*|M_br.det| ^ ((1:U)/(N:U))*H^(-γ/(N:U)))) =
       (scale i*(ρ (τ.symm i))⁻¹*|M_br.det| ^ ((1:U)/(N:U)))*H^(-γ/(N:U))*c0 by rg]
      ex Mml k2 bp)
    ex g9.trans (rLe d0.le (by ds[b0];la[(aLm (c5 i)).2]))
   have j2:¬ H<=e6 ⟨g0,h6⟩:=by
    have h1:=(lMr 0 (e6 ⟨g0,h6⟩)).trans (single_le_sum (fun g _=>lMl 0 (e6 g)) (mAt _ ⟨g0,h6⟩));ll
   obtain ⟨a,d8,ha_orth_v'⟩:=(c9 ⟨g0,h6⟩ H u b5 c8 f6 f3 j6
    (fun r i=>(h2_bd (v' ⟨r.1,bo⟩) i).trans (rLe d0.le (by ds[b0];la[(aLm (c4 i)).2])))
    (fun r i=>(h3_bd (v' ⟨r.1,bo⟩) i).trans (rLe d0.le (by ds[b0];la[(aLm (c1 i)).2])))).resolve_right j2
   rf ⟨a,mem_biUnion.mpr ⟨⟨g0,h6⟩,mAt _ _,d8⟩,fun j=>?_⟩;have j7:iR (v ⟨j.1,bo⟩)∈Spn U ((fun t=>iR (v' t)) '' {s:D N | s.1<N-1}):=by
    rw[c6 (N-1)];ex sSp ⟨⟨j.1,bo⟩,j.2,rfl⟩
   let φ:(D N->U) →ₗ[U] U:=
    { toFun:=fun z=>∑ i:D N,(a i:U)*(((B_br.map (Ic:Z->U)).mulVec z) i)
      map_add':=fun x y=>by simp[mulVec_add,mul_add,sAd]
      map_smul':=fun c x=>by sp[Msm,pSa,sEm,RingHom.id_apply,mul_sum];ex sCg rfl fun _ _=>by ring }
   have f4:∀ w:D N->Z,φ (iR w)=((∑ i:D N,a i*(B_br.mulVec w) i:Z):U):=fun w=>by
    spM[φ,LinearMap.coe_mk,AddHom.coe_mk,SubspaceND.intToReal,map_apply];pc;rfl
   have g8:Spn U ((fun t=>iR (v' t)) '' {s:D N | s.1<N-1})<=LinearMap.ker φ:=by
    rw[span_le];rintro _ ⟨t,ht,rfl⟩;rw[SetLike.mem_coe,LinearMap.mem_ker,f4];have h0:∑ i:D N,a i*(B_br.mulVec (v' t)) i=0:=by
     simpa[b5,b2,show (⟨t.1,bo⟩:D N)=t from Fin.ext rfl] using ha_orth_v' ⟨t.1,ht⟩
    rw[h0,Ic0]
   have hφ0:=LinearMap.mem_ker.mp (g8 j7);rw[f4] at hφ0;ex Int.cast_eq_zero.mp hφ0
end DavenportCore
namespace S0334EndToEnd
open SubspaceND SubspaceND.GeometryOfNumbers SubspaceND.BranchDispatcher
open GridToBranch
open DavenportCore
open S0334IntermediateBranch
open Mod7ND
lemma Q8 {ι:Type*} [Fintype ι] [DecidableEq ι] {R:Type*} [CommRing R] (M:V ι ι Z):(M.map (Ic:Z->R)).det=(M.det:R):=by
 change (M.map (IcR R)).det=IcR R M.det;ex ((IcR R).map_det M).symm
lemma Q49 {n:W} (M:V (D n) (D n) ℚ):(M.map (Rc:ℚ->U)).det=(M.det:U):=by
 change (M.map (Rat.castHom U)).det=Rat.castHom U M.det;ex ((Rat.castHom U).map_det M).symm
lemma Q59 {n:W} {R:Type*} [CommRing R] (A B:V (D n) (D n) Z):(A*B).map (Ic:Z->R)=A.map (Ic:Z->R)*B.map (Ic:Z->R):=by
 change (A*B).map (IcR R)=A.map (IcR R)*B.map (IcR R);ex Matrix.map_mul
lemma Q9 {n:W} {R:Type*} [CommRing R] (r:W) (A:V (D n) (D n) Z):cM r (A.map (Ic:Z->R))=(cM r A).map (Ic:Z->R):=by
 change cM r (A.map (IcR R))=(cM r A).map (IcR R);ex compoundMatrix_map r (IcR R) A
lemma Q57 {p k:W} (hp:p.Prime) {z:Z} (a0:(p:Z)^k ∣ z):A.X4 p z<=(p:U)^(-(k:Z)):=by
 unfold A.X4
 by_cases hz:z=0
 . sp[hz,↓reduceIte]
   have h1:(0:U)<(p:U):=by em hp.pos
   pp
 . sp[hz,↓reduceIte]
   have h0:p^k ∣ z.natAbs:=by
    have h:=Int.natAbs_dvd_natAbs.mpr a0;simpa[Int.natAbs_pow] using h
   have a2:k<=(pE z p):=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mp h0
   rw[zNg,zNg,zpow_natCast,zpow_natCast];have a1:(1:U)<=(p:U):=by em hp.one_lt.le
   have h1:(0:U)<(p:U)^k:=by
    have:(0:U)<(p:U):=by em hp.pos
    pp
   ex inv_anti₀ h1 (pow_le_pow_right₀ a1 a2)
lemma Q20 {p:W} (hp:2<=p) {H:U} (hH:2<=H) (k:W):H^(-((k:U)*Rlg (p:U)/Rlg H))=(p:U)^(-(k:Z)):=by
 have a0:(1:U)<H:=by ll
 have h0:0<H:=by ll
 have h2:0<Rlg H:=lP a0;have h1:(0:U)<(p:U):=by em (show 0<p by om)
 rw[rDf h0];have h3:Rlg H*(-((k:U)*Rlg (p:U)/Rlg H)) =
  -((k:U)*Rlg (p:U)):=by
  field_simp[h2.ne']
 rw[h3,Real.exp_neg,zNg,zpow_natCast];c1;rw[<- lW,exp_log (pow_pos h1 k)]
lemma Q23 (K:U):∃ E:U,0<=E/\∀ H:U,(2:U)<=H->K<=H^E:=by
 let M:U:=max 1 K;have a0:1<=M:=lMl 1 K;have a1:K<=M:=lMr 1 K;have h0:0<Rlg 2:=lP (by nn)
 let E:U:=Rlg M/Rlg 2;have hE:0<=E:=div_nonneg (log_nonneg a0) h0.le;rf ⟨E,hE,fun H hH=>?_⟩;have a2:(2:U)^E=M:=by
  rw[rDf (by nn:(0:U)<2)]
  have h1:Rlg 2*E=Rlg M:=by
   ds[E];field_simp[h0.ne']
  rw[h1,exp_log bl]
 calc K<=M:=a1
  _=(2:U)^E:=a2.symm
  _<=H^E:=rLp (by nn) hH hE
lemma Q34 {K:U} (hK:0<K):∃ E:U,0<=E/\∀ H:U,(2:U)<=H->H^(-E)<=K:=by
 obtain ⟨E,hE,a0⟩:=Q23 K⁻¹;rf ⟨E,hE,fun H hH=>?_⟩;have h0:0<H:=by ll
 have h1:=a0 H hH;rw[rNg h0.le];have h2:=inv_anti₀ (iPm hK) h1;rwa [inv_inv] at h2
def Q11 {n:ℕ} (a:Fin n->ℤ):(Fin n->ℚ) →ₗ[ℚ] ℚ where
 toFun x:=∑ i:D n,(a i:ℚ)*x i
 map_add' x y:=by simp[mul_add,sAd]
 map_smul' c x:=by
  sp[pSa,sEm,RingHom.id_apply,mul_sum]
  rf sCg rfl fun i _=>by rg
lemma Q46 {n:W} {a:D n->Z} (ha:a≠0):Q11 a≠0:=by
 intro h0;have a2:∃ i:D n,a i≠0:=by
  bc h;push Not at h;ex ha (funext h)
 obtain ⟨i0,a1⟩:=a2;have a0:=LinearMap.congr_fun h0 (Pi.single i0 (1:ℚ));sp[Q11,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply] at a0;rw[sum_eq_single i0] at a0
 . sp[Pi.single_eq_same,mul_one] at a0
   ex a1 (Int.cast_eq_zero.mp a0)
 . intro i _ hi
   simp[Pi.single_eq_of_ne hi]
 . intro h;ex absurd (mUv i0) h
lemma Q31 {n:W} (a x:D n->Z):Q11 a (iQ x)=((∑ i:D n,a i*x i:Z):ℚ):=by
 simp[Q11,SubspaceND.intToRat]
lemma Q45 {n:W} (hn:2<=n) (a0:U):∃ F:O ((D n->ℚ) →ₗ[ℚ] ℚ),(∀ φ∈F,φ≠0)/\∀ x:D n->Z,x≠0->(vH x:U)<=a0->∃ φ∈F,φ (iQ x)=0:=by
 classical
 let H0:W:=Nat.ceil (max 0 a0);obtain ⟨Hs,a2,a1⟩:=finite_hyperplanes_of_bounded_height hn H0;rf ⟨Hs.image Q11,?_,?_⟩
 . intro φ hφ
   obtain ⟨a,ha,rfl⟩:=mem_image.mp hφ;ex Q46 (a2 a ha)
 . intro x hx_ne hx_le
   have h0:vH x<=H0:=by
    have h1:(vH x:U)<=(H0:U):=
     hx_le.trans ((lMr 0 a0).trans (Nat.le_ceil _))
    em h1
   obtain ⟨a,ha,a3⟩:=a1 x hx_ne h0;rf ⟨Q11 a,mem_image_of_mem Q11 ha,?_⟩;rw[Q31,a3,Ic0]
lemma Q40 {N:W} (hN:1<=N) {Linf a1:V (D N) (D N) Z} {a7:V (D N) (D N) U} {a2:D N->U} {H a0:U} (a6:Linf.det≠0) (hB:a1.det≠0) (hH:0<H) (a3:∀ i,0<a2 i/\a2 i<=H^a0) (a8:∀ (z:D N->Z) (i:D N), |((MmV Linf (a1.mulVec z)) i:U)|=a2 i*|(a7.mulVec (iR z)) i|) {v:D N->D N->Z} {μ:D N->U} (a4:LIn U (fun j=>iR (v j))) (a5:∀ j i,|(a7.mulVec (iR (v j))) i|<=μ j):H^(-a0)<=μ ⟨0,bo⟩:=by
 have h7:v ⟨0,bo⟩≠0:=by
  intro h0;have h1:=a4.ne_zero ⟨0,bo⟩;ex h1 (by ext j;simp[SubspaceND.intToReal,h0])
 have h5:(Linf*a1).det≠0:=by
  rw[Mdm];ex mul_ne_zero a6 hB
 have h6:MmV Linf (a1.mulVec (v ⟨0,bo⟩))≠0:=by
  intro h0;have hq:((Linf*a1).map (Ic:Z->ℚ)).mulVec (iQ (v ⟨0,bo⟩))=0:=by
   ext i;have hi:=congrFun h0 i;have b4:(Linf*a1).mulVec (v ⟨0,bo⟩)=0:=by
    rw[<- Mmv];ex h0
   have a9:=congrFun b4 i;spM[map_apply,SubspaceND.intToRat,Pi.zero_apply] at a9 ⊢
   em a9
  have h8:((Linf*a1).map (Ic:Z->ℚ)).det≠0:=by
   rw[Q8];ex Icz h5
  have b5:=nonsing_inv_mul _ (iUm h8);have b3:iQ (v ⟨0,bo⟩)=0:=by
   calc iQ (v ⟨0,bo⟩)
    = (1:V (D N) (D N) ℚ).mulVec (iQ (v ⟨0,bo⟩)):=by sm
    _=(((Linf*a1).map (Ic:Z->ℚ))⁻¹ *
     ((Linf*a1).map (Ic:Z->ℚ))).mulVec (iQ (v ⟨0,bo⟩)):=by
     rw[b5]
    _=0:=by rw[<- Mmv,hq,mulVec_zero]
  ap h7;ext i;ex Int.cast_eq_zero.mp (congrFun b3 i)
 have b1:∃ i:D N,MmV Linf (a1.mulVec (v ⟨0,bo⟩)) i≠0:=by
  bc h;push Not at h;ex h6 (funext h)
 obtain ⟨i0,b0⟩:=b1;have h1:(1:U)<=|((MmV Linf (a1.mulVec (v ⟨0,bo⟩))) i0:U)|:=by
  have hz:(1:Z)<=|MmV Linf (a1.mulVec (v ⟨0,bo⟩)) i0|:=Int.one_le_abs b0;em hz
 have h2:|((MmV Linf (a1.mulVec (v ⟨0,bo⟩))) i0:U)| <=
  H^a0*μ ⟨0,bo⟩:=by
  rw[a8 (v ⟨0,bo⟩) i0];have b2:=a5 ⟨0,bo⟩ i0;ex Mlm (a3 i0).2 b2 (aNn _) (rPs hH a0).le
 have h3:(1:U)<=H^a0*μ ⟨0,bo⟩:=h1.trans h2;rw[rNg hH.le];have h9:0<H^a0:=rPs hH a0;have h4:=Mml h3 (iPm h9).le;rw[mul_one,<- mul_assoc,inv_mul_cancel₀ h9.ne',one_mul] at h4;ex h4
lemma Q48 (C:PG):∃ E_w:U,0<=E_w/\∀ (s:Q2 C) (i:D C.n),0<Q32 C s i/\(vH s.1:U)^(-E_w)<=Q32 C s i/\Q32 C s i<=(vH s.1:U)^E_w:=by
 have h2:0<C.n:=by have:=C.hn;om
 let E_w:U:=univ.sup' ⟨⟨0,h2⟩,mUv _⟩
  (fun i:D C.n=>|(C.qInf i:U)*C.step+C.step|)+1
 have h3:0<=E_w:=by
  have h0:0<=|(C.qInf ⟨0,h2⟩:U)*C.step+C.step|:=aNn _;have h1:=le_sup' (f:=fun i:D C.n=>|(C.qInf i:U)*C.step+C.step|)
   (mUv ⟨0,h2⟩)
  ll
 rf ⟨E_w,h3,fun s i=>?_⟩;have hH2:(2:U)<=(vH s.1:U):=(Q12 C s).2.2.2.2.2.2.2.2.2.2.2.2.1;have a0:(1:U)<=(vH s.1:U):=by ll
 have h4:(0:U)<(vH s.1:U):=by ll
 have h5:|(C.qInf i:U)*C.step+C.step|<=E_w:=by
  have h1:=le_sup' (f:=fun j:D C.n=>|(C.qInf j:U)*C.step+C.step|)
   (mUv i)
  ll
 have a1:-E_w<=-((C.qInf i:U)*C.step+C.step):=by
  have:=(aLm h5).2;ll
 have a2:-((C.qInf i:U)*C.step+C.step)<=E_w:=by
  have:=(aLm h5).1;ll
 unfold Q32;ex ⟨rPs h4 _,
  rLe a0 a1,
  rLe a0 a2⟩
lemma Q5 (C:PG) (s:Q2 C) (i:D C.n):0<=Q0 2 C.L2 s.1 i/\Q0 2 C.L2 s.1 i<=2/\0<=Q0 3 C.L3 s.1 i/\Q0 3 C.L3 s.1 i<=2:=by
 have h0:=Q12 C s;have a0:(2:U)<=(vH s.1:U):=h0.2.2.2.2.2.2.2.2.2.2.2.2.1;have h1:(Q1 C.L2:U)<=(vH s.1:U):=h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have h4:(Q1 C.L3:U)<=(vH s.1:U):=h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2;have h2:=Q10 2 bo C.L2 s.1 i a0 h1 (s.2.2.2.2.1 i);have h3:=Q10 3 bo C.L3 s.1 i a0 h4 (s.2.2.2.2.2.1 i);ex ⟨h2.1,h2.2,h3.1,h3.2⟩
lemma Q17 {ι:Type*} [DecidableEq ι] (s:O ι) (f g:ι->U) (hf:∀ i∈s,0<=f i) (hfg:∀ i∈s,f i<=g i):∏ i∈s,f i<=∏ i∈s,g i:=by
 induction s using Finset.induction_on with
 | empty=>sm
 | insert a s ha ih=>
  rw[prod_insert ha,prod_insert ha];have a3:=hf a (Finset.mem_insert_self a s);have a0:=hfg a (Finset.mem_insert_self a s);have a2:0<=∏ i∈s,f i:=
   pNn fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have a1:=ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
   (fun i hi=>hfg i (Finset.mem_insert_of_mem hi))
  ex Mlm a0 a1 a2 (a3.trans a0)
set_option maxHeartbeats 400000 in
lemma Q52 {n p:W} (hp:2<=p) {L:V (D n) (D n) Z} {x:D n->Z} {H:U} (hH2:(2:U)<=H) (a0:H=(vH x:U)) (hbd:∀ i:D n,Q0 p L x i<=2):(p:U)^(∑ i:D n,((pE (MmV L x i) p)))<=H^(2*(n:U)):=by
 have h0:0<H:=by ll
 rw[<- pPq];have a1:∀ i∈(univ:O (D n)),
  (p:U)^((pE (MmV L x i) p))<=H^(2:U):=by
  intro i _;have a2:=Q20 (p:=p) hp hH2 ((pE (MmV L x i) p));have h1:(p:U)^((pE (MmV L x i) p))=H^(Q0 p L x i):=by
   have:=congrArg Inv.inv a2
   rw[rNg h0.le,inv_inv,zNg,zpow_natCast,inv_inv] at this;simpa[Q0,a0] using this.symm
  rw[h1];ex rLe bl (hbd i)
 calc ∏ i:D n,(p:U)^((pE (MmV L x i) p))
  <= ∏ _i:D n,H^(2:U):=Q17 _ _ _ (fun _ _=>by pp) a1
  _=(H^(2:U))^n:=by rw[pCn,cUv,Fcf]
  _=H^(2*(n:U)):=by rw[<- rNc,<- rMl h0.le]
lemma Q51 {n p:W} (hp:2<=p) {L:V (D n) (D n) Z} {x:D n->Z} {H:U} (hH2:(2:U)<=H) (a0:H=(vH x:U)):H^(-(∑ i:D n,Q0 p L x i))=((p:U)^(∑ i:D n,((pE (MmV L x i) p))))⁻¹:=by
 have h0:0<H:=by ll
 rw[<- sNg,rpow_sum_of_pos h0,<- pPq,
  <- prod_inv_distrib]
 rf prod_congr rfl fun i _=>?_
 have:=Q20 (p:=p) hp hH2 ((pE (MmV L x i) p))
 rw[zNg,zpow_natCast] at this;simpa[Q0,a0] using this
lemma Q42 (C:PG) (s:Q2 C)
 {E_w E_Linf_hi E_L23_lo:U} (hELhi_nn:0<=E_Linf_hi) (hEL23_nn:0<=E_L23_lo)
 (hEw:∀ i,0<Q32 C s i/\(vH s.1:U)^(-E_w)<=Q32 C s i/\Q32 C s i<=(vH s.1:U)^E_w)
 (hELhi:|(C.Linf.det:U)|<=(vH s.1:U)^E_Linf_hi)
 (hEL23:(vH s.1:U)^(-E_L23_lo)<=|(C.Linf.det:U)|/(|(C.L2.det:U)| * |(C.L3.det:U)|)) :
 let H:U:=(vH s.1:U);let E_det:U:=(C.n:U)*E_w+E_Linf_hi+E_L23_lo+4*(C.n:U)
 (2:U)^(∑ i:D C.n,Q53 C s i)<=H^(2*(C.n:U)) /\
 (3:U)^(∑ i:D C.n,Q15 C s i)<=H^(2*(C.n:U)) /\
 H^(-E_det)<=|(Q38 C s).det|/\|(Q38 C s).det|<=H^E_det /\
 (∏ i:D C.n,(Q32 C s i)⁻¹)*|(Q38 C s).det| *
  (((2:U)^(∑ i:D C.n,Q53 C s i))⁻¹*((3:U)^(∑ i:D C.n,Q15 C s i))⁻¹)<=|(C.Linf.det:U)|:=by
 obtain ⟨_,_,_,_,_,_,_,_,_,a0,a1,a3,a5,_,_,_⟩:=Q12 C s;set H:U:=(vH s.1:U);set E_det:U:=(C.n:U)*E_w+E_Linf_hi+E_L23_lo+4*(C.n:U);have a2:0<H:=by ll
 have a7:(2:U)^(∑ i:D C.n,Q53 C s i)<=H^(2*(C.n:U)):=by simpa[Q53] using Q52 (p:=2) bo a5 rfl (L:=C.L2) fun i=>(Q5 C s i).2.1
 have a6:(3:U)^(∑ i:D C.n,Q15 C s i)<=H^(2*(C.n:U)):=by simpa[Q15] using Q52 (p:=3) bo a5 rfl (L:=C.L3) fun i=>(Q5 C s i).2.2.2
 rf ⟨a7,a6,?_,?_,?_⟩
 . rw[a0]
   have a4:H^(-((C.n:U)*E_w))<=∏ i:D C.n,Q32 C s i:=by
    rw[show H^(-((C.n:U)*E_w))=∏ _i:D C.n,H^(-E_w) by rw[pCn,cUv,Fcf,<- rNc,<- rMl a2.le];c1;rg]
    ex Q17 _ _ _ (fun _ _=>by pp) (fun i _=>(hEw i).2.1)
   have a9:H^(-E_L23_lo)<=|(C.Linf.det:U)| * |((Q27 C s).det:U)|:=by
    have hd:0 < |(C.L2.det:U)| * |(C.L3.det:U)|:=mP (aPm (Icz C.hL2)) (aPm (Icz C.hL3));have h4:=Mml ((div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nn)) (one_le_pow₀ (by nn))) hd.le).trans a3) (aNn (C.Linf.det:U))
    rw[<- mul_div_assoc,mul_one] at h4;ex hEL23.trans h4
   have h0:H^(-E_det)<=H^(-(C.n*E_w)+-E_L23_lo):=rLe bl (by ds[E_det];la[show (0:U)<=(C.n:U) by pp])
   ex h0.trans
    (by rw[rAd a2,mul_assoc];ex Mlm a4 a9 bp (pNn fun i _=>(hEw i).1.le))
 . rw[a0]
   have a4:∏ i:D C.n,Q32 C s i<=H^((C.n:U)*E_w):=by
    rw[show H^((C.n:U)*E_w)=∏ _i:D C.n,H^E_w by rw[pCn,cUv,Fcf,<- rNc,<- rMl a2.le];c1;rg]
    ex Q17 _ _ _ (fun i _=>(hEw i).1.le) (fun i _=>(hEw i).2.2)
   have b0:|((Q27 C s).det:U)|<=H^(4*(C.n:U)):=
    a1.trans ((Mlm a7 a6 bp bp).trans (by rw[<- rAd a2];c1;ring_nf;rfl))
   have h1:=Mlm (Mlm a4 hELhi (aNn _) bp) b0 (aNn _) bp;rw[<- rAd a2,<- rAd a2] at h1;ex h1.trans (rLe bl (by ds[E_det];ll))
 . have a8:(∏ i:D C.n,(Q32 C s i)⁻¹)*(∏ i:D C.n,Q32 C s i)=1:=by
    rw[<- pMd];ex prod_eq_one fun i _=>inv_mul_cancel₀ (hEw i).1.ne'
   rw[a0,<- mul_assoc (∏ i:D C.n,(Q32 C s i)⁻¹),<- mul_assoc (∏ i:D C.n,(Q32 C s i)⁻¹),a8,one_mul,mul_assoc];have h2:0<(2:U)^(∑ i:D C.n,Q53 C s i)*(3:U)^(∑ i:D C.n,Q15 C s i):=by pp
   have h3:|((Q27 C s).det:U)| * (((2:U)^(∑ i:D C.n,Q53 C s i))⁻¹*((3:U)^(∑ i:D C.n,Q15 C s i))⁻¹)<=1:=by
    rw[<- mul_inv];have h1:=Mmr a1 (iPm h2).le;rwa [mul_inv_cancel₀ h2.ne'] at h1
   simpa using Mml h3 (aNn |(C.Linf.det:U)|)
lemma Q43 {r:W} (A:V (D r) (D r) Z) (d:D r->Z) (hd:∀ i j,d i ∣ A i j):(∏ i:D r,d i) ∣ A.det:=by
 rw[Matrix.det_apply];rf dvd_sum fun σ _=>?_;rw[Units.smul_def,zsmul_eq_mul];rf dMr ?_ _;have h0:∏ i:D r,d i=∏ i:D r,d (σ i):=
  (Fintype.prod_equiv σ _ _ (fun _=>rfl)).symm
 rw[h0];ex Finset.prod_dvd_prod_of_dvd _ _ fun i _=>hd (σ i) i
lemma Q58 {n k:W} (hk1:1<=k) (hkn:k<n):2<=Nch n (n-k):=by
 have h1:n=(n-1)+1:=by om
 have h2:(n-1)+1-k=(n-k-1)+1:=by om
 rw[h1,h2,Nat.choose_succ_succ];have ha:1<=Nch (n-1) (n-k-1):=Nat.choose_pos bo;have hb:1<=Nch (n-1) (n-k-1).succ:=Nat.choose_pos bo;om
lemma Q44 {n r:W} (hr:1<=r) (f:D n->U):(∏ I:cB n r,∏ i∈I.1,f i)=(∏ i:D n,f i)^(Nch (n-1) (r-1)):=by
 have h1:∀ I:cB n r,(∏ i∈I.1,f i)=∏ i:D n,if i∈I.1 then f i else 1:=by
  intro I;rw[<- prod_filter];c1;ext i;sm
 simp_rw[h1];rw[prod_comm,<- prod_pow];rf prod_congr rfl fun i _=>?_;rw[<- prod_filter,pCn,card_comb_mem hr i]
lemma Q60 {n r:W} (hr:1<=r) (f:D n->U):(∑ I:cB n r,∑ i∈I.1,f i)=(Nch (n-1) (r-1):U)*∑ i:D n,f i:=by
 have h1:∀ I:cB n r,(∑ i∈I.1,f i)=∑ i:D n,if i∈I.1 then f i else 0:=by
  intro I;rw[<- sum_filter];c1;ext i;sm
 simp_rw[h1];rw[sum_comm,mul_sum];rf sCg rfl fun i _=>?_;rw[<- sum_filter,sCn,card_comb_mem hr i,nsmul_eq_mul]
lemma Q7 {n r:W} (hr:1<=r) (A:V (D n) (D n) Z) (hA:A.det≠0):(cM r A).det≠0:=by
 intro h0;have hQ:((cM r A).map (Ic:Z->ℚ)).det=0:=by
  rw[Q8,h0,Ic0]
 rw[<- Q9 r A,det_compoundMatrix hr] at hQ;have a0:(A.map (Ic:Z->ℚ)).det≠0:=by
  rw[Q8];ex Icz hA
 ex pow_ne_zero _ a0 hQ
lemma Q55 {N:W} (f:D N->U):∃ σ:Equiv.Perm (D N),Monotone (f ∘ σ):=by
 induction N with
 | zero=>ex ⟨Equiv.refl _,fun a=>Fin.elim0 a⟩
 | succ m ih=>
  obtain ⟨i0,_,a0⟩:=exists_min_image univ f Finset.univ_nonempty;let τ:Equiv.Perm (D (m+1)):=Equiv.swap 0 i0;obtain ⟨σ',hσ'⟩:=ih (fun j=>f (τ j.succ));let σL:Equiv.Perm (D (m+1)):=
   { toFun:=Fin.cases 0 (fun j=>(σ' j).succ)
     invFun:=Fin.cases 0 (fun j=>(σ'.symm j).succ)
     left_inv:=fun x=>Fin.cases (by sm) (fun j=>by sm) x
     right_inv:=fun x=>Fin.cases (by sm) (fun j=>by sm) x }
  rf ⟨τ*σL,fun a b hab=>Fin.cases (motive:=fun x=>x<=b->f (τ (σL x))<=f (τ (σL b)))
   (fun _=>by change f (τ (σL 0))<=_;simp[σL,τ];ex a0 _ (mUv _))
   (fun ja=>Fin.cases (motive:=fun y=>ja.succ<=y->f (τ (σL ja.succ))<=f (τ (σL y)))
    (fun hle=>absurd hle (not_le_of_gt (Fin.succ_pos ja)))
    (fun jb hle=>by change f (τ (σL ja.succ))<=f (τ (σL jb.succ));simp[σL];ex hσ' (Fin.succ_le_succ_iff.mp hle)) b) a hab⟩
lemma Q36 {n r N p:W} (hr:1<=r) (hp:Nat.Prime p)
 (e:cB n r ≃ D N) {L B:V (D n) (D n) Z} {x:D n->Z} {H:U}
 (hH2:(2:U)<=H) (hHeq:H=(vH x:U))
 (hbd:∀ i:D n,0<=Q0 p L x i/\Q0 p L x i<=2)
 (hdiv:∀ (i j:D n),(p:Z)^((pE (MmV L x i) p)) ∣ (L*B) i j) :
 let LC:V (D N) (D N) Z:=(cM r L).submatrix e.symm e.symm;let BC:V (D N) (D N) Z:=(cM r B).submatrix e.symm e.symm;let c:D N->U:=fun m=>-∑ i∈(e.symm m).1,Q0 p L x i
 (∀ m,|c m|<=2*(r:U)) /\
 (∀ (z:D N->Z) (m:D N),A.X4 p ((LC.mulVec (BC.mulVec z)) m)<=H^(c m)) /\
 H^(∑ m:D N,c m)=(((p:U)^(∑ i:D n,((pE (MmV L x i) p))))⁻¹)^(Nch (n-1) (r-1)):=by
 intro LC BC c;have a0:2<=p:=hp.two_le;have h0:0<H:=by ll
 rf ⟨?_,?_,?_⟩
 . intro m
   have a1:0<=∑ i∈(e.symm m).1,Q0 p L x i:=sum_nonneg fun i _=>(hbd i).1;rw[show c m=-∑ i∈(e.symm m).1,Q0 p L x i from rfl,abs_neg,abs_of_nonneg a1]
   calc ∑ i∈(e.symm m).1,Q0 p L x i<=∑ _i∈(e.symm m).1,(2:U):=sLl fun i _=>(hbd i).2
    _=2*(r:U):=by rw[sCn,(e.symm m).2,nsmul_eq_mul];rg
 . intro z m
   let I:cB n r:=e.symm m;have h4:(p:Z)^(∑ i∈I.1,(pE (MmV L x i) p)) ∣ (LC.mulVec (BC.mulVec z)) m:=by
    rw[Mmv];have h5:(LC*BC) m=fun m'=>cM r (L*B) I (e.symm m'):=by
     ext m';sp[LC,BC,Mma,Msa,I];rw[compoundMatrix_mul,Mma];ex e.symm.sum_comp (fun J=>cM r L (e.symm m) J*cM r B J (e.symm m'))
    spM[h5]
    rf dvd_sum fun m' _=>dMl ?_ _;dsimp[S0334IntermediateBranch.compoundMatrix];have h3:=Q43 _ (fun a:D r=>(p:Z)^((pE (MmV L x (cE I a)) p)))
     (fun a b=>hdiv (cE I a) (cE (e.symm m') b))
    have h6:(∏ a:D r,(p:Z)^((pE (MmV L x (cE I a)) p))) =
     (p:Z)^(∑ i∈I.1,(pE (MmV L x i) p)):=by
     rw[pPq];c1;rf sum_bij (fun (a:D r) _=>cE I a)
      (fun a _=>orderEmbOfFin_mem I.1 I.2 a) (fun a _ b _ h=>(cE I).injective h)
      (fun y hy=>⟨(I.1.orderIsoOfFin I.2).symm ⟨y,hy⟩,mUv _,
       congrArg Subtype.val ((I.1.orderIsoOfFin I.2).apply_symm_apply ⟨y,hy⟩)⟩) (fun _ _=>rfl)
    rwa [h6] at h3
   have h1:=Q57 hp h4;have h2:H^(c m)=(p:U)^(-((∑ i∈I.1,(pE (MmV L x i) p):W):Z)):=by
    have a2:c m=-(((∑ i∈I.1,(pE (MmV L x i) p):W):U)*Rlg (p:U)/Rlg H):=by
     ds[c,I,Q0];rw[hHeq,Nat.cast_sum,sum_mul,sum_div]
    rw[a2];ex Q20 (p:=p) a0 hH2 _
   rw[h2];ex h1
 . have hs:∑ m:D N,c m=-((Nch (n-1) (r-1):W):U)*∑ i:D n,Q0 p L x i:=by
    ds[c];rw[sNg,e.symm.sum_comp (fun I:cB n r=>∑ i∈I.1,Q0 p L x i),Q60 hr];rg
   rw[hs,show -((Nat.choose (n-1) (r-1):W):U)*∑ i:D n,Q0 p L x i =
    (-(∑ i:D n,Q0 p L x i))*((Nch (n-1) (r-1):W):U) by rg,
    rMl h0.le,rNc,Q51 a0 hH2 hHeq]
theorem Q37 (C:PG) (k:W) (hk1:1<=k) (hkn:k<C.n):∃ F_k:O ((D C.n->ℚ) →ₗ[ℚ] ℚ),(∀ φ∈F_k,φ≠0)/\∀ (s:Q2 C) (v:D C.n->D C.n->Z) (μ:D C.n->U),(∀ i,0 < μ i)->Monotone μ->LIn U (fun i=>iR (v i))->(∀ i,sN (Q38 C s) (v i)=μ i)->(∏ i:D C.n,μ i)<=((C.n:U)^((C.n:U)/2))*|(Q38 C s).det| -> iR (Q61 C s)∈Spn U (Set.range (fun i:{i:D C.n // i<⟨k,by have:=C.hn;om⟩}=>iR (v i))) -> μ ⟨k-1,by have:=C.hn;om⟩/μ ⟨k,by have:=C.hn;om⟩<=(Nfc C.n:U)^((1:U)/((C.n:U)*((C.n-1:W):U)))*(vH s.1:U)^(-C.delta/((C.n-1:W):U))->∃ φ∈F_k,φ (iQ s.1)=0:=by
 classical
 have hn:=C.hn;have d6:0<C.n:=by om
 let r:W:=C.n-k;have hr:1<=r:=by om
 have h9:0<r:=by om
 let N:W:=Nch C.n r;let d:W:=Nch (C.n-1) (r-1);have j5:2<=N:=Q58 hk1 hkn;have k5:Fintype.card (cB C.n r)=N:=by
  rw[Fintype.card_subtype,show (uFl (fun s:O (D C.n)=>s.card=r))=(univ:O (D C.n)).powersetCard r by ext s;simp[mem_powersetCard],card_powersetCard,cUv,Fcf]
 let e:cB C.n r ≃ D N:=Fintype.equivFinOfCardEq k5;let b1:V (D N) (D N) Z:=(cM r C.Linf).submatrix e.symm e.symm;let g6:V (D N) (D N) Z:=(cM r C.L2).submatrix e.symm e.symm;let g5:V (D N) (D N) Z:=(cM r C.L3).submatrix e.symm e.symm;have g0:b1.det≠0:=by rw[Mds];ex Q7 hr C.Linf C.hLinf
 have k3:g6.det≠0:=by rw[Mds];ex Q7 hr C.L2 C.hL2
 have k2:g5.det≠0:=by rw[Mds];ex Q7 hr C.L3 C.hL3
 obtain ⟨f1,hEw_nn,d3⟩:=Q48 C;obtain ⟨c5,c8,e7⟩:=Q23 |(C.Linf.det:U)|
 obtain ⟨d2,c9,e8⟩:=Q34
  (div_pos (aPm (Icz C.hLinf)) (mP (aPm (Icz C.hL2)) (aPm (Icz C.hL3))))
 let c0:U:=(r.factorial:U)^N*((C.n:U)^((C.n:U)/2))^d;let b6:U:=(Nfc C.n:U)^((1:U)/((C.n:U)*((C.n-1:W):U)));let b7:U:=|(C.Linf.det:U)| ^ d;let γ:U:=C.delta/((C.n-1:W):U);let a1:U:=(r:U)*f1;let b9:U:=(C.n:U)*f1+c5+d2+4*(C.n:U);let a9:U:=(d:U)*b9;have hγ:0 < γ:=div_pos C.delta_pos (by em (show 0<C.n-1 by om))
 obtain ⟨c1,d1,c7,c4⟩:=
  Q29 N j5 b1 g6 g5 g0 k3 k2 c0 b6 b7 γ a1 a1 a9 (2*(r:U))
   (mP (pow_pos (Ncp (Nat.factorial_pos r)) N) (pow_pos (rPs (by em d6) _) d))
   (rPs (Ncp (Nat.factorial_pos C.n)) _)
   (pow_pos (aPm (Icz C.hLinf)) d) hγ bp bp bp bp
 let a8:U:=(b6+1)^(1/γ);obtain ⟨d4,b8,b5⟩:=Q45 hn (max d1 a8);have m6:∀ a:{ x:D N->Z // x∈c1 },
  ∃ φ:(D C.n->ℚ) →ₗ[ℚ] ℚ,φ≠0/\∃ (J0:cB C.n r) (a6:D C.n) (hj:a6∈J0.1),
   φ=pFn h9 (fun I=>(a.1 (e I):ℚ)) J0 a6 hj:=fun a=>by
  obtain ⟨m0,g7⟩:∃ m:D N,a.1 m≠0:=by bc h;push Not at h;ex c7 a.1 a.2 (funext h)
  let J0:cB C.n r:=e.symm m0;obtain ⟨a6,hj⟩:=card_pos.mp (by rw[J0.2];om)
  let φ:=pFn h9 (fun I=>(a.1 (e I):ℚ)) J0 a6 hj;have hφ_ne:φ≠0:=fun h0=>pluckerFunctional_apply_single_ne_zero h9 (fun I=>(a.1 (e I):ℚ)) J0 a6 hj
   (by sp[J0,eAs];ex Icz g7) (show φ (Pi.single a6 1)=0 by rw[h0];rfl)
  ex ⟨φ,hφ_ne,J0,a6,hj,rfl⟩
 choose b2 b4 b0 using m6;rf ⟨d4 ∪ c1.attach.image b2,fun φ hφ=>by
  rcases mem_union.mp hφ with hs | hl
  . ex b8 φ hs
  . obtain ⟨a,_,rfl⟩:=mem_image.mp hl;ex b4 a,?_⟩
 intro s v μ hμ_pos hμ_mono hv_li hv_norm hμ_prod hy_span hgap;set H:U:=(vH s.1:U)
 by_cases hH_le:H<=max d1 a8
 . obtain ⟨φ,hφ_mem,hφ_zero⟩:=b5 s.1 s.2.1 hH_le
   ex ⟨φ,Finset.mem_union_left _ hφ_mem,hφ_zero⟩
 . have hH_gt_max:d1<H:=lOl (lMl _ _) (lt_of_not_ge hH_le)
   have h7:a8<H:=lOl (lMr _ _) (lt_of_not_ge hH_le);obtain ⟨d0,j8,_,e3,_,_,_,f2,d9,_,_,_,e6,_,_,_⟩:=Q12 C s;have c6:0<H:=by ll
   let b3:V (D N) (D N) Z:=(cM r (Q27 C s)).submatrix e.symm e.symm;let a7:V (D N) (D N) U:=(cM r (Q38 C s)).submatrix e.symm e.symm;have g4:b3.det≠0:=by rw[Mds];ex Q7 hr (Q27 C s) d0.ne'
   have h4:|a7.det|=|(Q38 C s).det| ^ d:=by rw[Mds,abs_det_compoundMatrix hr]
   have m5:a7.det≠0:=fun h0=>pow_ne_zero d (abs_ne_zero.mpr e3) (by rw[<- h4,h0,abs_zero])
   let a5:D N->U:=fun m=>∏ i∈(e.symm m).1,(Q32 C s i)⁻¹;let c2:D N->U:=fun m=>-∑ i∈(e.symm m).1,Q0 2 C.L2 s.1 i;let c3:D N->U:=fun m=>-∑ i∈(e.symm m).1,Q0 3 C.L3 s.1 i;have h5:∀ m,0<a5 m/\H^(-a1)<=a5 m/\a5 m<=H^a1:=fun m=>by
    rf ⟨prod_pos fun i _=>iPm (d3 s i).1,?_,?_⟩
    . rw[show H^(-a1)=∏ _i∈(e.symm m).1,H^(-f1) by rw[pCn,(e.symm m).2,<- rNc,<- rMl c6.le];c1;ds[a1];rg]
      ex Q17 _ _ _ (fun _ _=>by pp) fun i _=>by rw[rNg c6.le];ex inv_anti₀ (d3 s i).1 (d3 s i).2.2
    . rw[show H^a1=∏ _i∈(e.symm m).1,H^f1 by rw[pCn,(e.symm m).2,<- rNc,<- rMl c6.le];c1;ds[a1];rg]
      ex Q17 _ _ _ (fun i _=>(iPm (d3 s i).1).le) fun i _=>by
       have h1:=inv_anti₀ (rPs c6 (-f1)) (d3 s i).2.1;rwa [rNg c6.le,inv_inv] at h1
   have f4:∀ (z:D N->Z) (m:D N),|((b1.mulVec (b3.mulVec z)) m:U)|=a5 m*|(a7.mulVec (iR z)) m|:=fun z m=>by
    have k7:a7=Mdg (fun m'=>∏ i∈(e.symm m').1,Q32 C s i)*(b1.map (Ic:Z->U))*(b3.map (Ic:Z->U)):=by
     ext m1 m2;have j1:cM r (Q38 C s)=Mdg (fun I:cB C.n r=>∏ i∈I.1,Q32 C s i) *
      ((cM r C.Linf).map (Ic:Z->U))*((cM r (Q27 C s)).map (Ic:Z->U)):=by
      rw[f2,compoundMatrix_mul,compoundMatrix_mul,compoundMatrix_diagonal,Q9,Q9]
     sp[a7,b1,b3,Msa];rw[congrFun (congrFun j1 (e.symm m1)) (e.symm m2)]
     sp[Mma,diagonal_apply,map_apply,Msa,ite_mul,zero_mul,sum_ite_eq,mUv,↓reduceIte]
     ex (e.symm.sum_comp _).symm
    have j6:(a7.mulVec (iR z)) m=(∏ i∈(e.symm m).1,Q32 C s i)*((b1.mulVec (b3.mulVec z)) m:U):=by
     rw[k7,Matrix.mul_assoc,<- Mmv,Matrix.mulVec_diagonal];c1;rw[<- Mmv];rw[show (b3.map (Ic:Z->U)).mulVec (iR z)=iR (b3.mulVec z) by ext j;simp[Matrix.mulVec,dotProduct,SubspaceND.intToReal]]
     simp[Matrix.mulVec,dotProduct,SubspaceND.intToReal]
    rw[j6,abs_mul,abs_of_pos (prod_pos fun i _=>(d3 s i).1)];ds[a5];rw[<- mul_assoc,<- pMd,prod_eq_one fun i _=>inv_mul_cancel₀ (d3 s i).1.ne',one_mul]
   have g2:∀ (i j:D C.n),(2:Z)^(Q53 C s i) ∣ (C.L2*Q27 C s) i j/\(3:Z)^(Q15 C s i) ∣ (C.L3*Q27 C s) i j:=fun i j=>by
    have h1:=((d9 _).mpr ⟨Pi.single j 1,rfl⟩) i;have h2:(C.L2.mulVec ((Q27 C s).mulVec (Pi.single j 1))) i=(C.L2*Q27 C s) i j:=by rw[Mmv];simp[Matrix.mulVec,dotProduct,Pi.single_apply]
    have h3:(C.L3.mulVec ((Q27 C s).mulVec (Pi.single j 1))) i=(C.L3*Q27 C s) i j:=by rw[Mmv];simp[Matrix.mulVec,dotProduct,Pi.single_apply]
    ex ⟨h2 ▸ h1.1,h3 ▸ h1.2⟩
   obtain ⟨d8,j3,f0⟩:=Q36 hr Nat.prime_two e e6 rfl (fun i=>⟨(Q5 C s i).1,(Q5 C s i).2.1⟩) (fun i j=>(g2 i j).1);obtain ⟨d7,j2,e9⟩:=Q36 hr Nat.prime_three e e6 rfl (fun i=>⟨(Q5 C s i).2.2.1,(Q5 C s i).2.2.2⟩) (fun i j=>(g2 i j).2);obtain ⟨_,_,e4,e5,e2⟩:=Q42 C s c8 c9 (d3 s) (e7 H e6) (e8 H e6);have l5:H^(-a9)<=|a7.det|:=by
    rw[h4,show H^(-a9)=(H^(-b9))^d by rw[<- rNc,<- rMl c6.le];c1;ds[a9];rg]
    ex pLp bp e4 d
   have l6:|a7.det|<=H^a9:=by
    rw[h4,show H^a9=(H^b9)^d by rw[<- rNc,<- rMl c6.le];c1;ds[a9];rg]
    ex pLp (aNn _) e5 d
   have l2:(∏ m:D N,a5 m)*|a7.det| * H^(∑ m:D N,(c2 m+c3 m))<=b7:=by
    rw[show (∏ m:D N,a5 m)=(∏ i:D C.n,(Q32 C s i)⁻¹)^d by
     ds[a5];rw[e.symm.prod_comp (fun I:cB C.n r=>∏ i∈I.1,(Q32 C s i)⁻¹)];ex Q44 hr _,
     show H^(∑ m:D N,(c2 m+c3 m))=(((2:U)^(∑ i:D C.n,Q53 C s i))⁻¹*((3:U)^(∑ i:D C.n,Q15 C s i))⁻¹)^d by
      rw[sAd,rAd c6,mul_pow,f0,e9];norm_num[Q53,Q15,d],
     h4,<- mul_pow,<- mul_pow]
    ex pLp (mN (mN (pNn fun i _=>inv_nonneg.mpr (d3 s i).1.le) (aNn _)) bp) e2 d
   let a0:V (D C.n) (D C.n) Z:=fun i j=>v j i;let piV:D N->U:=fun m=>∏ j∈(e.symm m).1,μ j;obtain ⟨σ,hσ_mono⟩:=Q55 piV;let a4:D N->D N->Z:=fun m m'=>pVc (a0.submatrix id (cE (e.symm (σ m)))) (e.symm m');let μ_comp:D N->U:=fun m=>(r.factorial:U)*piV (σ m);have hpiV_pos:∀ m,0 < piV m:=fun m=>prod_pos fun j _=>hμ_pos j;have f9:(a0.map (Ic:Z->U)).det≠0:=fun h0=>by
    obtain ⟨g,e1,g8⟩:=exists_mulVec_eq_zero_iff.mpr h0;ex e1 (funext (Fintype.linearIndependent_iff.mp hv_li g (by
     ext i;simpa[a0,SubspaceND.intToReal,Matrix.mulVec,dotProduct,sum_apply,pSa,sEm,mul_comm,Matrix.map] using congrFun g8 i)))
   have f7:LIn U (fun m=>iR (a4 m)):=by
    let VC:V (D N) (D N) U:=(cM r (a0.map (Ic:Z->U))).submatrix e.symm e.symm;have l4:VC.det≠0:=by rw[Mds,det_compoundMatrix hr];ex pow_ne_zero d f9
    convert (plucker_cols_linearIndependent VC l4).comp σ σ.injective using 1
    ext m m';spR[Function.comp_apply,a4,S0334IntermediateBranch.pluckerVec,VC,S0334IntermediateBranch.compoundMatrix,Msa];rw[show ((a0.map (Ic:Z->U)).submatrix (cE (e.symm m')) (cE (e.symm (σ m)))) =
     ((a0.submatrix id (cE (e.symm (σ m)))).submatrix (cE (e.symm m')) id).map (Ic:Z->U) by ext a b;rfl,Q8]
   have f8:∀ m m',|(a7.mulVec (iR (a4 m))) m'|<=μ_comp m:=fun m m'=>by
    have j7:∀ i j,|(Q38 C s*a0.map (Ic:Z->U)) i j|<=μ j:=fun i j=>by
     rw[show (Q38 C s*a0.map (Ic:Z->U)) i j=((Q38 C s).mulVec (iR (v j))) i by spM[a0,SubspaceND.intToReal,Mma];rfl,<- hv_norm j]
     ex Q47 (Q38 C s) (v j) i
    rw[show (a7.mulVec (iR (a4 m))) m'=((cM r (Q38 C s)).mulVec (pVc ((a0.map (Ic:Z->U)).submatrix id (cE (e.symm (σ m)))))) (e.symm m') by
     spM[a7,Msa,SubspaceND.intToReal,a4]
     have hs:=e.symm.sum_comp (fun I:cB C.n r=>cM r (Q38 C s) (e.symm m') I*((pVc (a0.submatrix id (cE (e.symm (σ m)))) I:Z):U));rw[hs];rf sCg rfl fun I _=>?_;c1;sp[S0334IntermediateBranch.pluckerVec];rw[show ((a0.map (Ic:Z->U)).submatrix id (cE (e.symm (σ m)))).submatrix (cE I) id =
      ((a0.submatrix id (cE (e.symm (σ m)))).submatrix (cE I) id).map (Ic:Z->U) by ext a b;rfl,Q8]]
    ex compound_mulVec_coord_bound (Q38 C s) (a0.map (Ic:Z->U)) (e.symm m') (e.symm (σ m)) μ j7
   have hμc_prod:(∏ m:D N,μ_comp m)<=c0*|a7.det|:=by
    dsimp[μ_comp,c0];rw[pMd,pCn,cUv,Fcf,Equiv.prod_comp σ piV,e.symm.prod_comp (fun I:cB C.n r=>∏ j∈I.1,μ j),Q44 hr μ,h4,mul_assoc,<- mul_pow];ex Mml (pLp (pNn fun j _=>(hμ_pos j).le) hμ_prod d) bp
   let a3:cB C.n r:=⟨uFl (fun j:D C.n=>k<=j.1),by
    have k0:(uFl (fun j:D C.n=>k<=j.1)).card=(univ:O (D r)).card:=
     card_bij (fun j hj=>⟨j.1-k,by sp[mFl,mUv,true_and] at hj;om⟩) (fun _ _=>mUv _)
      (fun a ha b hb h=>Fin.ext (by sp[mFl,mUv,true_and] at ha hb;have hval:a.1-k=b.1-k:=congrArg Fin.val h;om))
      (fun t _=>⟨⟨k+t.1,bo⟩,by sm,by ext;sm⟩)
    rw[k0,cUv,Fcf]⟩
   have f6:μ ⟨k-1,bo⟩/μ ⟨k,bo⟩<=b6*H^(-γ):=by simpa[b6,γ,neg_div] using hgap
   have l8:μ ⟨k-1,bo⟩/μ ⟨k,bo⟩<1:=by
    have j9:=rpow_lt_rpow bp h7 hγ;rw[<- rMl bp,one_div_mul_cancel hγ.ne',r1] at j9;ex lOl f6 (by rw[rNg c6.le,<- div_eq_mul_inv,div_lt_one (rPs c6 γ)];ll)
   have g1:∀ J:cB C.n r,J≠a3->piV (e J)<=(μ ⟨k-1,bo⟩/μ ⟨k,bo⟩)*piV (e a3):=fun J hJ=>by
    simpa[piV,a3] using second_largest_subset_prod_le hk1 hkn μ hμ_pos hμ_mono J.1 J.2 (fun h=>hJ (Subtype.ext h))
   have h6:e.symm (σ ⟨N-1,bo⟩)=a3:=by
    bc hne;have h1:=g1 (e.symm (σ ⟨N-1,bo⟩)) hne;rw[eAs] at h1;have h2:=mul_lt_mul_of_pos_right l8 (hpiV_pos (e a3));have h3:piV (e a3)<=piV (σ ⟨N-1,bo⟩):=by simpa[Function.comp_apply] using hσ_mono (show σ.symm (e a3)<=⟨N-1,bo⟩ from Nat.le_sub_one_of_lt (σ.symm (e a3)).2)
    ll
   have hμc_gap:μ_comp ⟨N-2,bo⟩/μ_comp ⟨N-1,bo⟩<=b6*H^(-γ):=by
    have h1:=g1 (e.symm (σ ⟨N-2,bo⟩)) (fun h=>by rw[<- h6] at h;have:=congrArg Fin.val (σ.injective (e.symm.injective h));simp at this;om)
    rw[eAs,<- h6,eAs] at h1;dsimp[μ_comp];rw[mul_div_mul_left _ _ (Ncp (Nat.factorial_pos r)).ne'];ex ((dLi (hpiV_pos _)).mpr h1).trans f6
   rcases c4 H e6 b3 a7 a5 c2 c3 a4 μ_comp g4 m5 h5 f4 d8 d7 j3 j2 l5 l6 l2
    (fun m=>mP (Ncp (Nat.factorial_pos r)) (hpiV_pos (σ m)))
    (fun a b hab=>Mml (hσ_mono hab) (Ncn _))
    (Q40 bo g0 g4 c6 (fun m=>⟨(h5 m).1,(h5 m).2.2⟩) f4 f7 f8)
    f7 f8 hμc_prod hμc_gap with ⟨a,ha_mem,ha_orth⟩ | hH_le_max
   . let e0:{ x:D N->Z // x∈c1 }:=⟨a,ha_mem⟩
     obtain ⟨J0,a6,hj,hφ_eq⟩:=b0 e0;rf ⟨b2 e0,Finset.mem_union_right _ (mem_image_of_mem b2 (mAt c1 e0)),?_⟩;rw[hφ_eq];let VQ:V (D C.n) (D C.n) ℚ:=(Q27 C s*a0).map (Ic:Z->ℚ);have h8:VQ.det≠0:=by
      have j4:(a0.map (Ic:Z->ℚ)).det≠0:=fun h0=>f9 (by
       rw[show a0.map (Ic:Z->U)=(a0.map (Ic:Z->ℚ)).map (Rc:ℚ->U) by ext i j;sm,Q49,h0,Rat.cast_zero])
      ds[VQ];rw[Q59,Mdm,Q8];ex mul_ne_zero (Icz d0.ne') j4
     have g3:=mul_nonsing_inv VQ (iUm h8);have m3:=nonsing_inv_mul VQ (iUm h8);let c:D C.n->ℚ:=VQ⁻¹.mulVec (iQ s.1);have f3:iQ s.1=VQ.mulVec c:=by ds[c];rw[Mmv,g3,one_mulVec]
     have l3:∀ j:D C.n,k<=j.1->c j=0:=by
      rw[Submodule.mem_span_range_iff_exists_fun] at hy_span;obtain ⟨cR,g9⟩:=hy_span;let a2:D C.n->U:=fun j=>if hj:j.1<k then cR ⟨j,hj⟩ else 0;have l0:∑ j:D C.n,a2 j • iR (v j)=iR (Q61 C s):=by
       have hz:∑ j∈uFl (fun j:D C.n=>¬ j.1<k),a2 j • iR (v j)=0:=sum_eq_zero fun j hj=>by simp[a2,(mFm hj).2]
       rw[<- g9,<- sum_filter_add_sum_filter_not univ (fun j:D C.n=>j.1<k),hz,add_zero];ex sum_bij (fun j hj=>⟨j,(mFm hj).2⟩) (fun _ _=>mUv _)
        (fun _ _ _ _ h=>congrArg Subtype.val h) (fun j _=>⟨j.1,mem_filter.mpr ⟨mUv _,j.2⟩,rfl⟩)
        (fun j hj=>by simp[a2,(mFm hj).2])
      have k6:(VQ.map (Rc:ℚ->U)).mulVec (fun j=>(c j:U))=iR s.1:=by
       ext i;simpa[Matrix.mulVec,dotProduct,SubspaceND.intToRat,SubspaceND.intToReal] using congrArg (Rc:ℚ->U) (congrFun f3.symm i)
      have k9:(VQ.map (Rc:ℚ->U)).mulVec a2=iR s.1:=by
       rw[show VQ.map (Rc:ℚ->U)=((Q27 C s).map (Ic:Z->U))*(a0.map (Ic:Z->U)) by ext i j;simp[VQ,Mma],
        <- Mmv,show (a0.map (Ic:Z->U)).mulVec a2=iR (Q61 C s) by
         ext i;simpa[a0,SubspaceND.intToReal,Matrix.mulVec,dotProduct,sum_apply,pSa,sEm,mul_comm,Matrix.map] using congrFun l0 i]
       ext i;rw[<- j8];simp[Matrix.mulVec,dotProduct,SubspaceND.intToReal]
      have m4:(VQ.map (Rc:ℚ->U)).det≠0:=by rw[Q49];ex Rat.cast_ne_zero.mpr h8
      have h0:(fun j=>(c j:U)-a2 j)=0:=by
       have hd:(VQ.map (Rc:ℚ->U)).mulVec ((fun j=>(c j:U))-a2)=0:=by rw[Mvs,k6,k9,sub_self]
       have k1:((VQ.map (Rc:ℚ->U))⁻¹*(VQ.map (Rc:ℚ->U))).mulVec ((fun j=>(c j:U))-a2)=0:=by rw[<- Mmv,hd,mulVec_zero]
       rwa [nonsing_inv_mul _ (iUm m4),one_mulVec] at k1
      intro j hj;have h1:=sub_eq_zero.mp (congrFun h0 j);sp[a2,show ¬ j.1<k by om,↓reduceDIte] at h1;ex Rat.cast_eq_zero.mp h1
     have l9:∀ J:cB C.n r,(∃ j∈J.1,j.1<k)->∑ I:cB C.n r,(a (e I):ℚ)*(VQ.submatrix (cE I) (cE J)).det=0:=by
      intro J ⟨j0,hj0_mem,hj0_lt⟩;have k8:J≠a3:=fun h=>by rw[h] at hj0_mem;simp[a3] at hj0_mem;om
      let d5:D N:=σ.symm (e J);have l1:d5.1<N-1:=by
       have:d5.1≠N-1:=fun h=>k8 (by simpa[d5,h6] using congrArg (fun x=>e.symm (σ x)) (Fin.ext h:d5=⟨N-1,bo⟩))
       om
      have f5:=ha_orth ⟨d5.1,l1⟩;rw[show (⟨d5.1,bo⟩:D N)=d5 from Fin.ext rfl] at f5;have l7:(∑ I:cB C.n r,a (e I)*((Q27 C s*a0).submatrix (cE I) (cE J)).det)=0:=by
       rw[<- f5,<- e.sum_comp];rf sCg rfl fun I _=>?_;c1;have k4:=congrFun (pluckerVec_mul (Q27 C s) (a0.submatrix id (cE J))) I;rw[show ((Q27 C s*a0).submatrix (cE I) (cE J)).det=pVc (Q27 C s*a0.submatrix id (cE J)) I by
        dsimp[S0334IntermediateBranch.pluckerVec];c1,k4]
       spM[b3,Msa,Equiv.symm_apply_apply]
       rw[<- e.symm.sum_comp];ex sCg rfl fun m' _=>by simp[a4,d5]
      rw[show ∑ I:cB C.n r,(a (e I):ℚ)*(VQ.submatrix (cE I) (cE J)).det =
       ((∑ I:cB C.n r,a (e I)*((Q27 C s*a0).submatrix (cE I) (cE J)).det:Z):ℚ) by
       rw[Int.cast_sum];ex sCg rfl fun I _=>by
        rw[Int.cast_mul];c1;rw[show VQ.submatrix (cE I) (cE J)=((Q27 C s*a0).submatrix (cE I) (cE J)).map (Ic:Z->ℚ) by ext u w;rfl,Q8],
       l7,Ic0]
     ex pluckerFunctional_eq_zero_of_mem_span h9 VQ VQ⁻¹ g3 m3 (fun I=>(a (e I):ℚ)) J0 a6 hj l9 (iQ s.1) c l3 f3
   . ll
theorem Q24 (C:PG):∃ H_cell:O (D C.n->Z),(∀ a∈H_cell,a≠0)/\∀ s:Q2 C,∃ a∈H_cell,∑ i:D C.n,a i*s.1 i=0:=by
 classical
 let a2:D C.n->O ((D C.n->ℚ) →ₗ[ℚ] ℚ):=fun k=>
  if h:1<=k.1 then (Q37 C k.1 h k.2).choose else ∅
 let T:O ((D C.n->ℚ) →ₗ[ℚ] ℚ):=univ.biUnion a2;have h2:∀ φ∈T,φ≠0:=by
  intro φ hφ;obtain ⟨k,_,hk⟩:=mem_biUnion.mp hφ;ds[a2] at hk;split_ifs at hk with h
  . ex (Q37 C k.1 h k.2).choose_spec.1 φ hk
  . ex absurd hk (notMem_empty _)
 have h0:∀ s:Q2 C,∃ φ∈T,φ (iQ s.1)=0:=by
  intro s;have a7:=Q12 C s;obtain ⟨v,μ,k,b0,a9,hμ_pos,hμ_mono,a6,a5,hμ_upper,_,a4,_,a8⟩:=
   Q41 C.hn (Q38 C s) a7.2.2.2.1 (Q61 C s) a7.2.2.1
    (vH s.1:U) C.delta a7.2.2.2.2.1 C.delta_pos
    a7.2.2.2.2.2.1 a7.2.2.2.2.2.2.1
  obtain ⟨φ,hφ_mem,hφ_zero⟩:=
   (Q37 C k b0 a9).choose_spec.2 s v μ hμ_pos hμ_mono a6 a5 hμ_upper a4 a8
  rf ⟨φ,mem_biUnion.mpr ⟨⟨k,a9⟩,mUv _,?_⟩,hφ_zero⟩;simpa[a2,b0] using hφ_mem
 have h1:∀ φ:{ φ // φ∈T },∃ a:D C.n->Z,a≠0 /\
  ∀ x:D C.n->Z,φ.1 (fun i=>(x i:ℚ))=0->∑ i:D C.n,a i*x i=0:=
  fun φ=>exists_intVec_of_linearFunctional φ.1 (h2 φ.1 φ.2)
 choose a0 a3 a1 using h1;rf ⟨T.attach.image a0,?_,?_⟩
 . intro a ha;obtain ⟨φ,_,rfl⟩:=mem_image.mp ha;ex a3 φ
 . intro s;obtain ⟨φ,hφT,hφs⟩:=h0 s
   ex ⟨a0 ⟨φ,hφT⟩,mem_image_of_mem a0 (mAt T ⟨φ,hφT⟩),a1 ⟨φ,hφT⟩ s.1 hφs⟩
theorem padic_subspace_theorem_proved:PAdicSubspaceTheorem:=by
 classical
 intro n hn Linf L2 L3 hLinf hL2 hL3 ε hε;have h3:0<n:=by om
 have h2:(0:U)<(n:U):=Ncp h3;let b5:U:=ε/(4*(n:U));obtain ⟨G,hG⟩:=exists_finite_exponent_grid n 2 b5 (by nn) bp
 let G3:O ((D n->Z) × (D n->Z) × (D n->Z)):=G ×ˢ (G ×ˢ G);let b2:(D n->Z) × (D n->Z) × (D n->Z)->PG:=fun g=>
  ⟨n,hn,Linf,L2,L3,hLinf,hL2,hL3,ε,hε,g.1,g.2.1,g.2.2⟩
 choose b4 a1 a0 using fun g=>Q24 (b2 g);let H0:W:=Q50 Linf L2 L3 ε;obtain ⟨b0,b3,a9⟩:=finite_hyperplanes_of_bounded_height hn H0;rf ⟨b0 ∪ G3.biUnion b4,?_,?_⟩
 . intro a ha;rcases mem_union.mp ha with hs | hl
   . ex b3 a hs
   . obtain ⟨g,_,c0⟩:=mem_biUnion.mp hl;ex a1 g a c0
 . intro x hx_ne hL1 hL2x hL3x hineq
   by_cases hxB:vH x<=H0
   . obtain ⟨a,ha,b7⟩:=a9 x hx_ne hxB;ex ⟨a,Finset.mem_union_left _ ha,b7⟩
   . have b1:H0<vH x:=Nat.lt_of_not_ge hxB
     let b9:U:=|(Linf.det:U)|/(|(L2.det:U)| * |(L3.det:U)|);let K:U:=max 2 (max (Q1 Linf:U)
      (max (Q1 L2:U) (max (Q1 L3:U)
       (max ((b9⁻¹)^(4/ε)) ((Nfc n:U)^(4/ε))))))
     have h0:K<(vH x:U):=
      lOl (Nat.le_ceil K) (by em b1)
     have b8:(2:U)<=(vH x:U):=(lMl _ _).trans h0.le;have h1:(Q1 Linf:U)<=(vH x:U):=
      ((lMl _ _).trans (lMr _ _)).trans h0.le
     have h4:(Q1 L2:U)<=(vH x:U):=
      ((lMl _ _).trans ((lMr _ _).trans (lMr _ _))).trans h0.le
     have h5:(Q1 L3:U)<=(vH x:U):=
      ((lMl _ _).trans ((lMr _ _).trans ((lMr _ _).trans (lMr _ _)))).trans h0.le
     obtain ⟨b6,a2,a3⟩:=hG (Q4 Linf x) fun i=>
      let hi:=Q56 Linf x i b8 h1 (hL1 i);⟨by ll,hi.2⟩
     obtain ⟨q2,a6,a7⟩:=hG (Q0 2 L2 x) fun i=>
      let hi:=Q10 2 bo L2 x i b8 h4 (hL2x i);⟨by ll,hi.2⟩
     obtain ⟨q3,a4,a5⟩:=hG (Q0 3 L3 x) fun i=>
      let hi:=Q10 3 bo L3 x i b8 h5 (hL3x i);⟨by ll,hi.2⟩
     let g:=(b6,q2,q3);obtain ⟨a,a8,b7⟩:=a0 g ⟨x,hx_ne,b1,hL1,hL2x,hL3x,hineq,a3,a7,a5⟩;ex ⟨a,Finset.mem_union_right _ (mem_biUnion.mpr ⟨g,mem_product.mpr ⟨a2,mem_product.mpr ⟨a6,a4⟩⟩,a8⟩),b7⟩
theorem S0334_proved:Collatz.S.S0334:=
 Collatz.P.S0334Reduction.S0334_of_PAdicSubspaceTheorem fun n hn L1 L2 L3 h1 h2 h3 ε hε=>
  padic_subspace_theorem_proved n hn L1 L2 L3 h1 h2 h3 ε hε
end S0334EndToEnd
end
end
theorem Collatz.P.S0334 : Collatz.S.S0334 := S0334EndToEnd.S0334_proved
