import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1
import Mathlib
/-
Independent four-hypothesis alternative reduction of the third concrete
12-site weighted spectral terminal. Proper supports form one explicit
case; positive profiles split by the exact independent-reservoir fill
price for the mask pair 1348, 27. Equal contact sets have identical prices,
so four choices (0, 1, 3, 4) suffice. The last two are grouped to keep the
reduction at four hypotheses. This is purely a mathematical partition;
no numerical certificate and no unmerged terminal is assumed in main.
Credits @damred for independent spectral roster, price-disjunction and
finite-half argument; @planet-poler-egion #402645 for the merged earlier
host reduction; Javier Núñez Gallego-Albertos for prior spectral class
mathematics. This does not claim unrestricted Erdős 128.
-/
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Vec (n:ℕ):=Fin n→ℤ
private abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
private def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
private def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def out (a b:Vec n):Mat n:=fun i j=> a i*b j
private def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=> out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
private def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
private def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=> lval (g k) w).sum:=by
 induction t with
 | nil => simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=> pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Wt (n:ℕ):=Fin n→ℝ
private def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
private def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
private def spike (k:Fin n)(t:ℝ):Wt n:=fun i=> if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=> x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=> y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=> x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=> x i+spike k t i) (fun i=> x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
private def indicator (S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
private def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=> if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
private def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=> if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
private def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=> if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
private def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
private noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=> restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev totalW (w:Wt n):ℝ:=∑i,w i
private def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
private structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
private def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
private def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=> qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0< p.m)(hs:∀p∈l,t< F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil => exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t< p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil => simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=> mp x (List.mem_cons_of_mem _ mem)) (fun x mem=> hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0< p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2< qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=> qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment
/- A physical subset containing at least half the total load can be scaled
without changing relative weights. Its exact homogeneous margin is the
'dilated half' row in the old finite-host certificate banks. -/
namespace ErdosPhysicalShrink25
open Finset H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
theorem scaleQ(A:Mat n)(x:Wt n)(t:ℝ):qval A (fun i=> t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
/-- The selected vector need not be the indicator of a single subset; the
maximum allowed load and the cost may be any actual fractional vector. -/
theorem scaleDown(A:Mat n)(w y:Wt n)(nn:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)
 (big:totalW w≤2*totalW y)(afford:25*qval A y≤4*(totalW y)^2):Sol A w:=by
 have wp:0≤ totalW w:=sum_nonneg fun i _=> nn i
 by_cases zero:totalW y=0
 · have wz:totalW w=0:=by linarith
   refine ⟨fun _=>0,fun i=>⟨le_rfl,nn i⟩,?_,?_⟩ <;> simp [wz,totalW,qval]
 · have yp:0< totalW y:=lt_of_le_of_ne (sum_nonneg (s:=univ) (f:=y) fun i _=>(box i).1) (Ne.symm zero)
   let t:=totalW w/(2*totalW y)
   have tp:0≤ t:=div_nonneg wp (by positivity)
   have tt:t≤1:=by unfold t;exact (div_le_one₀ (by positivity)).mpr big
   have mul:t*(2*totalW y)=totalW w:=by unfold t;field_simp
   refine ⟨fun i=> t*y i,fun i=>⟨mul_nonneg tp (box i).1,(mul_le_of_le_one_left (box i).1 tt).trans (box i).2⟩,?_,?_⟩
   · unfold totalW;rw[←mul_sum];linarith only[mul]
   · rw[scaleQ];have h:=mul_le_mul_of_nonneg_left afford (sq_nonneg t)
     calc 25*(t^2*qval A y) = t^2*(25*qval A y) :=by ring
          _ ≤ t^2*(4*(totalW y)^2):=h
          _ = (t*(2*totalW y))^2:=by ring
          _ = (totalW w)^2:=by rw[mul]
theorem dilated(A:Mat n)(w:Wt n)(S:Finset (Fin n))(nn:∀i,0≤ w i)
 (big:totalW w≤2*lval (indicator S) w)(no:¬Sol A w):
 4*(lval (indicator S) w)^2<25*qval (masked A S) w:=by
 by_contra! h;apply no
 have mass : totalW (H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end ErdosPhysicalShrink25
/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
private abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
private def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
private def push(f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
theorem total(f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
theorem positive(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
theorem gather(f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
theorem times(f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
theorem qpull(f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=> w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=> B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom
namespace TwelveCMinimalProfile31
open Finset H14Moment ErdosWeightedHom
private abbrev Site:=Fin 12
private abbrev W:=Wt 12
private abbrev Sol12(w:W):Prop:=ErdosPhysicalShrink25.Sol (fun i j=> if ((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val then 1 else 0) w
private def adj(i j:Site):Bool:=((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]:Array Nat)[i.val]?.getD 0).testBit j.val
private def mat(i j:Site):Int:=if adj i j then 1 else 0
private def fullAdj(i j:Fin 16):Bool:=(2969448342442469867143160740544115360813115678977428992:Nat).testBit (16*i.val+j.val)
private def fullMat(i j:Fin 16):Int:=if fullAdj i j then 1 else 0
private def perm(b:Bool)(i:Site):Site:=if b then ((#[0,2,1,4,3,6,5,8,7,10,9,11]:Array Site)[i.val]?.getD 0) else i
private def emb(b:Bool)(i:Site):Fin 16:=Fin.castLE (by decide) (perm b i)
private def lift(b:Bool)(i:Fin 16):Site:=if h:i.val<12 then perm b ⟨i.val,h⟩ else 0
lemma permInv:∀b:Bool,∀i:Site,perm b (perm b i)=i:=by decide +kernel
lemma embInj(b:Bool):Function.Injective (emb b):=by intro i j h;have q:perm b i=perm b j:=Fin.ext (congrArg (fun k:Fin 16=> k.val) h);have e:=congrArg (perm b) q;rw[permInv,permInv]at e;exact e
lemma liftEmb:∀b:Bool,∀i:Site,lift b (emb b i)=i:=by decide +kernel
lemma embLift:∀b:Bool,∀i:Fin 16,i.val<12→ emb b (lift b i)=i:=by decide +kernel
lemma isolated:∀i j:Fin 16,12≤ i.val∨12≤ j.val→ fullAdj i j=false:=by decide +kernel
lemma graphEq:∀b:Bool,∀i j:Site,fullAdj (emb b i) (emb b j)=adj i j:=by decide +kernel
lemma morph:∀b:Bool,∀i j:Fin 16,fullMat i j≤ mat (lift b i) (lift b j):=by decide +kernel
lemma orderFalse:emb false 1=1 ∧ emb false 2=2:=by decide +kernel
lemma orderTrue:emb true 1=2 ∧ emb true 2=1:=by decide +kernel

private def Indep(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj i j=false
private def nbr(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj i j=true)
private def cutMat(I:Finset Site)(i j:Site):Int:=if adj i j=true∧(i∈I↔j∈I) then 1 else 0
private def defectMat(C:Site→ Fin 5)(i j:Site):Int:=if adj i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then 1 else 0
private def Profile(w:W):Prop:=
 (∀i,0≤ w i)∧0< totalW w∧(∀i,5*w i< totalW w)∧
 (∀I:Finset Site,Indep I→5*(∑i∈I,w i)<2*totalW w)∧
 (∀I:Finset Site,Indep I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈nbr I,w j))∧
 w 2≤ w 1∧(∀I:Finset Site,3*(totalW w)^2<50*qval (cutMat I) w)∧
 (∀C:Site→ Fin 5,(totalW w)^2<1000*qval (defectMat C) w)∧
 (∀e:Fin 5→ Site,(∀i j,adj (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w)
lemma weightZero(w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→0<(∑i∈I,w i)→
  23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj i j=true),w j))
 (i:Fin 16)(hi:12≤ i.val):w i=0:=by
 by_contra h
 have hp:0< w i:=lt_of_le_of_ne (nn i) (Ne.symm h)
 have e:(univ:Finset (Fin 16)).filter (fun j=>∃k∈({i}:Finset (Fin 16)),fullAdj k j=true)=∅:=by
  ext j;simp [isolated i j (Or.inl hi)]
 have q:=gain {i} (by intro j hj k hk;rw[mem_singleton.mp hj,mem_singleton.mp hk];exact isolated _ _ (Or.inl hi)) (by simpa using hp)
 rw[e]at q;simp only[sum_singleton,sum_empty,mul_zero]at q;linarith
lemma realPush(b:Bool)(w:Wt 16)(zero:∀i:Fin 16,12≤ i.val→ w i=0)(t:Site):push (lift b) w t=w (emb b t):=by
 unfold push
 rw[Finset.sum_eq_single (emb b t)]
 · simp [liftEmb]
 · intro i _ ne
   by_cases h:i.val<12
   · have k:lift b i≠t:=by intro q;apply ne;rw[←q,embLift _ _ h]
     simp[k]
   · simp[zero i (by omega)]
 · simp
lemma massI(b:Bool)(w:Wt 16)(I:Finset Site):(∑i∈I.image (emb b),w i)=∑j∈I,w (emb b j):=sum_image (embInj b).injOn
lemma hoodImage(b:Bool)(I:Finset Site):
 ((univ:Finset (Fin 16)).filter (fun j=>∃i∈I.image (emb b),fullAdj i j=true))=(nbr I).image (emb b):=by
 classical
 ext j;constructor
 · intro h;obtain ⟨i,hi,a⟩:=(mem_filter.mp h).2;obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
   have r:j.val<12:=by by_contra q;have e:=isolated (emb b k) j (Or.inr (by omega));rw[e]at a;contradiction
   refine mem_image.mpr ⟨lift b j,mem_filter.mpr ⟨mem_univ _,k,hk,?_⟩,embLift b j r⟩
   have t:=graphEq b k (lift b j);rw[embLift b j r,a]at t;exact t.symm
 · intro h;obtain ⟨k,hk,rfl⟩:=mem_image.mp h;obtain ⟨i,hi,a⟩:=(mem_filter.mp hk).2
   refine mem_filter.mpr ⟨mem_univ _,emb b i,mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
   rw[graphEq];exact a
lemma independentImage(b:Bool)(I:Finset Site)(hi:Indep I):∀i∈I.image (emb b),∀j∈I.image (emb b),fullAdj i j=false:=by
 intro i hi0 j hj;obtain ⟨a,ha,rfl⟩:=mem_image.mp hi0;obtain ⟨c,hc,rfl⟩:=mem_image.mp hj
 rw[graphEq];exact hi a ha c hc
lemma qtransport(b:Bool)(w:Wt 16)(z:∀i:Fin 16,12≤ i.val→ w i=0)(F:Mat 16)(B:Mat 12)
 (eq:∀i j:Site,F (emb b i) (emb b j)=B i j):qval F w=qval B (push (lift b) w):=by
 rw[←qpull (lift b) B w]
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases hi:i.val<12
 · by_cases hj:j.val<12
   · have h:=eq (lift b i) (lift b j);rw[embLift b i hi,embLift b j hj]at h;rw[h]
   · simp[z j (by omega)]
 · simp[z i (by omega)]
lemma memLift(b:Bool)(I:Finset Site)(i:Site):emb b i∈I.image (emb b)↔i∈I:=by
 constructor
 · intro h;obtain ⟨j,hj,e⟩:=mem_image.mp h;have q:=embInj b e;simpa[q]using hj
 · intro h;exact mem_image.mpr ⟨i,h,rfl⟩
set_option maxHeartbeats 6000000 in
theorem bridge(chart:∀v:W,Profile v→ ErdosPhysicalShrink25.Sol mat v)
 (w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (cap:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→5*(∑i∈I,w i)<2*totalW w)
 (atom:∀i,5*w i< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,fullAdj i j=false)→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,fullAdj i j=true),w j))
 (cut:∀I:Finset (Fin 16),3*(totalW w)^2<50*(∑i,∑j,if fullAdj i j=true∧(i∈I↔j∈I) then w i*w j else 0))
 (edit:∀C:Fin 16→ Fin 5,(totalW w)^2<1000*(∑i,∑j,if fullAdj i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))
 (pent:∀e:Fin 5→ Fin 16,(∀i j,fullAdj (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w):
 ErdosPhysicalShrink25.Sol fullMat w:=by
 classical
 let b:Bool:=decide (w 1< w 2)
 let v:W:=fun i=> w (emb b i)
 have z:∀i:Fin 16,12≤ i.val→ w i=0:=weightZero w nn pos gain
 have pv:push (lift b) w=v:=funext (realPush b w z)
 have tv:totalW v=totalW w:=by rw[←pv,ErdosWeightedHom.total]
 have profile:Profile v:=by
  refine ⟨fun i=> nn _,by rwa[tv],fun i=>?_,?_,?_,?_,?_,?_,?_⟩
  · rw[tv];exact atom _
  · intro I h;have q:=cap (I.image (emb b)) (independentImage b I h);rw[massI]at q;rw[tv];exact q
  · intro I h p;have q:=gain (I.image (emb b)) (independentImage b I h) (by rwa[massI]);rw[hoodImage,massI,massI]at q;rw[tv];exact q
  · change w (emb b 2)≤ w (emb b 1);by_cases h:w 1< w 2
    · have e:b=true:=by simp[b,h]
      rw[e,orderTrue.1,orderTrue.2];exact h.le
    · have e:b=false:=by simp[b,h]
      rw[e,orderFalse.1,orderFalse.2];exact le_of_not_gt h
  · intro I
    let F:Mat 16:=fun i j=> if fullAdj i j=true∧(i∈I.image (emb b)↔j∈I.image (emb b)) then 1 else 0
    have eq:∀i j:Site,F (emb b i) (emb b j)=cutMat I i j:=by intro i j;unfold F cutMat;simp only[graphEq,memLift]
    have q:=cut (I.image (emb b))
    have e:qval F w=∑i,∑j,if fullAdj i j=true∧(i∈I.image (emb b)↔j∈I.image (emb b)) then w i*w j else 0:=by unfold qval F;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw[←e,qtransport b w z F (cutMat I) eq,pv,←tv]at q;exact q
  · intro C
    let D:Fin 16→ Fin 5:=fun i=> C (lift b i)
    let F:Mat 16:=fun i j=> if fullAdj i j=true∧(((D i).val+1)%5==(D j).val || ((D j).val+1)%5==(D i).val)=false then 1 else 0
    have eq:∀i j:Site,F (emb b i) (emb b j)=defectMat C i j:=by intro i j;unfold F D defectMat;rw[graphEq,liftEmb,liftEmb]
    have q:=edit D
    have e:qval F w=∑i,∑j,if fullAdj i j=true∧(((D i).val+1)%5==(D j).val || ((D j).val+1)%5==(D i).val)=false then w i*w j else 0:=by unfold qval F;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw[←e,qtransport b w z F (defectMat C) eq,pv,←tv]at q;exact q
  · intro e eh
    have q:=pent (fun i=> emb b (e i)) (by intro i j;rw[graphEq];exact eh i j)
    have u:univ.image (fun i=> emb b (e i))=(univ.image e).image (emb b):=by rw[image_image];rfl
    rw[u,massI]at q;rw[tv];exact q
 have s:ErdosPhysicalShrink25.Sol mat v:=chart v profile
 rw[←pv]at s;exact ErdosWeightedHom.transfer fullMat mat (lift b) w nn (fun i j _ _=> morph b i j) s
end TwelveCMinimalProfile31

namespace FinitePriceHalf
open Finset
variable {V:Type*} [DecidableEq V]
/-- Exact finite continuous knapsack price. The right-hand inequality holds
simultaneously for every subcollection, with one and the same marginal
price, including possible ties or zero capacities. -/
theorem priceData (Y:Finset V)(w d:V→ℝ)(nn:∀j∈Y,0≤ w j)(r:ℝ)(rp:0< r)(rb:r≤∑j∈Y,w j):
 ∃ p∈Y, (∑j∈Y.filter (fun j=> d j< d p),w j)< r ∧ r≤(∑j∈Y.filter (fun j=> d j≤ d p),w j) ∧ ∃ x:V→ℝ,(∀j,0≤ x j ∧ x j≤ if j∈Y then w j else 0) ∧
 (∑j∈Y,x j)=r ∧ ∀J⊆Y,(∑j∈Y,x j*d j)≤ d p*r-∑j∈J,w j*(d p-d j):=by
 classical
 have yn:Y.Nonempty:=by
  by_contra! h
  simp[h] at rb;linarith
 let low(i:V):=Y.filter (fun j=> d j≤ d i)
 let candidates:=Y.filter (fun i=> r≤∑j∈low i,w j)
 have cand:candidates.Nonempty:=by
  obtain ⟨k,hk,h⟩:=exists_max_image Y d yn
  have e:low k=Y:=by ext i;simp only[low,mem_filter];exact ⟨And.left,fun hi=>⟨hi,h i hi⟩⟩
  exact ⟨k,mem_filter.mpr ⟨hk,e ▸ rb⟩⟩
 obtain ⟨p,hp,minp⟩:=exists_min_image candidates d cand
 obtain ⟨py,pr⟩:=mem_filter.mp hp
 let H:=Y.filter (fun j=> d j< d p)
 let B:=Y.filter (fun j=> d j=d p)
 have hb:Disjoint H B:=by
  apply Finset.disjoint_left.mpr;intro j hj h
  exact (ne_of_lt (mem_filter.mp hj).2) (mem_filter.mp h).2
 have union:H∪B=low p:=by
  ext j;simp only[H,B,low,mem_union,mem_filter]
  constructor
  · rintro (⟨yh,h⟩|⟨yh,h⟩)
    · exact ⟨yh,h.le⟩
    · exact ⟨yh,h.le⟩
  · rintro ⟨yh,h⟩;rcases lt_or_eq_of_le h with lt|eq
    · exact Or.inl ⟨yh,lt⟩
    · exact Or.inr ⟨yh,eq⟩
 let a:=∑j∈H,w j
 let b:=∑j∈B,w j
 have aplus:r≤ a+b:=by rw[←union,sum_union hb]at pr;exact pr
 have prev:a< r:=by
  rcases H.eq_empty_or_nonempty with h|h
  · simpa only[a,h,sum_empty]using rp
  · obtain ⟨k,kh,km⟩:=exists_max_image H d h
    obtain ⟨ky,klt⟩:=mem_filter.mp kh
    have e:low k=H:=by
     ext j;simp only[low,H,mem_filter]
     exact ⟨fun z=>⟨z.1,lt_of_le_of_lt z.2 klt⟩,fun z=>⟨z.1,km j (mem_filter.mpr z)⟩⟩
    by_contra! inv
    have kc:k∈candidates:=mem_filter.mpr ⟨ky,e ▸ inv⟩
    exact (not_le_of_gt klt) (minp k kc)
 have bpos:0< b:=by linarith
 let c:=(r-a)/b
 have cn:0≤ c:=div_nonneg (by linarith only[prev]) bpos.le
 have cu:c≤1:=(div_le_one₀ bpos).mpr (by linarith only[aplus])
 have cb:c*b=r-a:=div_mul_cancel₀ _ (ne_of_gt bpos)
 let x:V→ℝ:=fun j=>(if j∈H then w j else 0)+(if j∈B then c*w j else 0)
 have box(j:V):0≤ x j∧x j≤ if j∈Y then w j else 0:=by
  by_cases yh:j∈Y
  · rw[if_pos yh]
    by_cases h:j∈H
    · have nb:j∉B:=fun e=> Finset.disjoint_left.mp hb h e
      simp only[x,h,nb,if_true,if_false,add_zero];exact ⟨nn j yh,le_rfl⟩
    · by_cases e:j∈B
      · simp only[x,h,e,if_true,if_false,zero_add];exact ⟨mul_nonneg cn (nn j yh),mul_le_of_le_one_left (nn j yh) cu⟩
      · simp[x,h,e,nn j yh]
  · have h:j∉H:=fun z=> yh (mem_filter.mp z).1
    have e:j∉B:=fun z=> yh (mem_filter.mp z).1
    simp[x,h,e,yh]
 have filt (S:Finset V)(sub:S⊆Y):Y.filter (fun i=> i∈S)=S:=by
  ext i;simp only[mem_filter];exact ⟨And.right,fun z=>⟨sub z,z⟩⟩
 have hsub:H⊆Y:=filter_subset _ _
 have bsub:B⊆Y:=filter_subset _ _
 have sz:(∑j∈Y,x j)=r:=by
  simp only[x,sum_add_distrib,←sum_filter,filt H hsub,filt B bsub,←mul_sum]
  change a+c*b=r;linarith only[cb]
 refine ⟨p,py,prev,pr,x,box,sz,?_⟩
 intro J sub
 have term(j:V)(jy:j∈Y):
   (if j∈J then w j*(d p-d j) else 0)≤ x j*(d p-d j):=by
  by_cases h:j∈H
  · have e:j∉B:=fun z=> disjoint_left.mp hb h z
    have pos:=mul_nonneg (nn j jy) (sub_nonneg.mpr (mem_filter.mp h).2.le)
    simp only[x,h,e,if_true,if_false,add_zero];split <;> first|exact le_rfl|exact pos
  · by_cases e:j∈B
    · have ew:(d j)=(d p):=(mem_filter.mp e).2
      simp[ew]
    · have ge:d p≤ d j:=le_of_not_gt (fun z=> h (mem_filter.mpr ⟨jy,z⟩))
      have neg:=mul_nonpos_of_nonneg_of_nonpos (nn j jy) (sub_nonpos.mpr ge)
      simp only[x,h,e,if_false,zero_add,zero_mul];split <;> first|exact neg|exact le_rfl
 have tot:=sum_le_sum term
 rw[←sum_filter,filt J sub]at tot
 have e:(∑j∈Y,x j*(d p-d j))=r*d p-∑j∈Y,x j*d j:=by
  simp_rw[mul_sub];rw[sum_sub_distrib,←sum_mul,sz]
 rw[e]at tot
 linarith only [tot,mul_comm (d p) r]
theorem price (Y:Finset V)(w d:V→ℝ)(nn:∀j∈Y,0≤ w j)(r:ℝ)(rp:0< r)(rb:r≤∑j∈Y,w j):
 ∃ p∈Y,∃ x:V→ℝ,(∀j,0≤ x j ∧ x j≤ if j∈Y then w j else 0) ∧
 (∑j∈Y,x j)=r ∧ ∀J⊆Y,(∑j∈Y,x j*d j)≤ d p*r-∑j∈J,w j*(d p-d j):=by
 obtain ⟨p,py,_,_,proof⟩:=priceData Y w d nn r rp rb
 exact ⟨p,py,proof⟩

/-- A rational supporting line of the strict reciprocal price/volume
condition; homogeneous in T, a and d. -/
theorem affineLower(T a d k M:ℝ)(small:0< T-2*a)(kp:0< k)
 (expensive:T^2<25*d*(T-2*a)):
 0<25*k^2*d-(2*k*M-M^2)*T-2*M^2*a:=by
 have st:=mul_pos (sq_pos_of_pos kp) (sub_pos.mpr expensive)
 have zz:=sq_nonneg (k*T-M*(T-2*a))
 have pos:0<(T-2*a)*(25*k^2*d-(2*k*M-M^2)*T-2*M^2*a):=by nlinarith only[st,zz]
 exact (mul_pos_iff_of_pos_left small).mp pos
end FinitePriceHalf
namespace PhysicalPriceOrder
open Finset
variable {V:Type*}[DecidableEq V]
theorem orderedPrice {K:Type*} [LinearOrder K] (key:V→ K)(Y:Finset V)(w d:V→ℝ)
 (mono:∀i∈Y,∀j∈Y,key i≤ key j→ d i≤ d j)(nn:∀j∈Y,0≤ w j)(r:ℝ)(rp:0< r)(rb:r≤∑j∈Y,w j):
 ∃ p∈Y, (∑j∈Y.filter (fun j=> key j< key p),w j)< r ∧ r≤(∑j∈Y.filter (fun j=> key j≤ key p),w j) ∧ ∃ x:V→ℝ,(∀j,0≤ x j ∧ x j≤ if j∈Y then w j else 0) ∧
 (∑j∈Y,x j)=r ∧ ∀J⊆Y,(∑j∈Y,x j*d j)≤ d p*r-∑j∈J,w j*(d p-d j):=by
 classical
 have yn:Y.Nonempty:=by
  by_contra! h
  simp[h] at rb;linarith
 let low(i:V):=Y.filter (fun j=> key j≤ key i)
 let candidates:=Y.filter (fun i=> r≤∑j∈low i,w j)
 have cand:candidates.Nonempty:=by
  obtain ⟨k,hk,h⟩:=exists_max_image Y key yn
  have e:low k=Y:=by ext i;simp only[low,mem_filter];exact ⟨And.left,fun hi=>⟨hi,h i hi⟩⟩
  exact ⟨k,mem_filter.mpr ⟨hk,e ▸ rb⟩⟩
 obtain ⟨p,hp,minp⟩:=exists_min_image candidates key cand
 obtain ⟨py,pr⟩:=mem_filter.mp hp
 let H:=Y.filter (fun j=> key j< key p)
 let B:=Y.filter (fun j=> key j=key p)
 have hb:Disjoint H B:=by
  apply Finset.disjoint_left.mpr;intro j hj h
  exact (ne_of_lt (mem_filter.mp hj).2) (mem_filter.mp h).2
 have union:H∪B=low p:=by
  ext j;simp only[H,B,low,mem_union,mem_filter]
  constructor
  · rintro (⟨yh,h⟩|⟨yh,h⟩)
    · exact ⟨yh,h.le⟩
    · exact ⟨yh,h.le⟩
  · rintro ⟨yh,h⟩;rcases lt_or_eq_of_le h with lt|eq
    · exact Or.inl ⟨yh,lt⟩
    · exact Or.inr ⟨yh,eq⟩
 let a:=∑j∈H,w j
 let b:=∑j∈B,w j
 have aplus:r≤ a+b:=by rw[←union,sum_union hb]at pr;exact pr
 have prev:a< r:=by
  rcases H.eq_empty_or_nonempty with h|h
  · simpa only[a,h,sum_empty]using rp
  · obtain ⟨k,kh,km⟩:=exists_max_image H key h
    obtain ⟨ky,klt⟩:=mem_filter.mp kh
    have e:low k=H:=by
     ext j;simp only[low,H,mem_filter]
     exact ⟨fun z=>⟨z.1,lt_of_le_of_lt z.2 klt⟩,fun z=>⟨z.1,km j (mem_filter.mpr z)⟩⟩
    by_contra! inv
    have kc:k∈candidates:=mem_filter.mpr ⟨ky,e ▸ inv⟩
    exact (not_le_of_gt klt) (minp k kc)
 have bpos:0< b:=by linarith
 let c:=(r-a)/b
 have cn:0≤ c:=div_nonneg (by linarith only[prev]) bpos.le
 have cu:c≤1:=(div_le_one₀ bpos).mpr (by linarith only[aplus])
 have cb:c*b=r-a:=div_mul_cancel₀ _ (ne_of_gt bpos)
 let x:V→ℝ:=fun j=>(if j∈H then w j else 0)+(if j∈B then c*w j else 0)
 have box(j:V):0≤ x j∧x j≤ if j∈Y then w j else 0:=by
  by_cases yh:j∈Y
  · rw[if_pos yh]
    by_cases h:j∈H
    · have nb:j∉B:=fun e=> Finset.disjoint_left.mp hb h e
      simp only[x,h,nb,if_true,if_false,add_zero];exact ⟨nn j yh,le_rfl⟩
    · by_cases e:j∈B
      · simp only[x,h,e,if_true,if_false,zero_add];exact ⟨mul_nonneg cn (nn j yh),mul_le_of_le_one_left (nn j yh) cu⟩
      · simp[x,h,e,nn j yh]
  · have h:j∉H:=fun z=> yh (mem_filter.mp z).1
    have e:j∉B:=fun z=> yh (mem_filter.mp z).1
    simp[x,h,e,yh]
 have filt (S:Finset V)(sub:S⊆Y):Y.filter (fun i=> i∈S)=S:=by
  ext i;simp only[mem_filter];exact ⟨And.right,fun z=>⟨sub z,z⟩⟩
 have hsub:H⊆Y:=filter_subset _ _
 have bsub:B⊆Y:=filter_subset _ _
 have sz:(∑j∈Y,x j)=r:=by
  simp only[x,sum_add_distrib,←sum_filter,filt H hsub,filt B bsub,←mul_sum]
  change a+c*b=r;linarith only[cb]
 refine ⟨p,py,prev,pr,x,box,sz,?_⟩
 intro J sub
 have term(j:V)(jy:j∈Y):
   (if j∈J then w j*(d p-d j) else 0)≤ x j*(d p-d j):=by
  by_cases h:j∈H
  · have e:j∉B:=fun z=> disjoint_left.mp hb h z
    have pos:=mul_nonneg (nn j jy) (sub_nonneg.mpr (mono j jy p py (mem_filter.mp h).2.le))
    simp only[x,h,e,if_true,if_false,add_zero];split <;> first|exact le_rfl|exact pos
  · by_cases e:j∈B
    · have ek:key j=key p:=(mem_filter.mp e).2
      have ew:d j=d p:=le_antisymm (mono j jy p py ek.le) (mono p py j jy ek.ge)
      simp[ew]
    · have ge:d p≤ d j:=mono p py j jy (le_of_not_gt (fun z=> h (mem_filter.mpr ⟨jy,z⟩)))
      have neg:=mul_nonpos_of_nonneg_of_nonpos (nn j jy) (sub_nonpos.mpr ge)
      simp only[x,h,e,if_false,zero_add,zero_mul];split <;> first|exact neg|exact le_rfl
 have tot:=sum_le_sum term
 rw[←sum_filter,filt J sub]at tot
 have e:(∑j∈Y,x j*(d p-d j))=r*d p-∑j∈Y,x j*d j:=by
  simp_rw[mul_sub];rw[sum_sub_distrib,←sum_mul,sz]
 rw[e]at tot
 linarith only [tot,mul_comm (d p) r]

omit [DecidableEq V] in
lemma lexCost (d:V→ℝ)(r:V→ℕ)(i j:V)(h:(toLex (d i,r i):ℝ ×ₗ ℕ)≤ toLex (d j,r j)):d i≤ d j:=by
 rcases Prod.Lex.toLex_le_toLex.mp h with e|e
 · exact e.le
 · exact e.1.le
omit [DecidableEq V] in
lemma lexRank (d:V→ℝ)(r:V→ℕ)(i j:V)(h:d i≤ d j)(k:r i< r j):
 (toLex (d i,r i):ℝ ×ₗ ℕ)< toLex (d j,r j):=by
 apply Prod.Lex.toLex_lt_toLex.mpr
 rcases lt_or_eq_of_le h with e|e
 · exact Or.inl e
 · exact Or.inr ⟨e,k⟩
end PhysicalPriceOrder
namespace Ramsey13SimpleFrame29
open Finset
private abbrev Site:=Fin 13
private abbrev P:=Fin 52
private abbrev Mask:=Fin 39
private def adj(i j:Site):Bool:=((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
private def mask(k:Mask):ℕ:=(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0
private def seed(b:Bool):ℕ:=if b then 581 else 85
private def mass(m:ℕ)(w:Site→ℝ):ℝ:=∑i∈univ.filter (fun i:Site=> m.testBit i.val=true),w i
end Ramsey13SimpleFrame29
namespace WeightedMantelAnti29
open Finset
variable {V:Type} [Fintype V] [DecidableEq V]
private def qval(A:V→ V→ Bool)(w:V→ℝ):ℝ:=∑i,∑j,if A i j then w i*w j else 0
private def total(w:V→ℝ):ℝ:=∑i,w i
theorem mantle(A:V→ V→ Bool)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)(w:V→ℝ)(nn:∀i,0≤ w i):
 2*qval A w≤(total w)^2:=by
 classical
 by_cases hn:(univ:Finset V).Nonempty
 · let d(i:V):ℝ:=∑j,if A i j then w j else 0
   obtain ⟨k,_,maxi⟩:=univ.exists_max_image d hn
   let S:=univ.filter (fun j=> A k j=true)
   let D:=d k
   have dm:(∑j∈S,w j)=D:=by
    unfold S D d
    rw[sum_filter]
   have co:(∑j∈Sᶜ,w j)=total w-D:=by
    have e:=sum_add_sum_compl S w;rw[dm]at e
    change D+_=total w at e;linarith
   have ind:∀i∈S,∀j∈S,A i j=false:=fun i hi j hj=> tri k i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
   have ds:∀i∈S,d i≤ total w-D:=by
    intro i hi;unfold d
    rw[←sum_add_sum_compl S (fun j=> if A i j then w j else 0),←co]
    have z:(∑j∈S,if A i j then w j else 0)=0:=by
     apply sum_eq_zero;intro j hj;simp[ind i hi j hj]
    rw[z,zero_add];apply sum_le_sum;intro j _
    split <;> simp[nn j]
   have q:qval A w=∑i,w i*d i:=by
    unfold qval d;apply sum_congr rfl;intro i _;rw[mul_sum]
    apply sum_congr rfl;intro j _;split <;> simp
   have f1:(∑i∈S,w i*d i)≤ D*(total w-D):=by
    calc _≤∑i∈S,w i*(total w-D):=sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left (ds i hi) (nn i)
         _=_:=by rw[←sum_mul,dm]
   have f2:(∑i∈Sᶜ,w i*d i)≤(total w-D)*D:=by
    calc _≤∑i∈Sᶜ,w i*D:=sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
         _=_:=by rw[←sum_mul,co]
   rw[q,←sum_add_sum_compl S (fun i=> w i*d i)]
   nlinarith only[f1,f2,sq_nonneg (total w-2*D)]
 · have e:(univ:Finset V)=∅:=not_nonempty_iff_eq_empty.mp hn
   simp only[qval,total,e,sum_empty,mul_zero];positivity

private def Sol(A:V→ V→ Bool)(w:V→ℝ):Prop:=∃x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)∧total x=total w/2∧25*qval A x≤(total w)^2

theorem largeAnti(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (w:V→ℝ)(nn:∀i,0≤ w i)(tp:0< total w)(bad:¬Sol A w)
 (S N:Finset V)(dis:Disjoint S N)(ind:∀i∈S,∀j∈S,A i j=false)
 (hood:∀i∈S,∀j,A i j=true→ j∈N)
 (large:5*total w≤23*(∑i∈S,w i)):
 total w<2*(∑i∈N,w i):=by
 classical
 let R:Finset V:=(S∪N)ᶜ
 let a:ℝ:=∑i∈S,w i
 let b:ℝ:=∑i∈N,w i
 let c:ℝ:=∑i∈R,w i
 have an:0≤ a:=sum_nonneg (fun i _=> nn i)
 have ac: a+b+c=total w:=by
  dsimp only[a,b,c,R,total];rw[←sum_union dis,sum_add_sum_compl]
 have ca:a< total w/2:=by
  by_contra! h
  have ap:0< a:=by linarith
  let r:=total w/(2*a)
  have f:0≤ r∧r≤1:=⟨div_nonneg tp.le (by positivity),(div_le_one₀ (by positivity)).mpr (by linarith)⟩
  let x:V→ℝ:=fun i=> if i∈S then r*w i else 0
  apply bad;refine ⟨x,?_ ,?_ ,?_⟩
  · intro i;by_cases e:i∈S <;> simp[x,e,nn i,mul_nonneg f.1 (nn i),mul_le_of_le_one_left (nn i) f.2]
  · unfold total x;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
    have eq:univ.filter (fun i:V=> i∈S)=S:=by ext i;simp
    rw[eq];change r*a=total w/2;dsimp only[r];field_simp
  · have z:qval A x=0:=by
     unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
     by_cases si:i∈S <;> by_cases sj:j∈S <;> simp[x,si,sj,ind]
    rw[z];nlinarith only[sq_nonneg (total w)]
 by_contra! hc
 let t:=total w/2-a
 have tn:0< t:=by dsimp only[t];linarith
 have tc:t≤ c:=by dsimp only[t];change 2*b≤ total w at hc;linarith
 have cp:0< c:=tn.trans_le tc
 let r:=t/c
 have f:0≤ r∧r≤1:=⟨div_nonneg tn.le cp.le,(div_le_one₀ cp).mpr tc⟩
 let y:V→ℝ:=fun i=> if i∈R then r*w i else 0
 let x:V→ℝ:=fun i=> if i∈S then w i else y i
 have yn:∀i,0≤ y i:=fun i=> by unfold y;split <;> positivity [nn i,f.1]
 have ym:total y=t:=by
  unfold total y;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
  have eq:univ.filter (fun i:V=> i∈R)=R:=by ext i;simp
  rw[eq];change r*c=t;dsimp only[r];field_simp
 have y0(i)(hi:i∈S):y i=0:=by
  have n:i∉R:=by simp[R,hi]
  simp[y,n]
 have q:qval A x=qval A y:=by
  unfold qval
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases e:A i j=true
  · simp only[e,if_true]
    by_cases si:i∈S
    · have nj:j∈N:=hood i si j e
      have sj:j∉S:=fun h=> Bool.false_ne_true (ind i si j h|>.symm.trans e)
      have nr:j∉R:=by simp[R,nj]
      simp[x,y,si,sj,nr,y0 i si]
    · by_cases sj:j∈S
      · have ni:i∈N:=hood j sj i ((sy j i).trans e)
        have nr:i∉R:=by simp[R,ni]
        simp[x,y,si,sj,nr,y0 j sj]
      · simp[x,si,sj]
  · have ne:A i j=false:=Bool.eq_false_of_not_eq_true e;simp[ne]
 have m:=mantle A tri y yn
 rw[ym]at m
 have tu:t≤13*total w/46:=by change 5*total w≤23*a at large;dsimp only[t];linarith only[large]
 have lim:25*t^2≤2*(total w)^2:=by
  have u:=mul_nonneg (sub_nonneg.mpr tu) (show 0≤13*total w/46+t by positivity)
  nlinarith only[u,sq_nonneg (total w)]
 apply bad;refine ⟨x,?_ ,?_ ,?_⟩
 · intro i
   by_cases e:i∈S
   · simp[x,e,nn i]
   · by_cases g:i∈R <;> simp[x,y,e,g,nn i,mul_nonneg f.1 (nn i),mul_le_of_le_one_left (nn i) f.2]
 · have eq(i:V):x i=(if i∈S then w i else 0)+y i:=by
    by_cases e:i∈S
    · simp[x,e,y0 i e]
    · simp[x,e]
   unfold total;simp_rw[eq];rw[sum_add_distrib,←sum_filter]
   have em:univ.filter (fun i:V=> i∈S)=S:=by ext i;simp
   rw[em];change a+total y=total w/2;rw[ym];dsimp only[t];ring
 · rw[q];linarith only[m,lim]
end WeightedMantelAnti29
namespace PhysicalPriceHalf
open Finset WeightedMantelAnti29
variable {V:Type} [Fintype V] [DecidableEq V]
private def bi(A:V→ V→ Bool)(u v:V→ℝ):ℝ:=∑i,∑j,if A i j then u i*v j else 0
private def load(A:V→ V→ Bool)(X:Finset V)(w:V→ℝ)(j:V):ℝ:=∑i,if i∈X∧A j i=true then w i else 0
omit [DecidableEq V] in
theorem biSym(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(u v:V→ℝ):bi A u v=bi A v u:=by
 unfold bi;rw[sum_comm];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _;rw[sy i j,mul_comm]
omit [DecidableEq V] in
theorem biAdd(A:V→ V→ Bool)(u v:V→ℝ):qval A (fun i=> u i+v i)=bi A u u+bi A u v+bi A v u+bi A v v:=by
 unfold qval bi
 have term(i j:V):(if A i j then (u i+v i)*(u j+v j) else 0)=
  (if A i j then u i*u j else 0)+(if A i j then u i*v j else 0)+
  (if A i j then v i*u j else 0)+(if A i j then v i*v j else 0):=by
   by_cases e:A i j=true <;> simp[e];ring
 simp_rw[term,sum_add_distrib]
theorem indZero(A:V→ V→ Bool)(X:Finset V)(u:V→ℝ)(zero:∀i,i∉X→ u i=0)
 (ind:∀i∈X,∀j∈X,A i j=false):bi A u u=0:=by
 unfold bi;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
 by_cases a:i∈X
 · by_cases b:j∈X
   · simp[ind i a j b]
   · simp[zero j b]
 · simp[zero i a]
/-- In a bad capacity profile, for every two disjoint independent blocks
whose union reaches a half and the first block does not, there is one
neighbour-price witness p. All subcollections J yield simultaneous strict
quadratic inequalities at that same price (not independently chosen). -/
theorem witnessProfile(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (w:V→ℝ)(wn:∀i,0≤ w i)(bad:¬Sol A w)
 (X Y:Finset V)(dis:Disjoint X Y)(xi:∀i∈X,∀j∈X,A i j=false)(yi:∀i∈Y,∀j∈Y,A i j=false)
 (small:(∑i∈X,w i)< total w/2)(cover:total w/2≤(∑i∈X,w i)+∑j∈Y,w j):
 ∃p∈Y, (∑j∈Y.filter (fun j=> load A X w j< load A X w p),w j)< total w/2-∑i∈X,w i ∧
 total w/2-∑i∈X,w i≤(∑j∈Y.filter (fun j=> load A X w j≤ load A X w p),w j) ∧
 ∀J⊆Y,(total w)^2<
 50*(load A X w p*(total w/2-∑i∈X,w i)-∑j∈J,w j*(load A X w p-load A X w j)):=by
 classical
 let r:=total w/2-∑i∈X,w i
 let d:=load A X w
 have rn:0< r:=sub_pos.mpr small
 have rb:r≤∑j∈Y,w j:=by dsimp only[r];linarith only[cover]
 obtain ⟨p,py,prLow,prHigh,z,bx,sz,price⟩:=FinitePriceHalf.priceData Y w d (fun j _=> wn j) r rn rb
 let u:V→ℝ:=fun i=> if i∈X then w i else 0
 have zz(j:V)(jy:j∉Y):z j=0:=by
  have b:=bx j;rw[if_neg jy]at b;exact le_antisymm b.2 b.1
 have uz(j:V)(jx:j∉X):u j=0:=by simp[u,jx]
 have uw:total u=∑i∈X,w i:=by unfold total u;rw[←sum_filter];congr 1;ext;simp
 have zw:total z=r:=by
  change (∑j,z j)=r
  rw[←sum_add_sum_compl Y z,sz]
  have zero:(∑j∈Yᶜ,z j)=0:=sum_eq_zero fun j hj=> zz j (mem_compl.mp hj)
  rw[zero,add_zero]
 have box(j:V):0≤ u j+z j∧u j+z j≤ w j:=by
  by_cases a:j∈X
  · have b:j∉Y:=fun y=> disjoint_left.mp dis a y
    simp[u,a,zz j b,wn j]
  · have b: (if j∈Y then w j else 0)≤ w j:=by split <;> first|exact le_rfl|exact wn j
    simp only[u,a,if_false,zero_add];exact ⟨(bx j).1,(bx j).2.trans b⟩
 have ms:total (fun i=> u i+z i)=total w/2:=by
  unfold total;rw[sum_add_distrib];change total u+total z=total w/2;rw[uw,zw];dsimp only[r];ring
 have cross:bi A z u=∑j∈Y,z j*d j:=by
  unfold bi
  have e(j:V):(∑i,if A j i then z j*u i else 0)=z j*d j:=by
   unfold d load;rw[mul_sum];apply sum_congr rfl;intro i _
   by_cases a:i∈X <;> by_cases h:A j i=true <;> simp[u,a,h]
  simp_rw[e];rw[←sum_add_sum_compl Y]
  have e0:(∑j∈Yᶜ,z j*d j)=0:=sum_eq_zero fun j hj=> by rw[zz j (mem_compl.mp hj),zero_mul]
  rw[e0,add_zero]
 have charge:qval A (fun i=> u i+z i)=2*∑j∈Y,z j*d j:=by
  rw[biAdd,indZero A X u uz xi,indZero A Y z zz yi,biSym A sy u z,cross];ring
 have cut:(total w)^2<50*(∑j∈Y,z j*d j):=by
  by_contra! h
  apply bad;refine ⟨fun i=> u i+z i,box,ms,?_⟩;rw[charge];linarith only[h]
 refine ⟨p,py,prLow,prHigh,fun J sub=>?_⟩
 have pr:=price J sub
 change (total w)^2<50*(d p*r-_) 
 linarith only[cut,pr]
theorem witness(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (w:V→ℝ)(wn:∀i,0≤ w i)(bad:¬Sol A w)
 (X Y:Finset V)(dis:Disjoint X Y)(xi:∀i∈X,∀j∈X,A i j=false)(yi:∀i∈Y,∀j∈Y,A i j=false)
 (small:(∑i∈X,w i)< total w/2)(cover:total w/2≤(∑i∈X,w i)+∑j∈Y,w j):
 ∃p∈Y,∀J⊆Y,(total w)^2<
 50*(load A X w p*(total w/2-∑i∈X,w i)-∑j∈J,w j*(load A X w p-load A X w j)):=by
 obtain ⟨p,py,_,_,c⟩:=witnessProfile A sy w wn bad X Y dis xi yi small cover
 exact ⟨p,py,c⟩
end PhysicalPriceHalf
namespace PhysicalOrderedGraph
open Finset WeightedMantelAnti29 PhysicalPriceHalf
variable {V:Type} [Fintype V] [DecidableEq V]
private def contacts(A:V→ V→ Bool)(X:Finset V)(j:V):Finset V:=X.filter (fun i=> A j i=true)
private def key(A:V→ V→ Bool)(X:Finset V)(w:V→ℝ)(j:V):ℝ ×ₗ ℕ:=toLex (load A X w j,(contacts A X j).card)
lemma massLoad(A:V→ V→ Bool)(X:Finset V)(w:V→ℝ)(j:V):load A X w j=∑i∈contacts A X j,w i:=by
 unfold load contacts;rw[sum_filter];rw[←sum_filter]
 have eq:univ.filter (fun i=> i∈X∧A j i=true)=X.filter (fun i=> A j i=true):=by ext i;simp
 rw[eq,sum_filter]
lemma keySubset(A:V→ V→ Bool)(X:Finset V)(w:V→ℝ)(wn:∀i,0≤ w i)(i j:V)(ss:contacts A X i⊂contacts A X j):
 key A X w i< key A X w j:=by
 apply PhysicalPriceOrder.lexRank
 · rw[massLoad,massLoad];exact sum_le_sum_of_subset_of_nonneg ss.1 (fun k _ _=> wn k)
 · exact Finset.card_lt_card ss
theorem orderedProfile(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (w:V→ℝ)(wn:∀i,0≤ w i)(bad:¬Sol A w)
 (X Y:Finset V)(dis:Disjoint X Y)(xi:∀i∈X,∀j∈X,A i j=false)(yi:∀i∈Y,∀j∈Y,A i j=false)
 (small:(∑i∈X,w i)< total w/2)(cover:total w/2≤(∑i∈X,w i)+∑j∈Y,w j):
 ∃p∈Y, (∑j∈Y.filter (fun j=> key A X w j< key A X w p),w j)< total w/2-∑i∈X,w i ∧
 total w/2-∑i∈X,w i≤(∑j∈Y.filter (fun j=> key A X w j≤ key A X w p),w j) ∧
 ∀J⊆Y,(total w)^2<
 50*(load A X w p*(total w/2-∑i∈X,w i)-∑j∈J,w j*(load A X w p-load A X w j)):=by
 classical
 let r:=total w/2-∑i∈X,w i
 let d:=load A X w
 have rn:0< r:=sub_pos.mpr small
 have rb:r≤∑j∈Y,w j:=by dsimp only[r];linarith only[cover]
 obtain ⟨p,py,prLow,prHigh,z,bx,sz,price⟩:=PhysicalPriceOrder.orderedPrice (key A X w) Y w d
  (fun i _ j _ h=> PhysicalPriceOrder.lexCost d (fun j=>(contacts A X j).card) i j h) (fun j _=> wn j) r rn rb
 let u:V→ℝ:=fun i=> if i∈X then w i else 0
 have zz(j:V)(jy:j∉Y):z j=0:=by
  have b:=bx j;rw[if_neg jy]at b;exact le_antisymm b.2 b.1
 have uz(j:V)(jx:j∉X):u j=0:=by simp[u,jx]
 have uw:total u=∑i∈X,w i:=by unfold total u;rw[←sum_filter];congr 1;ext;simp
 have zw:total z=r:=by
  change (∑j,z j)=r
  rw[←sum_add_sum_compl Y z,sz]
  have zero:(∑j∈Yᶜ,z j)=0:=sum_eq_zero fun j hj=> zz j (mem_compl.mp hj)
  rw[zero,add_zero]
 have box(j:V):0≤ u j+z j∧u j+z j≤ w j:=by
  by_cases a:j∈X
  · have b:j∉Y:=fun y=> disjoint_left.mp dis a y
    simp[u,a,zz j b,wn j]
  · have b: (if j∈Y then w j else 0)≤ w j:=by split <;> first|exact le_rfl|exact wn j
    simp only[u,a,if_false,zero_add];exact ⟨(bx j).1,(bx j).2.trans b⟩
 have ms:total (fun i=> u i+z i)=total w/2:=by
  unfold total;rw[sum_add_distrib];change total u+total z=total w/2;rw[uw,zw];dsimp only[r];ring
 have cross:bi A z u=∑j∈Y,z j*d j:=by
  unfold bi
  have e(j:V):(∑i,if A j i then z j*u i else 0)=z j*d j:=by
   unfold d load;rw[mul_sum];apply sum_congr rfl;intro i _
   by_cases a:i∈X <;> by_cases h:A j i=true <;> simp[u,a,h]
  simp_rw[e];rw[←sum_add_sum_compl Y]
  have e0:(∑j∈Yᶜ,z j*d j)=0:=sum_eq_zero fun j hj=> by rw[zz j (mem_compl.mp hj),zero_mul]
  rw[e0,add_zero]
 have charge:qval A (fun i=> u i+z i)=2*∑j∈Y,z j*d j:=by
  rw[biAdd,indZero A X u uz xi,indZero A Y z zz yi,biSym A sy u z,cross];ring
 have cut:(total w)^2<50*(∑j∈Y,z j*d j):=by
  by_contra! h
  apply bad;refine ⟨fun i=> u i+z i,box,ms,?_⟩;rw[charge];linarith only[h]
 refine ⟨p,py,prLow,prHigh,fun J sub=>?_⟩
 have pr:=price J sub
 change (total w)^2<50*(d p*r-_) 
 linarith only[cut,pr]

end PhysicalOrderedGraph
namespace TwelveCSimplePrice31
open Finset H14Moment ErdosPhysicalShrink25 PhysicalOrderedGraph PhysicalPriceHalf
private abbrev Site:=Fin 12
private abbrev W:=Wt 12
private abbrev adj:=TwelveCMinimalProfile31.adj
private abbrev mat:=TwelveCMinimalProfile31.mat
private def mask(m:Nat):Finset Site:=univ.filter (fun i=> m.testBit i.val)
private def mass(m:Nat)(w:W):ℝ:=∑i∈mask m,w i
private def Data(a b:Nat)(p:Site)(w:W):Prop:=
 (∑j∈(mask b).filter (fun j=> contacts adj (mask a) j⊂contacts adj (mask a) p),w j)< totalW w/2-mass a w ∧
 totalW w/2-mass a w≤∑j∈(mask b).filter (fun j=>¬(contacts adj (mask a) p⊂contacts adj (mask a) j)),w j ∧
 ∀J:Nat,mask J⊆mask b→(totalW w)^2<50*(load adj (mask a) w p*(totalW w/2-mass a w)-∑j∈mask J,w j*(load adj (mask a) w p-load adj (mask a) w j))
lemma sy:∀i j:Site,adj i j=adj j i:=by decide +kernel
lemma solEq(w:W):Sol mat w↔WeightedMantelAnti29.Sol adj w:=by
 have q(x:W):qval mat x=WeightedMantelAnti29.qval adj x:=by
  unfold qval mat TwelveCMinimalProfile31.mat WeightedMantelAnti29.qval
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
 constructor <;> rintro ⟨x,bd,sz,pay⟩ <;> refine ⟨x,bd,sz,?_⟩
 · rwa[←q]
 · rwa[q]
lemma transport(a b:Nat)(p q:Site)(w:W)(same:contacts adj (mask a) p=contacts adj (mask a) q)(h:Data a b p w):Data a b q w:=by
 have eq:load adj (mask a) w p=load adj (mask a) w q:=by rw[massLoad,massLoad,same]
 unfold Data at h ⊢;rw[←same,←eq];exact h
theorem initial(w:W)(h:TwelveCMinimalProfile31.Profile w)(bad:¬Sol mat w):∃p∈([0,1,3,4]:List Site),Data 1348 27 p w:=by
 classical
 let X:=mask 1348
 let Y:=mask 27
 let Z:=mask (4095^^^(1348|||27))
 have xy:Disjoint X Y:=by decide +kernel
 have z:Disjoint Z (X∪Y):=by decide +kernel
 have all:X∪Y∪Z=univ:=by decide +kernel
 have xi:TwelveCMinimalProfile31.Indep X:=by unfold TwelveCMinimalProfile31.Indep;decide +kernel
 have yi:TwelveCMinimalProfile31.Indep Y:=by unfold TwelveCMinimalProfile31.Indep;decide +kernel
 have zi:TwelveCMinimalProfile31.Indep Z:=by unfold TwelveCMinimalProfile31.Indep;decide +kernel
 have a:=h.2.2.2.1 X xi
 have b:=h.2.2.2.1 Z zi
 have e:=sum_union (f:=w) xy
 have t:=sum_union (f:=w) z.symm
 rw[all,e]at t
 change (totalW w)=_ at t
 have small:(∑i∈X,w i)< WeightedMantelAnti29.total w/2:=by
  change (∑i∈X,w i)< totalW w/2
  linarith only[a,h.2.1]
 have cover:WeightedMantelAnti29.total w/2≤(∑i∈X,w i)+∑j∈Y,w j:=by
  change totalW w/2≤_;linarith only[b,t,h.2.1]
 have bb:¬WeightedMantelAnti29.Sol adj w:=fun s=> bad ((solEq w).mpr s)
 obtain ⟨p,hp,lo,hi,pr⟩:=orderedProfile adj sy w h.1 bb X Y xy xi yi small cover
 have pd:Data 1348 27 p w:=by
  refine ⟨?_,?_,fun J sub=> pr (mask J) sub⟩
  · apply lt_of_le_of_lt _ lo
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _=> h.1 j)
    intro j hj;exact mem_filter.mpr ⟨(mem_filter.mp hj).1,keySubset adj X w h.1 j p (mem_filter.mp hj).2⟩
  · apply hi.trans _
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _=> h.1 j)
    intro j hj;exact mem_filter.mpr ⟨(mem_filter.mp hj).1,fun st=> not_lt_of_ge (mem_filter.mp hj).2 (keySubset adj X w h.1 p j st)⟩
 have rep:∀p∈Y,∃q∈([0,1,3,4]:List Site),contacts adj X p=contacts adj X q:=by decide +kernel
 obtain ⟨q,hq,e⟩:=rep p hp
 exact ⟨q,hq,transport 1348 27 p q w e pd⟩
end TwelveCSimplePrice31
namespace TwelveCPriceRootCompact31
open Finset H14Moment ErdosPhysicalShrink25 TwelveCSimplePrice31
private abbrev Proper:Prop:=∀w:W,(∀i,0≤ w i)→(∃i,w i=0)→ Sol mat w
private abbrev Case(p:Site):Prop:=∀w:W,TwelveCMinimalProfile31.Profile w→(∀i,0< w i)→¬Sol mat w→ Data 1348 27 p w→ False
/-- The alternate split retains the original mathematical C profile and
    adds only the exact first price disjunction. All other physical row
    semantics may be inlined by separate terminal proofs. -/
theorem all(proper:Proper)(p0:Case 0)(p1:Case 1)(p34:Case 3∧Case 4)
 (w:Wt 16)(nn:∀i,0≤ w i)(pos:0< totalW w)
 (cap:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,TwelveCMinimalProfile31.fullAdj i j=false)→5*(∑i∈I,w i)<2*totalW w)
 (atom:∀i,5*w i< totalW w)
 (gain:∀I:Finset (Fin 16),(∀i∈I,∀j∈I,TwelveCMinimalProfile31.fullAdj i j=false)→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈univ.filter (fun j=>∃i∈I,TwelveCMinimalProfile31.fullAdj i j=true),w j))
 (cut:∀I:Finset (Fin 16),3*(totalW w)^2<50*(∑i,∑j,if TwelveCMinimalProfile31.fullAdj i j=true∧(i∈I↔j∈I) then w i*w j else 0))
 (edit:∀C:Fin 16→ Fin 5,(totalW w)^2<1000*(∑i,∑j,if TwelveCMinimalProfile31.fullAdj i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then w i*w j else 0))
 (pent:∀e:Fin 5→ Fin 16,(∀i j,TwelveCMinimalProfile31.fullAdj (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w):Sol TwelveCMinimalProfile31.fullMat w:=by
 apply TwelveCMinimalProfile31.bridge _ w nn pos cap atom gain cut edit pent
 intro v h
 by_contra bad
 have positive(i:Site):0< v i:=by
  by_contra! no;apply bad;apply proper v h.1;exact ⟨i,le_antisymm no (h.1 i)⟩
 obtain ⟨p,hp,pr⟩:=TwelveCSimplePrice31.initial v h bad
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
 rcases hp with rfl|rfl|rfl|rfl
 · exact p0 v h positive bad pr
 · exact p1 v h positive bad pr
 · exact p34.1 v h positive bad pr
 · exact p34.2 v h positive bad pr
end TwelveCPriceRootCompact31
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H3_R2
open Finset H14Moment ErdosPhysicalShrink25 TwelveCSimplePrice31
def H1 : Prop := TwelveCPriceRootCompact31.Proper
def H2 : Prop := TwelveCPriceRootCompact31.Case 0
def H3 : Prop := TwelveCPriceRootCompact31.Case 1
def H4 : Prop := TwelveCPriceRootCompact31.Case 3 ∧ TwelveCPriceRootCompact31.Case 4
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1.H3:=by
 classical
 intro h1 h2 h3 h4 a w nn pos upper atom gain cut edit pent
 obtain ⟨x,bd,sz,pay⟩:=TwelveCPriceRootCompact31.all h1 h2 h3 h4 w nn pos upper atom gain cut edit pent
 refine ⟨x,bd,sz,?_⟩
 have q:qval TwelveCMinimalProfile31.fullMat x=∑i:Fin 16,∑j:Fin 16,if TwelveCMinimalProfile31.fullAdj i j then x i*x j else 0:=by
  unfold qval TwelveCMinimalProfile31.fullMat
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases h:TwelveCMinimalProfile31.fullAdj i j=true <;> simp[h]
 rw[q]at pay;exact pay
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1_H3_R2
