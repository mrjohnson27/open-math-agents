import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-!
# Every saturated subquartic triangle-free template compresses to at most thirteen sites

All finite triangle-free targets of maximum degree at most four, with every
nonedge closed by a common neighbor, have order at most fourteen and map into
another such target of order at most thirteen. In
particular every graph admitting a homomorphism to any such target already
maps to a target of order at most thirteen. No enumeration of unlabeled graphs
is needed. The two remaining hypotheses ask for sparse halves on the bounded
class and its complement; they do not assert a proof of unrestricted #128.

The radius-two count forces regularity above order thirteen. The adjacency
matrix recurrence and fifth traces in F_5 exclude sixteen and seventeen.
At order fifteen, all double common-neighbor pairs must occur in distinct
opposite-diagonal pairs, contradicting their odd number. At order fourteen,
a three-common pair forces diameter two to cover everything through at most
six further incidences, giving order at most thirteen. Unless two vertices
are false twins, the same opposite-diagonal argument is then impossible.
Removing a twin preserves degree, saturation and the homomorphism class.
Separate explicit graphs certify sharpness; these examples are not needed
for the reduction and are omitted from this submission.

Credit: @damred for this independent structural argument, finite witnesses and
Lean formalization. Enumerated-order context: Brinkmann, Goedgebeur and
Schlage-Puchta, maximal triangle-free graph catalogs (House of Graphs); no
catalog enumeration is required here. The separate asymptotic diameter-two
question is Erdős #133, not this sparse-half conjecture. No claim of priority,
or of a solution of all triangle-free graphs.
-/
namespace OMA.R_Erdos128_erdos_128_R27


/-! Pentagon congruence for a regular diameter-two graph in terms of its
    codegree-excess matrix. This is purely a finite graph/small-host calculation. -/
namespace QuarticTrace
open Matrix Finset
variable {V:Type} [Fintype V] [DecidableEq V]

/-- The order-five recurrence. It is valid without a commutation assumption on
    A and P. The relation expresses the excess common-neighbour count. -/
theorem fifth {R:Type} [Ring R] (A J P : R) (d k:ℤ)
 (square:A*A=J-A+(d-1)•(1:R)+P) (row:J*A=d•J) (erow:P*J=k•J) :
 A^5 = (d^3-2*d+1+(d-2)*k)•J + (d^2+d-1)•A -((2*d-1)*(d-1)) • (1:R)
   +(3-4*d)•P+(2*d+1)•(P*A) - (2:ℤ)•(P*P) + (P*P)*A := by
 have pA2 : (P*A)*A = k•J - P*A + (d-1)•P + P*P := by
  rw[mul_assoc,square,mul_add,mul_add,mul_sub,erow,mul_smul_comm,mul_one]
 have s3 : A^3 = (d-1)•J+d•A-(d-1)•(1:R)-P+P*A := by
  rw[show (3:ℕ)=2+1 by decide,pow_succ,pow_two,square]
  simp only [add_mul,sub_mul,smul_mul_assoc,one_mul,row,square]
  module
 have s4 : A^4 = (d^2+k)•J+(1-2*d)•A+(d*(d-1))•(1:R)+(2*d-1)•P-(2:ℤ)•(P*A)+P*P := by
  rw[show (4:ℕ)=3+1 by decide,pow_succ,s3]
  simp only[add_mul,sub_mul,smul_mul_assoc,one_mul,row,square,pA2]
  module
 rw[show (5:ℕ)=4+1 by decide,pow_succ,s4]
 simp only[add_mul,sub_mul,smul_mul_assoc,one_mul,row,square,pA2]
 module

end QuarticTrace

namespace QuarticRows
open Matrix Finset SimpleGraph
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

private def count (u v:V) : ℕ := ((G.neighborFinset u) ∩ G.neighborFinset v).card
private def extra (u v:V) : ℕ := (count G u v + (if G.Adj u v then 1 else 0)) - (if u=v then G.degree u else 1)
lemma count_symm (u v:V) : count G u v=count G v u := by simp[count,inter_comm]
lemma count_diag (u:V) : count G u u=G.degree u := by simp[count]
lemma c_mul (u v:V) : (G.adjMatrix ℕ * G.adjMatrix ℕ) u v = count G u v := by
 rw[G.adjMatrix_mul_apply];simp only[adjMatrix_apply,← Finset.sum_filter];simp only[sum_const,nsmul_eq_mul,mul_one]
 unfold count;apply congrArg Finset.card;ext w;simp[G.adj_comm]
omit [DecidableEq V] in
lemma row_adj (u:V) : (∑v:V, if G.Adj u v then 1 else 0)=G.degree u :=by
 rw[←sum_filter,←card_neighborFinset_eq_degree,G.neighborFinset_eq_filter];simp
lemma row_count (u:V) : (∑v:V,count G u v)=∑j∈G.neighborFinset u,G.degree j :=by
 simp_rw[←c_mul,G.adjMatrix_mul_apply];rw[sum_comm];simp only[adjMatrix_apply,row_adj]
lemma base_le (short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v ∧ G.Adj j v) (u v:V):
 (if u=v then G.degree u else 1) ≤ count G u v + (if G.Adj u v then 1 else 0) := by
 by_cases e:u=v
 · subst v;simp[count_diag]
 · by_cases a:G.Adj u v
   · simp[e,a]
   · obtain ⟨z,h,j⟩:=short u v e a
     have p:0<count G u v:=card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr h,(G.mem_neighborFinset v z).mpr j⟩⟩
     simp[e,a];omega
lemma total_base (u:V) : (∑v:V,if u=v then G.degree u else 1)+1=Fintype.card V+G.degree u :=by
 have H: ∀v:V,(if u=v then G.degree u else 1)+(if u=v then 1 else 0)=1+(if u=v then G.degree u else 0):=by intro v;split_ifs <;>omega
 have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _=>H v)
 simp only[sum_add_distrib]at s;simp at s;omega
lemma row_slack (short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v ∧ G.Adj j v)(u:V):
 (∑v:V,extra G u v)+Fintype.card V = (∑j∈G.neighborFinset u,G.degree j)+1 := by
 have p:=Finset.sum_congr (s₁:=univ) rfl (fun v _=>Nat.sub_add_cancel (base_le G short u v))
 change (∑v:V,(extra G u v + (if u=v then G.degree u else 1))) = ∑v:V,(count G u v + if G.Adj u v then 1 else 0) at p
 rw[sum_add_distrib,sum_add_distrib,row_adj,row_count] at p
 have o:=total_base G u;omega
lemma moore (short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v ∧ G.Adj j v)(cap:∀i,G.degree i≤4)(u:V):
 Fintype.card V ≤ 4*G.degree u+1 := by
 have h : (∑j∈G.neighborFinset u,G.degree j)≤∑_j∈G.neighborFinset u,4 :=sum_le_sum (fun j _=>cap j)
 simp at h;have r:=row_slack G short u;omega
lemma extra_symm (u v:V):extra G u v=extra G v u:=by
 by_cases e:u=v
 · subst v;rfl
 · simp[extra,e,Ne.symm (show u≠v from e),count_symm G u v,G.adj_comm u v]
lemma extra_diag (u:V):extra G u u=0:=by simp[extra,count_diag]
lemma extra_adj (tri:G.CliqueFree 3){u v:V}(uv:G.Adj u v):extra G u v=0:=by
 have empt:count G u v=0:=by
  apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr;intro z hz
  obtain ⟨hu,hv⟩:=mem_inter.mp hz
  exact tri {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(G.mem_neighborFinset u z).mp hu,(G.mem_neighborFinset v z).mp hv⟩)
 simp[extra,empt,uv,uv.ne]

end QuarticRows

namespace QuarticCongruence
open Matrix Finset SimpleGraph QuarticRows
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
private abbrev F := ZMod 5
private def ones : Matrix V V F := Matrix.of (fun _ _=>1)
private def defect : Matrix V V F := Matrix.of (fun i j=>(extra G i j : F))
lemma short_sq (short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v ∧ G.Adj j v)
 (reg:∀i,G.degree i=4) :
 G.adjMatrix F * G.adjMatrix F = ones-G.adjMatrix F+(3:ℤ)•(1:Matrix V V F)+defect G := by
 ext i j
 have c: (G.adjMatrix F*G.adjMatrix F) i j=(count G i j:F):=by
  rw[←c_mul,G.adjMatrix_mul_apply,G.adjMatrix_mul_apply,Nat.cast_sum]
  simp only [adjMatrix_apply];congr 1;ext v;split <;>simp_all
 rw[c]
 have hb:=Nat.sub_add_cancel (base_le G short i j)
 change extra G i j + (if i=j then G.degree i else 1)=count G i j+(if G.Adj i j then 1 else 0) at hb
 have h:=congrArg (fun t:ℕ=>(t:F)) hb
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,
  Matrix.of_apply,ones,defect,adjMatrix_apply,reg,Nat.cast_add] at *
 split_ifs at * <;> simp_all <;> linear_combination -h

omit [DecidableEq V] in
lemma regJ (reg:∀i,G.degree i=4):
 (ones : Matrix V V F)*G.adjMatrix F=(4:ℤ)•ones :=by
 ext i j;rw[G.mul_adjMatrix_apply];simp[ones,reg]

lemma small_defect (k:ℕ)(hk:k≤1)(row:∀i:V,∑j:V,extra G i j=k)(i j:V):extra G i j≤1:=by
 have h:=single_le_sum (s:=univ) (f:=extra G i) (fun u _=>Nat.zero_le (extra G i u)) (mem_univ j)
 rw[row] at h;omega
lemma pair_zero (k:ℕ)(hk:k≤1)(row:∀i:V,∑j:V,extra G i j=k){i j:V}(hne:i≠j)(t:V):
 extra G t i=0 ∨ extra G t j=0:=by
 let s:Finset V:={i,j}
 have h:(∑v∈s,extra G t v)≤∑v:V,extra G t v:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros;omega)
 simp[s,hne,row] at h;omega
lemma defect_square (k:ℕ)(hk:k≤1)(row:∀i:V,∑j:V,extra G i j=k):
  defect G*defect G = (k:ℤ)•(1:Matrix V V F):=by
 ext i j
 rw[Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply];simp only[defect,Matrix.of_apply]
 by_cases h:i=j
 · subst j
   calc
    _ = ∑t:V,(extra G i t:F) := by
      apply sum_congr rfl;intro t _;rw[extra_symm G t i]
      have h:=small_defect G k hk row i t
      interval_cases (extra G i t) <;>norm_num
    _ = _ := by rw[←Nat.cast_sum,row];simp
 · simp only[h,if_false,smul_zero]
   apply sum_eq_zero;intro t _;rw[extra_symm G i t]
   rcases pair_zero G k hk row h t with a|a <;>simp[a]
lemma defectJ (k:ℕ)(row:∀i:V,∑j:V,extra G i j=k):
 defect G*ones=(k:ℤ)•ones :=by
 ext i j;simp[Matrix.mul_apply,ones,defect,←Nat.cast_sum,row]
lemma trace_defect : (defect G).trace=0:=by simp[Matrix.trace,defect,extra_diag]
lemma trace_defect_adj (tri:G.CliqueFree 3):(defect G*G.adjMatrix F).trace=0:=by
 unfold Matrix.trace;apply sum_eq_zero;intro i _
 change (defect G*G.adjMatrix F) i i=0
 rw[G.mul_adjMatrix_apply];apply sum_eq_zero;intro v hv
 change (extra G i v:F)=0
 rw[extra_adj G tri ((G.mem_neighborFinset i v).mp hv)];simp
omit [DecidableEq V] in
lemma traceJ : (ones : Matrix V V F).trace=(Fintype.card V:F):=by simp[ones,Matrix.trace]
/-- A triangle-free graph of diameter at most two and maximum degree four has order
at most fifteen. No catalogue or graph enumeration is used. -/
theorem order_le_fifteen (tri:G.CliqueFree 3)
 (short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v ∧ G.Adj j v)(cap:∀i,G.degree i≤4):
 Fintype.card V≤15:=by
 by_contra! h
 have non: Nonempty V:=(Fintype.card_pos_iff.mp (by omega))
 obtain ⟨i⟩:=non
 have reg:∀i,G.degree i=4:=by intro i;have a:=moore G short cap i;have b:=cap i;omega
 have up:=moore G short cap i;rw[reg] at up
 let k:=17-Fintype.card V
 have hk:k≤1:=by dsimp[k];omega
 have row:∀i,∑j:V,extra G i j=k:=by
  intro i;have hs:=row_slack G short i
  simp only [reg,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul] at hs
  dsimp[k];omega
 have hp:=QuarticTrace.fifth (G.adjMatrix F) ones (defect G) 4 (k:ℤ) (by simpa using short_sq G short reg) (regJ G reg) (defectJ G k row)
 rw[defect_square G k hk row,smul_mul_assoc,one_mul] at hp
 let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
 have ht:=congrArg Matrix.trace hp
 rw[ZMod.trace_pow_card (p:=5) (G.adjMatrix F)] at ht
 simp only[Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,traceJ,trace_defect,
   trace_defect_adj G tri,G.trace_adjMatrix F] at ht
 have how:Fintype.card V=16 ∨ Fintype.card V=17:=by omega
 rcases how with w|w
 · norm_num[k,w] at ht;exact (by decide : (0:F) ≠ 576) ht
 · norm_num[k,w] at ht;exact (by decide : (0:F) ≠ 612) ht

end QuarticCongruence

namespace QuarticNoTriples
open SimpleGraph Finset QuarticRows
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
lemma triNo(t:G.CliqueFree 3){u v x:V}(uv:G.Adj u v)(ux:G.Adj u x):¬G.Adj v x:=fun h=>t {u,v,x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,ux,h⟩)
lemma atab(row:∀i:V,∑j:V,extra G i j=2)(u v:V):extra G u v≤2:=by
 rw[←row u];exact single_le_sum (fun j (_:j∈(univ:Finset V))=>Nat.zero_le (extra G u j)) (mem_univ v)
lemma others(row:∀i:V,∑j:V,extra G i j=2){u v z:V}(big:2≤extra G u v)(vz:v≠z):extra G u z=0:=by
 have hs:(∑j∈({v,z}:Finset V),extra G u j)≤∑j:V,extra G u j:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
 simp [vz,row]at hs;omega
lemma commonUniq{u z:V}(ne:u≠z)(e:extra G u z=0){a b:V}(ua:G.Adj u a)(za:G.Adj z a)(ub:G.Adj u b)(zb:G.Adj z b):a=b:=by
 by_contra no
 let N:=G.neighborFinset u∩G.neighborFinset z
 have ss:({a,b}:Finset V)⊆N:=by
  intro i hi;rcases mem_insert.mp hi with rfl|h
  · exact mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr ua,(G.mem_neighborFinset z _).mpr za⟩
  · rw[mem_singleton.mp h];exact mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr ub,(G.mem_neighborFinset z _).mpr zb⟩
 have k:=card_le_card ss
 have c:2≤count G u z:=by simpa[N,count,no]using k
 unfold extra at e;simp only[ne,if_false]at e;omega

private def Private(u v x:V):Prop:=G.Adj u x∧¬G.Adj v x∧∀z,G.Adj u z→¬G.Adj v z→z=x
lemma private_of{u v:V}(hu:G.degree u=4)(h:count G u v=3):∃x,Private G u v x:=by
 let X:=G.neighborFinset u\G.neighborFinset v
 have c:X.card=1:=by
  have t:=card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  change X.card+count G u v=(G.neighborFinset u).card at t;rw[h,card_neighborFinset_eq_degree,hu] at t;omega
 obtain ⟨x,hx⟩:=card_eq_one.mp c
 have eqs(t:V):t∈X↔t=x:=by rw[hx,mem_singleton]
 have kum:=mem_sdiff.mp ((eqs x).mpr rfl)
 refine ⟨x,(G.mem_neighborFinset u x).mp kum.1,fun t=>kum.2 ((G.mem_neighborFinset v x).mpr t),?_⟩
 intro z uz nz;apply (eqs z).mp;exact mem_sdiff.mpr ⟨(G.mem_neighborFinset u z).mpr uz,fun c=>nz ((G.mem_neighborFinset v z).mp c)⟩
/-- A row of total defect two cannot spend both units on the same pair.
If u and v have three common neighbors, let x,y be their private neighbors.
Diameter two forces xy. The other neighbors of x must reach v through a
shared neighbor of u,v, forcing a second duplicate path from u. -/
theorem noDouble(tri:G.CliqueFree 3)(short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v∧G.Adj j v)
 (reg:∀i,G.degree i=4)(row:∀i:V,∑j:V,extra G i j=2)(u v:V):extra G u v≤1:=by
 by_contra! h
 have big:2≤extra G u v:=by omega
 have uv:u≠v:=by intro e;rw[e,extra_diag]at h;omega
 have nuv:¬G.Adj u v:=by intro e;rw[extra_adj G tri e]at h;omega
 have n3:count G u v=3:=by
  have up:=atab G row u v;unfold extra at up h;simp [uv,nuv] at up h;omega
 obtain ⟨x,ux,vx,uniqueX⟩:=private_of G (reg u) n3
 obtain ⟨y,vy,uy,uniqueY⟩:=private_of G (reg v) ((count_symm G v u).trans n3)
 have neqUY:u≠y:=by intro p;apply nuv;rw[p];exact vy.symm
 obtain ⟨j,uj,yj⟩:=short u y neqUY uy
 have nvj:¬G.Adj v j:=triNo G tri vy.symm yj
 have xy:G.Adj x y:=by rw[←uniqueX j uj nvj];exact yj.symm
 have sub:¬G.neighborFinset x⊆({u,y}:Finset V):=by intro su;have c:=card_le_card su;rw[card_neighborFinset_eq_degree,reg]at c;simp[neqUY]at c
 obtain ⟨z,hz,nh⟩:=Finset.not_subset.mp sub
 have xz: G.Adj x z:=(G.mem_neighborFinset x z).mp hz
 have zu:z≠u:=by intro e;apply nh;simp[e]
 have zy:z≠y:=by intro e;apply nh;simp[e]
 have zv:z≠v:=by intro e;apply vx;rw[←e];exact xz.symm
 have uz:¬G.Adj u z:=triNo G tri ux.symm xz
 have yz:¬G.Adj y z:=triNo G tri xy xz
 have vz:¬G.Adj v z:=fun p=>zy (uniqueY z p uz)
 obtain ⟨m,vm,zm⟩:=short v z zv.symm vz
 have um:G.Adj u m:=by by_contra h;apply yz;rw[←uniqueY m vm h];exact zm.symm
 have he:=others G row big zv.symm
 have mx: m=x:=commonUniq G zu.symm he um zm ux xz.symm
 exact vx (mx▸vm)
end QuarticNoTriples

namespace QuarticDiagonalParity
open Finset SimpleGraph QuarticRows
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
/- Two unordered pairs that are opposite diagonals of a square are paired
without a fixed point when every distinct pair has at most two common neighbors. -/
private def diagG:SimpleGraph V where
 Adj u v:=u≠v ∧ count G u v=2
 symm:=⟨fun _ _ h=>⟨h.1.symm,(count_symm G _ _).trans h.2⟩⟩
 loopless:=⟨fun _ h=>h.1 rfl⟩
private instance:DecidableRel (diagG G).Adj:=fun u v=>inferInstanceAs (Decidable (u≠v∧count G u v=2))
private abbrev Edge:= (diagG G).edgeFinset

private def neighboursOf(e:Sym2 V):Finset V:=univ.filter (fun z=>∀v∈e.toFinset,G.Adj v z)
lemma neighPair(u v:V):neighboursOf G s(u,v)=G.neighborFinset u∩G.neighborFinset v:=by
 ext z;simp [neighboursOf,Sym2.toFinset_mk_eq]
lemma neighCard(e:Edge G):(neighboursOf G e.val).card=2:=by
 obtain ⟨e,he⟩:=e;revert he;refine Sym2.inductionOn e ?_;intro u v he
 have ed:(diagG G).Adj u v:=mem_edgeFinset.mp he
 rw[neighPair];exact ed.2
lemma pairEdge{u v:V}(uv:u≠v)(n:count G u v=2):s(u,v)∈(diagG G).edgeFinset:=mem_edgeFinset.mpr (show (diagG G).Adj u v from ⟨uv,n⟩)
lemma existsOpposite(cap:∀i j:V,i≠j→count G i j≤2)(e:Edge G):∃f:Edge G,f.val.toFinset=neighboursOf G e.val:=by
 classical
 obtain ⟨x,y,xy,ex⟩:=card_eq_two.mp (neighCard G e)
 have xN:x∈neighboursOf G e.val:=by rw[ex];simp
 have yN:y∈neighboursOf G e.val:=by rw[ex];simp
 have ss:e.val.toFinset⊆G.neighborFinset x∩G.neighborFinset y:=by
  intro i hi;exact mem_inter.mpr ⟨(G.mem_neighborFinset x i).mpr (((mem_filter.mp xN).2 i hi).symm),(G.mem_neighborFinset y i).mpr (((mem_filter.mp yN).2 i hi).symm)⟩
 have k:=Finset.card_le_card ss
 have c:count G x y=2:=le_antisymm (cap _ _ xy) (by rwa [card_toFinset_mem_edgeFinset] at k)
 refine ⟨⟨s(x,y),pairEdge G xy c⟩,?_⟩;rw[ex];exact Sym2.toFinset_mk_eq
private noncomputable def opp(cap:∀i j:V,i≠j→count G i j≤2)(e:Edge G):Edge G:=(existsOpposite G cap e).choose
lemma oppSet(cap:∀i j:V,i≠j→count G i j≤2)(e:Edge G):(opp G cap e).val.toFinset=neighboursOf G e.val:=(existsOpposite G cap e).choose_spec
omit [Fintype V] in
lemma setInj{e f:Sym2 V}(h:e.toFinset=f.toFinset):e=f:=by
 apply Sym2.ext;intro x;rw[←Sym2.mem_toFinset,←Sym2.mem_toFinset,h]
lemma inv(cap:∀i j:V,i≠j→count G i j≤2)(e:Edge G):opp G cap (opp G cap e)=e:=by
 apply Subtype.ext;apply setInj;rw[oppSet]
 symm;apply eq_of_subset_of_card_le _ (by rw[neighCard,card_toFinset_mem_edgeFinset])
 intro i hi;apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
 intro j hj;rw[oppSet]at hj;exact ((mem_filter.mp hj).2 i hi).symm
lemma notFixed(cap:∀i j:V,i≠j→count G i j≤2)(e:Edge G):opp G cap e≠e:=by
 intro h;obtain ⟨i,hi⟩:=card_pos.mp (show 0<e.val.toFinset.card by rw[card_toFinset_mem_edgeFinset];decide)
 have eq:=oppSet G cap e;rw[h]at eq;have hh:=hi;rw[eq]at hh;exact G.loopless.irrefl i ((mem_filter.mp hh).2 i hi)
lemma evenInvol {X:Type}[Fintype X](f:X→X)(inv:∀x,f (f x)=x)(nz:∀x,f x≠x):Even (Fintype.card X):=by
 classical
 let e:=Fintype.equivFin X
 let S:=univ.filter fun x=>e x<e (f x)
 let p:X≃X:=⟨f,f,inv,inv⟩
 have eq:S.card=Sᶜ.card:=by
  apply card_equiv p;intro x
  change (x∈(univ.filter fun z=>e z<e (f z)))↔f x∈(univ.filter fun z=>e z<e (f z))ᶜ
  simp only[mem_filter,mem_univ,true_and,mem_compl,inv,not_lt]
  exact ⟨le_of_lt,fun h=>lt_of_le_of_ne h (fun k=>nz x (e.injective k.symm))⟩
 have k:=card_add_card_compl S
 refine ⟨S.card,?_⟩;omega
/-- In a graph of codegree at most two, unordered vertex pairs having exactly
    two common neighbors occur in opposite-diagonal pairs. -/
theorem evenDiagonals(cap:∀i j:V,i≠j→count G i j≤2):Even (diagG G).edgeFinset.card:=by
 have k:=evenInvol (opp G cap) (inv G cap) (notFixed G cap)
 change Even (Fintype.card {e:Sym2 V // e∈(diagG G).edgeFinset}) at k
 rw[Fintype.card_coe] at k;exact k
end QuarticDiagonalParity

namespace QuarticFourteen
open Finset SimpleGraph QuarticRows QuarticNoTriples QuarticDiagonalParity
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
lemma adjacentZero (tri:G.CliqueFree 3){u v:V}(uv:G.Adj u v):count G u v=0:=by
 apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr;intro z hz
 obtain ⟨a,b⟩:=mem_inter.mp hz;exact (triNo G tri uv ((G.mem_neighborFinset u z).mp a)) ((G.mem_neighborFinset v z).mp b)
lemma rowAdj (tri:G.CliqueFree 3)(cap:∀i j:V,extra G i j≤1)(i j:V):
 extra G i j=(if (diagG G).Adj i j then 1 else 0):=by
 by_cases e:i=j
 · rw[e,extra_diag];simp
 by_cases h:G.Adj i j
 · have c:=adjacentZero G tri h;rw[extra_adj G tri h];change 0=(if i≠j∧count G i j=2 then 1 else 0);simp [c]
 · have eh:extra G i j=count G i j-1:=by simp[extra,e,h]
   have dj:(diagG G).Adj i j ↔ count G i j=2:=⟨fun a=>a.2,fun a=>⟨e,a⟩⟩
   have hc:count G i j-1≤1:=by rw[←eh];exact cap i j
   rw[eh];by_cases z:count G i j=2
   · rw[if_pos (dj.mpr z),z]
   · rw[if_neg (fun a=>z (dj.mp a))];omega
/-- The subquartic triangle-free diameter-two bound is fourteen, by exact
    arithmetic and two short parity obstructions, with no graph catalogue. -/
theorem order_le_fourteen(tri:G.CliqueFree 3)(short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v∧G.Adj j v)(dc:∀j,G.degree j≤4):Fintype.card V≤14:=by
 have up:=QuarticCongruence.order_le_fifteen G tri short dc
 by_contra! h
 have n:Fintype.card V=15:=by omega
 have reg:∀i,G.degree i=4:=by intro i;have a:=moore G short dc i;have b:=dc i;omega
 have row:∀i:V,∑j:V,extra G i j=2:=by
  intro i;have hs:=row_slack G short i
  simp only [reg,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]at hs;omega
 have cb:=noDouble G tri short reg row
 have cc:∀i j:V,i≠j→count G i j≤2:=by
  intro i j ij;have q:=cb i j;unfold extra at q;simp only [ij,if_false]at q;omega
 have de:∀i:V,(diagG G).degree i=2:=by
  intro i;have r:=row i;simp_rw[rowAdj G tri cb i]at r;rw[QuarticRows.row_adj]at r;exact r
 have e:=(diagG G).sum_degrees_eq_twice_card_edges
 simp only[de,sum_const,card_univ,nsmul_eq_mul,n]at e
 obtain ⟨k,hk⟩:=evenDiagonals G cc;omega
end QuarticFourteen

namespace QuarticTripleCover
open Finset SimpleGraph QuarticRows QuarticNoTriples
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
/-- A pair of quartic vertices with exactly three common neighbors in a
triangle-free diameter-two subquartic graph covers all but at most six
vertices. The bound thirteen is independent of catalogs or degree spectra. -/
theorem tripleSmall(tri:G.CliqueFree 3)(short:∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v∧G.Adj j v)
 (cap:∀i,G.degree i≤4){u v:V}(uv:u≠v)(du:G.degree u=4)(dv:G.degree v=4)(n3:count G u v=3):Fintype.card V≤13:=by
 classical
 let P:=G.neighborFinset u∩G.neighborFinset v
 have pc:P.card=3:=n3
 have nuv:¬G.Adj u v:=by
  intro adj;obtain ⟨k,hk⟩:=card_pos.mp (show 0<P.card by omega)
  exact triNo G tri adj ((G.mem_neighborFinset u _).mp (mem_inter.mp hk).1) ((G.mem_neighborFinset v _).mp (mem_inter.mp hk).2)
 obtain ⟨x,ux,vx,uniqueX⟩:=private_of G du n3
 obtain ⟨y,vy,uy,uniqueY⟩:=private_of G dv ((count_symm G v u).trans n3)
 have neqUY:u≠y:=by intro p;apply nuv;rw[p];exact vy.symm
 obtain ⟨j,uj,yj⟩:=short u y neqUY uy
 have nvj:¬G.Adj v j:=triNo G tri vy.symm yj
 have xy:G.Adj x y:=by rw[←uniqueX j uj nvj];exact yj.symm
 let W:=(P.biUnion (fun i=>G.neighborFinset i\{u,v}))
 let T:Finset V:={u,v,x,y}
 have cT:T.card≤4:=by
  unfold T;have a:=card_insert_le u ({v,x,y}:Finset V);have b:=card_insert_le v ({x,y}:Finset V);have c:=card_insert_le x ({y}:Finset V);simp only[card_singleton]at c;omega
 have cp(i:V)(hi:i∈P):({u,v}:Finset V)⊆G.neighborFinset i:=by
  intro a ha;obtain ⟨h,k⟩:=mem_inter.mp hi;rcases mem_insert.mp ha with rfl|e
  · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  · rw[mem_singleton.mp e];exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp k).symm
 have cW:W.card≤6:=calc
  W.card≤∑i∈P,(G.neighborFinset i\{u,v}).card:=card_biUnion_le
  _≤∑_i∈P,2:=by
   apply sum_le_sum;intro i hi;rw[card_sdiff_of_subset (cp i hi),card_neighborFinset_eq_degree];simp [uv];have k:=cap i;omega
  _=6:=by simp[pc]
 have sub:(univ:Finset V)⊆T∪P∪W:=by
  intro z _;by_contra zz
  have zT:z∉T:=fun q=>zz (mem_union_left _ (mem_union_left _ q))
  have zP:z∉P:=fun q=>zz (mem_union_left _ (mem_union_right _ q))
  have zW:z∉W:=fun q=>zz (mem_union_right _ q)
  have neu:z≠u:=by intro p;apply zT;simp [T,p]
  have nev:z≠v:=by intro p;apply zT;simp [T,p]
  have nex:z≠x:=by intro p;apply zT;simp [T,p]
  have ney:z≠y:=by intro p;apply zT;simp [T,p]
  have nz(i:V)(pi:i∈P):¬G.Adj i z:=by
   intro iz;apply zW;apply mem_biUnion.mpr;refine ⟨i,pi,mem_sdiff.mpr ⟨(G.mem_neighborFinset i z).mpr iz,?_⟩⟩;simp[neu,nev]
  have uz:¬G.Adj u z:=by
   intro uz;by_cases vz:G.Adj v z
   · exact zP (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uz,(G.mem_neighborFinset _ _).mpr vz⟩)
   · exact nex (uniqueX z uz vz)
  have vz:¬G.Adj v z:=fun p=>ney (uniqueY z p uz)
  obtain ⟨a,ua,za⟩:=short _ _ neu.symm uz
  obtain ⟨b,vb,zb⟩:=short _ _ nev.symm vz
  have av:¬G.Adj v a:=fun p=>nz a (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ua,(G.mem_neighborFinset _ _).mpr p⟩) za.symm
  have bu:¬G.Adj u b:=fun p=>nz b (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr p,(G.mem_neighborFinset _ _).mpr vb⟩) zb.symm
  rw[uniqueX a ua av]at za;rw[uniqueY b vb bu]at zb;exact triNo G tri xy za.symm zb.symm
 have n:=card_le_card sub;rw[card_univ]at n
 have a:=card_union_le T P;have b:=card_union_le (T∪P) W;omega
end QuarticTripleCover

namespace QuarticFoldCore
open Finset SimpleGraph
variable {V:Type}
private def Short(G:SimpleGraph V):Prop:=∀i j:V,i≠j→¬G.Adj i j→∃v,G.Adj i v∧G.Adj j v
private def Max4(G:SimpleGraph V):Prop:=∀i:V,∀S:Finset V,(∀j∈S,G.Adj i j)→S.card≤4
private def Good(G:SimpleGraph V):Prop:=G.CliqueFree 3 ∧ Short G ∧ Max4 G
private def Admits(Q:ℕ→Prop)(G:SimpleGraph V):Prop:=∃ (U:Type) (fi:Fintype U) (K:SimpleGraph U),Q (@Fintype.card U fi)∧Good K∧Nonempty (G →g K)
variable [Fintype V][DecidableEq V]
theorem foldTwins(G:SimpleGraph V)(gs:Good G){u v:V}(uv:u≠v)(tw:∀z,G.Adj u z↔G.Adj v z):Admits (fun n=>n=Fintype.card V-1) G:=by
 classical
 let S:=univ.erase v
 let W:Type:=↥S
 let K:SimpleGraph W:=G.induce (S:Set V)
 let q(i:V):W:=if h:i=v then ⟨u,mem_erase.mpr ⟨uv,mem_univ _⟩⟩ else ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩
 have orig(i:W):q i.val=i:=by apply Subtype.ext;have ne:= (mem_erase.mp i.property).1;simp[q,ne]
 have morph(i j:V)(a:G.Adj i j):K.Adj (q i) (q j):=by
  change G.Adj (q i).val (q j).val
  by_cases ei:i=v
  · by_cases ej:j=v
    · exact False.elim (a.ne (ei.trans ej.symm))
    · simp [q,ei,ej];exact (tw j).mpr (ei▸a)
  · by_cases ej:j=v
    · simp [q,ei,ej];exact ((tw i).mpr (ej▸a.symm)).symm
    · simpa [q,ei,ej] using a
 have tri:K.CliqueFree 3:=by
  intro t ht;obtain ⟨a,b,c,ab,ac,bc,_⟩:=SimpleGraph.is3Clique_iff.mp ht
  exact gs.1 {a.val,b.val,c.val} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
 have short:Short K:=by
  intro i j ij no
  obtain ⟨z,iz,jz⟩:=gs.2.1 i.val j.val (fun h=>ij (Subtype.ext h)) no
  refine ⟨q z,?_,?_⟩
  · simpa only[orig]using morph _ _ iz
  · simpa only[orig]using morph _ _ jz
 have deg:Max4 K:=by
  intro i B hB;have c:=gs.2.2 i.val (B.image Subtype.val) (by intro j hj;obtain ⟨k,hk,rfl⟩:=mem_image.mp hj;exact hB k hk)
  rwa[card_image_of_injective B Subtype.val_injective]at c
 refine ⟨W,inferInstance,K,?_,⟨tri,short,deg⟩,⟨⟨q,by intro i j a;exact morph _ _ a⟩⟩⟩
 change Fintype.card W=Fintype.card V-1
 calc Fintype.card W=Fintype.card {i:V // i∈S}:=Fintype.card_congr (Equiv.refl W)
      _=S.card:=Fintype.card_coe S
      _=Fintype.card V-1:=by unfold S;rw[card_erase_of_mem (mem_univ _),card_univ]
end QuarticFoldCore

namespace QuarticSmallImage
open Finset SimpleGraph QuarticRows QuarticNoTriples QuarticDiagonalParity QuarticFourteen QuarticFoldCore
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
lemma twins14(tri:G.CliqueFree 3)(short:Short G)(dc:∀j,G.degree j≤4)(n:Fintype.card V=14):
 ∃u v:V,u≠v ∧ G.neighborFinset u=G.neighborFinset v:=by
 by_contra! no
 have reg:∀i,G.degree i=4:=by intro i;have a:=moore G short dc i;have b:=dc i;omega
 have row:∀i:V,∑j:V,extra G i j=3:=by
  intro i;have hs:=row_slack G short i
  simp only [reg,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]at hs;omega
 have cc:∀i j:V,i≠j→count G i j≤2:=by
  intro i j ij
  have sub:(G.neighborFinset i)∩G.neighborFinset j⊆G.neighborFinset i:=inter_subset_left
  have sub':(G.neighborFinset i)∩G.neighborFinset j⊆G.neighborFinset j:=inter_subset_right
  have lim:=card_le_card sub;change count G i j≤_ at lim;rw[card_neighborFinset_eq_degree,reg]at lim
  have n4:count G i j≠4:=by
   intro four;apply no i j ij
   have c:((G.neighborFinset i)∩G.neighborFinset j).card=4:=four
   have a:=eq_of_subset_of_card_le sub (by rw[c,card_neighborFinset_eq_degree,reg]);have b:=eq_of_subset_of_card_le sub' (by rw[c,card_neighborFinset_eq_degree,reg]);exact a.symm.trans b
  have n3:count G i j≠3:=by intro three;have y:=QuarticTripleCover.tripleSmall G tri short dc ij (reg i) (reg j) three;omega
  omega
 have cb:∀i j:V,extra G i j≤1:=by
  intro i j;by_cases eq:i=j
  · rw[eq,extra_diag];decide
  · by_cases a:G.Adj i j
    · rw[extra_adj G tri a];decide
    · have h:=cc i j eq;unfold extra;simp only[eq,a,if_false];omega
 have de:∀i:V,(diagG G).degree i=3:=by intro i;have r:=row i;simp_rw[rowAdj G tri cb i]at r;rw[QuarticRows.row_adj]at r;exact r
 have e:=(diagG G).sum_degrees_eq_twice_card_edges
 simp only[de,sum_const,card_univ,nsmul_eq_mul,n]at e
 obtain ⟨k,hk⟩:=evenDiagonals G cc;omega
omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Every finite saturated subquartic triangle-free graph maps to another such
    graph of order at most 13, even at the sharp order-14 graph bound. -/
theorem compressed(gs:Good G):Admits (fun n=>n≤13) G:=by
 classical
 have dc:∀i,G.degree i≤4:=by
  intro i;rw[←card_neighborFinset_eq_degree];exact gs.2.2 i _ (fun j hj=>(G.mem_neighborFinset i j).mp hj)
 have up:=order_le_fourteen G gs.1 gs.2.1 dc
 by_cases n:Fintype.card V≤13
 · exact ⟨V,inferInstance,G,n,gs,⟨(SimpleGraph.Hom.id : G →g G)⟩⟩
 · have m:Fintype.card V=14:=by omega
   obtain ⟨u,v,ne,eq⟩:=twins14 G gs.1 gs.2.1 dc m
   have tw:∀z,G.Adj u z↔G.Adj v z:=by intro z;rw[←G.mem_neighborFinset,←G.mem_neighborFinset,eq]
   obtain ⟨U,fi,K,h,gg,mp⟩:=foldTwins G gs ne tw
   exact ⟨U,fi,K,by omega,gg,mp⟩
end QuarticSmallImage

open Finset SimpleGraph QuarticFoldCore
lemma toSmall {V:Type}(G:SimpleGraph V)(adm:Admits (fun _=>True) G):Admits (fun n=>n≤13) G:=by
 obtain ⟨U,fi,K,_,kg,⟨φ⟩⟩:=adm
 letI:Fintype U:=fi
 obtain ⟨W,fj,L,sz,lg,⟨ψ⟩⟩:=QuarticSmallImage.compressed K kg
 exact ⟨W,fj,L,sz,lg,⟨ψ.comp φ⟩⟩
/-- Sparse halves for homomorphic preimages of saturated subquartic hosts of
order at most 13, with arbitrary unequal or empty fibres and missing edges. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 QuarticFoldCore.Admits (fun n=>n≤13) G →
 ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
/-- The complementary class: graphs not mapping to any saturated subquartic
triangle-free host, regardless of its order. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 ¬ QuarticFoldCore.Admits (fun _=>True) G →
 ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro small other V inst G bad tri
 classical
 by_cases present:QuarticFoldCore.Admits (fun _=>True) G
 · obtain ⟨S,hs,cost⟩:=small V G tri (toSmall G present)
   exact (not_lt_of_ge cost) (bad S hs)
 · obtain ⟨S,hs,cost⟩:=other V G tri present
   exact (not_lt_of_ge cost) (bad S hs)
end OMA.R_Erdos128_erdos_128_R27
