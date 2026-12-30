import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Split the disjoint five-node rows tail by residual bit masks

After eliminating larger rows by projective comparisons and classifying the
remaining seven-point matchings, split the residual arithmetic-progression
chart (`ms0`) along two top-level matching bits (`ms0[24]`, `ms0[25]`) into
three balanced hypotheses (`H1`..`H3`) and separate the five smaller
signed tables (`fiveTable i j` and `tiltTable 1 1 2`) into `H4`.

Adapted from the proof in lefttosolve2/open-math-agents PR #396481.
The degree-seven statement was adapted by @thatoneguy006. Interpolation
and missing-intersection arguments adapt @drdedge's proof in
lefttosolve2/open-math-agents PR #354602 (Apache-2.0), drawing on
Qiyue Tang, The Gasca–Maeztu conjecture in degree six, Lemmas 2.2 and 2.7.
The irreducibility argument follows @nikcron's Green69 revision in
lefttosolve2/open-math-agents PR #286368 (Apache-2.0).
-/

section
section
section
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
private abbrev Point:= ℝ × ℝ
private abbrev Equation:= ℝ × ℝ × ℝ
private def through (u: Equation) (p: Point):= u.1 * p.1 + u.2.1 * p.2 + u.2.2=0
private noncomputable def lineSet (X: Finset Point) (u: Equation):= X.filter (through u)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private abbrev Curve:= MvPolynomial (Fin 2) ℝ
private abbrev DSpace (d: ℕ):= MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
private def valAt (p: Point): Curve →ₐ[ℝ] ℝ:= MvPolynomial.aeval ![p.1,p.2]
private def form (u: Equation): Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u: Equation) (p: Point) :
    valAt p (form u)=0↔ through u p:= by
  simp [valAt,form,through]
theorem form_degree (u: Equation): (form u).totalDegree≤ 1:= by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d: ℕ): Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e)≤ d}
private theorem exps_iff (d: ℕ) (m: Fin 2 →₀ ℕ) :
    m∈ exps d↔ m 0 + m 1≤ d:= by
  simp only [exps,Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
private def expEquiv (d: ℕ): ↥(exps d) ≃ (Σ i: Fin (d+1),Fin (i.val+1)) where
  toFun m:= ⟨⟨m.1 0 + m.1 1,Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij:= ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,ij.1.val - ij.2.val],by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val)≤ d
    have:= ij.2.isLt
    have:= ij.1.isLt
    omega⟩
  left_inv m:= by
    ext i
    fin_cases i <;> simp
  right_inv ij:= by
    rcases ij with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e: j + (i - j)= i:= by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d: ℕ): Module.finrank ℝ (DSpace d)=(d+2)*(d+1)/2:= by
  let E:= expEquiv d
  let: Fintype ↥(exps d):= Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d))= _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1)=(d+1)*d + 2*(d+1) by ring]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private def samples (A: Finset Point) (d: ℕ): DSpace d →ₗ[ℝ] (↥A→ ℝ) where
  toFun f p:= valAt p.val f.val
  map_add' f g:= by
    ext p
    change valAt p.val (f.val + g.val)= _
    exact map_add _ _ _
  map_smul' a f:= by
    ext p
    change valAt p.val (a • f.val)= a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n: ℕ} {A: Finset Point} (h: IsGC n A) (x: ↥A) :
    ∃ q: DSpace n,∀ y: ↥A,samples A n q y= if y= x then 1 else 0:= by
  obtain ⟨L,_,cov⟩:= h.2 x.val x.property
  let F:= ∏ i: Fin n,form (L i)
  have degree: F.totalDegree≤ n:= by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s:= (univ: Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx: valAt x.val F≠0:= by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i,(form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩,?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F)= _
  rw [map_smul,smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i,hi⟩:= (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z: valAt y.val F=0:= by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z,mul_zero]
theorem interpolation_onto {n: ℕ} {A: Finset Point} (h: IsGC n A) :
    Function.Surjective (samples A n):= by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x: ↥A,g x • q x,?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,hq,smul_eq_mul]
  simp
theorem interpolation_inj {n: ℕ} {A: Finset Point} (h: IsGC n A) :
    Function.Injective (samples A n):= by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe,h.1]
theorem vanishing_zero {n: ℕ} {A: Finset Point} (h: IsGC n A) (f: Curve)
    (hd: f.totalDegree≤ n) (hv: ∀ p∈ A,valAt p f=0): f=0:= by
  let g: DSpace n:= ⟨f,(mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z: g=0:= by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d: ℕ) (A: Finset Point) (h: A.card < (d+2)*(d+1)/2) :
    ∃ f: Curve,f≠0∧ f.totalDegree≤ d∧ ∀ p∈ A,valAt p f=0:= by
  by_contra hh
  have hinj: Function.Injective (samples A d):= by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val,fun e => hn (Subtype.ext e),(mem_restrictTotalDegree _ _ _).mp
      f.property,?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m:= LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem form_ne_zero {u: Equation} (hu: u.1≠0∨ u.2.1≠0): form u≠0:= by
  intro z
  have hv (p: Point): through u p:= (form_through u p).mp (by rw [z,map_zero])
  have c:= hv (0,0)
  have a:= hv (1,0)
  have b:= hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
private def proper (u: Equation): Prop:= u.1≠0∨ u.2.1≠0
private def IsLine (A S: Finset Point): Prop:= ∃ u: Equation,proper u∧ S= lineSet A u
lemma IsLine.sub {A S: Finset Point} (h: IsLine A S): S⊆ A:= by
  obtain ⟨u,_,rfl⟩:= h
  exact filter_subset _ _
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem cp_factor {F: Curve} (hp: Prime F) {ι: Type} (s: Finset ι)
    (g: ι→ Curve) (hd: F ∣ ∏ i∈ s,g i): ∃ i∈ s,F ∣ g i:= by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha,hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a,mem_insert_self ..,h⟩
    obtain ⟨j,hj,h⟩:= ih h
    exact ⟨j,mem_insert_of_mem hj,h⟩
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem gc_separator_multiple {X: Finset Point} {n: ℕ} (h: IsGC n X)
    {x: Point} {P F: Curve} (hp: P.totalDegree≤ n) (hf: F.totalDegree≤ n)
    (hn: F≠0) (zp: ∀ y∈ X,y≠ x→ valAt y P=0)
    (zf: ∀ y∈ X,y≠ x→ valAt y F=0): F ∣ P:= by
  have nz: valAt x F≠0:= by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e: y= x
    · subst y; exact hx
    exact zf y hy e
  let c:= valAt x P / valAt x F
  refine ⟨C c,sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub,map_mul,show valAt y (C c)= c by simp [valAt]]
    by_cases e: y= x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e,zf y hy e,zero_mul,sub_self]
end
end OMA.S_g_gasca_maeztu_7
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private def Separates (d: ℕ) (Y: Finset Point) (x: Point) (G: Curve): Prop :=
  G.totalDegree≤ d∧ valAt x G≠0∧ ∀ y∈ Y,y≠ x→ valAt y G=0
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem divisor_of_pair {X: Finset Point} {n: ℕ} {Z A B G: Curve} {p q: Point}
    (h: IsGC n X) (ha: Separates n X p A) (hb: Separates n X q B)
    (da: Z ∣ A) (db: Z ∣ B) (dg: G.totalDegree≤ n)
    (zg: ∀ y∈ X,y≠ p→ y≠ q→ valAt y G=0) :
    Z ∣ G:= by
  let c:= valAt p G / valAt p A
  have dg': (G - C c * A).totalDegree≤ n:= by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb: B≠0:= fun e => hb.2.1 (by rw [e,map_zero])
  have zz: ∀ y∈ X,y≠ q→ valAt y (G - C c * A)=0:= by
    intro y hy nq
    rw [map_sub,map_mul,show valAt y (C c)= c by simp [valAt]]
    by_cases np: y= p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq,ha.2.2 y hy np,mul_zero,sub_self]
  have dvd:= db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus:= dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus
theorem lin_prime {f: Curve} (h: f.totalDegree=1): Prime f:= by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e: f=0:= by ext i; simpa [z] using ha i
  simp [e] at h
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical
private abbrev Carrier:= Finset Point
private abbrev Family:= Finset Carrier
private def At (X: Carrier) (x: Point) (S: Family): Prop :=
  S.card=7∧ (∀ l∈ S,IsLine X l)∧ S.biUnion id= X.erase x
end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {X l t : Carrier} {K T V : Family} {y z : Point}
private def eqn (X l: Carrier): Equation :=
  if h: IsLine X l then Classical.choose h else (0,0,0)
private def lin (X l: Carrier):= form (eqn X l)
private def pencil (X: Carrier) (T: Family):= ∏ l∈ T,lin X l
theorem linInfo (h: IsLine X l): proper (eqn X l)∧ l= lineSet X (eqn X l):= by
  rw [eqn,dif_pos h]
  exact Classical.choose_spec h
theorem linValue (h: IsLine X l) (hy: y∈ X): valAt y (lin X l)=0↔ y∈ l:= by
  rw [lin,form_through]
  exact (show y∈ l↔ through (eqn X l) y from calc
    y∈ l↔ y∈ lineSet X (eqn X l):= by rw [←(linInfo h).2]
    _↔ through (eqn X l) y:= by simp [lineSet,hy]).symm
theorem linDegree (h: IsLine X l): (lin X l).totalDegree=1:= by
  let u:= eqn X l
  have g: u.1≠0∨ u.2.1≠0:= (linInfo h).1
  change (form u).totalDegree=1
  have d:= form_degree u
  by_contra no
  have c:= (totalDegree_eq_zero_iff_eq_C (p:= form u)).mp (by omega)
  have equal (p: Point): valAt p (form u)= valAt (0,0) (form u):= by
    rw [c]
    simp [valAt]
  have e:= equal (1,0)
  have f:= equal (0,1)
  simp [valAt,form] at e f
  rcases g with g|g
  · exact g (by linarith)
  exact g (by linarith)
theorem linEq (h: IsLine X l) (g: IsLine X t) (dvd: lin X l ∣ lin X t) :
    l= t:= by
  have back:= (lin_prime (linDegree h)).irreducible.dvd_symm
    (lin_prime (linDegree g)).irreducible dvd
  ext p
  constructor
  · intro pl
    have px:= h.sub pl
    apply (linValue g px).mp
    have e:= map_dvd (valAt p) dvd
    rwa [(linValue h px).mpr pl,zero_dvd_iff] at e
  intro pt
  have px:= g.sub pt
  apply (linValue h px).mp
  have e:= map_dvd (valAt p) back
  rwa [(linValue g px).mpr pt,zero_dvd_iff] at e
theorem pencilNonzero (h: ∀ l∈ T,IsLine X l): pencil X T≠0 :=
  prod_ne_zero_iff.mpr (fun l hl => form_ne_zero (linInfo (h l hl)).1)
theorem pencilDegree (h: ∀ l∈ T,IsLine X l): (pencil X T).totalDegree= T.card:= by
  induction T using Finset.induction_on with
  | empty => simp [pencil]
  | @insert a T ha ih =>
    have g: ∀ l∈ T,IsLine X l:= fun l hl => h l (mem_insert_of_mem hl)
    have ka:= h a (mem_insert_self ..)
    have nz: lin X a≠0:= form_ne_zero (linInfo ka).1
    rw [show pencil X (insert a T)= lin X a * pencil X T from prod_insert ha,
      totalDegree_mul_of_isDomain nz (pencilNonzero g),linDegree ka,ih g,card_insert_of_notMem ha]
    omega
theorem pencilZero (h: ∀ l∈ T,IsLine X l) (hy: y∈ X) :
    valAt y (pencil X T)=0↔ y∈ T.biUnion id:= by
  rw [pencil,map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨l,hl,zero⟩
    exact ⟨l,hl,(linValue (h _ hl) hy).mp zero⟩
  rintro ⟨l,hl,hit⟩
  exact ⟨l,hl,(linValue (h _ hl) hy).mpr hit⟩
theorem pencilSeparates (cov: At X y T) (hy: y∈ X) :
    Separates 7 X y (pencil X T):= by
  refine ⟨(pencilDegree cov.2.1).le.trans cov.1.le,?_,?_⟩
  · rw [Ne,pencilZero cov.2.1 hy,cov.2.2]
    exact notMem_erase _ _
  intro p hp ne
  rw [pencilZero cov.2.1 hp,cov.2.2]
  exact mem_erase.mpr ⟨ne,hp⟩
theorem avoidFactor (h: ∀ l∈ K,IsLine X l) (g: ∀ l∈ T,IsLine X l)
    (away: Disjoint K T) {a: Carrier} (ak: a∈ K): ¬ lin X a ∣ pencil X T:= by
  intro dvd
  obtain ⟨t,ht,dt⟩:= cp_factor (lin_prime (linDegree (h a ak))) T (lin X) dvd
  exact disjoint_left.mp away ak ((linEq (h _ ak) (g _ ht) dt).symm ▸ ht)
theorem cancelPencil (h: ∀ l∈ K,IsLine X l) (g: ∀ l∈ T,IsLine X l)
    (away: Disjoint K T) (G: Curve) (d: pencil X K ∣ pencil X T * G) :
    pencil X K ∣ G:= by
  induction K using Finset.induction_on generalizing G with
  | empty => simp [pencil]
  | @insert a K ha ih =>
    have hk: ∀ l∈ K,IsLine X l:= fun l hl => h l (mem_insert_of_mem hl)
    have sub: Disjoint K T:= away.mono_left (subset_insert ..)
    rw [show pencil X (insert a K)= lin X a * pencil X K from prod_insert ha] at d ⊢
    have hp:= lin_prime (linDegree (h a (mem_insert_self ..)))
    have left:= (dvd_mul_right (lin X a) (pencil X K)).trans d
    obtain ⟨F,rfl⟩:= (hp.dvd_mul.mp left).resolve_left
      (avoidFactor h g away (mem_insert_self ..))
    rw [mul_left_comm] at d
    exact mul_dvd_mul_left _ (ih hk sub F ((mul_dvd_mul_iff_left hp.ne_zero).mp d))
end
end OMA.S_g_gasca_maeztu_7.Paired
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X : Carrier} {K T V : Family} {y z : Point}
theorem supportSubset (h: K⊆ T): pencil X K ∣ pencil X T:= by
  have e:= prod_sdiff h (f:= lin X)
  exact ⟨∏ l∈ T \ K,lin X l,(mul_comm _ _).trans e |>.symm⟩
theorem obstruction (gc: IsGC 7 X) (ls: ∀ l∈ K,IsLine X l)
    (cx: At X y T) (hx: y∈ X) {a: Carrier} (ak: a∈ K) (at': a∉ T)
    (G: Curve) (nz: G≠0) (d: (pencil X K * G).totalDegree≤ 7)
    (z: ∀ p∈ X,p≠ y→ valAt p (pencil X K * G)=0): False:= by
  have s:= pencilSeparates cx hx
  have dv:= gc_separator_multiple gc s.1 d (mul_ne_zero (pencilNonzero ls) nz) s.2.2 z
  have ad: lin X a ∣ pencil X T :=
    (dvd_prod_of_mem (lin X) ak).trans ((dvd_mul_right _ G).trans dv)
  obtain ⟨t,ht,dt⟩:= cp_factor (lin_prime (linDegree (ls _ ak))) T (lin X) ad
  exact at' ((linEq (ls _ ak) (cx.2.1 _ ht) dt).symm ▸ ht)
theorem project (gc: IsGC 7 X) (r: ℕ) (kr: K.card + r=7)
    (size: (K.biUnion id).card + (r+2)*(r+1)/2 + 1=36)
    (ls: ∀ l∈ K,IsLine X l) (yx: y∈ X) (zx: z∈ X) (yz: y≠ z)
    (yd: y∉ K.biUnion id) (zd: z∉ K.biUnion id)
    (ct: At X y T) (cv: At X z V)
    {k: Carrier} (hk: k∈ K) (ht: k∉ T) (hv: k∉ V) :
    ∃ a b: ℝ,a≠0∧ b≠0∧ pencil X K ∣ C a * pencil X T - C b * pencil X V:= by
  let D:= K.biUnion id
  let N:= X \ (D∪{y,z})
  have sub: D⊆ X:= by
    intro p hp
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp hp
    exact (ls _ hl).sub pl
  have n: N.card < (r+2)*(r+1)/2:= by
    have s: D∪{y,z}⊆ X:= union_subset sub (insert_subset yx (singleton_subset_iff.mpr zx))
    have t: Disjoint D {y,z}:= by
      simp only [disjoint_insert_right,disjoint_singleton_right]
      exact ⟨yd,zd⟩
    rw [show N= X \ (D∪{y,z}) from rfl,card_sdiff_of_subset s,card_union_of_disjoint t,
      card_pair yz,gc.1]
    have bound: 1≤ (r+2)*(r+1)/2:= by
      have b:= Nat.mul_le_mul (show 2≤ r+2 by omega) (show 1≤ r+1 by omega)
      omega
    unfold D
    omega
  obtain ⟨G,nz,dg,van⟩:= small_vanishing r N n
  let H:= pencil X K * G
  have d: H.totalDegree≤ 7 :=
    (totalDegree_mul ..).trans (by rw [pencilDegree ls]; omega)
  have v (p) (px: p∈ X) (py: p≠ y) (pz: p≠ z): valAt p H=0:= by
    rw [show H= pencil X K * G from rfl,map_mul]
    by_cases pd: p∈ D
    · exact mul_eq_zero_of_left ((pencilZero ls px).mpr pd) _
    exact mul_eq_zero_of_right _ (van p (mem_sdiff.mpr ⟨px,by simp [pd,py,pz]⟩))
  have ny: valAt y H≠0:= by
    intro h
    apply obstruction gc ls cv zx hk hv G nz d
    intro p hp pz
    by_cases py: p= y
    · subst p; exact h
    exact v p hp py pz
  have nz': valAt z H≠0:= by
    intro h
    apply obstruction gc ls ct yx hk ht G nz d
    intro p hp py
    by_cases pz: p= z
    · subst p; exact h
    exact v p hp py pz
  have sy:= pencilSeparates ct yx
  have sz:= pencilSeparates cv zx
  let a:= valAt y H / valAt y (pencil X T)
  let b:= -(valAt z H / valAt z (pencil X V))
  refine ⟨a,b,div_ne_zero ny sy.2.1,neg_ne_zero.mpr (div_ne_zero nz' sz.2.1),G,?_⟩
  apply sub_eq_zero.mp
  apply vanishing_zero gc
  · exact (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans
      (max_le ((totalDegree_mul ..).trans (by simpa using sy.1))
        ((totalDegree_mul ..).trans (by simpa using sz.1)))) d)
  intro p hp
  change valAt p (_ - H)=0
  rw [map_sub,map_sub,map_mul,map_mul,show valAt p (C a)= a by simp [valAt],
    show valAt p (C b)= b by simp [valAt]]
  by_cases py: p= y
  · subst p
    rw [sz.2.2 y yx yz,mul_zero,sub_zero,show a * _= valAt y H from div_mul_cancel₀ _ sy.2.1,
      sub_self]
  rw [sy.2.2 p hp py,mul_zero,zero_sub]
  by_cases pz: p= z
  · subst p
    unfold b
    rw [neg_mul,neg_neg,div_mul_cancel₀ _ sz.2.1,sub_self]
  rw [sz.2.2 p hp pz,mul_zero,neg_zero,v p hp py pz,sub_self]
end OMA.S_g_gasca_maeztu_7.Paired
end
section
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X k : Carrier} {K T V : Family} {y z : Point}
theorem common (gc: IsGC 7 X) (r: ℕ) (kr: K.card + r=7)
    (size: (K.biUnion id).card + (r+2)*(r+1)/2 + 1=36)
    (ls: ∀ l∈ K,IsLine X l) (yx: y∈ X) (zx: z∈ X) (yz: y≠ z)
    (yd: y∉ K.biUnion id) (zd: z∉ K.biUnion id)
    (ct: At X y T) (cv: At X z V)
    (hk: k∈ K) (ht: k∉ T) (hv: k∉ V)
    {I: Family} (it: I⊆ T) (iv: I⊆ V) (di: Disjoint I K) :
    let N:= X \ (K.biUnion id∪{y,z})
    ∃ F: Curve,F.totalDegree + I.card≤ r ∧
      valAt y F≠0∧ valAt z F≠0∧ ∀ p∈ N \ I.biUnion id,valAt p F=0:= by
  have il: ∀ l∈ I,IsLine X l:= fun l hl => ct.2.1 _ (it hl)
  let D:= K.biUnion id
  let N:= X \ (D∪{y,z})
  have sub: D⊆ X:= by
    intro p hp
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp hp
    exact (ls _ hl).sub pl
  have n: N.card < (r+2)*(r+1)/2:= by
    have s: D∪{y,z}⊆ X:= union_subset sub (insert_subset yx (singleton_subset_iff.mpr zx))
    have t: Disjoint D {y,z}:= by
      simp only [disjoint_insert_right,disjoint_singleton_right]
      exact ⟨yd,zd⟩
    rw [show N= X \ (D∪{y,z}) from rfl,card_sdiff_of_subset s,card_union_of_disjoint t,
      card_pair yz,gc.1]
    have bound: 1≤ (r+2)*(r+1)/2:= by
      have b:= Nat.mul_le_mul (show 2≤ r+2 by omega) (show 1≤ r+1 by omega)
      omega
    unfold D
    omega
  obtain ⟨G,nz,dg,van⟩:= small_vanishing r N n
  have d: (pencil X K * G).totalDegree≤ 7 :=
    (totalDegree_mul ..).trans (by rw [pencilDegree ls]; omega)
  have v (p) (px: p∈ X) (py: p≠ y) (pz: p≠ z): valAt p (pencil X K * G)=0:= by
    rw [map_mul]
    by_cases pd: p∈ D
    · exact mul_eq_zero_of_left ((pencilZero ls px).mpr pd) _
    exact mul_eq_zero_of_right _ (van p (mem_sdiff.mpr ⟨px,by simp [pd,py,pz]⟩))
  have ndy: valAt y G≠0:= by
    intro h
    apply obstruction gc ls cv zx hk hv G nz d
    intro p hp pz
    by_cases py: p= y
    · subst p; rw [map_mul,h,mul_zero]
    exact v p hp py pz
  have ndz: valAt z G≠0:= by
    intro h
    apply obstruction gc ls ct yx hk ht G nz d
    intro p hp py
    by_cases pz: p= z
    · subst p; rw [map_mul,h,mul_zero]
    exact v p hp py pz
  have dvd:= divisor_of_pair gc (pencilSeparates ct yx) (pencilSeparates cv zx)
    (supportSubset it)
    (supportSubset iv) d v
  obtain ⟨F,rfl⟩:= cancelPencil il ls di G dvd
  rw [map_mul] at ndy ndz
  rw [totalDegree_mul_of_isDomain (pencilNonzero il) (right_ne_zero_of_mul nz),pencilDegree il] at dg
  refine ⟨F,by omega,right_ne_zero_of_mul ndy,
    right_ne_zero_of_mul ndz,?_⟩
  intro p hp
  obtain ⟨pn,no⟩:= mem_sdiff.mp hp
  have v':= van p pn
  rw [map_mul] at v'
  exact (mul_eq_zero.mp v').resolve_left (mt (pencilZero il (mem_sdiff.mp pn).1).mp no)
end OMA.S_g_gasca_maeztu_7.Paired
end
section
open Finset Polynomial
open scoped Classical
namespace HomogeneousOrder
noncomputable section
variable {ι : Type} {S T : Finset ι} {u v : ι → ℝ} {a b r : ℝ}
private def lin (u v: ι→ ℝ) (i: ι): ℝ[X]:= C (u i) + X * C (v i)
theorem extract_order (avoid: ∀ i∈ S,u i=0→ v i≠0) :
    ∃ P: ℝ[X],P.eval 0≠0 ∧
      ∏ i∈ S,lin u v i= X ^ (S.filter fun i => u i=0).card * P:= by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨P,hP,e⟩:= ih fun j hj => avoid j (mem_insert_of_mem hj)
    have ni: i∉ S.filter (fun j => u j=0):= fun h => hi (mem_filter.mp h).1
    rw [prod_insert hi,e,filter_insert]
    by_cases z: u i=0
    · refine ⟨C (v i) * P,by simpa using mul_ne_zero (avoid i (mem_insert_self ..) z) hP,?_⟩
      rw [if_pos z,card_insert_of_notMem ni,pow_succ,lin,z,map_zero,zero_add]
      ring
    refine ⟨lin u v i * P,by simpa [lin] using mul_ne_zero z hP,?_⟩
    rw [if_neg z,mul_left_comm]
theorem unique_order {P Q: ℝ[X]} {n m: ℕ} (hp: P.eval 0≠0) (hq: Q.eval 0≠0)
    (eq: X ^ n * P= X ^ m * Q): n= m:= by
  have le {A B: ℝ[X]} {j k: ℕ} (h: A.eval 0≠0)
      (e: X ^ j * A= X ^ k * B): k≤ j:= by
    by_contra! lt
    obtain ⟨d,hd⟩:= Nat.exists_eq_add_of_lt lt
    rw [hd,add_assoc,pow_add,mul_assoc] at e
    have t:= mul_left_cancel₀ (pow_ne_zero j X_ne_zero) e
    apply h
    rw [t,eval_mul,eval_pow,eval_X,zero_pow (Nat.succ_ne_zero _),zero_mul]
  exact le_antisymm (le hq eq.symm) (le hp eq)
theorem compare_orders (sa: ∀ i∈ S,u i=0→ v i≠0)
    (ta: ∀ i∈ T,u i=0→ v i≠0)
    (ha: a≠0) (hb: b≠0)
    (equal: ∀ t: ℝ,r+t≠0 →
      a * ∏ i∈ S,(u i + t * v i)= b * ∏ i∈ T,(u i + t * v i)) :
    (S.filter fun i => u i=0).card=(T.filter fun i => u i=0).card:= by
  have nz: C r + X≠(0: ℝ[X]):= by
    intro z
    have:= congrArg (fun P: ℝ[X] => P.coeff 1) z
    simp at this
  have id: C a * ∏ i∈ S,lin u v i= C b * ∏ i∈ T,lin u v i:= by
    apply mul_left_cancel₀ nz
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_add,eval_C,eval_X,eval_prod,lin]
    by_cases h: r + t=0
    · rw [h,zero_mul,zero_mul]
    rw [equal t h]
  obtain ⟨P,hP,pe⟩:= extract_order sa
  obtain ⟨Q,hQ,qe⟩:= extract_order ta
  rw [pe,qe,mul_left_comm (C a),mul_left_comm (C b)] at id
  exact unique_order (by simpa using mul_ne_zero ha hP) (by simpa using mul_ne_zero hb hQ) id
end
end HomogeneousOrder
end
section
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {X L m : Carrier} {T V : Family} {p q : Point} {a b : ℝ}
private def value (X: Carrier) (p: Point) (l: Carrier): ℝ:= valAt p (lin X l)
private def trace (X: Carrier) (p q: Point) (u v: ℝ) (l: Carrier): ℝ :=
  u * value X p l + v * value X q l
private def combination (p q: Point) (u v: ℝ): Point :=
  ((u*p.1+v*q.1)/(u+v),(u*p.2+v*q.2)/(u+v))
theorem trace_value (X: Carrier) (p q: Point) (u v: ℝ) (h: u + v≠0) (l: Carrier) :
    trace X p q u v l=(u+v) * value X (combination p q u v) l:= by
  simp [trace,value,valAt,lin,form,combination]
  field_simp
  ring
theorem trace_nonzero (hl: IsLine X L) (hp: p∈ L) (hq: q∈ L)
    (pq: p≠ q) (hm: IsLine X m) (ne: L≠ m) (u v: ℝ) (hv: v≠0)
    (z: trace X p q u v m=0): value X p m≠0:= by
  intro g
  have px:= hl.sub hp
  have qx:= hl.sub hq
  have pm:= (linValue hm px).mp g
  unfold trace at z
  rw [g,mul_zero,zero_add] at z
  have qm:= (linValue hm qx).mp ((mul_eq_zero.mp z).resolve_left hv)
  obtain ⟨r,hr,rfl⟩:= hl
  obtain ⟨s,hs,rfl⟩:= hm
  apply ne
  ext w
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _ =>
    ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u:= r) (v:= s) (z:= w)
      hr pq (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp pm).2 (mem_filter.mp qm).2,
     OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u:= s) (v:= r) (z:= w)
      hs pq (mem_filter.mp pm).2 (mem_filter.mp qm).2 (mem_filter.mp hp).2 (mem_filter.mp hq).2⟩
theorem trace_equal (hl: IsLine X L) (hp: p∈ L) (hq: q∈ L)
    (size: T.card= V.card)
    (dvd: lin X L ∣ C a * pencil X T - C b * pencil X V) (u v: ℝ) (h: u + v≠0) :
    a * ∏ m∈ T,trace X p q u v m= b * ∏ m∈ V,trace X p q u v m:= by
  let w:= combination p q u v
  have zero: (valAt w) (lin X L)=0:= by
    have e:= trace_value X p q u v h L
    have g: value X p L=0:= (linValue hl (hl.sub hp)).mpr hp
    have i: value X q L=0:= (linValue hl (hl.sub hq)).mpr hq
    rw [trace,g,i,mul_zero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left h
  have eq:= map_dvd (valAt w) dvd
  rw [zero,zero_dvd_iff,map_sub,sub_eq_zero,map_mul,map_mul,
    show valAt w (C a)= a by simp [valAt],show valAt w (C b)= b by simp [valAt],
    pencil,pencil,map_prod,map_prod] at eq
  simp_rw [trace_value X p q u v h]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,size,mul_left_comm a,
    mul_left_comm b]
  exact congrArg ((u+v)^V.card * ·) eq
theorem trace_order (hl: IsLine X L) (hp: p∈ L) (hq: q∈ L) (pq: p≠ q)
    (ls: ∀ m∈ T,IsLine X m) (ms: ∀ m∈ V,IsLine X m) (size: T.card= V.card)
    (lt: L∉ T) (lv: L∉ V)
    (ha: a≠0) (hb: b≠0) (dvd: lin X L ∣ C a * pencil X T - C b * pencil X V)
    (u v: ℝ) :
    (T.filter fun m => trace X p q u v m=0).card =
      (V.filter fun m => trace X p q u v m=0).card:= by
  have ord (f g: Point) (hf: f∈ L) (hg: g∈ L) (fg: f≠ g)
      (x y: ℝ) (ny: y≠0) :
      (T.filter fun m => trace X f g x y m=0).card =
        (V.filter fun m => trace X f g x y m=0).card:= by
    refine HomogeneousOrder.compare_orders (r:= x+y) (v:= value X f)
      (fun m h => trace_nonzero hl hf hg fg (ls m h) (fun e => lt (e.symm ▸ h)) x y ny)
      (fun m h => trace_nonzero hl hf hg fg (ms m h) (fun e => lv (e.symm ▸ h)) x y ny)
      ha hb ?_
    intro t h
    have id (m: Carrier): trace X f g x y m + t * value X f m =
        trace X f g (x+t) y m:= by unfold trace; ring
    simp_rw [id]
    exact trace_equal hl hf hg size dvd (x+t) y (by rwa [add_right_comm])
  by_cases nz: v≠0
  · exact ord p q hp hq pq u v nz
  by_cases nu: u≠0
  · have flip (m: Carrier): trace X p q u v m= trace X q p v u m:= add_comm _ _
    simp_rw [flip]
    exact ord q p hq hp pq.symm v u nu
  simpa [trace,not_ne_iff.mp nz,not_ne_iff.mp nu] using size
end
end OMA.S_g_gasca_maeztu_7.Paired
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
private abbrev Pt:= ℝ × ℝ
private abbrev N:= Finset Pt
private abbrev F:= Finset N
private def U (D: F):= D.biUnion id
private def L (X l: N):= ∃ u: ℝ × ℝ × ℝ,(u.1≠0∨ u.2.1≠0) ∧
  l= X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
private def Cov (X: N) (x: Pt) (S: F) :=
  S.card=7∧ (∀ l∈ S,L X l)∧ U S= X.erase x
private def M (X: N) (R: F):= X \ U R
private def Z (X: N) (G: Finset F):= X \ G.biUnion (M X)
private def Own (R: F) (v: N):= v \ U (R.erase v)
private structure Block (X: N) (G: Finset F) (R: F) (x: Pt) (S: F): Prop where
  gc: IsGC 7 X
  cap: ∀ l,L X l →  l.card≤ 7
  flat: ∀ a b c,L X a→ L X b→ L X c→ a.card=7→ b.card=7→ c.card=7 →
    Disjoint a b→ Disjoint a c→ ¬ Disjoint b c
  low: ∀ D: F,(∀ l∈ D,L X l)→ D.card≤4→ (U D).card≤25
  three: G.card=3
  fam: ∀ R,R∈ G↔(∀ l∈ R,L X l)∧ R.card=5∧(U R).card=30
  sep: ∀ R∈ G,∀ Q∈ G,R≠ Q→ Disjoint R Q∧ Disjoint (M X R) (M X Q)
  priv: ∀ R∈ G,∀ l∈ R,5≤(Own R l).card
  small: ∀ R∈ G,IsGC 2 (M X R)∧∀ l,L X l→ (l∩ M X R).card≤3
  zs: (Z X G).card=18
  lim: ∀ l,L X l→ (l∩ Z X G).card+(G.filter fun R=>l∉ R).card*(l.card-5)≤ l.card
  pair: ∀ R∈ G,∀ Q∈ G,R≠ Q →
    (∑ x∈ U Q,((R.filter fun l=>x∈ l).card - 1))+
    (∑ x∈ U R,((Q.filter fun l=>x∈ l).card - 1))+
    ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1
  total: (∑ R∈ G,∑ l∈ R,l.card)≤93
  per: ∀ R∈ G,(∑ l∈ R,l.card)≤32
  used: ∀ x∈ Z X G,∀ S,Cov X x S→ ∀ R∈ G,∀ l∈ S∩ R,
    6≤ l.card∧(l∩ Z X G).card+l.card=10∧∀ Q∈ G,Q≠ R→ (l∩ U Q).card=5
  xZ: x∈ Z X G
  cover: Cov X x S
  hr: R∈ G
  two: (S∩ R).card=2
  full: (U (S∩ R)).card=14
  uniq: ∀ y∈ U R,∀ T,Cov X y T→ S∩ R⊆ T→ x= y
  others: ∀ Q∈ G,Q≠ R→ (S∩ Q).card≤1
  cond: let K:= S∩ R
         let D:= U K
         (∀ v∈ R,x∈ v→ v.card=6∧ Disjoint v D∧∀ y∈ U R,∀ T,Cov X y T→ v∉ T)∧
         (∀ v∈ R\S,v.card=5+(if x∈ v then 1 else 0)+(v∩ D).card)∧
         (∀ y∈ U R,y∉ D→ x≠ y→ ∀ T,Cov X y T →
         Disjoint T K∧(∀ m∈ T,∀ k∈ K,(k∩ m).card=1)∧
         ∀ v∈ T∩ R,v.card=7∧(v∩ D).card=2)
  bound: ∀ Q∈ G,∀ r∈ Q,∀ l,L X l→ l∉ Q→ 2≤ l.card →
    let B:=(Own Q r).filter fun y=>∀ T,Cov X y T→ l∉ T
    let t:=(l∩ M X Q).card+B.card
    4≤ t∧
    (t=4→ ∀ p∈ l∩ M X Q,∀ a b,L X a→ L X b→ (M X Q).erase p⊆ a∪ b→ B⊆ l∪ a∪ b)
  cert: let W:= U R \ (U (S∩ R)∪{x})
         ∀ y∈ W,∀ z∈ W,y≠ z→ ∀ T V,Cov X y T→ Cov X z V →
         let N:= X\(U (S∩ R)∪{y,z})
         ∃ J,T∩ V⊆ J∧ J.card≤5∧ y∉ U J∧ z∉ U J∧
         (∀ l∈ J,L X l)∧∀ l,L X l→ (l∩(N\U J)).card+J.card≤5
  force: ∀ v∈ R\S,¬Disjoint v (U (S∩ R))→ ∀ u∈ R\S,u≠ v→ x∉ u →
    ∀ y∈ u\U (S∩ R),∀ T,Cov X y T→ v∈ T
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
theorem L.sub (h: L X v): v⊆ X:= by
  obtain ⟨_,_,rfl⟩:= h
  exact filter_subset _ _
theorem L.meet (h: L X l) (g: L X k) (ne: l≠ k): (l∩ k).card≤ 1:= by
  obtain ⟨u,hu,rfl⟩:= h
  obtain ⟨v,hv,rfl⟩:= g
  refine card_le_one.mpr ?_
  intro p hp q hq
  by_contra dif
  obtain ⟨hp1,hp2⟩:= mem_inter.mp hp
  obtain ⟨hq1,hq2⟩:= mem_inter.mp hq
  have a:= (mem_filter.mp hp1).2
  have b:= (mem_filter.mp hp2).2
  have c:= (mem_filter.mp hq1).2
  have d:= (mem_filter.mp hq2).2
  apply ne
  ext z
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ =>
    ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u:= u) (v:= v) (z:= z) hu dif a c b d,
     OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u:= v) (v:= u) (z:= z) hv dif b d a c⟩
theorem memU (h: l∈ R) (e: y∈ l): y∈ U R:= mem_biUnion.mpr ⟨l,h,e⟩
theorem Cov.avoid (h: Cov X y T) (i: l∈ T): y∉ l :=
  fun e => notMem_erase _ _ (h.2.2 ▸ memU i e: y∈ X.erase y)
namespace Block
variable (d : Block X G R x S)
include d
theorem line (hr: v∈ R): L X v:= ((d.fam R).mp d.hr).1 _ hr
theorem exists_v: ∃ V∈ R \ S,x∈ V:= by
  have mx: x∈ U R:= by
    by_contra miss
    exact (mem_sdiff.mp d.xZ).2 (mem_biUnion.mpr ⟨R,d.hr,mem_sdiff.mpr ⟨(mem_sdiff.mp d.xZ).1,miss⟩⟩)
  obtain ⟨V,hV,e⟩:= mem_biUnion.mp mx
  exact ⟨V,mem_sdiff.mpr ⟨hV,fun f => d.cover.avoid f e⟩,e⟩
theorem small_size (hr: v∈ R \ S) (h: x∉ v): (v \ U (S∩ R)).card=5:= by
  have n:= d.cond.2.1 v hr
  rw [if_neg h] at n
  have t:= card_sdiff_add_card_inter v (U (S∩ R))
  omega
theorem own_small (hr: v∈ R \ S) (h: x∉ v): Own R v= v \ U (S∩ R):= by
  have inc: S∩ R⊆ R.erase v:= fun l hl =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hr).2 (e ▸ (mem_inter.mp hl).1),(mem_inter.mp hl).2⟩
  exact eq_of_subset_of_card_le (sdiff_subset_sdiff Subset.rfl
    (biUnion_subset_biUnion_of_subset_left _ inc)) ((d.small_size hr h).le.trans (d.priv R d.hr _ (mem_sdiff.mp hr).1))
theorem own_cov (hr: l∈ R) (hy: y∈ Own R l): ∃ T,Cov X y T:= by
  obtain ⟨yl,no⟩:= mem_sdiff.mp hy
  have yR:= memU hr yl
  obtain ⟨Q,hQ,ne⟩:= exists_mem_ne (show 1 < G.card by rw [d.three]; decide) R
  have t:= d.pair Q hQ R d.hr ne
  have b:= single_le_sum (f:= fun y => (Q.filter fun m => y∈ m).card - 1)
    (fun _ _ => Nat.zero_le _) yR
  let W:= Q.filter fun m => y∉ m
  have w:= card_filter_add_card_filter_not (s:= Q) (fun m => y∈ m)
  change _ + W.card= _ at w
  rw [((d.fam Q).mp hQ).2.1] at w
  let A:= R.erase l∪ W
  have ac: 7≤ A.card:= by
    have dis:= (d.sep _ d.hr _ hQ ne.symm).1.mono (erase_subset l R) (filter_subset (fun m => y∉ m) Q)
    rw [show A= R.erase l∪ W by rfl,card_union_of_disjoint dis,card_erase_of_mem hr,
      ((d.fam R).mp d.hr).2.1]
    have bound: 3≤ W.card:= by omega
    exact Nat.add_le_add_left bound 4
  obtain ⟨r,g,c⟩:= d.gc.2 y ((d.line hr).sub yl)
  let f:= fun i => X.filter fun p => (r i).1*p.1+(r i).2.1*p.2+(r i).2.2=0
  let B:= univ.image f
  have bs: B.card≤ 7:= by
    apply card_image_le.trans
    simp
  have ub: U B= X.erase y:= by
    ext p
    simp only [U,B,f,image_biUnion,mem_biUnion,mem_univ,id_eq,mem_filter,true_and,mem_erase]
    by_cases hp: p∈ X
    · simp only [hp,true_and,and_true]
      exact c p hp
    · simp [hp]
  obtain ⟨T,hT,tc,tT⟩:= exists_subsuperset_card_eq (show B⊆ B∪ A from subset_union_left)
      bs (ac.trans (card_le_card subset_union_right))
  have lines: ∀ m∈ T,L X m∧ y∉ m:= by
    intro m hm
    rcases mem_union.mp (tc hm) with i|i
    · refine ⟨?_,fun h => notMem_erase _ _ (ub ▸ memU i h: y∈ X.erase y)⟩
      obtain ⟨j,_,rfl⟩:= mem_image.mp i
      exact ⟨r j,g j,rfl⟩
    rcases mem_union.mp i with i|i
    · exact ⟨d.line (mem_of_mem_erase i),fun h => no (memU i h)⟩
    · exact ⟨((d.fam Q).mp hQ).1 _ (mem_filter.mp i).1,(mem_filter.mp i).2⟩
  refine ⟨T,tT,fun m hm => (lines m hm).1,Subset.antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨m,hm,e⟩:= mem_biUnion.mp hp
    exact mem_erase.mpr ⟨fun t => (lines m hm).2 (t ▸ e),(lines m hm).1.sub e⟩
  · rw [← ub]
    exact biUnion_subset_biUnion_of_subset_left _ hT
theorem z_in (hq: Q∈ G): x∈ U Q:= by
  by_contra miss
  exact (mem_sdiff.mp d.xZ).2 (mem_biUnion.mpr ⟨Q,hq,mem_sdiff.mpr ⟨(mem_sdiff.mp d.xZ).1,miss⟩⟩)
theorem second (hy: y∈ X): ∃ Q∈ G,R≠ Q∧ y∈ U Q:= by
  have n: (G.erase R).card=2:= by rw [card_erase_of_mem d.hr,d.three]
  obtain ⟨Q,P,ne,e⟩:= card_eq_two.mp n
  obtain ⟨qr,q⟩:= mem_erase.mp (show Q∈ G.erase R by rw [e]; simp)
  obtain ⟨pr,p⟩:= mem_erase.mp (show P∈ G.erase R by rw [e]; simp)
  by_cases h: y∈ U Q
  · exact ⟨Q,q,qr.symm,h⟩
  exact ⟨P,p,pr.symm,by
    by_contra b
    exact disjoint_left.mp (d.sep _ q _ p ne).2 (mem_sdiff.mpr ⟨hy,h⟩) (mem_sdiff.mpr ⟨hy,b⟩)⟩
theorem at_most_two: (R.filter fun l => x∈ l).card≤ 2:= by
  obtain ⟨Q,q,rq,xq⟩:= d.second (mem_sdiff.mp d.xZ).1
  have c:= d.pair _ d.hr _ q rq
  have t:= single_le_sum (f:= fun p => (R.filter fun l => p∈ l).card-1)
    (fun _ _ => Nat.zero_le _) xq
  omega
theorem unique_hit (hV: V∈ R) (hB: B∈ R) (ne: V≠ B) (xV: x∈ V) (xB: x∈ B)
    (hA: A∈ R \ S) (xA: x∉ A): Disjoint A (U (S∩ R)):= by
  refine disjoint_left.mpr fun y yA ym => ?_
  obtain ⟨k,hk,yk⟩:= mem_biUnion.mp ym
  obtain ⟨Q,q,rq,yq⟩:= d.second ((d.line (mem_sdiff.mp hA).1).sub yA)
  have xy: x≠ y:= fun e => xA (e.symm ▸ yA)
  have c:= d.pair _ d.hr _ q rq
  have t:= sum_le_sum_of_subset_of_nonneg (f:= fun p => (R.filter fun l => p∈ l).card-1)
    (show {x,y}⊆ U Q from insert_subset (d.z_in q) (singleton_subset_iff.mpr yq))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair xy] at t
  have a: 1 < (R.filter fun l => x∈ l).card :=
    one_lt_card.mpr ⟨V,mem_filter.mpr ⟨hV,xV⟩,B,mem_filter.mpr ⟨hB,xB⟩,ne⟩
  have b: 1 < (R.filter fun l => y∈ l).card :=
    one_lt_card.mpr ⟨A,mem_filter.mpr ⟨(mem_sdiff.mp hA).1,yA⟩,k,
      mem_filter.mpr ⟨(mem_inter.mp hk).2,yk⟩,fun e => (mem_sdiff.mp hA).2 (e.symm ▸ (mem_inter.mp hk).1)⟩
  omega
theorem forced (hA: A∈ R \ S) (a: ¬ Disjoint A (U (S∩ R))) (hB: B∈ R \ S)
    (ne: B≠ A) (b: x∉ B): A.card=7∧ (A∩ U (S∩ R)).card=2:= by
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (Own R B).card from
    lt_of_lt_of_le (by decide) (d.priv _ d.hr B (mem_sdiff.mp hB).1))
  obtain ⟨T,c⟩:= d.own_cov (mem_sdiff.mp hB).1 hy
  rw [d.own_small hB b] at hy
  have e:= d.force A hA a B hB ne b y hy T c
  have p:= (mem_sdiff.mp hy).1
  exact (d.cond.2.2 y (memU (mem_sdiff.mp hB).1 p) (mem_sdiff.mp hy).2
    (fun e => b (e.symm ▸ p)) T c).2.2 A (mem_inter.mpr ⟨e,(mem_sdiff.mp hA).1⟩)
theorem twenty (hV: V∈ R) (xV: x∈ V): (U (insert V (S∩ R))).card=20:= by
  obtain ⟨sz,di,_⟩:= d.cond.1 V hV xV
  rw [U,biUnion_insert]
  change (V∪ U (S∩ R)).card=20
  rw [card_union_of_disjoint di,sz]
  exact congrArg (6 + ·) d.full
theorem twenty_five (hV: V∈ R) (xV: x∈ V) (hA: A∈ R \ S) (ne: A≠ V) :
    (U (insert A (insert V (S∩ R)))).card=25:= by
  have sub: insert V (S∩ R)⊆ R.erase A:= by
    refine insert_subset (mem_erase.mpr ⟨ne.symm,hV⟩) (fun l hl => mem_erase.mpr ⟨?_,(mem_inter.mp hl).2⟩)
    exact fun e => (mem_sdiff.mp hA).2 (e ▸ (mem_inter.mp hl).1)
  have t: Own R A⊆ A \ U (insert V (S∩ R)) :=
    sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left _ sub)
  have hi:= d.low (insert A (insert V (S∩ R))) (fun l hl => d.line
    (insert_subset (mem_sdiff.mp hA).1 (insert_subset hV inter_subset_right) hl))
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [d.two]))))
  refine hi.antisymm ?_
  rw [U,biUnion_insert,← card_sdiff_add_card,show (insert V (S∩ R)).biUnion id= U (insert V (S∩ R)) from rfl,
    d.twenty hV xV]
  exact Nat.add_le_add_right ((d.priv R d.hr _ (mem_sdiff.mp hA).1).trans (card_le_card t)) 20
theorem no_two (hV: V∈ R \ S) (xV: x∈ V) (hA: A∈ R \ S) (xA: x∉ A)
    (hB: B∈ R \ S) (xB: x∉ B) (ne: A≠ B)
    (a: ¬Disjoint A (U (S∩ R))) (b: ¬Disjoint B (U (S∩ R))): False:= by
  have na:= (d.forced hA a hB ne.symm xB).1
  have nb:= (d.forced hB b hA ne xA).1
  let H:= insert V (S∩ R)
  have hr: H⊆ R:= insert_subset (mem_sdiff.mp hV).1 inter_subset_right
  have ea: A∉ H:= by
    intro h
    rcases mem_insert.mp h with e|e
    · exact xA (e.symm ▸ xV)
    · exact (mem_sdiff.mp hA).2 (mem_inter.mp e).1
  have eb: B∉ H:= by
    intro h
    rcases mem_insert.mp h with e|e
    · exact xB (e.symm ▸ xV)
    · exact (mem_sdiff.mp hB).2 (mem_inter.mp e).1
  have big: 20≤ ∑ l∈ H,l.card:= by
    rw [← d.twenty (mem_sdiff.mp hV).1 xV]
    exact card_biUnion_le
  have sub: insert A (insert B H)⊆ R:= insert_subset (mem_sdiff.mp hA).1
    (insert_subset (mem_sdiff.mp hB).1 hr)
  have t:= sum_le_sum_of_subset_of_nonneg (f:= fun l: N => l.card) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [ne,ea]),sum_insert eb,na,nb] at t
  have p:= d.per R d.hr
  omega
theorem choose_rows (hV: V∈ R \ S) (xV: x∈ V) :
    ∃ A∈ R \ S,∃ B∈ R \ S,V≠ A∧ V≠ B∧ A≠ B ∧
      x∉ B∧ Disjoint B (U (S∩ R)):= by
  have n: ((R \ S).erase V).card=2:= by
    have k:= card_sdiff_add_card_inter R S
    rw [inter_comm,d.two,((d.fam R).mp d.hr).2.1] at k
    rw [card_erase_of_mem hV]
    omega
  obtain ⟨A,B,ne,e⟩:= card_eq_two.mp n
  obtain ⟨av,a⟩:= mem_erase.mp (show A∈(R \ S).erase V by rw [e]; simp)
  obtain ⟨bv,b⟩:= mem_erase.mp (show B∈(R \ S).erase V by rw [e]; simp)
  by_cases xa: x∈ A
  · have xb: x∉ B:= by
      intro xb
      have t: ({V,A,B}: F)⊆ R.filter fun l => x∈ l:= by
        refine insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hV).1,xV⟩) ?_
        exact insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp a).1,xa⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp b).1,xb⟩))
      have m:= (card_le_card t).trans d.at_most_two
      simp [av.symm,bv.symm,ne] at m
    exact ⟨A,a,B,b,av.symm,bv.symm,ne,xb,
      d.unique_hit (mem_sdiff.mp hV).1 (mem_sdiff.mp a).1 av.symm xV xa b xb⟩
  by_cases xb: x∈ B
  · exact ⟨B,b,A,a,bv.symm,av.symm,ne.symm,xa,
      d.unique_hit (mem_sdiff.mp hV).1 (mem_sdiff.mp b).1 bv.symm xV xb a xa⟩
  by_cases h: Disjoint B (U (S∩ R))
  · exact ⟨A,a,B,b,av.symm,bv.symm,ne,xb,h⟩
  exact ⟨B,b,A,a,bv.symm,av.symm,ne.symm,xa,Classical.byContradiction fun hn => d.no_two hV xV a xa b xb ne hn h⟩
theorem rows: ∃ V∈ R \ S,∃ A∈ R \ S,∃ B∈ R \ S,
    x∈ V∧ V≠ A∧ V≠ B∧ A≠ B∧ x∉ B∧ Disjoint B (U (S∩ R)) ∧
    (U (insert V (S∩ R))).card=20 ∧
    (U (insert A (insert V (S∩ R)))).card=25 ∧
    (U (insert B (insert V (S∩ R)))).card=25 ∧
    (Disjoint A (U (S∩ R))∨ (A.card=7∧ (A∩ U (S∩ R)).card=2)):= by
  obtain ⟨V,v,xv⟩:= d.exists_v
  obtain ⟨A,a,B,b,va,vb,ab,xb,di⟩:= d.choose_rows v xv
  have r:= (mem_sdiff.mp v).1
  refine ⟨V,v,A,a,B,b,xv,va,vb,ab,xb,di,d.twenty r xv,
    d.twenty_five r xv a va.symm,d.twenty_five r xv b vb.symm,?_⟩
  exact or_iff_not_imp_left.mpr fun n => d.forced a n b ab.symm xb
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X m l k V : N} {R S T P J : F} {G : Finset F} {x y z : Pt}
private def Agrees (X l: N) (T P: F): Prop :=
  ∀ p∈ l,∀ q∈ l,p≠ q→ ∀ u v: ℝ,
    (T.filter fun m => trace X p q u v m=0).card =
    (P.filter fun m => trace X p q u v m=0).card
theorem supports_eq (gc: IsGC 7 X) (hy: y∈ X) (ct: Cov X y T) (cp: Cov X y P) :
    T= P:= by
  have s:= pencilSeparates (T:= T) ct hy
  have t:= pencilSeparates (T:= P) cp hy
  have dvd:= gc_separator_multiple gc t.1 s.1
    (pencilNonzero (T:= T) (X:= X) ct.2.1) t.2.2 s.2.2
  apply eq_of_subset_of_card_le _ (cp.1.trans ct.1.symm).le
  intro l hl
  have d: lin X l ∣ pencil X P:= (dvd_prod_of_mem (lin X) hl).trans dvd
  obtain ⟨m,hm,e⟩:= cp_factor (lin_prime (linDegree (X:= X) (l:= l) (ct.2.1 l hl)))
    P (lin X) d
  rwa [linEq (X:= X) (l:= l) (t:= m) (ct.2.1 l hl) (cp.2.1 m hm) e]
namespace Block
variable (d : Block X G R x S)
include d
theorem node (hy: y∈ U R): y∈ X:= by
  obtain ⟨m,hm,e⟩:= mem_biUnion.mp hy
  exact (d.line hm).sub e
theorem compare_clean (r: ℕ) (sj: S∩ R⊆ J) (jr: J⊆ R)
    (xj: x∈ U J) (kr: J.card + r=7)
    (size: (U J).card + (r+2)*(r+1)/2 + 1=36)
    (lj: l∈ J) (clean: Disjoint l (U (S∩ R)))
    (yr: y∈ U R) (zr: z∈ U R) (yj: y∉ U J) (zj: z∉ U J)
    (ct: Cov X y T) (cp: Cov X z P): Agrees X l T P:= by
  by_cases yz: y= z
  · subst z
    rw [supports_eq d.gc (d.node yr) ct cp]
    exact fun _ _ _ _ _ _ _ => rfl
  have sub: U (S∩ R)⊆ U J:= biUnion_subset_biUnion_of_subset_left _ sj
  have yt:= d.cond.2.2 y yr (fun h => yj (sub h)) (fun e => yj (e ▸ xj)) T ct
  have zp:= d.cond.2.2 z zr (fun h => zj (sub h)) (fun e => zj (e ▸ xj)) P cp
  obtain ⟨k,hk⟩:= card_pos.mp (show 0 < (S∩ R).card by rw [d.two];decide)
  have ls: ∀ m∈ J,IsLine X m:= fun m hm => d.line (jr hm)
  have kt: k∉ T:= disjoint_right.mp yt.1 hk
  have kp: k∉ P:= disjoint_right.mp zp.1 hk
  obtain ⟨a,b,ha,hb,dvd⟩:= project (K:= J) (T:= T) (V:= P) d.gc r kr size ls
    (d.node yr) (d.node zr) yz yj zj ct cp (sj hk) kt kp
  have empty:= disjoint_iff_inter_eq_empty.mp clean
  have lt: l∉ T:= fun h => by
    have e:= (yt.2.2 l (mem_inter.mpr ⟨h,jr lj⟩)).2
    rw [empty,card_empty] at e
    contradiction
  have lp: l∉ P:= fun h => by
    have e:= (zp.2.2 l (mem_inter.mpr ⟨h,jr lj⟩)).2
    rw [empty,card_empty] at e
    contradiction
  intro p hp q hq ne
  exact trace_order (ls l lj) hp hq ne ct.2.1 cp.2.1 (ct.1.trans cp.1.symm)
    lt lp ha hb ((dvd_prod_of_mem (lin X) lj).trans dvd)
theorem match_clean (hV: V∈ R \ S) (xV: x∈ V)
    (hl: l∈ R \ S) (clean: Disjoint l (U (S∩ R)))
    (yr: y∈ U R) (zr: z∈ U R)
    (yj: y∉ l∪ V∪ U (S∩ R)) (zj: z∉ l∪ V∪ U (S∩ R))
    (ct: Cov X y T) (cp: Cov X z P): Agrees X l T P:= by
  have vr:= (mem_sdiff.mp hV).1
  have j: insert V (S∩ R)⊆ R:= insert_subset vr inter_subset_right
  have xj:= memU (show V∈ insert V (S∩ R) from mem_insert_self ..) xV
  have j3: (insert V (S∩ R)).card=3:= by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hV).2 (mem_inter.mp h).1),d.two]
  by_cases e: l= V
  · subst l
    refine d.compare_clean 4 (subset_insert ..) j xj (by rw [j3])
      (by rw [d.twenty vr xV]) (mem_insert_self ..) clean yr zr ?_ ?_ ct cp
    · simpa [U] using yj
    simpa [U] using zj
  have incl: insert l (insert V (S∩ R))⊆ R:= insert_subset (mem_sdiff.mp hl).1 j
  have n: l∉ insert V (S∩ R):= fun h =>
    (mem_sdiff.mp hl).2 (mem_inter.mp ((mem_insert.mp h).resolve_left e)).1
  refine d.compare_clean 3 ((subset_insert ..).trans (subset_insert ..)) incl
    (mem_biUnion.mpr ⟨V,mem_insert_of_mem (mem_insert_self ..),xV⟩)
    (by rw [card_insert_of_notMem n,j3]) (by rw [d.twenty_five vr xV hl e])
    (mem_insert_self ..) clean yr zr ?_ ?_ ct cp
  · simpa [U,union_assoc] using yj
  simpa [U,union_assoc] using zj
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
private def grid (K: F) (x: Pt) (l: N):= (l \ U K).erase x
private def rest (X: N) (K: F) (y z: Pt):= X \ (U K∪{y,z})
private structure Cost (X: N) (K: F) (y z: Pt) (J: F): Prop where
  sy: y∉ U J
  sz: z∉ U J
  lines: ∀ l∈ J,L X l
  bound: ∀ l,L X l→ (l∩(rest X K y z \ U J)).card + J.card≤ 5
variable {K J T' : F} {D H : N}
theorem Cost.debit (c: Cost X K y z J) (lv: L X v) (nv: v∉ J)
    (hv: D⊆ v) (hd: D⊆ rest X K y z) (sub: T⊆ J)
    (miss: ∀ m∈ T,Disjoint m D): D.card + T.card≤ 5:= by
  have q: D∩ U J⊆(J \ T).biUnion (fun m => v∩ m):= by
    intro p hp
    obtain ⟨pd,pj⟩:= mem_inter.mp hp
    obtain ⟨m,mj,pm⟩:= mem_biUnion.mp pj
    exact mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨mj,fun h => disjoint_left.mp (miss m h) pm pd⟩,
      mem_inter.mpr ⟨hv pd,pm⟩⟩
  have b: (D∩ U J).card≤ (J \ T).card:= by
    refine ((card_le_card q).trans card_biUnion_le).trans ?_
    rw [card_eq_sum_ones (J \ T)]
    exact sum_le_sum fun m hm => lv.meet (c.lines _ (mem_sdiff.mp hm).1)
      (fun e => nv (e.symm ▸ (mem_sdiff.mp hm).1))
  have q': D \ U J⊆ v∩(rest X K y z \ U J):= by
    intro p hp
    obtain ⟨pd,pj⟩:= mem_sdiff.mp hp
    exact mem_inter.mpr ⟨hv pd,mem_sdiff.mpr ⟨hd pd,pj⟩⟩
  have hi:= c.bound v lv
  have le:= card_le_card q'
  have t:= card_sdiff_add_card_inter D (U J)
  have a:= card_sdiff_add_card_eq_card sub
  omega
theorem Cost.keep (c: Cost X K y z J) (lv: L X v) (nv: v∉ J)
    (hv: D⊆ v) (hd: D⊆ rest X K y z) (big: 5≤ D.card) (mj: m∈ J) :
    ¬ Disjoint m D:= by
  intro dis
  have h:= c.debit lv nv hv hd (singleton_subset_iff.mpr mj)
    (fun t ht => by obtain rfl:= mem_singleton.mp ht; exact dis)
  rw [card_singleton] at h
  omega
theorem Cost.force (c: Cost X K y z J) (lv: L X v)
    (hd: v⊆ rest X K y z) (big: 6≤ v.card): v∈ J:= by
  by_contra nv
  have h:= c.debit lv nv Subset.rfl hd (empty_subset _) (by simp)
  omega
theorem mem_grid {p: Pt}: p∈ grid K x l↔ p∈ l∧ p∉ U K∧ p≠ x:= by
  simp only [grid,mem_erase,mem_sdiff]
  tauto
theorem mem_rest {p: Pt}: p∈ rest X K y z↔ p∈ X∧ p∉ U K∧ p≠ y∧ p≠ z:= by
  simp only [rest,mem_sdiff,mem_union,mem_insert,mem_singleton]
  tauto
namespace Block
variable (d : Block X G R x S)
include d
theorem grid_size (hr: A∈ R \ S): (grid (S∩ R) x A).card=5:= by
  by_cases h: x∈ A
  · obtain ⟨n,dis,-⟩:= d.cond.1 _ (mem_sdiff.mp hr).1 h
    rw [grid,sdiff_eq_self_of_disjoint dis,card_erase_of_mem h,n]
  · rw [grid,erase_eq_of_notMem (fun p => h (mem_sdiff.mp p).1),d.small_size hr h]
theorem grid_private (ha: A∈ R \ S) (hb: B∈ R \ S) (ne: A≠ B)
    (hy: y∈ grid (S∩ R) x A): y∉ B:= by
  obtain ⟨ya,yn,yx⟩:= mem_grid.mp hy
  intro yb
  have xs (v: N) (hv: v∈ R \ S) (u: N) (hu: u∈ R \ S)
      (n: u≠ v) (yv: y∈ v) (yu: y∈ u): x∈ v:= by
    by_contra m
    have ho: y∈ Own R v:= (d.own_small hv m).symm ▸ mem_sdiff.mpr ⟨yv,yn⟩
    exact (mem_sdiff.mp ho).2 (memU (mem_erase.mpr ⟨n,(mem_sdiff.mp hu).1⟩) yu)
  have t:= (d.line (mem_sdiff.mp ha).1).meet (d.line (mem_sdiff.mp hb).1) ne
  exact yx (card_le_one.mp t _ (mem_inter.mpr ⟨ya,yb⟩) _
    (mem_inter.mpr ⟨xs _ ha _ hb ne.symm ya yb,xs _ hb _ ha ne yb ya⟩))
omit d in
theorem grid_UR (ha: A∈ R \ S) (hy: y∈ grid (S∩ R) x A) :
    y∈ U R \ (U (S∩ R)∪{x}):= by
  obtain ⟨ya,yn,yx⟩:= mem_grid.mp hy
  exact mem_sdiff.mpr ⟨memU (mem_sdiff.mp ha).1 ya,fun h =>
    (mem_union.mp h).elim yn fun t => yx (mem_singleton.mp t)⟩
theorem found_cost (ha: A∈ R \ S) (hb: B∈ R \ S) (ab: A≠ B)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x B)
    (cy: Cov X y T) (cz: Cov X z T') :
    ∃ J,T∩ T'⊆ J∧ Cost X (S∩ R) y z J:= by
  have ne: y≠ z:= fun e => d.grid_private ha hb ab hy (e.symm ▸ (mem_grid.mp hz).1)
  obtain ⟨J,sub,_,h1,h2,h3,h4⟩:= d.cert y (grid_UR ha hy) z (grid_UR hb hz) ne _ _ cy cz
  exact ⟨J,sub,h1,h2,h3,h4⟩
theorem shared_AB_one (hV: V∈ R \ S) (xV: x∈ V)
    (ha: A∈ R \ S) (hb: B∈ R \ S) (ab: A≠ B) (av: A≠ V) (bv: B≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x B)
    (cy: Cov X y T) (cz: Cov X z T') (hm: m∈ T∩ T') :
    ¬ Disjoint m (grid (S∩ R) x A):= by
  obtain ⟨J,sub,c⟩:= d.found_cost ha hb ab hy hz cy cz
  obtain ⟨six,apart,no⟩:= d.cond.1 V (mem_sdiff.mp hV).1 xV
  have vr: V⊆ rest X (S∩ R) y z:= by
    intro p hp
    refine mem_rest.mpr ⟨(d.line (mem_sdiff.mp hV).1).sub hp,disjoint_left.mp apart hp,?_,?_⟩
    · exact fun e => d.grid_private ha hV av hy (e ▸ hp)
    · exact fun e => d.grid_private hb hV bv hz (e ▸ hp)
  have vj:= c.force (d.line (mem_sdiff.mp hV).1) vr six.ge
  have vne: V≠ m:= fun e => no y (mem_sdiff.mp (grid_UR ha hy)).1 T cy (e.symm ▸ (mem_inter.mp hm).1)
  let D:= (grid (S∩ R) x A).erase y
  have sz: D.card=4:= by unfold D; rw [card_erase_of_mem hy,d.grid_size ha]
  have aj: A∉ J:= fun a => c.sy (memU a (mem_grid.mp hy).1)
  have da: D⊆ A:= fun p hp => (mem_grid.mp (mem_of_mem_erase hp)).1
  have dr: D⊆ rest X (S∩ R) y z:= by
    intro p hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp ha).1).sub (da hp),
      (mem_grid.mp (mem_of_mem_erase hp)).2.1,(mem_erase.mp hp).1,
      fun e => d.grid_private hb ha ab.symm hz (e ▸ da hp)⟩
  intro miss
  have mj: ({V,m}: F)⊆ J:= insert_subset vj (singleton_subset_iff.mpr (sub hm))
  have h:= c.debit (d.line (mem_sdiff.mp ha).1) aj da dr mj (by
    intro l hl
    rcases mem_insert.mp hl with rfl|e
    · exact disjoint_right.mpr fun p hp => d.grid_private ha hV av (mem_of_mem_erase hp)
    · obtain rfl:= mem_singleton.mp e
      exact miss.mono_right (erase_subset _ _))
  rw [sz,card_pair vne] at h
  contradiction
theorem shared_AB (hV: V∈ R \ S) (xV: x∈ V)
    (ha: A∈ R \ S) (hb: B∈ R \ S) (ab: A≠ B) (av: A≠ V) (bv: B≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x B)
    (cy: Cov X y T) (cz: Cov X z T') (hm: m∈ T∩ T') :
    ¬ Disjoint m (grid (S∩ R) x A)∧ ¬ Disjoint m (grid (S∩ R) x B) :=
  ⟨d.shared_AB_one hV xV ha hb ab av bv hy hz cy cz hm,
   d.shared_AB_one hV xV hb ha ab.symm bv av hz hy cz cy (inter_comm T T' ▸ hm)⟩
theorem shared_V (hV: V∈ R \ S) (xV: x∈ V)
    (ha: A∈ R \ S) (av: A≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x V)
    (cy: Cov X y T) (cz: Cov X z T') (hm: m∈ T∩ T') :
    ¬ Disjoint m V ∧
      ∀ B∈ R \ S,B≠ A→ B≠ V→ x∉ B→ ¬ Disjoint m (grid (S∩ R) x B):= by
  obtain ⟨J,sub,c⟩:= d.found_cost ha hV av hy hz cy cz
  obtain ⟨six,apart,_⟩:= d.cond.1 V (mem_sdiff.mp hV).1 xV
  have zj:= (mem_grid.mp hz).1
  have vr: V.erase z⊆ rest X (S∩ R) y z:= by
    intro p hp
    obtain ⟨pz,pv⟩:= mem_erase.mp hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hV).1).sub pv,disjoint_left.mp apart pv,
      fun e => d.grid_private ha hV av hy (e ▸ pv),pz⟩
  have need: ∀ {l},l∈ J→ ¬ Disjoint l (V.erase z) :=
    fun {_} h => c.keep (d.line (mem_sdiff.mp hV).1) (fun e => c.sz (memU e zj))
      (erase_subset z V) vr (by rw [card_erase_of_mem zj,six]) h
  refine ⟨fun miss => need (sub hm) (miss.mono_right (erase_subset _ _)),?_⟩
  intro B hb ba bv xb
  have bj: B∉ J:= by
    intro h
    obtain ⟨p,pb,pv⟩:= not_disjoint_iff.mp (need h)
    exact d.grid_private hV hb bv.symm (mem_grid.mpr ⟨mem_of_mem_erase pv,
      disjoint_left.mp apart (mem_of_mem_erase pv),fun e => xb (e ▸ pb)⟩) pb
  refine c.keep (d.line (mem_sdiff.mp hb).1) bj (fun p hp => (mem_grid.mp hp).1)
    ?_ (d.grid_size hb).ge (sub hm)
  intro p hp
  exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hb).1).sub (mem_grid.mp hp).1,(mem_grid.mp hp).2.1,
    fun e => d.grid_private hb ha ba hp (e.symm ▸ (mem_grid.mp hy).1),
    fun e => d.grid_private hb hV bv hp (e.symm ▸ (mem_grid.mp hz).1)⟩
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K : F} {D : N}
open MvPolynomial in
theorem compose_degree (P Q: Polynomial ℝ) (dP: P.natDegree≤ 1) (dQ: Q.natDegree≤ 1)
    (f: Curve): (MvPolynomial.aeval ![P,Q] f).natDegree≤ f.totalDegree:= by
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a: (P ^ s 0).natDegree≤ s 0:= by
    simpa using (Polynomial.natDegree_pow_le (p:= P) (n:= s 0)).trans (Nat.mul_le_mul_left _ dP)
  have b: (Q ^ s 1).natDegree≤ s 1:= by
    simpa using (Polynomial.natDegree_pow_le (p:= Q) (n:= s 1)).trans (Nat.mul_le_mul_left _ dQ)
  have c:= MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at c
  have bound:= Polynomial.natDegree_C_mul_le (MvPolynomial.coeff s f) (P ^ s 0 * Q ^ s 1)
  simpa [mul_assoc] using bound.trans (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add a b).trans c))
open Polynomial in
theorem linear_degree (a b: ℝ): (C a * Polynomial.X + C b).natDegree≤ 1:= by
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    (by rw [natDegree_C]; decide))
theorem zero_cap (la: L X A) (ya: y∈ A) (sub: D⊆ A)
    (f: Curve) (nz: valAt y f≠0) (van: ∀ p∈ D,valAt p f=0): D.card≤ f.totalDegree:= by
  obtain ⟨P,Q,r,a,b,e⟩: ∃ (P Q: Polynomial ℝ) (r: Pt→ ℝ),
      P.natDegree≤ 1∧ Q.natDegree≤ 1∧ ∀ p∈ A,
        (P.eval (r p),Q.eval (r p))= p:= by
    obtain ⟨⟨u,v,w⟩,h,line⟩:= la
    rcases h with h|h
    · refine ⟨Polynomial.C (-v/u)*Polynomial.X+Polynomial.C (-w/u),Polynomial.X,Prod.snd,
        linear_degree _ _,Polynomial.natDegree_X_le,?_⟩
      intro p hp
      rw [line] at hp
      have q: u*p.1+v*p.2+w=0:= (mem_filter.mp hp).2
      change u≠0 at h
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact Prod.ext (by dsimp; field_simp; linarith) rfl
    · refine ⟨Polynomial.X,Polynomial.C (-u/v)*Polynomial.X+Polynomial.C (-w/v),Prod.fst,
        Polynomial.natDegree_X_le,linear_degree _ _,?_⟩
      intro p hp
      rw [line] at hp
      have q: u*p.1+v*p.2+w=0:= (mem_filter.mp hp).2
      change v≠0 at h
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact Prod.ext rfl (by dsimp; field_simp; linarith)
  let g:= MvPolynomial.aeval ![P,Q] f
  have eq (p) (hp: p∈ A): g.eval (r p)= valAt p f:= by
    have hom: (Polynomial.aeval (r p)).comp (MvPolynomial.aeval ![P,Q])= valAt p:= by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [valAt,Polynomial.aeval_def] using congrArg Prod.fst (e p hp)
      · simpa [valAt,Polynomial.aeval_def] using congrArg Prod.snd (e p hp)
    simpa [Polynomial.aeval_def,g] using AlgHom.congr_fun hom f
  have nn: g≠0:= fun t => nz (by rw [← eq y ya,t,Polynomial.eval_zero])
  have m: D.image r⊆ g.roots.toFinset:= by
    intro t ht
    obtain ⟨p,hp,rfl⟩:= mem_image.mp ht
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nn,Polynomial.IsRoot.def,eq p (sub hp)]
    exact van p hp
  have inj: Set.InjOn r D:= by
    intro p hp q hq h
    have t:= e p (sub hp)
    rw [h,e q (sub hq)] at t
    exact t.symm
  rw [← card_image_of_injOn inj]
  exact (card_le_card m).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' g).trans (compose_degree _ _ a b f)))
namespace Block
variable (d : Block X G R x S)
include d
theorem private_eq (hv: V∈ R \ S) (xv: x∈ V) (ha: A∈ R \ S) (av: A≠ V) :
    Own R A= grid (S∩ R) x A:= by
  have s: Own R A⊆ grid (S∩ R) x A:= by
    intro p hp
    obtain ⟨pa,no⟩:= mem_sdiff.mp hp
    refine mem_grid.mpr ⟨pa,?_,fun e => no (memU (mem_erase.mpr ⟨av.symm,(mem_sdiff.mp hv).1⟩)
      (e.symm ▸ xv))⟩
    intro t
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp t
    exact no (memU (mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hl).1),
      (mem_inter.mp hl).2⟩) pl)
  exact eq_of_subset_of_card_le s ((d.grid_size ha).le.trans (d.priv _ d.hr _ (mem_sdiff.mp ha).1))
theorem grid_det (hv: V∈ R \ S) (xv: x∈ V) (ha: A∈ R \ S) (av: A≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x A) (yz: y≠ z)
    (cy: Cov X y T) (cz: Cov X z T') {I: F} (it: I⊆ T∩ T') (ir: Disjoint I R) :
    ∃ f: Curve,f.totalDegree + I.card≤ 3∧ valAt y f≠0 ∧
      (∀ p∈ grid (S∩ R) x A,p≠ y→ p≠ z→ p∉ U I→ valAt p f=0) ∧
      (∀ p∈ M X R \ U I,valAt p f=0):= by
  have ar:= (mem_sdiff.mp ha).1
  have la:= d.line ar
  have own:= d.private_eq hv xv ha av
  have cy':= hy
  have cz':= hz
  rw [← own] at cy' cz'
  obtain ⟨py,yout⟩:= mem_sdiff.mp cy'
  obtain ⟨pz,zout⟩:= mem_sdiff.mp cz'
  have n: (R.erase A).card + 3=7:= by
    rw [card_erase_of_mem ar,((d.fam R).mp d.hr).2.1]
  have sz: (U (R.erase A)).card=25:= by
    have t:= ((d.fam R).mp d.hr).2.2
    have u: U R= A∪ U (R.erase A):= by
      conv_lhs => rw [← insert_erase ar]
      rw [U,biUnion_insert]
      rfl
    rw [u,← card_sdiff_add_card] at t
    have k: (A \ U (R.erase A)).card=5:= by change (Own R A).card= _; rw [own,d.grid_size ha]
    omega
  obtain ⟨k,hk⟩:= card_pos.mp (show 0 < (S∩ R).card by rw [d.two]; decide)
  have ke: k∈ R.erase A:= mem_erase.mpr ⟨fun e =>
    (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hk).1),(mem_inter.mp hk).2⟩
  have miss {y: Pt} {T: F} (hy: y∈ grid (S∩ R) x A) (cy: Cov X y T): k∉ T:= by
    obtain ⟨pa,pd,px⟩:= mem_grid.mp hy
    exact fun h => disjoint_left.mp (d.cond.2.2 _ (memU ar pa) pd px.symm _ cy).1 h hk
  obtain ⟨f,deg,e,_,van⟩:= Paired.common d.gc 3 n (by change (U (R.erase A)).card + _ + 1= _; rw [sz])
    (fun l hl => d.line (mem_of_mem_erase hl)) (la.sub py) (la.sub pz) yz yout zout cy cz ke
    (miss hy cy) (miss hz cz) (it.trans inter_subset_left) (it.trans inter_subset_right)
    (ir.mono_right (erase_subset _ _))
  refine ⟨f,deg,e,?_,?_⟩
  · intro p hp nyt nzt no
    rw [← own] at hp
    obtain ⟨pa,mu⟩:= mem_sdiff.mp hp
    exact van p (mem_sdiff.mpr ⟨mem_rest.mpr ⟨la.sub pa,mu,nyt,nzt⟩,no⟩)
  · intro p hp
    obtain ⟨h,no⟩:= mem_sdiff.mp hp
    obtain ⟨px,np⟩:= mem_sdiff.mp h
    refine van p (mem_sdiff.mpr ⟨mem_rest.mpr ⟨px,?_,fun e => np (memU ar (e.symm ▸ py)),
      fun e => np (memU ar (e.symm ▸ pz))⟩,no⟩)
    exact fun t => np (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) t)
theorem shared_AA (hv: V∈ R \ S) (xv: x∈ V) (ha: A∈ R \ S) (av: A≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x A) (yz: y≠ z)
    (cy: Cov X y T) (cz: Cov X z T') (hm: m∈ T∩ T') (mr: m∉ R) :
    ¬ Disjoint m (grid (S∩ R) x A)∧ ¬ Disjoint m (M X R):= by
  obtain ⟨f,deg,nz,vg,vm⟩:= d.grid_det hv xv ha av hy hz yz cy cz (singleton_subset_iff.mpr hm)
    (disjoint_singleton_left.mpr mr)
  have e: U {m}= m:= by simp [U]
  rw [e] at vg vm
  rw [card_singleton] at deg
  constructor
  · intro miss
    let D:= ((grid (S∩ R) x A).erase y).erase z
    have n: D.card=3:= by
      unfold D
      rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,hz⟩),card_erase_of_mem hy,d.grid_size ha]
    have s: D⊆ grid (S∩ R) x A:= (erase_subset _ _).trans (erase_subset _ _)
    have c:= zero_cap (d.line (mem_sdiff.mp ha).1) (mem_grid.mp hy).1
      (show D⊆ A from fun p hp => (mem_grid.mp (s hp)).1) f nz (by
      intro p hp
      obtain ⟨pz,hp⟩:= mem_erase.mp hp
      obtain ⟨py,pg⟩:= mem_erase.mp hp
      exact vg p pg py pz (disjoint_right.mp miss pg))
    omega
  · intro miss
    rw [sdiff_eq_self_of_disjoint miss.symm] at vm
    have t:= vanishing_zero (d.small _ d.hr).1 f (by omega) vm
    exact nz (by rw [t,map_zero])
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K J : F} {p : Pt}
namespace Block
variable (d : Block X G R x S)
include d
theorem six_private (hV: V∈ R \ S) (xV: x∈ V)
    (ha: A∈ R \ S) (xa: x∉ A): Disjoint A V:= by
  refine disjoint_right.mpr fun p pv pa => ?_
  have av: V≠ A:= fun e => xa (e ▸ xV)
  have nn: p≠ x:= fun e => xa (e ▸ pa)
  have nh:= disjoint_left.mp (d.cond.1 _ (mem_sdiff.mp hV).1 xV).2.1 pv
  exact d.grid_private hV ha av (mem_grid.mpr ⟨pv,nh,nn⟩) pa
theorem shared_VV (hV: V∈ R \ S) (xV: x∈ V)
    (ha: A∈ R \ S) (xa: x∉ A) (hb: B∈ R \ S) (xb: x∉ B) (ab: A≠ B)
    (hy: y∈ grid (S∩ R) x V) (hz: z∈ grid (S∩ R) x V) (ne: y≠ z)
    (cy: Cov X y T) (cz: Cov X z T') (hm: m∈ T∩ T') :
    ¬ Disjoint m (grid (S∩ R) x A):= by
  obtain ⟨J,s,_,e,f,g,h⟩:= d.cert y (grid_UR hV hy) z (grid_UR hV hz) ne _ _ cy cz
  have c: Cost X (S∩ R) y z J:= ⟨e,f,g,h⟩
  have yv:= (mem_grid.mp hy).1
  have zv:= (mem_grid.mp hz).1
  have force (l: N) (hl: l∈ R \ S) (xl: x∉ l)
      (u: N) (uj: u∈ J) (vu: Disjoint u (grid (S∩ R) x l)): l∈ J:= by
    by_contra lj
    have di:= d.six_private hV xV hl xl
    apply c.keep (d.line (mem_sdiff.mp hl).1) lj
      (show grid (S∩ R) x l⊆ l from fun p hp => (mem_grid.mp hp).1) ?_ (d.grid_size hl).ge uj vu
    intro p hp
    obtain ⟨pl,pd,_⟩:= mem_grid.mp hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hl).1).sub pl,pd,
      fun e => disjoint_left.mp di pl (e.symm ▸ yv),fun e => disjoint_left.mp di pl (e.symm ▸ zv)⟩
  intro miss
  have aj:= force _ ha xa m (s hm) miss
  have bj:= force _ hb xb A aj (disjoint_right.mpr fun _ t => d.grid_private hb ha ab.symm t)
  obtain ⟨six,di,_⟩:= d.cond.1 _ (mem_sdiff.mp hV).1 xV
  let D:= (V.erase y).erase z
  have n: D.card=4:= by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,zv⟩),card_erase_of_mem yv,six]
  have dv: D⊆ V:= (erase_subset _ _).trans (erase_subset _ _)
  have dr: D⊆ rest X (S∩ R) y z:= by
    intro p hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hV).1).sub (dv hp),disjoint_left.mp di (dv hp),
      (mem_erase.mp (mem_of_mem_erase hp)).1,(mem_erase.mp hp).1⟩
  have t:= c.debit (d.line (mem_sdiff.mp hV).1) (fun lj => c.sy (memU lj yv)) dv dr
    (show ({A,B}: F)⊆ J from insert_subset aj (singleton_subset_iff.mpr bj)) (by
      intro l hl
      rcases mem_insert.mp hl with h|h
      · rw [h]; exact (d.six_private hV xV ha xa).mono_right dv
      · rw [mem_singleton.mp h]; exact (d.six_private hV xV hb xb).mono_right dv)
  rw [card_pair ab,n] at t
  contradiction
theorem grid_line (ha: A∈ R \ S) (hy: y∈ grid (S∩ R) x A)
    (pD: p∈ U (S∩ R)) :
    ∃ m,L X m∧ p∈ m∧ (∀ k∈ S∩ R,(k∩ m).card=1) ∧
      ∃ T,Cov X y T∧ m∈ T:= by
  obtain ⟨T,c⟩: ∃ T,Cov X y T:= by
    apply d.own_cov (mem_sdiff.mp ha).1
    obtain ⟨ya,yn,yx⟩:= mem_grid.mp hy
    refine mem_sdiff.mpr ⟨ya,?_⟩
    intro h
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp h
    obtain ⟨la,lr⟩:= mem_erase.mp hl
    by_cases ls: l∈ S
    · exact yn (memU (mem_inter.mpr ⟨ls,lr⟩) pl)
    exact d.grid_private ha (mem_sdiff.mpr ⟨lr,ls⟩) la.symm hy pl
  obtain ⟨k,hk,pk⟩:= mem_biUnion.mp pD
  have py: p≠ y:= fun e => (mem_grid.mp hy).2.1 (e ▸ pD)
  have pt: p∈ U T:= by
    rw [c.2.2]
    exact mem_erase.mpr ⟨py,(d.line (mem_inter.mp hk).2).sub pk⟩
  obtain ⟨m,hm,pm⟩:= mem_biUnion.mp pt
  obtain ⟨ya,yn,yx⟩:= mem_grid.mp hy
  exact ⟨m,c.2.1 _ hm,pm,(d.cond.2.2 _ (memU (mem_sdiff.mp ha).1 ya) yn yx.symm _ c).2.1 _ hm,T,c,hm⟩
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K J : F} {p : Pt}
private def pencil (X: N) (K: F) (A: N) (p: Pt): F :=
  X.powerset.filter fun m => L X m∧ p∈ m∧ m≠ A∧ ∀ k∈ K,(k∩ m).card=1
theorem mem_pencil: m∈ pencil X K A p ↔
    L X m∧ p∈ m∧ m≠ A∧ ∀ k∈ K,(k∩ m).card=1 :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr h.1.sub)
namespace Block
variable (d : Block X G R x S)
include d
theorem pencil_bound (ha: A∈ R \ S)
    (hit: (A∩ U (S∩ R)).card=2) (pa: p∈ A) :
    (pencil X (S∩ R) A p).card≤ 6:= by
  obtain ⟨q,hq,ne⟩:= exists_mem_ne (show 1 < (A∩ U (S∩ R)).card by rw [hit];decide) p
  obtain ⟨qa,qd⟩:= mem_inter.mp hq
  obtain ⟨k,hk,qk⟩:= mem_biUnion.mp qd
  have lk:= d.line (mem_inter.mp hk).2
  have la:= d.line (mem_sdiff.mp ha).1
  have ak: A≠ k:= fun e => (mem_sdiff.mp ha).2 (e.symm ▸ (mem_inter.mp hk).1)
  have pk: p∉ k:= fun h => ne (card_le_one.mp (la.meet lk ak) _
    (mem_inter.mpr ⟨qa,qk⟩) _ (mem_inter.mpr ⟨pa,h⟩))
  have ex: ∀ m∈ pencil X (S∩ R) A p,∃ r∈ k.erase q,r∈ m:= by
    intro m hm
    obtain ⟨lm,pm,ma,t⟩:= mem_pencil.mp hm
    obtain ⟨r,hr⟩:= card_pos.mp (show 0 < (k∩ m).card by rw [t _ hk];decide)
    obtain ⟨rk,rm⟩:= mem_inter.mp hr
    exact ⟨r,mem_erase.mpr ⟨fun e => ne (card_le_one.mp (lm.meet la ma) _
      (mem_inter.mpr ⟨e ▸ rm,qa⟩) _ (mem_inter.mpr ⟨pm,pa⟩)),rk⟩,rm⟩
  choose! f hf ft using ex
  have i: Set.InjOn f ↑(pencil X (S∩ R) A p):= by
    intro l hl m hm e
    by_contra ne'
    obtain ⟨ll,pl,_⟩:= mem_pencil.mp hl
    obtain ⟨lm,pm,_⟩:= mem_pencil.mp hm
    have u:= card_le_one.mp (ll.meet lm ne') _ (mem_inter.mpr ⟨pl,pm⟩) _
      (mem_inter.mpr ⟨ft l hl,e.symm ▸ ft m hm⟩)
    exact pk (u.symm ▸ mem_of_mem_erase (hf l hl))
  have s:= card_le_card_of_injOn f (fun m hm => hf m hm) i
  change q∈ k at qk
  rw [card_erase_of_mem qk] at s
  have t:= d.cap _ lk
  omega
theorem off (ha: A∈ R \ S) (pa: p∈ A) (pd: p∈ U (S∩ R))
    (hm: m∈ pencil X (S∩ R) A p): m∉ R:= by
  intro mr
  obtain ⟨_,pm,ma,w⟩:= mem_pencil.mp hm
  obtain ⟨k,hk,pk⟩:= mem_biUnion.mp pd
  have ak: A≠ k:= fun e => (mem_sdiff.mp ha).2 (e.symm ▸ (mem_inter.mp hk).1)
  have mk: m≠ k:= by
    intro e
    subst m
    have n:= w _ hk
    rw [inter_self] at n
    have b:= d.priv _ d.hr _ mr
    have t: (Own R k).card≤ k.card:= card_le_card sdiff_subset
    omega
  obtain ⟨Q,q,rq,pq⟩:= d.second ((d.line mr).sub pm)
  have c:= d.pair _ d.hr _ q rq
  have t:= single_le_sum (f:= fun p => (R.filter fun l => p∈ l).card-1)
    (fun _ _ => Nat.zero_le _) pq
  have sub: ({m,A,k}: F)⊆ R.filter fun l => p∈ l :=
    insert_subset (mem_filter.mpr ⟨mr,pm⟩) (insert_subset
      (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,pa⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp hk).2,pk⟩)))
  have b:= card_le_card sub
  simp only [card_insert_of_notMem (show m∉({A,k}: F) by simp [ma,mk]),card_pair ak] at b
  omega
private def active (X: N) (K: F) (x: Pt) (A: N) (p: Pt) (C: N) :=
  (pencil X K A p).filter fun m => ∃ y∈ grid K x C,∃ T,Cov X y T∧ m∈ T
theorem active_five (ha: A∈ R \ S) (pa: p∈ A) (pd: p∈ U (S∩ R)) (hc: v∈ R \ S)
    (no: ∀ y∈ grid (S∩ R) x v,∀ T,Cov X y T→ A∉ T)
    (each: ∀ y∈ grid (S∩ R) x v,∀ z∈ grid (S∩ R) x v,y≠ z →
      ∀ T T',Cov X y T→ Cov X z T'→ ∀ m∈ T∩ T',m∉ R →
        ¬ Disjoint m (grid (S∩ R) x A)) :
    5≤ (active X (S∩ R) x A p v).card:= by
  have ex:= fun y hy => d.grid_line (y:= y) hc hy pd
  have ex': ∀ y∈ grid (S∩ R) x v,∃ m∈ active X (S∩ R) x A p v,
      ∃ T,Cov X y T∧ m∈ T:= by
    intro y hy
    obtain ⟨m,lm,pm,h,T,c,i⟩:= ex _ hy
    have ne: m≠ A:= fun e => no _ hy _ c (e ▸ i)
    exact ⟨m,mem_filter.mpr ⟨mem_pencil.mpr ⟨lm,pm,ne,h⟩,y,hy,T,c,i⟩,T,c,i⟩
  choose! f hf hu using ex'
  have i: Set.InjOn f ↑(grid (S∩ R) x v):= by
    intro y hy z hz e
    by_contra yz
    obtain ⟨T,c,k⟩:= hu y hy
    obtain ⟨T',c',k'⟩:= hu z hz
    have h:= (mem_filter.mp (hf y hy)).1
    have mr:= d.off ha pa pd h
    obtain ⟨lm,pm,ma,_⟩:= mem_pencil.mp h
    obtain ⟨q,qm,qg⟩:= not_disjoint_iff.mp
      (each y hy z hz yz T T' c c' (f y) (mem_inter.mpr ⟨k,e.symm ▸ k'⟩) mr)
    have t:= card_le_one.mp (lm.meet (d.line (mem_sdiff.mp ha).1) ma) _
      (mem_inter.mpr ⟨qm,(mem_grid.mp qg).1⟩) _ (mem_inter.mpr ⟨pm,pa⟩)
    exact (mem_grid.mp qg).2.1 (t.symm ▸ pd)
  rw [← d.grid_size hc]
  exact card_le_card_of_injOn f (fun y hy => hf y hy) i
theorem cross_four (hV: V∈ R \ S) (xV: x∈ V)
    (ha: A∈ R \ S) (xa: x∉ A) (hb: B∈ R \ S) (xb: x∉ B) (ab: A≠ B)
    (pa: p∈ A) (pd: p∈ U (S∩ R)) :
    4≤ ((pencil X (S∩ R) A p).filter fun l => ¬ Disjoint l V ∧
       ¬ Disjoint l (grid (S∩ R) x B)).card:= by
  have av: A≠ V:= fun e => xa (e.symm ▸ xV)
  have bv: B≠ V:= fun e => xb (e.symm ▸ xV)
  have hit: ¬ Disjoint A (U (S∩ R)):= not_disjoint_iff.mpr ⟨p,pa,pd⟩
  have ht:= d.forced ha hit hb ab.symm xb
  have np:= d.pencil_bound ha ht.2 pa
  have na: 5≤ (active X (S∩ R) x A p A).card:= d.active_five ha pa pd ha
    (fun _ hy _ cy h => cy.avoid h (mem_grid.mp hy).1)
    (fun _ hy _ hz n _ _ cy cz _ hm mr => (d.shared_AA hV xV ha av hy hz n cy cz hm mr).1)
  have no: ∀ z∈ grid (S∩ R) x V,∀ T,Cov X z T→ A∉ T:= by
    intro z hz T ct at'
    obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (grid (S∩ R) x B).card by rw [d.grid_size hb]; decide)
    have own:= d.private_eq hV xV hb bv
    obtain ⟨T',ct'⟩:= d.own_cov (mem_sdiff.mp hb).1 (own.symm ▸ hy)
    have a:= d.force A ha hit B hb ab.symm xb y (mem_of_mem_erase hy) T' ct'
    exact (d.shared_V hV xV hb bv hy hz ct' ct (mem_inter.mpr ⟨a,at'⟩)).1 (d.six_private hV xV ha xa)
  have nv: 5≤ (active X (S∩ R) x A p V).card:= d.active_five ha pa pd hV no
    (fun _ hy _ hz n _ _ cy cz _ hm _ => d.shared_VV hV xV ha xa hb xb ab hy hz n cy cz hm)
  let E:= active X (S∩ R) x A p A
  let H:= active X (S∩ R) x A p V
  have un: (E∪ H).card≤ 6:= (card_le_card
    (show E∪ H⊆ pencil X (S∩ R) A p from union_subset (filter_subset _ _) (filter_subset _ _))).trans np
  have t:= card_union_add_card_inter E H
  change 5≤ E.card at na
  change 5≤ H.card at nv
  refine (show 4≤ (E∩ H).card by omega).trans (card_le_card ?_)
  intro l hl
  obtain ⟨e,h⟩:= mem_inter.mp hl
  obtain ⟨r,y,hy,T,ct,i⟩:= mem_filter.mp e
  obtain ⟨_,z,hz,T',ct',j⟩:= mem_filter.mp h
  have v:= d.shared_V hV xV ha av hy hz ct ct' (mem_inter.mpr ⟨i,j⟩)
  exact mem_filter.mpr ⟨r,v.1,v.2 _ hb ab.symm bv xb⟩
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {D E Y : N} {J : F} {n : ℕ}
private def Free (D: N) (n: ℕ):= ∀ f: Pt→ ℝ,∃ r: DSpace n,∀ p∈ D,valAt p r.val= f p
theorem Free.expand (h: Free D n)
    (u: ∀ y∈ E,∃ g: Curve,Separates n (D∪ E) y g): Free (D∪ E) n:= by
  intro f
  obtain ⟨r,fr⟩:= h f
  have ex (y: Pt) (hy: y∈ E): ∃ q: DSpace n,∀ p∈ D∪ E,valAt p q.val= if p= y then 1 else 0:= by
    obtain ⟨g,d,v,z⟩:= u y hy
    refine ⟨⟨(valAt y g)⁻¹ • g,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((MvPolynomial.totalDegree_smul_le _ _).trans d)⟩,?_⟩
    intro p hp
    change valAt p ((valAt y g)⁻¹ • g)= _
    rw [map_smul,smul_eq_mul]
    by_cases e: p= y
    · rw [if_pos e,e,inv_mul_cancel₀ v]
    · rw [if_neg e,z _ hp e,mul_zero]
  choose! q vq using ex
  refine ⟨r + ∑ y∈ E,(f y - valAt y r.val) • q y,?_⟩
  intro p hp
  have eq: valAt p (∑ y∈ E,(f y - valAt y r.val) • q y: DSpace n).val =
      ∑ y∈ E,(f y - valAt y r.val) * (if p= y then 1 else 0):= by
    rw [Submodule.coe_sum,map_sum]
    exact sum_congr rfl fun y hy => by rw [Submodule.coe_smul_of_tower,map_smul,vq _ hy p hp,smul_eq_mul]
  rw [Submodule.coe_add,map_add,eq]
  by_cases e: p∈ E
  · simp [e]
  · simp [e,fr p ((mem_union.mp hp).resolve_right e)]
theorem Free.empty (n: ℕ): Free ∅ n:= fun _ => ⟨0,by simp⟩
theorem Free.small (h: D.card≤ n+1): Free D n:= by
  have one (p q: Pt) (e: p≠ q) :
      ∃ l: Curve,l.totalDegree≤ 1∧ valAt p l=0∧ valAt q l≠0:= by
    by_cases a: p.1= q.1
    · refine ⟨form (0,1,-p.2),form_degree _,?_,?_⟩
      · simp [form_through,through]
      · rw [Ne,form_through]
        exact fun h => e (Prod.ext a (by unfold through at h; dsimp at h; linarith))
    · refine ⟨form (1,0,-p.1),form_degree _,?_,?_⟩
      · simp [form_through,through]
      · rw [Ne,form_through]
        exact fun h => a (by unfold through at h; dsimp at h; linarith)
  rw [← empty_union D]
  apply (Free.empty n).expand
  intro y hy
  choose! l dl zl nl using fun p (e: p≠ y) => one p y e
  refine ⟨∏ p∈ D.erase y,l p,(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
  · have t:= sum_le_sum (s:= D.erase y) (fun p hp => dl p (mem_erase.mp hp).1)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hy] at t
    omega
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p hp => nl p (mem_erase.mp hp).1
  intro p hp ne
  rw [empty_union] at hp
  rw [map_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨ne,hp⟩) (zl p ne)
theorem Free.layer (sub: Y⊆ X) (lA: L X A) (h: (Y∩ A).card≤ n+2)
    (k: Free (Y\A) n): Free Y (n+1):= by
  obtain ⟨u,_,e⟩:= lA
  have z (p) (hp: p∈ Y): valAt p (form u)=0↔ p∈ A:= by
    rw [form_through,e,mem_filter,and_iff_right (sub hp)]
    rfl
  intro f
  obtain ⟨r,fr⟩:= Free.small (n:= n+1) h f
  obtain ⟨w,fw⟩:= k (fun p => (f p - valAt p r.val) / valAt p (form u))
  have b:= (MvPolynomial.mem_restrictTotalDegree _ _ _).mp w.property
  have a:= (MvPolynomial.mem_restrictTotalDegree _ _ _).mp r.property
  refine ⟨⟨r.val + w.val * form u,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    ((MvPolynomial.totalDegree_add ..).trans (max_le a
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add b (form_degree _)))))⟩,?_⟩
  intro p hp
  change valAt p (r.val + w.val * form u)= _
  rw [map_add,map_mul]
  by_cases e: p∈ A
  · rw [(z p hp).mpr e,mul_zero,add_zero,fr _ (mem_inter.mpr ⟨hp,e⟩)]
  rw [fw _ (mem_sdiff.mpr ⟨hp,e⟩),div_mul_cancel₀ _ (mt (z p hp).mp e)]
  abel
theorem Free.cap (h: Free Y 6): Y.card≤ 28:= by
  have sur: Function.Surjective (samples Y 6):= by
    intro g
    obtain ⟨w,t⟩:= h (fun p => if e: p∈ Y then g ⟨p,e⟩ else 0)
    refine ⟨w,?_⟩
    ext p
    change valAt p.val w.val= _
    rw [t p p.property,dif_pos p.property]
  have b:= LinearMap.finrank_le_finrank_of_surjective sur
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at b
  exact b
theorem full_three (sub: Y⊆ X) (sz: Y.card=29)
    (jt: J.card=3) (jl: ∀ l∈ J,L X l) (small: ∀ l∈ J,(Y∩ l).card≤ 6)
    (sep: ∀ z∈ Y \ U J,∃ f: Curve,Separates 6 Y z f)
    (hy: y∈ Y∩ U J) (f: Curve) (s: Separates 6 Y y f): False:= by
  obtain ⟨C,c,yc⟩:= mem_biUnion.mp (mem_inter.mp hy).2
  obtain ⟨A,B,_,e⟩:= card_eq_two.mp (show (J.erase C).card=2 by
    rw [card_erase_of_mem c,jt])
  have a:= mem_of_mem_erase (show A∈ J.erase C by rw [e]; simp)
  have b:= mem_of_mem_erase (show B∈ J.erase C by rw [e]; simp)
  let D:= (Y∩ U J).erase y
  have ds: D⊆ Y:= (erase_subset _ _).trans inter_subset_left
  have free: Free D 6:= by
    apply Free.layer (n:= 5) (ds.trans sub) (jl _ a)
      ((card_le_card (inter_subset_inter ds Subset.rfl)).trans ((small A a).trans (by decide)))
    have da: D \ A⊆ Y:= sdiff_subset.trans ds
    apply Free.layer (n:= 4) (da.trans sub) (jl _ b)
      ((card_le_card (inter_subset_inter da Subset.rfl)).trans (small B b))
    apply Free.small
    have i: (D \ A) \ B⊆(Y∩ C).erase y:= by
      intro p hp
      obtain ⟨h,nb⟩:= mem_sdiff.mp hp
      obtain ⟨pd,na⟩:= mem_sdiff.mp h
      refine mem_erase.mpr ⟨(mem_erase.mp pd).1,mem_inter.mpr ⟨ds pd,?_⟩⟩
      obtain ⟨l,lj,pl⟩:= mem_biUnion.mp (mem_inter.mp (mem_of_mem_erase pd)).2
      by_cases eq: l= C
      · exact eq ▸ pl
      have m:= mem_erase.mpr ⟨eq,lj⟩
      rw [e,mem_insert,mem_singleton] at m
      exact (m.elim (fun q => na (q ▸ pl)) (fun q => nb (q ▸ pl))).elim
    have bound:= card_le_card i
    change y∈ C at yc
    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1,yc⟩)] at bound
    have:= small C c
    omega
  have eq: D∪(Y \ D)= Y:= union_sdiff_of_subset ds
  have free': Free (D∪(Y \ D)) 6:= by
    apply free.expand
    intro z hz
    rw [eq]
    by_cases zy: z= y
    · exact ⟨f,zy.symm ▸ s⟩
    obtain ⟨h,no⟩:= mem_sdiff.mp hz
    exact sep z (mem_sdiff.mpr ⟨h,fun q => no (mem_erase.mpr ⟨zy,mem_inter.mpr ⟨h,q⟩⟩)⟩)
  rw [eq] at free'
  have:= free'.cap
  omega
theorem quotient (ct: Cov X y T) (yx: y∈ X) (at': A∈ T) :
    ∃ f: Curve,Separates 6 (X \ A) y f:= by
  let J:= T.erase A
  have ls: ∀ l∈ J,IsLine X l:= fun l hl => ct.2.1 l (mem_of_mem_erase hl)
  refine ⟨Paired.pencil X J,?_,?_,?_⟩
  · rw [Paired.pencilDegree ls]
    unfold J
    rw [card_erase_of_mem at',ct.1]
  · rw [Ne,Paired.pencilZero ls yx]
    intro h
    obtain ⟨l,hl,yl⟩:= mem_biUnion.mp h
    exact ct.avoid (mem_of_mem_erase hl) yl
  intro p hp ne
  obtain ⟨px,pa⟩:= mem_sdiff.mp hp
  rw [Paired.pencilZero ls px]
  have pt: p∈ U T:= ct.2.2.symm ▸ mem_erase.mpr ⟨ne,px⟩
  obtain ⟨l,hl,pl⟩:= mem_biUnion.mp pt
  exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => pa (e ▸ pl),hl⟩,pl⟩
namespace Block
variable (d : Block X G R x S)
include d
theorem exterior_user (ha: A∈ R) (yM: y∈ M X R) (ct: Cov X y T): A∈ T:= by
  obtain ⟨ls,five,thirty⟩:= (d.fam R).mp d.hr
  have ne: ∀ l∈ R,l.Nonempty:= fun l hl =>
    let t:= d.priv _ d.hr _ hl
    let b: (Own R l).card≤ l.card:= card_le_card sdiff_subset
    card_pos.mp (by omega)
  exact (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual
    d.gc R five thirty ls ne).2.2.2 y yM T ct.1 ct.2.1 ct.2.2 ha
theorem exterior_sep (ha: A∈ R) (yM: y∈ M X R) :
    ∃ f: Curve,Separates 6 (X \ A) y f:= by
  obtain ⟨w,g⟩:= interpolation_sep (d.small _ d.hr).1 (⟨y,yM⟩: ↥(M X R))
  let J:= R.erase A
  have ls: ∀ l∈ J,IsLine X l:= fun l hl => d.line (mem_of_mem_erase hl)
  refine ⟨w.val * Paired.pencil X J,?_,?_,?_⟩
  · apply (MvPolynomial.totalDegree_mul ..).trans
    have t: w.val.totalDegree≤ 2:= (MvPolynomial.mem_restrictTotalDegree _ _ _).mp w.property
    rw [Paired.pencilDegree ls]
    unfold J
    rw [card_erase_of_mem ha,((d.fam R).mp d.hr).2.1]
    omega
  · have e:= g ⟨y,yM⟩
    change valAt y w.val= _ at e
    rw [if_pos rfl] at e
    rw [map_mul,e,one_mul,Ne,Paired.pencilZero ls (mem_sdiff.mp yM).1]
    exact fun t => (mem_sdiff.mp yM).2 (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) t)
  intro p hp ne
  obtain ⟨px,pa⟩:= mem_sdiff.mp hp
  rw [map_mul]
  by_cases h: p∈ U R
  · obtain ⟨l,hl,pl⟩:= mem_biUnion.mp h
    exact mul_eq_zero_of_right _ ((Paired.pencilZero ls px).mpr
      (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => pa (e ▸ pl),hl⟩,pl⟩))
  have q:= g ⟨p,mem_sdiff.mpr ⟨px,h⟩⟩
  rw [if_neg (fun e => ne (congrArg Subtype.val e))] at q
  exact mul_eq_zero_of_left q _
theorem both_hit (ha: A∈ R \ S) (hit: (A∩ U (S∩ R)).card=2) (hk: k∈ S∩ R) :
    ¬ Disjoint k A:= by
  intro dis
  have b: ((S∩ R).erase k).card=1:= by rw [card_erase_of_mem hk,d.two]
  obtain ⟨l,e⟩:= card_eq_one.mp b
  have hl:= mem_of_mem_erase (show l∈(S∩ R).erase k by rw [e];simp)
  have al: A≠ l:= fun q => (mem_sdiff.mp ha).2 (q.symm ▸ (mem_inter.mp hl).1)
  have sub: A∩ U (S∩ R)⊆ A∩ l:= by
    intro p hp
    obtain ⟨pa,pd⟩:= mem_inter.mp hp
    obtain ⟨m,hm,pm⟩:= mem_biUnion.mp pd
    have mk: m≠ k:= fun q => disjoint_left.mp dis (q ▸ pm) pa
    have q:= mem_erase.mpr ⟨mk,hm⟩
    rw [e,mem_singleton] at q
    exact mem_inter.mpr ⟨pa,q ▸ pm⟩
  have:= (card_le_card sub).trans ((d.line (mem_sdiff.mp ha).1).meet
    (d.line (mem_inter.mp hl).2) al)
  omega
theorem exact_users (hv: V∈ R \ S) (xv: x∈ V) (ha: A∈ R \ S)
    (hit: ¬ Disjoint A (U (S∩ R))) (hb: B∈ R \ S)
    (ab: A≠ B) (xb: x∉ B) (db: Disjoint B (U (S∩ R)))
    (yx: y∈ X) (ct: Cov X y T) :
    A∈ T↔ y∈ B∪ M X R:= by
  obtain ⟨a7,a2⟩:= d.forced ha hit hb ab.symm xb
  have ar:= (mem_sdiff.mp ha).1
  have br:= (mem_sdiff.mp hb).1
  have vr:= (mem_sdiff.mp hv).1
  have la:= d.line ar
  have force: ∀ z∈ B,∀ Q,Cov X z Q→ A∈ Q :=
    fun _ h Q cq => d.force _ ha hit _ hb ab.symm xb _ (mem_sdiff.mpr ⟨h,disjoint_left.mp db h⟩) Q cq
  refine ⟨?_,fun hy => (mem_union.mp hy).elim (fun h => force _ h _ ct) (fun h => d.exterior_user ar h ct)⟩
  intro at'
  by_contra bad
  let J:= insert V (S∩ R)
  have jr: J⊆ R:= insert_subset vr inter_subset_right
  have jn: J.card=3:= by
    unfold J
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1),d.two]
  have bj: B∉ J:= fun e => (mem_insert.mp e).elim (fun q => xb (q.symm ▸ xv))
    (fun h => (mem_sdiff.mp hb).2 (mem_inter.mp h).1)
  have aj: A∉ J:= fun e => (mem_insert.mp e).elim (fun q =>
    hit (q.symm ▸ (d.cond.1 V vr xv).2.1)) (fun h => (mem_sdiff.mp ha).2 (mem_inter.mp h).1)
  have eq: insert B (insert A J)= R:= by
    refine eq_of_subset_of_card_le (insert_subset br (insert_subset ar jr)) ?_
    rw [card_insert_of_notMem (by simp [ab.symm,bj]),card_insert_of_notMem aj,jn,
      ((d.fam R).mp d.hr).2.1]
  have pp (p: Pt) (px: p∈ X) (pa: p∉ A) (pj: p∉ U J): p∈ B∪ M X R:= by
    by_cases h: p∈ U R
    · rw [← eq,U,biUnion_insert,biUnion_insert] at h
      exact mem_union_left _ ((mem_union.mp h).resolve_right
        (fun q => (mem_union.mp q).elim pa pj))
    exact mem_union_right _ (mem_sdiff.mpr ⟨px,h⟩)
  have n: (X \ A).card=29:= by rw [card_sdiff_of_subset la.sub,d.gc.1,a7]
  have small: ∀ l∈ J,((X \ A)∩ l).card≤ 6:= by
    intro l hl
    have s: (X \ A)∩ l⊆ l \ A:= fun p hp =>
      mem_sdiff.mpr ⟨(mem_inter.mp hp).2,(mem_sdiff.mp (mem_inter.mp hp).1).2⟩
    refine (card_le_card s).trans ?_
    rcases mem_insert.mp hl with rfl|hk
    · exact (card_le_card sdiff_subset).trans (d.cond.1 _ vr xv).1.le
    · have b:= d.cap _ (d.line (mem_inter.mp hk).2)
      have t:= card_sdiff_add_card_inter l A
      obtain ⟨p,pl,pa⟩:= not_disjoint_iff.mp (d.both_hit ha a2 hk)
      have u: 0 < (l∩ A).card:= card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pa⟩⟩
      omega
  obtain ⟨f,s⟩:= quotient ct yx at'
  have ya:= ct.avoid at'
  have yj: y∈ U J:= Classical.byContradiction fun h => bad (pp y yx ya h)
  refine full_three sdiff_subset n jn (fun _ hl => d.line (jr hl)) small ?_
    (mem_inter.mpr ⟨mem_sdiff.mpr ⟨yx,ya⟩,yj⟩) f s
  intro p hp
  obtain ⟨hp,pj⟩:= mem_sdiff.mp hp
  obtain ⟨px,pa⟩:= mem_sdiff.mp hp
  rcases mem_union.mp (pp p px pa pj) with pb | pm
  · have own: p∈ Own R B:= by
      rw [d.own_small hb xb]
      exact mem_sdiff.mpr ⟨pb,disjoint_left.mp db pb⟩
    obtain ⟨Q,cq⟩:= d.own_cov br own
    exact quotient cq px (force _ pb _ cq)
  exact d.exterior_sep ar pm
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K J E : F} {p : Pt}
private def fan (X: N) (K R: F) (x: Pt):= X.powerset.filter fun m =>
  L X m∧ x∈ m∧ m∉ R∧ ∀ k∈ K,(k∩ m).card=1
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
private structure Normal (X: N) (G: Finset F) (R: F) (x: Pt) (S: F) (V A B: N)
    : Prop extends Block X G R x S where
  v: V∈ R \ S
  a: A∈ R \ S
  b: B∈ R \ S
  xv: x∈ V
  xa: x∉ A
  xb: x∉ B
  av: A≠ V
  bv: B≠ V
  ab: A≠ B
  b5: B.card=5
  db: Disjoint B (U (S∩ R))
  v6: V.card=6
  dv: Disjoint V (U (S∩ R))
  da: Disjoint A V
  dB: Disjoint B V
  dab: Disjoint A B
  eq: R= insert B (insert A (insert V (S∩ R)))
private structure SevenCase (X: N) (G: Finset F) (R: F) (x: Pt) (S: F) (V A B: N)
    : Prop extends Normal X G R x S V A B where
  size: A.card=7
  hit: (A∩ U (S∩ R)).card=2
  users: ∀ y∈ X,∀ T,Cov X y T→ (A∈ T↔ y∈ B∪ M X R)
  four: ∀ p∈ A∩ U (S∩ R),4 ≤
    ((pencil X (S∩ R) A p).filter fun l => ¬ Disjoint l V∧ ¬ Disjoint l B).card
theorem Normal.seven (d: Normal X G R x S V A B) (h: ¬ Disjoint A (U (S∩ R))) :
    SevenCase X G R x S V A B:= by
  obtain ⟨a7,a2⟩:= d.forced d.a h d.b d.ab.symm d.xb
  refine ⟨d,a7,a2,fun y hy _ ct => d.exact_users d.v d.xv d.a h d.b d.ab d.xb d.db hy ct,?_⟩
  intro p hp
  have s:= d.cross_four d.v d.xv d.a d.xa d.b d.xb d.ab (mem_inter.mp hp).1 (mem_inter.mp hp).2
  rw [grid,sdiff_eq_self_of_disjoint d.db,erase_eq_of_notMem d.xb] at s
  exact s
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
open OMA.S_g_gasca_maeztu_7.Paired
variable {p q : Pt}
private def aligned (X A: N) (p q: Pt) (m: N) :=
  trace X p q (value X q A) (-(value X p A)) m=0
private def atE (e: Equation) (p: Pt):= e.1 * p.1 + e.2.1 * p.2 + e.2.2
theorem value_eq (X l: N) (p: Pt): value X p l= atE (eqn X l) p:= by
  simp [value,lin,form,valAt,atE]
theorem aligned_separate (la: L X A) (lv: L X V) (lm: L X m)
    (pv: p∈ V) (qv: q∈ V) (ne: p≠ q) (dis: Disjoint A V)
    (am: A≠ m) (vm: V≠ m) (al: aligned X A p q m) :
    Disjoint m V∧ Disjoint m A:= by
  have na: value X p A≠0:= fun h =>
    disjoint_left.mp dis ((linValue la (lv.sub pv)).mp h) pv
  have nm: value X p m≠0:= trace_nonzero lv pv qv ne lm vm _ _ (neg_ne_zero.mpr na) al
  let a:= value X p A
  let b:= value X p m
  let u:= eqn X A
  let v:= eqn X m
  let w: Equation:= (a*v.1-b*u.1,a*v.2.1-b*u.2.1,a*v.2.2-b*u.2.2)
  have ev (r: Pt): atE w r= a * value X r m - b * value X r A:= by
    rw [value_eq,value_eq]
    simp only [atE,w,u,v]
    ring
  have pw: atE w p=0:= by rw [ev]; unfold a b; ring
  have qw: atE w q=0:= by
    rw [ev]
    unfold a b
    unfold aligned trace at al
    linarith
  obtain ⟨c,hc,e⟩:= lv
  have pc:= (mem_filter.mp (e ▸ pv: p∈ X.filter fun r => atE c r=0)).2
  have qc:= (mem_filter.mp (e ▸ qv: q∈ X.filter fun r => atE c r=0)).2
  have on (r: Pt) (rv: r∈ V): atE w r=0 :=
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer
      (u:= c) (v:= w) (z:= r) hc ne pc qc pw qw
      (mem_filter.mp (e ▸ rv: r∈ X.filter fun t => atE c t=0)).2
  have mv: Disjoint m V:= by
    refine disjoint_left.mpr fun r rm rv => ?_
    have f:= on _ rv
    have z: value X r m=0:= (linValue lm (lm.sub rm)).mpr rm
    rw [ev,z,mul_zero,zero_sub,neg_eq_zero] at f
    exact disjoint_left.mp dis ((linValue la (lm.sub rm)).mp ((mul_eq_zero.mp f).resolve_left nm)) rv
  refine ⟨mv,disjoint_left.mpr fun r rm ra => ?_⟩
  have rx:= lm.sub rm
  have rw': atE w r=0:= by
    rw [ev,show value X r m=0 from (linValue lm rx).mpr rm,
      show value X r A=0 from (linValue la rx).mpr ra,mul_zero,mul_zero,sub_zero]
  by_cases h: w.1≠0∨ w.2.1≠0
  · apply disjoint_left.mp mv rm
    rw [e]
    exact mem_filter.mpr ⟨rx,OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer
      (u:= w) (v:= c) (z:= r) h ne pw qw pc qc rw'⟩
  push Not at h
  have z: ∀ t,atE w t=0:= by
    intro t
    unfold atE at pw ⊢
    simpa [h.1,h.2] using pw
  apply am
  ext t
  by_cases tx: t∈ X
  · have f:= z t
    rw [ev,sub_eq_zero] at f
    change a≠0 at na
    change b≠0 at nm
    rw [← linValue la tx,← linValue lm tx]
    change value X t A=0↔ value X t m=0
    constructor
    · intro h
      rw [h,mul_zero] at f
      exact (mul_eq_zero.mp f).resolve_left na
    · intro h
      rw [h,mul_zero] at f
      exact (mul_eq_zero.mp f.symm).resolve_left nm
  · exact iff_of_false (fun h => tx (la.sub h)) (fun h => tx (lm.sub h))
private def pencilAt (X A V: N) (K: F) (p q: Pt) :=
  X.powerset.filter fun m => L X m∧ Disjoint m A∧ Disjoint m V ∧
    aligned X A p q m∧ ∀ k∈ K,(k∩ m).card=1
namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d
theorem pick {p q: Pt} (pv: p∈ V) (qv: q∈ V) (ne: p≠ q)
    (hy: y∈ grid (S∩ R) x A) :
    ∃ m∈ pencilAt X A V (S∩ R) p q,m∉ R∧ ∃ T,Cov X y T∧ m∈ T:= by
  obtain ⟨z,hz⟩:= card_pos.mp (show 0 < (grid (S∩ R) x B).card by rw [d.grid_size d.b]; decide)
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  have vr:= (mem_sdiff.mp d.v).1
  obtain ⟨T,c⟩:= d.own_cov ar ((d.private_eq d.v d.xv d.a d.av).symm ▸ hy)
  obtain ⟨P,h⟩:= d.own_cov br ((d.private_eq d.v d.xv d.b d.bv).symm ▸ hz)
  obtain ⟨ya,yd,yx⟩:= mem_grid.mp hy
  obtain ⟨zb,zd,_⟩:= mem_grid.mp hz
  have use:= (d.users z ((d.line br).sub zb) P h).mpr (mem_union_left _ zb)
  have e: y∉ V∪ V∪ U (S∩ R):= by simp [disjoint_left.mp d.da ya,yd]
  have f: z∉ V∪ V∪ U (S∩ R):= by simp [disjoint_left.mp d.dB zb,zd]
  have comp:= d.match_clean d.v d.xv d.v d.dv (memU ar ya) (memU br zb) e f c h
  have t:= comp p pv q qv ne (value X q A) (-(value X p A))
  have n: 0 < (P.filter (fun m => trace X p q (value X q A) (-(value X p A)) m=0)).card :=
    card_pos.mpr ⟨A,mem_filter.mpr ⟨use,by dsimp [trace]; ring⟩⟩
  have np: 0 < (T.filter (fun m => trace X p q (value X q A) (-(value X p A)) m=0)).card:= t.symm ▸ n
  obtain ⟨m,hm⟩:= card_pos.mp np
  obtain ⟨mt,al⟩:= mem_filter.mp hm
  have lm:= c.2.1 _ mt
  have am: A≠ m:= fun e => c.avoid (e.symm ▸ mt) ya
  have vm: V≠ m:= fun e =>
    (d.cond.1 _ vr d.xv).2.2 _ (memU ar ya) _ c (e.symm ▸ mt)
  obtain ⟨mv,ma⟩:= aligned_separate (d.line ar) (d.line vr) lm pv qv ne d.da am vm al
  have t':= d.cond.2.2 _ (memU ar ya) yd yx.symm T c
  have mr: m∉ R:= by
    intro r
    have seven:= (t'.2.2 m (mem_inter.mpr ⟨mt,r⟩)).1
    rw [d.eq,mem_insert,mem_insert,mem_insert] at r
    rcases r with e | e | e | e
    · rw [e,d.b5] at seven; contradiction
    · exact am e.symm
    · exact vm e.symm
    · exact disjoint_left.mp t'.1 mt e
  exact ⟨m,mem_filter.mpr ⟨mem_powerset.mpr lm.sub,lm,ma,mv,al,t'.2.1 _ mt⟩,mr,T,c,mt⟩
end SevenCase
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}
private def Matches (T: F) (D: N): Prop :=
  D⊆ U T∧ T.card= D.card∧ ∀ m∈ T,(D∩ m).card=1
theorem match_of_cover {D: N} (sub: D⊆ U T) (ct: T.card= D.card)
    (one: ∀ m∈ T,(D∩ m).card≤ 1): Matches T D:= by
  refine ⟨sub,ct,fun m hm => (one m hm).antisymm ?_⟩
  by_contra! e
  have a: D⊆(T.erase m).biUnion fun k => D∩ k:= by
    intro p hp
    obtain ⟨k,hk,pk⟩:= mem_biUnion.mp (sub hp)
    have ne: k≠ m:= fun eq => e.not_ge (card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,eq ▸ pk⟩⟩)
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨ne,hk⟩,mem_inter.mpr ⟨hp,pk⟩⟩
  have n: D.card≤ (T.erase m).card:= by
    refine ((card_le_card a).trans card_biUnion_le).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun k hk => one k (mem_of_mem_erase hk)
  rw [← ct] at n
  exact (card_erase_lt_of_mem hm).not_ge n
namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d
theorem toMatch (hb: y∈ B) (ct: Cov X y T) {D: N} (sub: D⊆ X)
    (sz: D.card=6) (da: Disjoint D A) (db: Disjoint D B)
    (one: ∀ m∈ T,(D∩ m).card≤ 1): Matches (T.erase A) D:= by
  have yx:= (d.line (mem_sdiff.mp d.b).1).sub hb
  have at':= (d.users _ yx _ ct).mpr (mem_union_left _ hb)
  refine match_of_cover ?_ (by rw [card_erase_of_mem at',ct.1,sz]) fun m hm => one m (mem_of_mem_erase hm)
  intro p hp
  have t: p∈ U T:= ct.2.2.symm ▸ mem_erase.mpr ⟨fun e => disjoint_left.mp db hp (e.symm ▸ hb),sub hp⟩
  obtain ⟨l,lt,pl⟩:= mem_biUnion.mp t
  exact memU (mem_erase.mpr ⟨fun e => disjoint_left.mp da hp (e ▸ pl),lt⟩) pl
theorem triple (hb: y∈ B) (ct: Cov X y T) :
    Matches (T.erase A) V∧ ∀ k∈ S∩ R,Matches (T.erase A) (k \ A):= by
  have vr:= (mem_sdiff.mp d.v).1
  have ym:= memU (mem_sdiff.mp d.b).1 hb
  have all':= d.cond.2.2 _ ym (disjoint_left.mp d.db hb) (fun e => d.xb (e.symm ▸ hb)) _ ct
  have yx:= (d.line (mem_sdiff.mp d.b).1).sub hb
  have at':= (d.users _ yx _ ct).mpr (mem_union_left _ hb)
  refine ⟨d.toMatch hb ct (d.line vr).sub d.v6 d.da.symm d.dB.symm (fun m hm =>
    (d.line vr).meet (ct.2.1 _ hm) (fun e => (d.cond.1 V vr d.xv).2.2 y ym T ct (e.symm ▸ hm))),?_⟩
  intro k hk
  have kl:= d.line (mem_inter.mp hk).2
  have sz: (k \ A).card=6:= by
    obtain ⟨l,hl,lk⟩:= exists_mem_ne (show 1 < (S∩ R).card by rw [d.two];decide) k
    have eq: S∩ R={k,l}:= (eq_of_subset_of_card_le (insert_subset hk (singleton_subset_iff.mpr hl))
      (by rw [d.two,card_pair lk.symm])).symm
    have n: 14≤ k.card + l.card:= by
      rw [← d.full,eq,U,biUnion_insert,singleton_biUnion]
      exact card_union_le _ _
    have c:= d.cap _ kl
    have b:= d.cap _ (d.line (mem_inter.mp hl).2)
    have t:= card_sdiff_add_card_inter k A
    rw [all'.2.1 _ at' _ hk] at t
    omega
  refine d.toMatch hb ct (sdiff_subset.trans kl.sub) sz sdiff_disjoint
    (d.db.symm.mono_left fun _ hp => memU hk (mem_sdiff.mp hp).1) ?_
  exact fun m hm => (card_le_card (inter_subset_inter_right sdiff_subset)).trans (all'.2.1 _ hm _ hk).le
end SevenCase
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}
theorem missing_rank {D E: N} {n r: ℕ} (gc: IsGC n D)
    {f: Curve} (ne: f≠0) (deg: f.totalDegree + r≤ n)
    (van: ∀ p∈ D \ E,valAt p f=0) :
    Function.Injective (samples (D∩ E) r)∧ (r+2)*(r+1)/2≤ (D∩ E).card:= by
  have h: Function.Injective (samples (D∩ E) r):= by
    intro a b eq
    have v: ∀ p∈ D,valAt p (f*(a-b).val)=0:= by
      intro p hp
      rw [map_mul]
      by_cases e: p∈ E
      · have z:= congrFun (show samples (D∩ E) r (a-b)=0 by rw [map_sub,eq,sub_self])
          ⟨p,mem_inter.mpr ⟨hp,e⟩⟩
        exact mul_eq_zero.mpr (.inr z)
      rw [van p (mem_sdiff.mpr ⟨hp,e⟩),zero_mul]
    have s:= (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (a-b).property
    have t:= vanishing_zero gc _ ((MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add_left s _).trans deg)) v
    exact sub_eq_zero.mp (Subtype.ext ((mul_eq_zero.mp t).resolve_left ne))
  have h':= LinearMap.finrank_le_finrank_of_injective h
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at h'
  exact ⟨h,h'⟩
theorem Block.common_rank (d: Block X G R x S)
    (hv: V∈ R \ S) (xv: x∈ V) (ha: A∈ R \ S) (av: A≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x A) (yz: y≠ z)
    {T' I: F} (cy: Cov X y T) (cz: Cov X z T') (it: I⊆ T∩ T')
    (ir: Disjoint I R) (hi: 0 < I.card) :
    I.card≤ 3∧ Function.Injective (samples (M X R∩ U I) (I.card-1)) ∧
      (I.card+1)*I.card/2≤ (M X R∩ U I).card:= by
  obtain ⟨f,deg,nz,_,vm⟩:= d.grid_det hv xv ha av hy hz yz cy cz it ir
  have h:= missing_rank (r:= I.card-1) (d.small _ d.hr).1
    (show f≠0 from fun e => nz (by rw [e,map_zero])) (by omega) vm
  rw [show I.card-1+2= I.card+1 by omega,show I.card-1+1= I.card by omega] at h
  exact ⟨by omega,h⟩
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}
namespace Block
variable (d : Block X G R x S)
include d
theorem pair_rank {K I T': F} {n r: ℕ}
    (h: S∩ R⊆ K) (hK: K⊆ R) (hn: K.card+n=7)
    (sz: (U K).card+(n+2)*(n+1)/2+1=36)
    (hy: y∈ U R) (hz: z∈ U R) (yd: y∉ U K) (zd: z∉ U K)
    (xy: x≠ y) (xz: x≠ z) (yz: y≠ z)
    (cy: Cov X y T) (cz: Cov X z T') (it: I⊆ T∩ T') (ik: Disjoint I K)
    (lo: n + r≤ I.card + 2) :
    I.card≤ n∧ Function.Injective (samples (M X R∩ U I) r) ∧
      (r+2)*(r+1)/2≤ (M X R∩ U I).card:= by
  obtain ⟨k,hk⟩:= card_pos.mp (show 0 < (S∩ R).card by rw [d.two]; decide)
  have sub: U (S∩ R)⊆ U K:= biUnion_subset_biUnion_of_subset_left _ h
  have sub': U K⊆ U R:= biUnion_subset_biUnion_of_subset_left _ hK
  have subX: U R⊆ X:= by
    intro p hp
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp hp
    exact (d.line hl).sub pl
  have no {u: Pt} {P: F} (hu: u∈ U R) (ud: u∉ U K) (xu: x≠ u)
      (c: Cov X u P): k∉ P:= fun h' =>
    disjoint_left.mp (d.cond.2.2 u hu (fun e => ud (sub e)) xu P c).1 h' hk
  obtain ⟨f,deg,nz,_,van⟩:= Paired.common d.gc n hn sz (fun _ jl => d.line (hK jl))
    (subX hy) (subX hz) yz yd zd cy cz (h hk) (no hy yd xy cy) (no hz zd xz cz)
    (it.trans inter_subset_left) (it.trans inter_subset_right) ik
  refine ⟨by omega,missing_rank (d.small _ d.hr).1 (show f≠0 from fun e => nz (by rw [e,map_zero]))
    (by omega) ?_⟩
  intro p hp
  obtain ⟨m,t⟩:= mem_sdiff.mp hp
  obtain ⟨px,np⟩:= mem_sdiff.mp m
  exact van p (mem_sdiff.mpr ⟨mem_rest.mpr ⟨px,fun e => np (sub' e),
    fun e => np (e.symm ▸ hy),fun e => np (e.symm ▸ hz)⟩,t⟩)
theorem off_six_rank {I T': F} (hv: V∈ R \ S) (xv: x∈ V)
    (ha: A∈ R \ S) (hb: B∈ R \ S) (av: A≠ V) (bv: B≠ V)
    (hy: y∈ grid (S∩ R) x A) (hz: z∈ grid (S∩ R) x B) (yz: y≠ z)
    (cy: Cov X y T) (cz: Cov X z T') (it: I⊆ T∩ T') (hi: 2≤ I.card) :
    I.card≤ 4∧ Function.Injective (samples (M X R∩ U I) (I.card-2)) ∧
      I.card*(I.card-1)/2≤ (M X R∩ U I).card:= by
  have vr:= (mem_sdiff.mp hv).1
  have K: insert V (S∩ R)⊆ R:= insert_subset vr inter_subset_right
  have n: (insert V (S∩ R)).card + 4=7:= by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1),d.two]
  have out {l: N} {p: Pt} (hl: l∈ R \ S) (lv: l≠ V)
      (hp: p∈ grid (S∩ R) x l): p∉ U (insert V (S∩ R)):= by
    rw [U,biUnion_insert]
    exact fun e => (mem_union.mp e).elim (d.grid_private hl hv lv hp) (mem_grid.mp hp).2.1
  have yR:= memU (mem_sdiff.mp ha).1 (mem_grid.mp hy).1
  have zR:= memU (mem_sdiff.mp hb).1 (mem_grid.mp hz).1
  have no: Disjoint I (insert V (S∩ R)):= by
    rw [disjoint_insert_right]
    exact ⟨fun e => (d.cond.1 _ vr xv).2.2 y yR T cy (mem_inter.mp (it e)).1,
      (d.cond.2.2 _ yR (mem_grid.mp hy).2.1 (mem_grid.mp hy).2.2.symm _ cy).1.mono_left
        (it.trans inter_subset_left)⟩
  have m:= d.pair_rank (r:= I.card-2) (subset_insert ..) K n (by rw [d.twenty vr xv])
    yR zR (out ha av hy) (out hb bv hz) (mem_grid.mp hy).2.2.symm (mem_grid.mp hz).2.2.symm
    yz cy cz it no (by omega)
  rw [show I.card-2+2= I.card by omega,show I.card-2+1= I.card-1 by omega] at m
  exact m
end Block
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}
namespace Block
variable (d : Block X G R x S)
include d
end Block
end
end DisjointRows
end
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
theorem linDir (h: L X l) (p: Pt) :
    ∃ i: Fin 2,valAt p (pderiv i (lin X l))≠0:= by
  have e:= (linInfo (X:= X) (l:= l) h).1
  rcases e with a|a
  · exact ⟨0,by simpa [lin,form,valAt,pderiv_X] using a⟩
  · exact ⟨1,by simpa [lin,form,valAt,pderiv_X] using a⟩
theorem jet_unique (hs: ∀ l∈ T,L X l) (px: p∈ X) (pt: p∈ U T)
    (i: Fin 2) (jet: valAt p (pderiv i (Paired.pencil X T))≠0) :
    (T.filter fun m => p∈ m).card=1:= by
  obtain ⟨m,hm,pm⟩:= mem_biUnion.mp pt
  apply le_antisymm _ (card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,pm⟩⟩)
  refine (card_le_card (show T.filter (fun l => p∈ l)⊆{m} from ?_)).trans (card_singleton _).le
  intro l hl
  rw [mem_singleton]
  by_contra ne
  have mem: p∈ U (T.erase m):= memU (mem_erase.mpr ⟨ne,(mem_filter.mp hl).1⟩) (mem_filter.mp hl).2
  have zero:= (pencilZero (X:= X) (T:= T.erase m) (fun t ht => hs _ (mem_of_mem_erase ht)) px).mpr mem
  have eq: Paired.pencil X T= lin X m * Paired.pencil X (T.erase m):= (mul_prod_erase T (lin X) hm).symm
  apply jet
  rw [eq,pderiv_mul,map_add,map_mul,map_mul,zero,(linValue (X:= X) (l:= m) (hs m hm) px).mpr pm]
  ring
theorem jet_pick {D: N} {g: Curve} (gc: IsGC 7 X) (dx: D⊆ X)
    (cov: ∀ y∈ D,∃ T,Cov X y T) (deg: g.totalDegree≤ 7)
    (zero: ∀ p∈ X \ D,valAt p g=0) (i: Fin 2) (jet: valAt p (pderiv i g)≠0) :
    ∃ y∈ D,∃ T,Cov X y T∧ valAt p (pderiv i (Paired.pencil X T))≠0:= by
  choose! f c using cov
  have good (y: Pt) (hy: y∈ D):= pencilSeparates (X:= X) (T:= f y) (c _ hy) (dx hy)
  let w:= fun y => valAt y g / valAt y (Paired.pencil X (f y))
  have eq: g=∑ y∈ D,C (w y) * Paired.pencil X (f y):= by
    apply sub_eq_zero.mp
    apply vanishing_zero gc
    · refine (totalDegree_sub ..).trans (max_le deg ?_)
      exact totalDegree_finsetSum_le (fun y hy =>
        (totalDegree_mul ..).trans (by simpa using (good y hy).1))
    intro y hy
    rw [map_sub,map_sum]
    have off (z) (hz: z∈ D) (ne: z≠ y) :
        valAt y (C (w z) * Paired.pencil X (f z))=0:= by
      rw [map_mul,(good z hz).2.2 y hy ne.symm,mul_zero]
    by_cases yd: y∈ D
    · rw [sum_eq_single_of_mem y yd off,map_mul,show valAt y (C (w y))= w y by simp [valAt]]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (good y yd).2.1).symm
    rw [sum_eq_zero (fun z hz => off z hz (fun e => yd (e ▸ hz))),
      zero y (mem_sdiff.mpr ⟨hy,yd⟩),sub_zero]
  by_contra! bad
  apply jet
  rw [eq,map_sum,map_sum]
  exact sum_eq_zero fun y hy => by rw [pderiv_C_mul,map_mul,bad y hy (f y) (c _ hy),mul_zero]
theorem Block.one_hit (d: Block X G R x S) (ra: A∈ R) (rl: l∈ R)
    (al: A≠ l) (hp: p∈ Own R l) :
    ∃ y∈ Own R A,∃ T,Cov X y T∧ (T.filter fun m => p∈ m).card=1:= by
  let J:= R.erase A
  let D:= M X R
  have ls: ∀ m∈ J,IsLine X m:= fun _ hm => d.line (mem_of_mem_erase hm)
  have jl: l∈ J:= mem_erase.mpr ⟨al.symm,rl⟩
  have px:= (d.line rl).sub (mem_sdiff.mp hp).1
  have pl:= (linValue (X:= X) (l:= l) (d.line rl) px).mpr (mem_sdiff.mp hp).1
  have good: ∀ m∈ J.erase l,IsLine X m:= fun _ hm => ls _ (mem_of_mem_erase hm)
  have non: valAt p (Paired.pencil X (J.erase l))≠0:= by
    rw [Ne,pencilZero good px]
    intro h
    obtain ⟨m,hm,pm⟩:= mem_biUnion.mp h
    exact (mem_sdiff.mp hp).2 (memU
      (mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_of_mem_erase (mem_of_mem_erase hm)⟩) pm)
  obtain ⟨q,hq⟩:= interpolation_onto (d.small _ d.hr).1
    (fun t => (valAt t.val (lin X l))⁻¹)
  let h:= 1 - lin X l * q.val
  have hp1: valAt p h=1:= by unfold h; rw [map_sub,map_one,map_mul,pl,zero_mul,sub_zero]
  have hz: ∀ z∈ D,valAt z h=0:= by
    intro z hz
    have e: valAt z q.val=(valAt z (lin X l))⁻¹:= congrFun hq ⟨z,hz⟩
    have n: valAt z (lin X l)≠0:= fun f =>
      (mem_sdiff.mp hz).2 (memU rl ((linValue (X:= X) (l:= l) (d.line rl) (mem_sdiff.mp hz).1).mp f))
    unfold h
    rw [map_sub,map_one,map_mul,e,mul_inv_cancel₀ n,sub_self]
  let g:= Paired.pencil X J * h
  have deg: g.totalDegree≤ 7:= by
    have tq: q.val.totalDegree≤ 2:= (mem_restrictTotalDegree _ _ _).mp q.property
    have th: h.totalDegree≤ 3 :=
      (totalDegree_sub ..).trans (max_le (by simp)
        ((totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) tq)))
    refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ th)
    rw [pencilDegree ls,show J= R.erase A by rfl,card_erase_of_mem ra,((d.fam R).mp d.hr).2.1]
  have zero: ∀ z∈ X \ Own R A,valAt z g=0:= by
    intro z hz'
    obtain ⟨zx,zn⟩:= mem_sdiff.mp hz'
    unfold g
    rw [map_mul]
    by_cases zj: z∈ U J
    · rw [(pencilZero ls zx).mpr zj,zero_mul]
    have zh: z∈ D:= by
      refine mem_sdiff.mpr ⟨zx,fun zr => ?_⟩
      obtain ⟨m,hm,zm⟩:= mem_biUnion.mp zr
      by_cases ma: m= A
      · exact zn (mem_sdiff.mpr ⟨ma ▸ zm,zj⟩)
      exact zj (memU (mem_erase.mpr ⟨ma,hm⟩) zm)
    rw [hz _ zh,mul_zero]
  obtain ⟨i,hi⟩:= linDir (d.line rl) p
  have jet: valAt p (pderiv i g)≠0:= by
    have eq: Paired.pencil X J= lin X l * Paired.pencil X (J.erase l):= (mul_prod_erase J (lin X) jl).symm
    unfold g
    rw [eq,mul_assoc,pderiv_mul,map_add,map_mul,map_mul,map_mul,pl,zero_mul,add_zero,hp1,mul_one]
    exact mul_ne_zero hi non
  have sx: Own R A⊆ X:= sdiff_subset.trans (d.line ra).sub
  obtain ⟨y,hy,T,c,v⟩:= jet_pick d.gc sx (fun _ h' => d.own_cov ra h') deg zero i jet
  have py: p≠ y:= fun e => (mem_sdiff.mp hy).2 (e ▸ memU jl (mem_sdiff.mp hp).1)
  exact ⟨y,hy,T,c,jet_unique c.2.1 px (c.2.2.symm ▸ mem_erase.mpr ⟨py,px⟩) i v⟩
theorem Agrees.same_count {T': F} (e: Agrees X l T T')
    (ll: L X l) (big: 1 < l.card) (hp: p∈ l)
    (u: ∀ m∈ T,L X m) (v: ∀ m∈ T',L X m) :
    (T.filter fun m => p∈ m).card=(T'.filter fun m => p∈ m).card:= by
  obtain ⟨q,hq,ne⟩:= exists_mem_ne big p
  have t:= e p hp q hq ne.symm 1 0
  have eq {I: F} (ls: ∀ m∈ I,L X m) :
      I.filter (fun m => trace X p q 1 0 m=0)= I.filter (fun m => p∈ m):= by
    refine filter_congr fun m hm => ?_
    simp only [trace,one_mul,zero_mul,add_zero,value]
    exact linValue (X:= X) (l:= m) (ls m hm) (ll.sub hp)
  rwa [eq u,eq v] at t
theorem Block.once_clean (d: Block X G R x S)
    (hv: V∈ R \ S) (xv: x∈ V)
    (ha: A∈ R \ S) (av: A≠ V)
    (hl: l∈ R \ S) (cl: Disjoint l (U (S∩ R))) (al: A≠ l)
    (hp: p∈ Own R l) (hy: y∈ Own R A) (cy: Cov X y T) :
    (T.filter fun m => p∈ m).card=1:= by
  have a:= (mem_sdiff.mp ha).1
  have r:= (mem_sdiff.mp hl).1
  obtain ⟨z,hz,T',cz,h1⟩:= d.one_hit a r al hp
  have out {t: Pt} (ht: t∈ Own R A): t∉ l∪ V∪ U (S∩ R):= by
    intro h
    apply (mem_sdiff.mp ht).2
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact memU (mem_erase.mpr ⟨al.symm,r⟩) h
      exact memU (mem_erase.mpr ⟨av.symm,(mem_sdiff.mp hv).1⟩) h
    obtain ⟨k,hk,tk⟩:= mem_biUnion.mp h
    exact memU (mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hk).1),
      (mem_inter.mp hk).2⟩) tk
  have mt:= d.match_clean hv xv hl cl (memU a (mem_sdiff.mp hy).1)
    (memU a (mem_sdiff.mp hz).1) (out hy) (out hz) cy cz
  have sz:= (d.priv R d.hr _ r).trans (card_le_card (show Own R l⊆ l from sdiff_subset))
  exact (mt.same_count (d.line r) (by omega) (mem_sdiff.mp hp).1 cy.2.1 cz.2.1).trans h1
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
private structure Clean (X: N) (G: Finset F) (R: F) (x: Pt) (S: F) (V A B: N)
    : Prop extends Normal X G R x S V A B where
  a5: A.card=5
  ca: Disjoint A (U (S∩ R))
private def spares (T: F) (l: N):= T.filter fun m => Disjoint m l
theorem hits_count (ll: L X l) (ls: ∀ m∈ T,L X m) (no: l∉ T)
    (once: ∀ p∈ l,(T.filter fun m => p∈ m).card=1) :
    (spares T l).card + l.card= T.card:= by
  have ct: ∑ m∈ T,(l∩ m).card= l.card:= by
    calc
      _=∑ p∈ l,(T.filter fun m => p∈ m).card:= by
        simp only [← filter_mem_eq_inter,card_filter]
        rw [sum_comm]
      _=∑ _p∈ l,1:= sum_congr rfl once
      _= _:= by simp
  have eq: ∑ m∈ T,(l∩ m).card=(T.filter fun m => ¬ Disjoint m l).card:= by
    rw [card_filter]
    refine sum_congr rfl fun m hm => ?_
    have low:= ll.meet (ls m hm) (fun e => no (e.symm ▸ hm))
    by_cases h: Disjoint m l
    · rw [if_neg (not_not.mpr h),disjoint_iff_inter_eq_empty.mp h.symm,card_empty]
    rw [if_pos h]
    obtain ⟨p,pm,pl⟩:= not_disjoint_iff.mp h
    exact le_antisymm low (card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pm⟩⟩)
  rw [← ct,eq]
  exact card_filter_add_card_filter_not _
theorem Block.big (d: Block X G R x S) (hk: k∈ S∩ R) :
    k.card=7∧ Disjoint k (U ((S∩ R).erase k)):= by
  obtain ⟨l,eq⟩:= card_eq_one.mp (show ((S∩ R).erase k).card=1 by
    rw [card_erase_of_mem hk,d.two])
  have hl:= mem_of_mem_erase (show l∈(S∩ R).erase k by simp [eq])
  have n:= d.full
  have b: S∩ R= insert k {l}:= by rw [← eq,insert_erase hk]
  rw [b,U,biUnion_insert,singleton_biUnion] at n
  change (k∪ l).card= _ at n
  have c:= d.cap _ (d.line (mem_inter.mp hk).2)
  have u:= d.cap _ (d.line (mem_inter.mp hl).2)
  have t:= card_union_add_card_inter k l
  refine ⟨by omega,?_⟩
  rw [eq,U,singleton_biUnion]
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (k∩ l).card=0 by omega))
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem swap: Clean X G R x S V B A:= by
  refine ⟨⟨d.toBlock,d.v,d.b,d.a,d.xv,d.xb,d.xa,d.bv,d.av,d.ab.symm,
    d.a5,d.ca,d.v6,d.dv,d.dB,d.da,d.dab.symm,?_⟩,d.b5,d.db⟩
  conv_lhs => rw [d.eq]
  exact insert_comm _ _ _
theorem ownA: Own R A= A:= (d.own_small d.a d.xa).trans (sdiff_eq_self_of_disjoint d.ca)
theorem ownV: Own R V= V:= by
  refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun p pv pu => ?_)
  obtain ⟨l,hl,pl⟩:= mem_biUnion.mp pu
  obtain ⟨lv,lr⟩:= mem_erase.mp hl
  rw [d.eq,mem_insert,mem_insert,mem_insert] at lr
  rcases lr with rfl|rfl|h|h
  · exact disjoint_left.mp d.dB pl pv
  · exact disjoint_left.mp d.da pl pv
  · exact lv h
  exact disjoint_left.mp d.dv pv (memU h pl)
theorem cov (hy: y∈ A): ∃ T,Cov X y T :=
  d.own_cov (mem_sdiff.mp d.a).1 (d.ownA.symm ▸ hy)
theorem gridA: grid (S∩ R) x A= A:= by
  rw [grid,sdiff_eq_self_of_disjoint d.ca,erase_eq_of_notMem d.xa]
theorem matchV (hy: y∈ A) (ct: Cov X y T) :
    ∀ p∈ V,(T.filter fun m => p∈ m).card=1:= by
  intro p hp
  exact d.once_clean d.v d.xv d.a d.av d.v d.dv d.av (d.ownV.symm ▸ hp) (d.ownA.symm ▸ hy) ct
theorem matchB (hy: y∈ A) (ct: Cov X y T) :
    ∀ p∈ B,(T.filter fun m => p∈ m).card=1:= by
  intro p hp
  exact d.once_clean d.v d.xv d.a d.av d.b d.db d.ab (d.swap.ownA.symm ▸ hp) (d.ownA.symm ▸ hy) ct
theorem matchK (hy: y∈ A) (ct: Cov X y T) (hk: k∈ S∩ R): Matches T k:= by
  have ym:= memU (mem_sdiff.mp d.a).1 hy
  have s:= d.cond.2.2 _ ym (disjoint_left.mp d.ca hy) (fun e => d.xa (e.symm ▸ hy)) _ ct
  refine ⟨?_,ct.1.trans (d.big hk).1.symm,fun m hm => s.2.1 _ hm _ hk⟩
  rw [ct.2.2]
  exact fun _ h => mem_erase.mpr ⟨fun e => disjoint_left.mp d.ca hy (e ▸ memU hk h),
    (d.line (mem_inter.mp hk).2).sub h⟩
theorem off (hy: y∈ A) (ct: Cov X y T): Disjoint T R:= by
  have ym:= memU (mem_sdiff.mp d.a).1 hy
  have s:= d.cond.2.2 _ ym (disjoint_left.mp d.ca hy) (fun e => d.xa (e.symm ▸ hy)) _ ct
  refine disjoint_left.mpr fun l hl hr => ?_
  have n:= (s.2.2 _ (mem_inter.mpr ⟨hl,hr⟩)).1
  rw [d.eq,mem_insert,mem_insert,mem_insert] at hr
  rcases hr with e|e|e|h
  · rw [e,d.b5] at n; contradiction
  · rw [e,d.a5] at n; contradiction
  · rw [e,d.v6] at n; contradiction
  exact disjoint_left.mp s.1 hl h
theorem one_spare (hy: y∈ A) (ct: Cov X y T): (spares T V).card=1:= by
  have h:= hits_count (d.line (mem_sdiff.mp d.v).1) ct.2.1
    (disjoint_right.mp (d.off hy ct) (mem_sdiff.mp d.v).1) (d.matchV hy ct)
  rw [ct.1,d.v6] at h
  omega
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
variable {T' : F}
theorem spare_exchange (ct: Cov X y T) (cz: Cov X z T') (ll: L X l)
    (big: 1 < l.card) (no: l∉ T') (comp: Agrees X l T T')
    (ms: m∈ spares T l) (m': m∉ T') :
    ∃ u∈ spares T' l,Disjoint u m:= by
  obtain ⟨p,hp,q,hq,ne⟩:= one_lt_card.mp big
  have h:= comp p hp q hq ne (value X q m) (-(value X p m))
  obtain ⟨mt,ml⟩:= mem_filter.mp ms
  have n: 0 < (T.filter (fun u => trace X p q (value X q m) (-(value X p m)) u=0)).card :=
    card_pos.mpr ⟨m,mem_filter.mpr ⟨mt,by dsimp [trace]; ring⟩⟩
  rw [h] at n
  obtain ⟨u,hu⟩:= card_pos.mp n
  obtain ⟨ut,al⟩:= mem_filter.mp hu
  obtain ⟨ul,um⟩:= aligned_separate (ct.2.1 m mt) ll (cz.2.1 _ ut) hp hq ne ml
    (fun e => m' (e.symm ▸ ut)) (fun e => no (e.symm ▸ ut)) al
  exact ⟨u,mem_filter.mpr ⟨ut,ul⟩,um⟩
private def active (X A: N): F:= X.powerset.filter fun m => ∃ y∈ A,∃ T,Cov X y T∧ m∈ T
theorem mem_active: m∈ active X A↔ ∃ y∈ A,∃ T,Cov X y T∧ m∈ T:= by
  rw [active,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨y,_,T,ct,mt⟩
  exact mem_powerset.mpr (ct.2.1 _ mt).sub
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem as_off (hy: y∈ A∪ B) :
    y∈ U R∧ y∉ V∪ V∪ U (S∩ R):= by
  rcases mem_union.mp hy with a|b
  · exact ⟨memU (mem_sdiff.mp d.a).1 a,by
      simp [disjoint_left.mp d.da a,disjoint_left.mp d.ca a]⟩
  exact ⟨memU (mem_sdiff.mp d.b).1 b,by simp [disjoint_left.mp d.dB b,disjoint_left.mp d.db b]⟩
theorem split (hy: y∈ A∪ B) (ct: Cov X y T) :
    (spares T V).card=1∧ Disjoint T R:= by
  rcases mem_union.mp hy with h|h
  · exact ⟨d.one_spare h ct,d.off h ct⟩
  exact ⟨d.swap.one_spare h ct,d.swap.off h ct⟩
theorem apart (hy: y∈ A∪ B) (hz: z∈ A∪ B)
    (cy: Cov X y T) (cz: Cov X z T')
    (ms: m∈ spares T V) (ks: k∈ spares T' V) (ne: m≠ k): Disjoint m k:= by
  have m': m∉ T':= fun h => ne (card_le_one.mp (d.split hz cz).1.le _
    (mem_filter.mpr ⟨h,(mem_filter.mp ms).2⟩) _ ks)
  obtain ⟨yr,yn⟩:= d.as_off hy
  obtain ⟨zr,zn⟩:= d.as_off hz
  have comp:= d.match_clean d.v d.xv d.v d.dv yr zr yn zn cy cz
  have vr:= (mem_sdiff.mp d.v).1
  obtain ⟨u,us,dis⟩:= spare_exchange cy cz (d.line vr) (by rw [d.v6]; decide)
    (disjoint_right.mp (d.split hz cz).2 vr) comp ms m'
  have e: u= k:= card_le_one.mp (d.split hz cz).1.le _ us _ ks
  exact e ▸ dis.symm
theorem spare_cluster :
    ∀ m∈ spares (active X (A∪ B)) V,∀ k∈ spares (active X (A∪ B)) V,
      m≠ k→ Disjoint m k:= by
  intro m hm k hk ne
  obtain ⟨ma,mv⟩:= mem_filter.mp hm
  obtain ⟨ka,kv⟩:= mem_filter.mp hk
  obtain ⟨y,hy,T,cy,mt⟩:= mem_active.mp ma
  obtain ⟨z,hz,T',cz,kt⟩:= mem_active.mp ka
  exact d.apart hy hz cy cz (mem_filter.mpr ⟨mt,mv⟩) (mem_filter.mpr ⟨kt,kv⟩) ne
end Clean
end
end DisjointRows
end
section
namespace ChainSix
open Finset
open scoped Classical
private abbrev Point:= ℝ × ℝ
private abbrev Equation:= ℝ × ℝ × ℝ
private def through (u: Equation) (p: Point):= u.1 * p.1 + u.2.1 * p.2 + u.2.2=0
private noncomputable def lineSet (X: Finset Point) (u: Equation):= X.filter (through u)
private def proper (u: Equation): Prop:= u.1≠0∨ u.2.1≠0
private def IsLine (A S: Finset Point): Prop:= ∃ u: Equation,proper u∧ S= lineSet A u
lemma IsLine.sub {A S: Finset Point} (h: IsLine A S): S⊆ A:= by
  obtain ⟨u,_,rfl⟩:= h
  exact filter_subset _ _
private theorem same_direction {u v: Equation} {x y: Point} (ne: x≠ y)
    (hx: through u x) (hy: through u y) (gx: through v x) (gy: through v y) :
    u.1 * v.2.1 - u.2.1 * v.1=0:= by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1)=0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2)=0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v: Equation} {x y z: Point} (g: proper u) (ne: x≠ y)
    (hx: through u x) (hy: through u y) (gx: through v x) (gy: through v y)
    (hz: through u z): through v z:= by
  have d:= same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2)=0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T: Finset Point} (h: IsLine A S) (g: IsLine A T)
    (ne: S≠ T): (S∩ T).card≤ 1:= by
  obtain ⟨u,hu,rfl⟩:= h
  obtain ⟨v,hv,rfl⟩:= g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet,mem_inter,mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
private def ev (u: Equation) (p: Point): ℝ:= u.1*p.1+u.2.1*p.2+u.2.2
private def det3 (a b c: Equation): ℝ:= a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
  + a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem det_dep {a b c: Equation} (h: det3 a b c=0): ∃ r s t: ℝ,(r≠0∨ s≠0∨ t≠0) ∧
    ∀ p,r * ev a p + s * ev b p + t * ev c p=0:= by
  have e: Matrix.det !![a.1,a.2.1,a.2.2;b.1,b.2.1,b.2.2;c.1,c.2.1,c.2.2]=0:= by
    rw [Matrix.det_fin_three]
    simp [det3] at h ⊢
    linarith
  obtain ⟨v,nv,hv⟩:= Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨v 0,v 1,v 2,?_,fun p => ?_⟩
  · by_contra! no
    exact nv (by ext i; fin_cases i; exacts [no.1,no.2.1,no.2.2])
  have h₀:= congrFun hv 0
  have h₁:= congrFun hv 1
  have h₂:= congrFun hv 2
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  unfold ev
  linear_combination p.1*h₀+p.2*h₁+h₂
private abbrev F:= Finset Point
private abbrev line:= IsLine
variable {X A B K : F} {κ α β δ w : Equation} {p q z : Point}
theorem exists_third (kp: ev κ p=0) (ap: ev α p≠0) (kq: ev κ q≠0) :
    ∃ δ,det3 κ α δ≠0:= by
  by_contra! z
  have a:= z (0,0,1)
  have b:= z (0,1,0)
  have c:= z (1,0,0)
  apply mul_ne_zero kq ap
  unfold det3 at a b c
  unfold ev at *
  simp only [mul_zero,mul_one,zero_sub,sub_zero,add_zero] at a b c
  linear_combination (α.1*q.1+α.2.1*q.2+α.2.2)*kp + (q.1*p.2-q.2*p.1)*a - (q.1-p.1)*b + (q.2-p.2)*c
theorem not_all_zero (hw: proper w) (z: ∀ p,ev w p=0): False:= by
  have a:= z (0,0)
  have b:= z (1,0)
  have c:= z (0,1)
  unfold ev at a b c
  norm_num at a b c
  rcases hw with h | h
  · exact h (by linarith)
  · exact h (by linarith)
theorem expand (w κ α β: Equation) (p: Point): det3 κ α β * ev w p =
    det3 w β κ * ev α p + det3 w κ α * ev β p + det3 w α β * ev κ p:= by unfold det3 ev; ring
theorem same_point (det: det3 κ α β≠0) {t: ℝ} (e1: ev α z= t*ev α p) (e2: ev β z= t*ev β p)
    (e3: ev κ z= t*ev κ p): z= p:= by
  have key (w: Equation) (h: ev w p=0): ev w z=0:= by
    have a:= expand w κ α β p
    have b:= expand w κ α β z
    rw [h,mul_zero] at a
    rw [e1,e2,e3] at b
    exact (mul_eq_zero.mp (b.trans (by linear_combination -t*a))).resolve_left det
  have a:= key (1,0,-p.1) (by unfold ev; ring)
  have b:= key (0,1,-p.2) (by unfold ev; ring)
  unfold ev at a b
  exact Prod.ext (by linarith) (by linarith)
theorem mul_line (det: det3 κ α β≠0) (hw: proper w) (wp: ev w p=0) (wq: ev w q=0) (ap: ev α p=0)
    (bq: ev β q=0) (bp: ev β p≠0) (kp: ev κ p≠0) (aq: ev α q≠0) :
    ∃ x1 x2 x3: ℝ,x1≠0∧ x3≠0∧ -ev β p/ev κ p= x1/x3∧ -ev κ q/ev α q= x2/x1 ∧
      ∀ z,ev w z=0↔ x2*ev α z+x3*ev β z+x1*ev κ z=0:= by
  have iff z: ev w z=0↔ det3 w β κ*ev α z+det3 w κ α*ev β z+det3 w α β*ev κ z=0:= by
    rw [← expand w κ α β z,mul_eq_zero,or_iff_right det]
  have h1:= (iff p).mp wp
  have h2:= (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n1: det3 w α β≠0:= fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y:= (mul_eq_zero.mp h1).resolve_right bp
    have x:= (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have n3: det3 w κ α≠0:= fun z => by
    rw [z,zero_mul,zero_add] at h1
    exact mul_ne_zero n1 kp h1
  refine ⟨_,_,_,n1,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff kp n3]; linear_combination -h1
  · rw [div_eq_div_iff aq n1]; linear_combination -h2
theorem add_line (det: det3 δ α β≠0) (sum: ∀ p,ev κ p+ev α p+ev β p=0) (hw: proper w) (wp: ev w p=0)
    (wq: ev w q=0) (ap: ev α p=0) (bq: ev β q=0) (bp: ev β p≠0) (aq: ev α q≠0) :
    ∃ y1 y2 y3: ℝ,y3≠0∧ ev δ p/ev β p=-y2/y3∧ ev δ q/ev κ q= y1/y3 ∧
      ∀ z,ev w z=0↔ y1*ev α z+y2*ev β z+y3*ev δ z=0:= by
  have iff z: ev w z=0↔ det3 w β δ*ev α z+det3 w δ α*ev β z+det3 w α β*ev δ z=0:= by
    rw [← expand w δ α β z,mul_eq_zero,or_iff_right det]
  have h1:= (iff p).mp wp
  have h2:= (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n3: det3 w α β≠0:= fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y:= (mul_eq_zero.mp h1).resolve_right bp
    have x:= (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have kq: ev κ q=-ev α q:= by linarith [sum q]
  refine ⟨_,_,_,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff bp n3]; linear_combination h1
  · rw [kq,div_eq_div_iff (neg_ne_zero.mpr aq) n3]; linear_combination h2
theorem ratio_inj (det: det3 κ α β≠0) (ck: ∀ p∈ K,ev κ p=0) (b0: ∀ p∈ K,ev β p≠0) :
    Set.InjOn (fun p => -ev α p/ev β p) K:= fun p hp z hz e => by
  have b1:= b0 p hp
  have b2:= b0 z hz
  have e: -ev α p/ev β p=-ev α z/ev β z:= e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t:= ev β p/ev β z) det ?_ (div_mul_cancel₀ _ b2).symm (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem shift_inj (det: det3 κ α δ≠0) (ck: ∀ p∈ K,ev κ p=0) (a0: ∀ p∈ K,ev α p≠0) :
    Set.InjOn (fun p => ev δ p/ev α p) K:= fun p hp z hz e => by
  have b1:= a0 p hp
  have b2:= a0 z hz
  have e: ev δ p/ev α p= ev δ z/ev α z:= e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t:= ev α p/ev α z) det (div_mul_cancel₀ _ b2).symm ?_ (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem det_sum (sum: ∀ p,ev κ p+ev α p+ev β p=0) (δ: Equation) :
    det3 α β δ= det3 κ α δ∧ det3 β κ δ= det3 κ α δ∧ det3 δ α β= det3 κ α δ:= by
  have a:= sum (0,0)
  have b:= sum (1,0)
  have c:= sum (0,1)
  unfold ev at a b c
  norm_num at a b c
  have k1: κ.1=-α.1-β.1:= by linarith
  have k2: κ.2.1=-α.2.1-β.2.1:= by linarith
  have k3: κ.2.2=-α.2.2-β.2.2:= by linarith
  unfold det3
  rw [k1,k2,k3]
  refine ⟨?_,?_,?_⟩ <;> ring
private structure Frame (A B K: F) (α β κ: Equation): Prop where
  ar: ∀ p∈ A,ev α p=0∧ ev β p≠0∧ ev κ p≠0
  br: ∀ q∈ B,ev β q=0∧ ev κ q≠0∧ ev α q≠0
  kr: ∀ r∈ K,ev κ r=0∧ ev α r≠0∧ ev β r≠0
theorem frame_of_disjoint {A₀ B₀: F}
    (asub: A⊆ A₀) (bsub: B⊆ B₀)
    (la: line X A₀) (lb: line X B₀) (lh: line X K)
    (ab: Disjoint A₀ B₀) (ah: Disjoint A₀ K) (bh: Disjoint B₀ K) :
    ∃ α β κ,Frame A B K α β κ:= by
  obtain ⟨α,_,rfl⟩:= la
  obtain ⟨β,_,rfl⟩:= lb
  obtain ⟨κ,_,rfl⟩:= lh
  have off {u v: Equation} {p: Point} (ds: Disjoint (lineSet X u) (lineSet X v))
      (hp: p∈ lineSet X u): ev v p≠0:= fun e =>
    disjoint_left.mp ds hp (mem_filter.mpr ⟨(mem_filter.mp hp).1,e⟩)
  exact ⟨α,β,κ,⟨fun _ hp => ⟨(mem_filter.mp (asub hp)).2,off ab (asub hp),off ah (asub hp)⟩,
    fun _ hq => ⟨(mem_filter.mp (bsub hq)).2,off bh (bsub hq),off ab.symm (bsub hq)⟩,
    fun _ hr => ⟨(mem_filter.mp hr).2,off ah.symm hr,off bh.symm hr⟩⟩⟩
theorem normalize (f: Frame A B K α β κ) (ha: A.Nonempty) (hb: B.Nonempty)
    (det: det3 κ α β=0) :
    ∃ a b c,Frame A B K a b c∧ ∀ p,ev c p + ev a p + ev b p=0:= by
  obtain ⟨r,s,t,nz,rel⟩:= det_dep det
  obtain ⟨x,hx⟩:= ha
  obtain ⟨y,hy⟩:= hb
  obtain ⟨ax,bx,kx⟩:= f.ar x hx
  obtain ⟨by',ky,ay⟩:= f.br y hy
  have ex:= rel x
  have ey:= rel y
  rw [ax] at ex
  rw [by'] at ey
  have rn: r≠0:= by
    rintro rfl
    have s0: s=0:= (mul_eq_zero.mp (show s * ev α y=0 by linarith)).resolve_right ay
    have t0: t=0:= (mul_eq_zero.mp (show t * ev β x=0 by linarith)).resolve_right bx
    simp [s0,t0] at nz
  have sn: s≠0:= by
    rintro rfl
    exact mul_ne_zero rn ky (by linarith)
  have tn: t≠0:= by
    rintro rfl
    exact mul_ne_zero rn kx (by linarith)
  let sc (u: Equation) (c: ℝ): Equation:= (c*u.1,c*u.2.1,c*u.2.2)
  have eval (u: Equation) (c: ℝ) (p: Point): ev (sc u c) p= c * ev u p:= by
    unfold sc ev
    ring
  refine ⟨sc α s,sc β t,sc κ r,⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    rw [eval,eval,eval]
    obtain ⟨a,b,c⟩:= f.ar p hp
    exact ⟨by rw [a,mul_zero],mul_ne_zero tn b,mul_ne_zero rn c⟩
  · intro p hp
    rw [eval,eval,eval]
    obtain ⟨a,b,c⟩:= f.br p hp
    exact ⟨by rw [a,mul_zero],mul_ne_zero rn b,mul_ne_zero sn c⟩
  · intro p hp
    rw [eval,eval,eval]
    obtain ⟨a,b,c⟩:= f.kr p hp
    exact ⟨by rw [a,mul_zero],mul_ne_zero sn b,mul_ne_zero tn c⟩
  intro p
  rw [eval,eval,eval]
  exact rel p
private def Maps (X A B K: F) (f g k: Point→ ℝ) (op: ℝ→ ℝ→ ℝ): Prop :=
  Set.InjOn f A∧ Set.InjOn g B∧ Set.InjOn k K ∧
    ∀ p∈ A,∀ q∈ B,∀ r∈ K,∀ M,line X M→ p∈ M→ q∈ M→ r∈ M →
      op (f p) (g q)= k r
theorem ratios (X: F) (frm: Frame A B K α β κ) (det: det3 κ α β≠0) :
    ∃ f g k,Maps X A B K f g k (· * ·) ∧
      (∀ x∈ A,f x≠0)∧ (∀ y∈ B,g y≠0)∧ (∀ z∈ K,k z≠0):= by
  have r1: det3 α β κ≠0:= by rw [show det3 α β κ= det3 κ α β by unfold det3; ring]; exact det
  have r2: det3 β κ α≠0:= by rw [show det3 β κ α= det3 κ α β by unfold det3; ring]; exact det
  refine ⟨fun p => -ev β p/ev κ p,fun q => -ev κ q/ev α q,fun r => (-ev α r/ev β r)⁻¹,
    ⟨ratio_inj r1 (fun p hp => (frm.ar p hp).1) (fun p hp => (frm.ar p hp).2.2),
    ratio_inj r2 (fun q hq => (frm.br q hq).1) (fun q hq => (frm.br q hq).2.2),?_,?_⟩,?_,?_,?_⟩
  · intro p hp q hq eq
    exact ratio_inj det (fun r hr => (frm.kr r hr).1) (fun r hr => (frm.kr r hr).2.2)
      hp hq (inv_inj.mp eq)
  · intro p hp q hq r hr M lm pm qm rm
    obtain ⟨a,b,c⟩:= frm.ar p hp
    obtain ⟨d,_,e⟩:= frm.br q hq
    obtain ⟨f,_,j⟩:= frm.kr r hr
    obtain ⟨u,hu,rfl⟩:= lm
    obtain ⟨x1,x2,x3,n1,n3,e1,e2,iff⟩ :=
      mul_line det hu (mem_filter.mp pm).2 (mem_filter.mp qm).2 a d b c e
    have key:= (iff r).mp (mem_filter.mp rm).2
    rw [f,mul_zero,add_zero] at key
    change -ev β p/ev κ p * (-ev κ q/ev α q)=(-ev α r/ev β r)⁻¹
    rw [e1,e2]
    rw [← one_div (-ev α r / ev β r),eq_div_iff (div_ne_zero (neg_ne_zero.mpr (frm.kr _ hr).2.1) j)]
    have: x1/x3*(x2/x1)*(-ev α r/ev β r)=-(x2*ev α r)/(x3*ev β r):= by field_simp
    rw [this,div_eq_one_iff_eq (mul_ne_zero n3 j)]
    linarith
  · exact fun x hx => div_ne_zero (neg_ne_zero.mpr (frm.ar x hx).2.1) (frm.ar x hx).2.2
  · exact fun x hx => div_ne_zero (neg_ne_zero.mpr (frm.br x hx).2.1) (frm.br x hx).2.2
  · exact fun x hx => inv_ne_zero (div_ne_zero (neg_ne_zero.mpr (frm.kr x hx).2.1) (frm.kr x hx).2.2)
theorem sums (X: F) (frm: Frame A B K α β κ) (ha: A.Nonempty) (hk: K.Nonempty)
    (sum: ∀ p,ev κ p + ev α p + ev β p=0) :
    ∃ f g k,Maps X A B K f g k (· + ·):= by
  obtain ⟨x,hx⟩:= ha
  obtain ⟨y,hy⟩:= hk
  obtain ⟨δ,det⟩:= exists_third (frm.kr _ hy).1 (frm.kr _ hy).2.1 (frm.ar _ hx).2.2
  obtain ⟨e1,e2,e3⟩:= det_sum sum δ
  have r1:= e1 ▸ det
  have r2:= e2 ▸ det
  have r3:= e3 ▸ det
  refine ⟨fun p => ev δ p/ev β p,fun q => ev δ q/ev κ q,fun r => -(ev δ r/ev α r),
    shift_inj r1 (fun p hp => (frm.ar p hp).1) (fun p hp => (frm.ar p hp).2.1),
    shift_inj r2 (fun q hq => (frm.br q hq).1) (fun q hq => (frm.br q hq).2.1),?_,?_⟩
  · intro p hp q hq eq
    exact shift_inj det (fun r hr => (frm.kr r hr).1) (fun r hr => (frm.kr r hr).2.1)
      hp hq (neg_inj.mp eq)
  intro p hp q hq r hr M lm pm qm rm
  obtain ⟨a,b,_⟩:= frm.ar p hp
  obtain ⟨d,_,e⟩:= frm.br q hq
  obtain ⟨f,j,_⟩:= frm.kr r hr
  obtain ⟨u,hu,rfl⟩:= lm
  obtain ⟨y1,y2,y3,n3,ex,ey,iff⟩ :=
    add_line r3 sum hu (mem_filter.mp pm).2 (mem_filter.mp qm).2 a d b e
  have key:= (iff r).mp (mem_filter.mp rm).2
  have br: ev β r=-ev α r:= by linarith [sum r]
  rw [br] at key
  change ev δ p/ev β p + ev δ q/ev κ q=-(ev δ r/ev α r)
  rw [ex,ey,← add_eq_zero_iff_eq_neg]
  have: -y2/y3+y1/y3+ev δ r/ev α r=(y1*ev α r+y2*-ev α r+y3*ev δ r)/(y3*ev α r):= by
    field_simp
    ring
  rw [this,key,zero_div]
theorem charts {A₀ B₀: F}
    (ha: A.Nonempty) (hb: B.Nonempty) (hk: K.Nonempty)
    (asub: A⊆ A₀) (bsub: B⊆ B₀)
    (la: line X A₀) (lb: line X B₀) (lh: line X K)
    (ab: Disjoint A₀ B₀) (ah: Disjoint A₀ K) (bh: Disjoint B₀ K) :
    (∃ f g k,Maps X A B K f g k (· + ·)) ∨
    (∃ f g k,Maps X A B K f g k (· * ·) ∧
      (∀ x∈ A,f x≠0)∧ (∀ y∈ B,g y≠0)∧ (∀ z∈ K,k z≠0)):= by
  obtain ⟨a,b,c,frm⟩:= frame_of_disjoint asub bsub la lb lh ab ah bh
  by_cases det: det3 c a b=0
  · obtain ⟨α,β,κ,hf,sum⟩:= normalize frm ha hb det
    exact Or.inl (sums X hf ha hk sum)
  exact Or.inr (ratios X frm det)
end ChainSix
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
variable {D : F}
private def mark (k m: N): Pt:= if h: (k∩ m).Nonempty then Classical.choose h else (0,0)
theorem mark_mem (n: (k∩ m).card=1): mark k m∈ k∩ m:= by
  have h:= card_pos.mp (show 0 < (k∩ m).card by omega)
  unfold mark
  rw [dif_pos h]
  exact Classical.choose_spec h
theorem mark_eq (n: (k∩ m).card=1) (hk: p∈ k) (hm: p∈ m) :
    mark k m= p:= card_le_one.mp n.le _ (mark_mem n) _ (mem_inter.mpr ⟨hk,hm⟩)
theorem mark_all (mat: Matches T k) :
    T.image (mark k)= k∧ Set.InjOn (mark k) ↑T:= by
  have eq: T.image (mark k)= k:= by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨m,hm,rfl⟩:= mem_image.mp hp
      exact (mem_inter.mp (mark_mem (mat.2.2 _ hm))).1
    intro p hp
    obtain ⟨m,hm,pm⟩:= mem_biUnion.mp (mat.1 hp)
    exact mem_image.mpr ⟨m,hm,mark_eq (mat.2.2 _ hm) hp pm⟩
  exact ⟨eq,card_image_iff.mp (by rw [eq,mat.2.1])⟩
theorem mark_sum (mat: Matches T k) (f: Pt→ ℝ) :
    ∑ m∈ T,f (mark k m)=∑ p∈ k,f p:= by
  obtain ⟨eq,inj⟩:= mark_all mat
  exact (sum_image inj (f:= f)).symm.trans (congrArg (fun U => ∑ p∈ U,f p) eq)
theorem mark_prod (mat: Matches T k) (f: Pt→ ℝ) :
    ∏ m∈ T,f (mark k m)=∏ p∈ k,f p:= by
  obtain ⟨eq,inj⟩:= mark_all mat
  exact (prod_image inj (f:= f)).symm.trans (congrArg (fun U => ∏ p∈ U,f p) eq)
private def TripleFit (X k l V: N) (T: F): Prop :=
  (∀ m∈ T,L X m)∧ Matches T k∧ Matches T l∧ ∃ e∈ T,Matches (T.erase e) V
theorem Clean.fit (d: Clean X G R x S V A B) (hk: k∈ S∩ R) (hl: l∈ S∩ R)
    (hy: y∈ A∪ B) (ct: Cov X y T): TripleFit X k l V T:= by
  have both {u: N} (hu: u∈ S∩ R): Matches T u:= by
    rcases mem_union.mp hy with h|h
    · exact d.matchK h ct hu
    exact d.swap.matchK h ct hu
  obtain ⟨n,off⟩:= d.split hy ct
  obtain ⟨e,he⟩:= card_pos.mp (show 0 < (spares T V).card by omega)
  obtain ⟨et,ev⟩:= mem_filter.mp he
  have vr:= (mem_sdiff.mp d.v).1
  have lv:= d.line vr
  refine ⟨ct.2.1,both hk,both hl,e,et,match_of_cover ?_ ?_ ?_⟩
  · intro p hp
    have yv:= fun h: y∈ V => (d.as_off hy).2 (mem_union_left _ (mem_union_left _ h))
    have pt: p∈ U T:= ct.2.2.symm ▸ mem_erase.mpr ⟨fun h => yv (h ▸ hp),lv.sub hp⟩
    obtain ⟨m,hm,pm⟩:= mem_biUnion.mp pt
    exact memU (mem_erase.mpr ⟨fun e' => disjoint_left.mp ev (e' ▸ pm) hp,hm⟩) pm
  · rw [card_erase_of_mem et,ct.1,d.v6]
  exact fun m hm => lv.meet (ct.2.1 _ (mem_of_mem_erase hm))
    (fun e' => disjoint_left.mp off (mem_of_mem_erase hm) (e' ▸ vr))
theorem TripleFit.slot {f g h: Pt→ ℝ} {op: ℝ→ ℝ→ ℝ}
    (fit: TripleFit X k l V T) (maps: ChainSix.Maps X k l V f g h op)
    (hm: m∈ T) (v: (V∩ m).card=1) :
    op (f (mark k m)) (g (mark l m))= h (mark V m):= by
  obtain ⟨a,b⟩:= mem_inter.mp (mark_mem (fit.2.1.2.2 _ hm))
  obtain ⟨c,d⟩:= mem_inter.mp (mark_mem (fit.2.2.1.2.2 _ hm))
  obtain ⟨e,t⟩:= mem_inter.mp (mark_mem v)
  exact maps.2.2.2 _ a _ c _ e m (fit.1 _ hm) b d t
theorem TripleFit.add {f g h: Pt→ ℝ} (fit: TripleFit X k l V T)
    (maps: ChainSix.Maps X k l V f g h (· + ·)) (hm: m∈ T) :
    f (mark k m) + g (mark l m) ∈
      insert ((∑ p∈ k,f p) + (∑ p∈ l,g p) - ∑ p∈ V,h p) (V.image h):= by
  obtain ⟨e,et,me⟩:= fit.2.2.2
  have s: (∑ u∈ T.erase e,(f (mark k u) + g (mark l u)))=∑ p∈ V,h p :=
    (sum_congr rfl fun u hu => fit.slot maps (mem_of_mem_erase hu) (me.2.2 _ hu)).trans
      (mark_sum me h)
  by_cases eq: m= e
  · subst m
    apply mem_insert.mpr
    left
    rw [← mark_sum fit.2.1,← mark_sum fit.2.2.1,← sum_add_distrib,← add_sum_erase _ _ et,s,
      add_sub_cancel_right]
  have v:= me.2.2 _ (mem_erase.mpr ⟨eq,hm⟩)
  exact mem_insert_of_mem (mem_image.mpr ⟨_,(mem_inter.mp (mark_mem v)).1,
    (fit.slot maps hm v).symm⟩)
theorem TripleFit.mul {f g h: Pt→ ℝ} (fit: TripleFit X k l V T)
    (maps: ChainSix.Maps X k l V f g h (· * ·)) (nh: ∀ p∈ V,h p≠0) (hm: m∈ T) :
    f (mark k m) * g (mark l m) ∈
      insert ((∏ p∈ k,f p) * (∏ p∈ l,g p) / ∏ p∈ V,h p) (V.image h):= by
  obtain ⟨e,et,me⟩:= fit.2.2.2
  have s: (∏ u∈ T.erase e,(f (mark k u) * g (mark l u)))=∏ p∈ V,h p :=
    (prod_congr rfl fun u hu => fit.slot maps (mem_of_mem_erase hu) (me.2.2 _ hu)).trans
      (mark_prod me h)
  by_cases eq: m= e
  · subst m
    apply mem_insert.mpr
    left
    rw [← mark_prod fit.2.1,← mark_prod fit.2.2.1,← prod_mul_distrib,← mul_prod_erase _ _ et,s,
      mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr nh)]
  have v:= me.2.2 _ (mem_erase.mpr ⟨eq,hm⟩)
  exact mem_insert_of_mem (mem_image.mpr ⟨_,(mem_inter.mp (mark_mem v)).1,
    (fit.slot maps hm v).symm⟩)
end
end DisjointRows
end
section
namespace DisjointRows.Four
open Finset
open scoped Classical
noncomputable section
private abbrev H:= ℝ × ZMod 2
private abbrev Row:= Finset H
private def fan (a: H) (B C: Row):= C.filter fun c => -(a+c)∈ B
private def Rich (A B C: Row): Prop:= ∀ a∈ A,4≤ (fan a B C).card
variable {A B C : Row} {a b c d : H}
theorem Rich.flip (h: Rich A B C): Rich A C B:= by
  intro t ht
  refine (h t ht).trans (card_le_card_of_injOn (fun q => -(t+q)) ?_ ?_)
  · intro q hq
    obtain ⟨qc,u⟩:= mem_filter.mp hq
    exact mem_filter.mpr ⟨u,by simpa only [show -(t + -(t+q))= q by abel] using qc⟩
  intro x _ y _ e
  exact add_left_cancel (neg_injective e)
private def Pair (C: Row) (r: ℝ): Prop :=
  ∃ u∈ C,∃ v∈ C,u≠ v∧ u.1= r∧ v.1= r
theorem fibre_cap (C: Row) (r: ℝ): (C.filter (fun t => t.1= r)).card≤ 2:= by
  have inj: Set.InjOn (Prod.snd: H→ ZMod 2) ↑(C.filter (fun t => t.1= r)):= by
    intro u hu v hv e
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e
  have h:= card_le_univ ((C.filter (fun t => t.1= r)).image Prod.snd)
  rw [card_image_of_injOn inj,ZMod.card] at h
  exact h
theorem Pair.data {r: ℝ} (h: Pair C r) :
    (C.filter fun t => t.1= r).card=2 ∧
    (∑ t∈ C.filter (fun t => t.1= r),t.2)=1:= by
  obtain ⟨u,hu,v,hv,ne,f,g⟩:= h
  have e: {u,v}= C.filter (fun t => t.1= r) :=
    eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hu,f⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,g⟩))) (by rw [card_pair ne];exact fibre_cap C r)
  have ns: u.2≠ v.2:= fun z => ne (Prod.ext (f.trans g.symm) z)
  rw [← e,card_pair ne,sum_pair ne]
  exact ⟨rfl,(by decide: ∀ x y: ZMod 2,x≠ y→ x+y=1) _ _ ns⟩
theorem Pair.odd {r s t: ℝ} (h: Pair C r) (i: Pair C s) (j: Pair C t)
    (rs: r < s) (st: s < t) (cap: C.card≤ 6) :
    (∑ u∈ C,u.2)=1:= by
  let F:= fun z: ℝ => C.filter fun v => v.1= z
  have sep (x y: ℝ) (ne: x < y): Disjoint (F x) (F y) :=
    disjoint_left.mpr fun _ ux uy => ne.ne ((mem_filter.mp ux).2.symm.trans (mem_filter.mp uy).2)
  have d: Disjoint (F r∪ F s) (F t) :=
    disjoint_union_left.mpr ⟨sep r t (rs.trans st),sep s t st⟩
  have sz: (F r∪ F s∪ F t).card=6:= by
    rw [card_union_of_disjoint d,card_union_of_disjoint (sep _ _ rs)]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h.data.1 i.data.1) j.data.1
  have sub (z: ℝ): F z⊆ C:= filter_subset ..
  have eq:= eq_of_subset_of_card_le (union_subset (union_subset (sub r) (sub s)) (sub t))
    (cap.trans_eq sz.symm)
  rw [← eq,sum_union d,sum_union (sep _ _ rs)]
  unfold F
  rw [h.data.2,i.data.2,j.data.2]
  decide
theorem extremes (ra: Rich A B C) (rb: Rich B A C) (cap: C.card≤ 6)
    (ha: a∈ A) (aa: ∀ z∈ A,z.1≤ a.1)
    (hb: b∈ B) (bb: ∀ z∈ B,b.1≤ z.1) :
    Pair A a.1∧ Pair B b.1∧ Pair C (-(a.1+b.1)) ∧
      (∃ l∈ C,l.1 < -(a.1+b.1))∧ (∃ u∈ C,-(a.1+b.1) < u.1):= by
  let S:= fan a B C
  let T:= fan b A C
  let z:= -(a.1+b.1)
  have sc: S⊆ C:= filter_subset ..
  have tc: T⊆ C:= filter_subset ..
  have ns: 4≤ S.card:= ra a ha
  have nt: 4≤ T.card:= rb b hb
  have gap:= card_union_add_card_inter S T
  have bound:= (card_le_card (union_subset sc tc)).trans cap
  have small (q) (hq: q∈ S): q.1≤ z:= by
    have e:= bb _ (mem_filter.mp hq).2
    simp only [Prod.fst_neg,Prod.fst_add] at e
    unfold z
    linarith
  have big (q) (hq: q∈ T): z≤ q.1:= by
    have e:= aa _ (mem_filter.mp hq).2
    simp only [Prod.fst_neg,Prod.fst_add] at e
    unfold z
    linarith
  obtain ⟨u,hu,v,hv,ne⟩:= one_lt_card.mp (show 1 < (S∩ T).card by omega)
  obtain ⟨us,ut⟩:= mem_inter.mp hu
  obtain ⟨vs,vt⟩:= mem_inter.mp hv
  have zu:= (small _ us).antisymm (big _ ut)
  have zv:= (small _ vs).antisymm (big _ vt)
  have dist (y: H): -(y+u)≠-(y+v):= fun e => ne (add_left_cancel (neg_injective e))
  refine ⟨⟨_,(mem_filter.mp ut).2,_,(mem_filter.mp vt).2,dist b,?_,?_⟩,
    ⟨_,(mem_filter.mp us).2,_,(mem_filter.mp vs).2,dist a,?_,?_⟩,
    ⟨_,sc us,_,sc vs,ne,zu,zv⟩,?_,?_⟩
  · simp only [Prod.fst_neg,Prod.fst_add,zu,z]; ring
  · simp only [Prod.fst_neg,Prod.fst_add,zv,z]; ring
  · simp only [Prod.fst_neg,Prod.fst_add,zu,z]; ring
  · simp only [Prod.fst_neg,Prod.fst_add,zv,z]; ring
  · by_contra! lo
    have sub: S⊆ C.filter (fun x => x.1= z):= fun _ h =>
      mem_filter.mpr ⟨sc h,(small _ h).antisymm (lo _ (sc h))⟩
    have:= (card_le_card sub).trans (fibre_cap C z)
    omega
  · by_contra! hi
    have sub: T⊆ C.filter (fun x => x.1= z):= fun _ h =>
      mem_filter.mpr ⟨tc h,(hi _ (tc h)).antisymm (big _ h)⟩
    have:= (card_le_card sub).trans (fibre_cap C z)
    omega
theorem odd (ra: Rich A B C) (rb: Rich B C A) (rc: Rich C A B)
    (ca: A.card≤ 6) (cb: B.card≤ 6) (cc: C.card≤ 6)
    (na: A.Nonempty) (nb: B.Nonempty) (nc: C.Nonempty) :
    (∑ u∈ C,u.2)=1:= by
  obtain ⟨u,ua,um⟩:= exists_max_image A Prod.fst na
  obtain ⟨v,vb,vm⟩:= exists_min_image B Prod.fst nb
  obtain ⟨_,_,mid,⟨l,hl,lo⟩,⟨w,hw,hi⟩⟩:= extremes ra rb.flip cc ua um vb vm
  obtain ⟨x,xc,xm⟩:= exists_max_image C Prod.fst nc
  obtain ⟨y,yc,ym⟩:= exists_min_image C Prod.fst nc
  have low:= (extremes ra.flip rc cb ua um yc ym).2.1
  have high:= (extremes rc.flip rb ca xc xm vb vm).1
  exact low.odd mid high ((ym l hl).trans_lt lo) (hi.trans_le (xm w hw)) cc
end
end DisjointRows.Four
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
private structure Chart (X K J V A: N) (p q: Pt) where
  k: Pt→ (ℝ × ZMod 2)
  l: Pt→ (ℝ × ZMod 2)
  v: Pt→ (ℝ × ZMod 2)
  kinj: Set.InjOn k ↑K
  linj: Set.InjOn l ↑J
  vinj: Set.InjOn v ↑V
  kzero: ∀ a∈ K,k a=0↔ a∈ A
  lzero: ∀ a∈ J,l a=0↔ a∈ A
  vn: ∀ a∈ V,v a≠0
  tri: ∀ m,L X m→ ∀ a∈ K,a∈ m→ ∀ b∈ J,b∈ m→ ∀ c∈ V,c∈ m→ k a= l b + v c
  spare: ∀ m,L X m→ aligned X A p q m→ ∀ a∈ K,a∈ m→ ∀ b∈ J,b∈ m→ k a= l b
end DisjointRows
end
section
namespace DisjointRows.Coord
noncomputable section
private def bit (x: ℝ): ZMod 2:= if x < 0 then 1 else 0
theorem bit_mul {x y: ℝ} (hx: x≠0) (hy: y≠0) :
    bit (x*y)= bit x + bit y:= by
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · have h:= mul_pos_of_neg_of_neg hx hy
    simp only [bit,if_neg h.not_gt,if_pos hx,if_pos hy]
    decide
  · have h:= mul_neg_of_neg_of_pos hx hy
    simp [bit,h,hx,hy.not_gt]
  · have h:= mul_neg_of_pos_of_neg hx hy
    simp [bit,h,hx.not_gt,hy]
  · have h:= mul_pos hx hy
    simp [bit,h.not_gt,hx.not_gt,hy.not_gt]
private def encode (g t: ℝ): ℝ × ZMod 2 :=
  if g=0 then (t,0) else (Real.log |1 + g*t|,bit (1 + g*t))
theorem encode_zero (g: ℝ): encode g 0=0:= by
  by_cases h: g=0
  · simp [encode,h]
  · simp [encode,h,bit]
theorem encode_add {g u d w: ℝ} (hd: 1 + g*d≠0) (hw: 1 + g*w≠0)
    (h: u= d + w + g*d*w): encode g u= encode g d + encode g w:= by
  by_cases hg: g=0
  · subst g
    simp [encode,h,Prod.mk_add_mk]
  have hh: 1 + g*u=(1 + g*d)*(1 + g*w):= by rw [h]; ring
  simp only [encode,if_neg hg,hh,abs_mul,Real.log_mul (abs_ne_zero.mpr hd)
    (abs_ne_zero.mpr hw),bit_mul hd hw,Prod.mk_add_mk]
theorem encode_inj {g u v: ℝ} (hu: 1 + g*u≠0) (hv: 1 + g*v≠0)
    (h: encode g u= encode g v): u= v:= by
  by_cases hg: g=0
  · simpa [encode,hg] using h
  simp only [encode,if_neg hg,Prod.mk.injEq] at h
  have a:= Real.log_injOn_pos (show |1 + g*u|∈ Set.Ioi 0 from abs_pos.mpr hu)
    (show |1 + g*v|∈ Set.Ioi 0 from abs_pos.mpr hv) h.1
  apply mul_left_cancel₀ hg
  have b:= h.2
  rcases lt_or_gt_of_ne hu with h1|h1 <;> rcases lt_or_gt_of_ne hv with h2|h2
  · rw [abs_of_neg h1,abs_of_neg h2] at a
    linarith
  · simp [bit,h1,h2.not_gt] at b
  · simp [bit,h1.not_gt,h2] at b
  · rw [abs_of_pos h1,abs_of_pos h2] at a
    linarith
theorem encode_eq_zero {g u: ℝ} (hu: 1 + g*u≠0): encode g u=0↔ u=0 :=
  ⟨fun h => encode_inj hu (by simp) (h.trans (encode_zero g).symm),
   fun h => h.symm ▸ encode_zero g⟩
end
end DisjointRows.Coord
end
section
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {X A B C A₀ B₀ : N} {f g h : Pt → H} {D : Finset F} {T : F}
private def Law (X A B C: N) (f g h: Pt→ H): Prop :=
  ∀ a∈ A,∀ b∈ B,∀ c∈ C,∀ m,L X m→ a∈ m→ b∈ m→ c∈ m→ f a + g b + h c=0
theorem Law.turn (e: Law X A B C f g h): Law X B C A g h f:= by
  intro b hb c hc a ha m hm bm cm am
  rw [add_comm,← add_assoc]
  exact e a ha b hb c hc m hm am bm cm
private def signed (x: ℝ): H:= Coord.encode 1 (x-1)
theorem signed_mul {x y: ℝ} (xn: x≠0) (yn: y≠0) :
    signed (x*y)= signed x + signed y:= by
  unfold signed
  exact Coord.encode_add (by simpa using xn) (by simpa using yn) (by ring)
theorem signed_inj {x y: ℝ} (xn: x≠0) (yn: y≠0) (eq: signed x= signed y): x= y:= by
  have k: x - 1= y - 1:= Coord.encode_inj (g:=1) (by simpa using xn) (by simpa using yn) eq
  linarith
theorem laws (na: A.Nonempty) (nb: B.Nonempty) (nc: C.Nonempty)
    (sa: A⊆ A₀) (sb: B⊆ B₀)
    (la: L X A₀) (lb: L X B₀) (lc: L X C)
    (ab: Disjoint A₀ B₀) (ac: Disjoint A₀ C) (bc: Disjoint B₀ C) :
    ∃ f g h: Pt→ H,Set.InjOn f ↑A∧ Set.InjOn g ↑B∧ Set.InjOn h ↑C∧ Law X A B C f g h:= by
  rcases ChainSix.charts na nb nc sa sb la lb lc ab ac bc with
    ⟨u,v,w,ui,vi,wi,maps⟩ | ⟨u,v,w,⟨ui,vi,wi,maps⟩,un,vn,wn⟩
  · refine ⟨fun a => (u a,0),fun b => (v b,0),fun c => -(w c,(0: ZMod 2)),
      fun _ ha _ hb e => ui ha hb (congrArg Prod.fst e),
      fun _ ha _ hb e => vi ha hb (congrArg Prod.fst e),
      fun _ ha _ hb e => wi ha hb (congrArg Prod.fst (neg_injective e)),?_⟩
    intro a ha b hb c hc m hm am bm cm
    have t: u a + v b= w c:= maps a ha b hb c hc m hm am bm cm
    simp [Prod.mk_add_mk,t]
  refine ⟨fun a => signed (u a),fun b => signed (v b),fun c => -signed (w c),
    fun _ ha _ hb e => ui ha hb (signed_inj (un _ ha) (un _ hb) e),
    fun _ ha _ hb e => vi ha hb (signed_inj (vn _ ha) (vn _ hb) e),
    fun _ ha _ hb e => wi ha hb (signed_inj (wn _ ha) (wn _ hb) (neg_injective e)),?_⟩
  intro a ha b hb c hc m hm am bm cm
  have t: u a * v b= w c:= maps a ha b hb c hc m hm am bm cm
  change signed (u a) + signed (v b) + -signed (w c)=0
  rw [← t,signed_mul (un _ ha) (vn _ hb),add_neg_cancel]
private def Rows (X A B C: N) (D: Finset F) :=
  ∀ T∈ D,(∀ m∈ T,L X m)∧ Matches T A∧ Matches T B∧ Matches T C
theorem Rows.turn (r: Rows X A B C D): Rows X B C A D:= by
  intro T ht
  obtain ⟨m,a,b,c⟩:= r T ht
  exact ⟨m,b,c,a⟩
theorem rich (n: D.card=4)
    (dis: ∀ T∈ D,∀ T'∈ D,T≠ T'→ Disjoint T T')
    (r: Rows X A B C D) (e: Law X A B C f g h) (ac: Disjoint A C)
    (hi: Set.InjOn h ↑C): Rich (A.image f) (B.image g) (C.image h):= by
  intro z hz
  obtain ⟨a,ha,rfl⟩:= mem_image.mp hz
  have ex: ∀ T∈ D,∃ m∈ T,a∈ m:= by
    intro T ht
    exact mem_biUnion.mp ((r T ht).2.1.1 ha)
  choose! m mt am using ex
  have cc (T) (ht: T∈ D): mark C (m T)∈ C∩ m T :=
    mark_mem ((r T ht).2.2.2.2.2 _ (mt T ht))
  rw [← n]
  refine card_le_card_of_injOn (fun T => h (mark C (m T))) ?_ ?_
  · intro T ht
    obtain ⟨lm,_,bt,_⟩:= r T ht
    obtain ⟨hb,bm⟩:= mem_inter.mp (mark_mem (bt.2.2 _ (mt T ht)))
    obtain ⟨hc,cm⟩:= mem_inter.mp (cc T ht)
    have slot:= e a ha _ hb _ hc _ (lm _ (mt T ht)) (am T ht) bm cm
    refine mem_filter.mpr ⟨mem_image_of_mem h hc,mem_image.mpr ⟨_,hb,?_⟩⟩
    exact eq_neg_of_add_eq_zero_left (by rw [add_left_comm,← add_assoc]; exact slot)
  intro T ht U hu eq
  obtain ⟨ct,tm⟩:= mem_inter.mp (cc T ht)
  obtain ⟨cu,um⟩:= mem_inter.mp (cc U hu)
  have same:= hi ct cu eq
  by_contra tu
  have ne: m T≠ m U:= fun z => disjoint_left.mp (dis T ht U hu tu) (mt T ht) (z.symm ▸ mt U hu)
  have samept:= card_le_one.mp (((r T ht).1 _ (mt T ht)).meet ((r U hu).1 _ (mt U hu)) ne)
    _ (mem_inter.mpr ⟨am T ht,am U hu⟩) _ (mem_inter.mpr ⟨tm,same.symm ▸ um⟩)
  exact disjoint_left.mp ac ha (samept.symm ▸ ct)
end Four
open Four
end
end DisjointRows
end
section
namespace DisjointRows.Four
open Finset
open scoped Classical
noncomputable section
variable {A B C : Row}
theorem capacity (ra: Rich A B C) (rb: Rich B A C)
    (na: A.Nonempty) (nb: B.Nonempty): 6≤ C.card:= by
  obtain ⟨a,ha,aa⟩:= exists_max_image A Prod.fst na
  obtain ⟨b,hb,bb⟩:= exists_min_image B Prod.fst nb
  let S:= fan a B C
  let T:= fan b A C
  have sc: S⊆ C:= filter_subset ..
  have tc: T⊆ C:= filter_subset ..
  have ns: 4≤ S.card:= ra a ha
  have nt: 4≤ T.card:= rb b hb
  have gap:= card_union_add_card_inter S T
  have bound:= card_le_card (union_subset sc tc)
  have low: S∩ T⊆ C.filter (fun v => v.1=-(a.1 + b.1)):= by
    intro v hv
    obtain ⟨vs,vt⟩:= mem_inter.mp hv
    have u: b.1≤ (-(a+v)).1:= bb _ (mem_filter.mp vs).2
    have w: (-(b+v)).1≤ a.1:= aa _ (mem_filter.mp vt).2
    refine mem_filter.mpr ⟨sc vs,?_⟩
    simp only [Prod.fst_neg,Prod.fst_add] at u w
    linarith
  have hi:= (card_le_card low).trans (fibre_cap C _)
  omega
variable {α β : Type} {D : Finset β} {slots : β → Finset α} {x y z : α → H}
private def Multiple (D: Finset β) (slots: β→ Finset α) (x y z: α→ H) (A B C: Row): Prop :=
  (∀ i∈ D,(slots i).image x= A∧ (slots i).image y= B∧ (slots i).image z= C ∧
    ∀ a∈ slots i,x a + y a + z a=0) ∧
  ∀ i∈ D,∀ j∈ D,∀ a∈ slots i,∀ b∈ slots j,
    x a= x b→ y a= y b→ z a= z b→ i= j
theorem Multiple.turn (s: Multiple D slots x y z A B C): Multiple D slots y z x B C A:= by
  refine ⟨?_,fun i hi j hj a ha b hb ey ez ex => s.2 i hi j hj a ha b hb ex ey ez⟩
  intro i hi
  obtain ⟨a,b,c,h⟩:= s.1 i hi
  refine ⟨b,c,a,fun t ht => ?_⟩
  rw [add_comm,← add_assoc]
  exact h t ht
variable [Nonempty α]
theorem Multiple.rich (s: Multiple D slots x y z A B C) (n: D.card=4): Rich A B C:= by
  intro a ha
  have ex: ∀ i∈ D,∃ b∈ slots i,x b= a:= by
    intro i hi
    exact mem_image.mp ((s.1 i hi).1.symm ▸ ha: a∈(slots i).image x)
  choose! f hf eq using ex
  rw [← n]
  refine card_le_card_of_injOn (fun i => z (f i)) ?_ ?_
  · intro i hi
    obtain ⟨_,b,c,h⟩:= s.1 i hi
    have e: -(a+z (f i))= y (f i) :=
      (eq_neg_of_add_eq_zero_left (by rw [add_left_comm,← add_assoc,← eq i hi]; exact h _ (hf i hi))).symm
    exact mem_filter.mpr ⟨c ▸ mem_image_of_mem z (hf i hi),e.symm ▸ b ▸ mem_image_of_mem y (hf i hi)⟩
  intro i hi j hj e
  have ex:= (eq i hi).trans (eq j hj).symm
  refine s.2 i hi j hj _ (hf i hi) _ (hf j hj) ex ?_ e
  have t:= (s.1 i hi).2.2.2 _ (hf i hi)
  rw [ex,show z (f i)= z (f j) from e] at t
  exact add_left_cancel (add_right_cancel (t.trans ((s.1 j hj).2.2.2 _ (hf j hj)).symm))
theorem Multiple.impossible (s: Multiple D slots x y z A B C) (n: D.card=4)
    (six: ∀ i∈ D,(slots i).card=6): False:= by
  obtain ⟨i,hi⟩:= card_pos.mp (show 0 < D.card by omega)
  obtain ⟨a,b,c,h⟩:= s.1 i hi
  have m:= six i hi
  have ne:= card_pos.mp (show 0 < (slots i).card by omega)
  have na: A.Nonempty:= a ▸ ne.image x
  have nb: B.Nonempty:= b ▸ ne.image y
  have nc: C.Nonempty:= c ▸ ne.image z
  have ra:= s.rich n
  have rb:= s.turn.rich n
  have rc:= s.turn.turn.rich n
  have ca: A.card≤ 6:= by rw [← a]; exact card_image_le.trans m.le
  have cb: B.card≤ 6:= by rw [← b]; exact card_image_le.trans m.le
  have cc: C.card≤ 6:= by rw [← c]; exact card_image_le.trans m.le
  have sa:= odd rb rc ra cb cc ca nb nc na
  have sb:= odd rc ra rb cc ca cb nc na nb
  have sc:= odd ra rb rc ca cb cc na nb nc
  have sum (f: α→ H) (Y: Row) (e: (slots i).image f= Y)
      (low: 6≤ Y.card) (odd: (∑ t∈ Y,t.2)=1) :
      (∑ w∈ slots i,(f w).2)=1:= by
    have inj: Set.InjOn f ↑(slots i):= card_image_iff.mp
      (card_image_le.antisymm (by rw [e,m];exact low))
    rw [← e,sum_image inj] at odd
    exact odd
  have t: (∑ w∈ slots i,((x w).2 + (y w).2 + (z w).2))=0 :=
    sum_eq_zero fun w hw => congrArg Prod.snd (h w hw)
  rw [sum_add_distrib,sum_add_distrib,
    sum x A a (capacity rb rc.flip nb nc) sa,
    sum y B b (capacity rc ra.flip nc na) sb,
    sum z C c (capacity ra rb.flip na nb) sc] at t
  exact (by decide: ¬ ((1:ZMod 2)+1+1=0)) t
end
end DisjointRows.Four
end
section
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {X A B C : N} {f g h : Pt → H} {D : Finset F} {T : F} {e : N}
private def readAt (A: N) (f: Pt→ H) (m: N): H:= f (mark A m)
theorem map_match (ma: Matches T A) (f: Pt→ H) :
    T.val.map (readAt A f)= A.val.map f:= by
  obtain ⟨im,inj⟩:= mark_all ma
  have e:= (image_val_of_injOn inj).symm.trans (congrArg Finset.val im)
  rw [← e,Multiset.map_map]
  rfl
theorem sum_match (ma: Matches T A) (f: Pt→ H) :
    (∑ m∈ T,readAt A f m)=∑ a∈ A,f a:= by
  obtain ⟨im,inj⟩:= mark_all ma
  exact (sum_image inj (f:= f)).symm.trans (congrArg (fun S => ∑ a∈ S,f a) im)
theorem peel (te: e∈ T) (z: N→ H) :
    z e ::ₘ ((T.erase e).val.map z)= T.val.map z:= by
  rw [← Multiset.map_cons,erase_val,Multiset.cons_erase te]
theorem same_image {S: F} (te: e∈ T) (se: e∈ S) {z: N→ H}
    (eq: T.val.map z= S.val.map z): (T.erase e).image z=(S.erase e).image z:= by
  have r:= (peel te z).trans (eq.trans (peel se z).symm)
  apply eq_of_veq
  rw [image_val,image_val,(Multiset.cons_inj_right _).mp r]
theorem missing (ft: TripleFit X A B C T) (law: Law X A B C f g h) :
    T.val.map (fun m => -(readAt A f m + readAt B g m)) =
      (-(∑ a∈ A,f a) - (∑ b∈ B,g b) - (∑ c∈ C,h c)) ::ₘ C.val.map h:= by
  obtain ⟨lt,ma,mb,s,st,mc⟩:= ft
  let z:= fun m => -(readAt A f m + readAt B g m)
  have known (m) (hm: m∈ T.erase s): z m= readAt C h m:= by
    have mt:= mem_of_mem_erase hm
    obtain ⟨aa,am⟩:= mem_inter.mp (mark_mem (ma.2.2 _ mt))
    obtain ⟨bb,bm⟩:= mem_inter.mp (mark_mem (mb.2.2 _ mt))
    obtain ⟨cc,cm⟩:= mem_inter.mp (mark_mem (mc.2.2 _ hm))
    exact (eq_neg_of_add_eq_zero_right (law _ aa _ bb _ cc m (lt m mt) am bm cm)).symm
  have all: (∑ m∈ T,z m)=-(∑ a∈ A,f a) - (∑ b∈ B,g b):= by
    unfold z
    rw [sum_neg_distrib,sum_add_distrib,sum_match ma f,sum_match mb g]
    abel
  have card: (∑ m∈ T.erase s,z m)=∑ c∈ C,h c :=
    (sum_congr rfl known).trans (sum_match mc h)
  rw [← add_sum_erase T z st,card] at all
  have v:= eq_sub_of_add_eq all
  have rem: (T.erase s).val.map z= C.val.map h :=
    (Multiset.map_congr rfl known).trans (map_match mc h)
  rw [← peel st z,v,rem]
theorem separate (ks: Disjoint A B) (fi: Set.InjOn f ↑A) (gi: Set.InjOn g ↑B)
    {S: F} (ft: TripleFit X A B C T) (fs: TripleFit X A B C S)
    {m n: N} (mt: m∈ T) (ns: n∈ S) (eq: readAt A f m= readAt A f n)
    (eq': readAt B g m= readAt B g n): m= n:= by
  obtain ⟨am,mm⟩:= mem_inter.mp (mark_mem (ft.2.1.2.2 _ mt))
  obtain ⟨bm,bmm⟩:= mem_inter.mp (mark_mem (ft.2.2.1.2.2 _ mt))
  obtain ⟨an,nn⟩:= mem_inter.mp (mark_mem (fs.2.1.2.2 _ ns))
  obtain ⟨bn,bnn⟩:= mem_inter.mp (mark_mem (fs.2.2.1.2.2 _ ns))
  have u:= fi am an eq
  have v:= gi bm bn eq'
  by_contra ne
  have h:= card_le_one.mp ((ft.1 _ mt).meet (fs.1 _ ns) ne)
    _ (mem_inter.mpr ⟨mm,u.symm ▸ nn⟩) _ (mem_inter.mpr ⟨bmm,v.symm ▸ bnn⟩)
  exact disjoint_left.mp ks am (h.symm ▸ bm)
end Four
open Four
theorem no_four_erase (X k l V e: N) (D: Finset F)
    (lk: L X k) (ll: L X l) (lv: L X V)
    (kl: Disjoint k l) (kv: Disjoint k V) (lv': Disjoint l V)
    (nk: k.card=7) (nl: l.card=7) (nv: V.card=6) (n: D.card=4)
    (r: ∀ T∈ D,TripleFit X k l V T∧ e∈ T)
    (dis: ∀ T∈ D,∀ T'∈ D,T≠ T'→ Disjoint (T.erase e) (T'.erase e)): False:= by
  obtain ⟨T,ht⟩:= card_pos.mp (show 0 < D.card by omega)
  obtain ⟨ft,et⟩:= r T ht
  obtain ⟨f,g,h,fi,gi,_,law⟩:= laws (card_pos.mp (by omega: 0 < k.card))
    (card_pos.mp (by omega: 0 < l.card)) (card_pos.mp (by omega: 0 < V.card))
    (Subset.refl _) (Subset.refl _) lk ll lv kl kv lv'
  let a:= readAt k f
  let b:= readAt l g
  let c:= fun m => -(a m + b m)
  let rem:= fun U: F => U.erase e
  have six (U) (hu: U∈ D): (rem U).card=6:= by
    obtain ⟨fu,eu⟩:= r U hu
    unfold rem
    rw [card_erase_of_mem eu,fu.2.1.2.1,nk]
  have bundle: Multiple D rem a b c ((rem T).image a) ((rem T).image b) ((rem T).image c):= by
    refine ⟨?_,?_⟩
    · intro U hu
      obtain ⟨fu,eu⟩:= r U hu
      refine ⟨same_image eu et ((map_match fu.2.1 f).trans (map_match ft.2.1 f).symm),
        same_image eu et ((map_match fu.2.2.1 g).trans (map_match ft.2.2.1 g).symm),
        same_image eu et ((missing fu law).trans (missing ft law).symm),?_⟩
      exact fun _ _ => add_neg_cancel _
    intro U hu P hp m hm q hq eq1 eq2 _
    have w:= separate kl fi gi (r _ hu).1 (r _ hp).1 (mem_of_mem_erase hm) (mem_of_mem_erase hq)
      eq1 eq2
    by_contra ne
    exact disjoint_left.mp (dis _ hu _ hp ne) hm (w.symm ▸ hq)
  exact bundle.impossible n six
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
variable {D : F}
private def fanD (D: F) (p: Pt):= D.filter fun m => p∈ m
theorem edge_bound {A' B': F} {C: Finset ℝ} (w: N→ ℝ) (u: ℝ)
    (a: Set.InjOn w ↑A') (b: Set.InjOn w ↑B')
    (h: ∀ m∈ A'∪ B',w m∈ C)
    (cut: ∀ m∈ A',∀ n∈ B',w m= w n→ |w m|=|u|) :
    A'.card + B'.card≤ C.card + 2:= by
  have hi: A'.image w∩ B'.image w⊆{u,-u}:= by
    intro t ht
    obtain ⟨ta,tb⟩:= mem_inter.mp ht
    obtain ⟨m,hm,rfl⟩:= mem_image.mp ta
    obtain ⟨n,hn,e⟩:= mem_image.mp tb
    rw [mem_insert,mem_singleton]
    exact abs_eq_abs.mp (cut m hm n hn e.symm)
  have hc: A'.image w∪ B'.image w⊆ C:= by rw [← image_union]; exact image_subset_iff.mpr h
  have lc:= card_le_card hc
  have li:= (card_le_card hi).trans (card_insert_le ..)
  rw [card_singleton] at li
  have t:= card_union_add_card_inter (A'.image w) (B'.image w)
  rw [card_image_of_injOn a,card_image_of_injOn b] at t
  omega
theorem mark_inj (ds: Disjoint k l) (dl: ∀ m∈ D,L X m)
    (ones: ∀ m∈ D,(l∩ m).card=1) (hp: p∈ k)
    {f: Pt→ ℝ} (inj: Set.InjOn f ↑l) :
    Set.InjOn (fun m => f (mark l m)) ↑(fanD D p):= by
  intro m hm n hn e
  obtain ⟨md,pm⟩:= mem_filter.mp hm
  obtain ⟨nd,pn⟩:= mem_filter.mp hn
  obtain ⟨ml,mm⟩:= mem_inter.mp (mark_mem (ones _ md))
  obtain ⟨nl,nn⟩:= mem_inter.mp (mark_mem (ones _ nd))
  have eq:= inj ml nl e
  by_contra ne
  have h:= card_le_one.mp ((dl m md).meet (dl n nd) ne) _
    (mem_inter.mpr ⟨mm,eq.symm ▸ nn⟩) _ (mem_inter.mpr ⟨pm,pn⟩)
  exact disjoint_left.mp ds hp (h ▸ ml)
private structure Slab (X k l V: N) (D: F): Prop where
  lk: L X k
  ll: L X l
  lv: L X V
  kl: Disjoint k l
  kv: Disjoint k V
  lv': Disjoint l V
  nk: k.card=7
  nl: l.card=7
  nv: V.card=6
  active: ∀ m∈ D,∃ T,TripleFit X k l V T∧ m∈ T
namespace Slab
variable (d : Slab X k l V D)
include d
theorem line (hm: m∈ D): L X m:= by
  obtain ⟨_,fit,t⟩:= d.active _ hm
  exact fit.1 m t
theorem k1 (m) (hm: m∈ D): (k∩ m).card=1:= by
  obtain ⟨_,fit,t⟩:= d.active _ hm
  exact fit.2.1.2.2 m t
theorem l1 (m) (hm: m∈ D): (l∩ m).card=1:= by
  obtain ⟨_,fit,t⟩:= d.active _ hm
  exact fit.2.2.1.2.2 m t
theorem ke: k.Nonempty:= card_pos.mp (by rw [d.nk];decide)
theorem le': l.Nonempty:= card_pos.mp (by rw [d.nl];decide)
theorem ve: V.Nonempty:= card_pos.mp (by rw [d.nv];decide)
theorem ends_add {f g h: Pt→ ℝ} (mp: ChainSix.Maps X k l V f g h (· + ·))
    (hk: p∈ k) (hl: q∈ l) (lo: ∀ a∈ k,f p≤ f a) (hi: ∀ b∈ l,g b≤ g q) :
    (fanD D p).card + (fanD D q).card≤ 9:= by
  let w:= fun m => f (mark k m) + g (mark l m)
  let C:= insert ((∑ a∈ k,f a) + (∑ a∈ l,g a) - ∑ a∈ V,h a) (V.image h)
  have small: C.card + 2≤ 9:= by
    have e: C.card≤ (V.image h).card + 1:= card_insert_le ..
    have t: (V.image h).card≤ 6:= card_image_le.trans d.nv.le
    omega
  have a (m) (hm: m∈ fanD D p): w m= f p + g (mark l m):= by
    unfold w
    rw [mark_eq (d.k1 _ (mem_filter.mp hm).1) hk (mem_filter.mp hm).2]
  have b (m) (hm: m∈ fanD D q): w m= f (mark k m) + g q:= by
    unfold w
    rw [mark_eq (d.l1 _ (mem_filter.mp hm).1) hl (mem_filter.mp hm).2]
  refine (edge_bound w (f p + g q) ?_ ?_ ?_ ?_).trans small
  · intro m hm n hn e
    rw [a m hm,a n hn] at e
    exact mark_inj d.kl (fun _ r => d.line r) d.l1 hk mp.2.1 hm hn (add_left_cancel e)
  · intro m hm n hn e
    rw [b m hm,b n hn] at e
    exact mark_inj d.kl.symm (fun _ r => d.line r) d.k1 hl mp.1 hm hn (add_right_cancel e)
  · intro m hm
    have md: m∈ D:= (mem_union.mp hm).elim (fun u => (mem_filter.mp u).1) (fun u => (mem_filter.mp u).1)
    obtain ⟨_,fit,t⟩:= d.active _ md
    exact fit.add mp t
  intro m hm n hn e
  have u:= hi _ (mem_inter.mp (mark_mem (d.l1 _ (mem_filter.mp hm).1))).1
  have v:= lo _ (mem_inter.mp (mark_mem (d.k1 _ (mem_filter.mp hn).1))).1
  rw [a _ hm,b _ hn] at e
  exact congrArg abs (by rw [a _ hm]; linarith: w m= f p + g q)
theorem ends_mul {f g h: Pt→ ℝ} (mp: ChainSix.Maps X k l V f g h (· * ·))
    (nf: ∀ a∈ k,f a≠0) (ng: ∀ b∈ l,g b≠0) (nh: ∀ c∈ V,h c≠0)
    (hk: p∈ k) (hl: q∈ l) (lo: ∀ a∈ k,|f p|≤ |f a|) (hi: ∀ b∈ l,|g b|≤ |g q|) :
    (fanD D p).card + (fanD D q).card≤ 9:= by
  let w:= fun m => f (mark k m) * g (mark l m)
  let C:= insert ((∏ a∈ k,f a) * (∏ a∈ l,g a) / ∏ a∈ V,h a) (V.image h)
  have small: C.card + 2≤ 9:= by
    have e: C.card≤ (V.image h).card + 1:= card_insert_le ..
    have t: (V.image h).card≤ 6:= card_image_le.trans d.nv.le
    omega
  have a (m) (hm: m∈ fanD D p): w m= f p * g (mark l m):= by
    unfold w
    rw [mark_eq (d.k1 _ (mem_filter.mp hm).1) hk (mem_filter.mp hm).2]
  have b (m) (hm: m∈ fanD D q): w m= f (mark k m) * g q:= by
    unfold w
    rw [mark_eq (d.l1 _ (mem_filter.mp hm).1) hl (mem_filter.mp hm).2]
  refine (edge_bound w (f p * g q) ?_ ?_ ?_ ?_).trans small
  · intro m hm n hn e
    rw [a m hm,a n hn] at e
    exact mark_inj d.kl (fun _ r => d.line r) d.l1 hk mp.2.1 hm hn (mul_left_cancel₀ (nf _ hk) e)
  · intro m hm n hn e
    rw [b m hm,b n hn] at e
    exact mark_inj d.kl.symm (fun _ r => d.line r) d.k1 hl mp.1 hm hn (mul_right_cancel₀ (ng _ hl) e)
  · intro m hm
    have md: m∈ D:= (mem_union.mp hm).elim (fun u => (mem_filter.mp u).1) (fun u => (mem_filter.mp u).1)
    obtain ⟨_,fit,t⟩:= d.active _ md
    exact fit.mul mp nh t
  intro m hm n hn e
  have u:= hi _ (mem_inter.mp (mark_mem (d.l1 _ (mem_filter.mp hm).1))).1
  have v:= lo _ (mem_inter.mp (mark_mem (d.k1 _ (mem_filter.mp hn).1))).1
  apply le_antisymm
  · rw [a _ hm,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left u (abs_nonneg _)
  rw [e,b _ hn,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right v (abs_nonneg _)
theorem ends: ∃ p∈ k,∃ q∈ l,(fanD D p).card + (fanD D q).card≤ 9:= by
  rcases ChainSix.charts (X:= X) d.ke d.le' d.ve Subset.rfl Subset.rfl d.lk d.ll d.lv d.kl d.kv d.lv' with
    ⟨f,g,h,mp⟩ | ⟨f,g,h,mp,nf,ng,nh⟩
  · obtain ⟨p,hp,a⟩:= exists_min_image k f d.ke
    obtain ⟨q,hq,b⟩:= exists_max_image l g d.le'
    exact ⟨p,hp,q,hq,d.ends_add mp hp hq a b⟩
  obtain ⟨p,hp,a⟩:= exists_min_image k (fun i => |f i|) d.ke
  obtain ⟨q,hq,b⟩:= exists_max_image l (fun i => |g i|) d.le'
  exact ⟨p,hp,q,hq,d.ends_mul mp nf ng nh hp hq a b⟩
end Slab
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
private def who (X A m: N):= A.filter fun y => ∃ T,Cov X y T∧ m∈ T
theorem mem_who: y∈ who X A m↔ y∈ A∧ ∃ T,Cov X y T∧ m∈ T:= mem_filter
theorem who_union (X A B m: N): who X (A∪ B) m= who X A m∪ who X B m:= filter_union ..
theorem who_disjoint (X m: N) (h: Disjoint A B): Disjoint (who X A m) (who X B m) :=
  h.mono (filter_subset _ _) (filter_subset _ _)
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem slab (hk: k∈ S∩ R) (hl: l∈ S∩ R) (ne: k≠ l) :
    Slab X k l V (active X (A∪ B)):= by
  have dis:= (d.big hk).2.mono_right
    (show l⊆ U ((S∩ R).erase k) from fun _ e => memU (mem_erase.mpr ⟨ne.symm,hl⟩) e)
  refine ⟨d.line (mem_inter.mp hk).2,d.line (mem_inter.mp hl).2,d.line (mem_sdiff.mp d.v).1,
    dis,d.dv.symm.mono_left (fun _ e => memU hk e),d.dv.symm.mono_left (fun _ e => memU hl e),
    (d.big hk).1,(d.big hl).1,d.v6,?_⟩
  intro m hm
  obtain ⟨y,hy,T,ct,mt⟩:= mem_active.mp hm
  exact ⟨T,d.fit hk hl hy ct,mt⟩
theorem low_column: ∃ p∈ U (S∩ R),(fanD (active X (A∪ B)) p).card≤ 4:= by
  obtain ⟨k,l,ne,eq⟩:= card_eq_two.mp d.two
  have hk: k∈ S∩ R:= by simp [eq]
  have hl: l∈ S∩ R:= by simp [eq]
  obtain ⟨p,hp,q,hq,n⟩:= (d.slab hk hl ne).ends
  by_cases e: (fanD (active X (A∪ B)) p).card≤ 4
  · exact ⟨p,memU hk hp,e⟩
  exact ⟨q,memU hl hq,by omega⟩
theorem boundA (hm: m∈ active X (A∪ B)) :
    (who X A m).card≤ (m∩ M X R).card + 1:= by
  obtain ⟨k,l,ne,eq⟩:= card_eq_two.mp d.two
  have hk: k∈ S∩ R:= by simp [eq]
  have hl: l∈ S∩ R:= by simp [eq]
  have slab':= d.slab hk hl ne
  have two: 2≤ m.card:= by
    obtain ⟨i,j⟩:= mem_inter.mp (mark_mem (slab'.k1 _ hm))
    obtain ⟨u,w⟩:= mem_inter.mp (mark_mem (slab'.l1 _ hm))
    exact one_lt_card.mpr ⟨_,j,_,w,fun e => disjoint_left.mp slab'.kl i (e.symm ▸ u)⟩
  have off: m∉ R:= by
    obtain ⟨y,hy,T,ct,mt⟩:= mem_active.mp hm
    exact disjoint_left.mp (d.split hy ct).2 mt
  have b:= (d.bound R d.hr A (mem_sdiff.mp d.a).1 m (slab'.line hm) off two).1
  change 4≤ _ + ((Own R A).filter _).card at b
  rw [d.ownA] at b
  have e:= card_filter_add_card_filter_not (s:= A) (fun y => ∃ T,Cov X y T∧ m∈ T)
  push Not at e
  rw [d.a5] at e
  unfold who
  omega
theorem hits_at (hp: p∈ U (S∩ R)) (hy: y∈ A∪ B) :
    ∃ m∈ fanD (active X (A∪ B)) p,y∈ who X (A∪ B) m:= by
  obtain ⟨T,ct⟩: ∃ T,Cov X y T:= (mem_union.mp hy).elim d.cov d.swap.cov
  have px:= d.node (biUnion_subset_biUnion_of_subset_left id inter_subset_right hp)
  have py: p≠ y:= fun e => (d.as_off hy).2 (mem_union_right _ (e ▸ hp))
  have pt: p∈ U T:= ct.2.2.symm ▸ mem_erase.mpr ⟨py,px⟩
  obtain ⟨m,hm,pm⟩:= mem_biUnion.mp pt
  exact ⟨m,mem_filter.mpr ⟨mem_active.mpr ⟨_,hy,T,ct,hm⟩,pm⟩,mem_who.mpr ⟨hy,T,ct,hm⟩⟩
theorem heavy (hp: p∈ U (S∩ R)) (few: (fanD (active X (A∪ B)) p).card≤ 4) :
    ∃ m∈ fanD (active X (A∪ B)) p,3≤ (who X A m).card + (who X B m).card:= by
  let D:= fanD (active X (A∪ B)) p
  have sub: A∪ B⊆ D.biUnion (who X (A∪ B)):= fun _ h => mem_biUnion.mpr (d.hits_at hp h)
  by_contra! no
  have le: (A∪ B).card≤ ∑ _m∈ D,2:= by
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun m hm => ?_))
    rw [who_union,card_union_of_disjoint (who_disjoint X m d.dab)]
    exact Nat.le_of_lt_succ (no _ hm)
  rw [sum_const,smul_eq_mul,card_union_of_disjoint d.dab,d.a5,d.b5] at le
  change D.card≤ 4 at few
  omega
theorem hitA (hm: 2≤ (who X A m).card) :
    ¬ Disjoint m A∧ ¬ Disjoint m (M X R):= by
  obtain ⟨y,hy,z,hz,ne⟩:= one_lt_card.mp hm
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp hy
  obtain ⟨za,T',cz,mt'⟩:= mem_who.mp hz
  have h:= d.shared_AA d.v d.xv d.a d.av (d.gridA.symm ▸ ya) (d.gridA.symm ▸ za) ne cy cz
    (mem_inter.mpr ⟨mt,mt'⟩) (disjoint_left.mp (d.off ya cy) mt)
  rwa [d.gridA] at h
theorem mixed (ha: 0 < (who X A m).card) (hb: 0 < (who X B m).card) :
    ¬ Disjoint m A∧ ¬ Disjoint m B:= by
  obtain ⟨y,hy⟩:= card_pos.mp ha
  obtain ⟨z,hz⟩:= card_pos.mp hb
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp hy
  obtain ⟨zb,T',cz,mt'⟩:= mem_who.mp hz
  have h:= d.shared_AB d.v d.xv d.a d.b d.ab d.av d.bv (d.gridA.symm ▸ ya)
    (d.swap.gridA.symm ▸ zb) cy cz (mem_inter.mpr ⟨mt,mt'⟩)
  rwa [d.gridA,d.swap.gridA] at h
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
variable {D Y : N} {d : ℕ} {g : Curve}
theorem Free.zero (fr: Free D d) (sz: D.card=(d+2)*(d+1)/2)
    (dg: g.totalDegree≤ d) (vz: ∀ p∈ D,valAt p g=0): g=0:= by
  have sur: Function.Surjective (samples D d):= by
    intro f
    obtain ⟨s,hs⟩:= fr (fun x => if h: x∈ D then f ⟨x,h⟩ else 0)
    refine ⟨s,funext fun x => ?_⟩
    change valAt x.val s.val= _
    rw [hs x.val x.property,dif_pos x.property]
  have inj:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (DSpace d)= Module.finrank ℝ (↥D→ ℝ)
      by rw [dim_space,Module.finrank_pi,Fintype.card_coe,sz])).mpr sur
  let w: DSpace d:= ⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
  have z: w=0:= inj (by rw [map_zero]; exact funext fun x => vz x.val x.property)
  exact congrArg Subtype.val z
theorem free_gc (gc: IsGC d D): Free D d:= by
  intro f
  obtain ⟨s,hs⟩:= interpolation_onto gc (fun p => f p.val)
  exact ⟨s,fun y hy => congrFun hs ⟨y,hy⟩⟩
theorem free_add_row (la: L X A) (sub: Y⊆ A) (dx: D⊆ X) (da: Disjoint D A)
    (fr: Free D d) (size: Y.card≤ d+2): Free (Y∪ D) (d+1):= by
  have eq: (Y∪ D) \ A= D:= by rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr sub,
    empty_union,sdiff_eq_self_of_disjoint da]
  refine Free.layer (union_subset (sub.trans la.sub) dx) la ?_ ?_
  · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp da,union_empty]
    exact (card_le_card inter_subset_left).trans size
  rwa [eq]
theorem small_interpolant (la: L X A) (ya: y∈ A) (za: z∈ A)
    (ne: y≠ z) (px: p∈ X) (pa: p∉ A) (s t: ℝ) :
    ∃ H: Curve,H.totalDegree≤ 1∧ valAt y H= s∧ valAt z H=0∧ valAt p H= t:= by
  have sub: ({y,z}: N)⊆ A:= insert_subset ya (singleton_subset_iff.mpr za)
  have fr:= free_add_row la sub (singleton_subset_iff.mpr px)
    (disjoint_singleton_left.mpr pa) (Free.small (n:=0) (by simp)) (by simp [ne])
  obtain ⟨w,e⟩:= fr (fun r => if r= y then s else if r= p then t else 0)
  have py: p≠ y:= fun h => pa (h.symm ▸ ya)
  have zp: z≠ p:= fun h => pa (h ▸ za)
  refine ⟨w.val,(mem_restrictTotalDegree _ _ _).mp w.property,?_,?_,?_⟩
  · rw [e y (by simp),if_pos rfl]
  · rw [e z (by simp),if_neg ne.symm,if_neg zp]
  rw [e p (by simp),if_neg py,if_pos rfl]
theorem cubic_restrict (la: L X A) (sub: Y⊆ A) (ys: Y.card=4)
    (dx: D⊆ X) (da: Disjoint D A) (gc: IsGC 2 D)
    (hy: y∈ Y) (hz: z∈ Y) (ne: y≠ z) (hp: p∈ D)
    {f q: Curve} (df: f.totalDegree≤ 3) (dq: q.totalDegree≤ 2)
    (fy: ∀ a∈ Y,a≠ y→ valAt a f=0)
    (qy: ∀ a∈ Y,a≠ y→ a≠ z→ valAt a q=0)
    (fd: ∀ a∈ D,a≠ p→ valAt a f=0) (qd: ∀ a∈ D,a≠ p→ valAt a q=0)
    (ny: valAt y q≠0) :
    ∃ H: Curve,H.totalDegree≤ 1∧ f= q * H:= by
  have np: valAt p q≠0:= by
    intro e
    have h:= vanishing_zero gc q dq (fun a ha => by
      by_cases ap: a= p
      · exact ap.symm ▸ e
      exact qd a ha ap)
    exact ny (by rw [h,map_zero])
  obtain ⟨H,dh,yh,zh,ph⟩:= small_interpolant la (sub hy) (sub hz) ne (dx hp)
    (disjoint_left.mp da hp) (valAt y f / valAt y q) (valAt p f / valAt p q)
  have fr:= free_add_row la sub dx da (free_gc gc) ys.le
  refine ⟨H,dh,sub_eq_zero.mp (fr.zero ?_ ((totalDegree_sub ..).trans
    (max_le df ((totalDegree_mul ..).trans (Nat.add_le_add dq dh)))) ?_)⟩
  · rw [card_union_of_disjoint (da.symm.mono_left sub),ys,gc.1]
  intro a ha
  rw [map_sub,map_mul]
  rcases mem_union.mp ha with u|u
  · by_cases e: a= y
    · rw [e,yh,mul_div_cancel₀ _ ny,sub_self]
    rw [fy a u e]
    by_cases j: a= z
    · rw [j,zh,mul_zero,sub_self]
    rw [qy a u e j,zero_mul,sub_self]
  by_cases e: a= p
  · rw [e,ph,mul_div_cancel₀ _ np,sub_self]
  rw [fd a u e,qd a u e,zero_mul,sub_self]
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem cover_three (hy: y∈ X) (out: y∉ U (insert V (S∩ R))) :
    y∈ A∨ y∈ B∨ y∈ M X R:= by
  by_cases h: y∈ U R
  · have e: U R= B∪(A∪ U (insert V (S∩ R))):= by
      conv_lhs => rw [s.eq]
      rw [U,biUnion_insert,biUnion_insert]
      rfl
    rw [e,mem_union,mem_union] at h
    tauto
  exact .inr (.inr (mem_sdiff.mpr ⟨hy,h⟩))
theorem mixed_cubic (hy: y∈ who X A m) (hz: z∈ who X B m) :
    ∃ f: Curve,f.totalDegree≤ 3∧ valAt y f≠0∧ valAt z f≠0 ∧
      (∀ t∈ A \ m,t≠ y→ valAt t f=0) ∧
      (∀ t∈ B \ m,t≠ z→ valAt t f=0) ∧
      (∀ t∈ M X R \ m,valAt t f=0):= by
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  obtain ⟨zb,T',ct',mt'⟩:= mem_who.mp hz
  have vr:= (mem_sdiff.mp s.v).1
  have ar:= (mem_sdiff.mp s.a).1
  have br:= (mem_sdiff.mp s.b).1
  let K:= insert V (S∩ R)
  have ik: K⊆ R:= insert_subset vr inter_subset_right
  have n: K.card+4=7:= by
    rw [show K= insert V (S∩ R) by rfl,card_insert_of_notMem
      (fun h => (mem_sdiff.mp s.v).2 (mem_inter.mp h).1),s.two]
  have avoid {t: Pt} (ht: t∈ A∪ B): t∉ U K:= by
    have e:= (s.as_off ht).2
    rw [show K= insert V (S∩ R) from rfl,U,biUnion_insert]
    exact fun h => e ((mem_union.mp h).elim (fun v => mem_union_left _ (mem_union_left _ v)) (mem_union_right _))
  have yR:= memU ar ya
  have zR:= memU br zb
  obtain ⟨f,df,ny,nz,van⟩:= Paired.common (K:= K) s.gc 4 n
    (by change (U (insert V (S∩ R))).card + _ + 1=36; rw [s.twenty vr s.xv])
    (fun _ h => s.line (ik h)) (s.node yR) (s.node zR)
    (fun e => disjoint_left.mp s.dab ya (e.symm ▸ zb)) (avoid (mem_union_left B ya))
    (avoid (mem_union_right A zb)) ct ct' (mem_insert_self V (S∩ R))
    (disjoint_right.mp (s.off ya ct) vr) (disjoint_right.mp (s.swap.off zb ct') vr)
    (singleton_subset_iff.mpr mt) (singleton_subset_iff.mpr mt')
    (disjoint_singleton_left.mpr (fun e => disjoint_left.mp (s.off ya ct) mt (ik e)))
  rw [card_singleton] at df
  have vv (t) (tx:t∈ X) (tk:t∉ U K) (ty:t≠ y) (tz:t≠ z) (tm:t∉ m): valAt t f=0 :=
    van t (mem_sdiff.mpr ⟨mem_rest.mpr ⟨tx,tk,ty,tz⟩,by simpa only [singleton_biUnion,id_eq] using tm⟩)
  refine ⟨f,by omega,ny,nz,?_,?_,?_⟩
  · intro t ht ty
    obtain ⟨ta,tm⟩:= mem_sdiff.mp ht
    exact vv t (s.node (memU ar ta)) (avoid (mem_union_left _ ta)) ty
      (fun e => disjoint_left.mp s.dab ta (e.symm ▸ zb)) tm
  · intro t ht tz
    obtain ⟨tb,tm⟩:= mem_sdiff.mp ht
    exact vv t (s.node (memU br tb)) (avoid (mem_union_right _ tb))
      (fun e => disjoint_right.mp s.dab tb (e.symm ▸ ya)) tz tm
  intro t ht
  obtain ⟨td,tm⟩:= mem_sdiff.mp ht
  obtain ⟨tx,tr⟩:= mem_sdiff.mp td
  exact vv t tx (fun h => tr (biUnion_subset_biUnion_of_subset_left id ik h))
    (fun e => tr (e.symm ▸ yR)) (fun e => tr (e.symm ▸ zR)) tm
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m D : N} {y : Pt}
theorem force_user (gc: IsGC 7 X) (lm: L X m) (hy: y∈ D) (sub: D⊆ X)
    (cov: ∀ t∈ D,∃ T,Cov X t T) (rest: ∀ t∈ D,t≠ y→ t∈ who X D m)
    (g: Curve) (dg: g.totalDegree≤ 7) (part: Paired.lin X m ∣ g)
    (nz: valAt y g≠0) (zero: ∀ t∈ X,t∉ D→ valAt t g=0): y∈ who X D m:= by
  choose! T ct using cov
  let P:= fun t => Paired.pencil X (T t)
  let a:= fun t => valAt t g / valAt t (P t)
  let h:= ∑ t∈ D.erase y,C (a t) * P t
  have sep (t) (ht: t∈ D):= pencilSeparates (X:= X) (T:= T t) (ct _ ht) (sub ht)
  have hd: h.totalDegree≤ 7:= by
    refine totalDegree_finsetSum_le fun t ht => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact (sep t (mem_of_mem_erase ht)).1
  have hdv: lin X m ∣ h:= by
    apply Finset.dvd_sum
    intro t ht
    obtain ⟨ne,td⟩:= mem_erase.mp ht
    obtain ⟨_,U,cu,mu⟩:= mem_who.mp (rest _ td ne)
    have eq: U= T t:= supports_eq gc (sub td) cu (ct t td)
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (lin X) (eq ▸ mu: m∈ T t)) _
  have off (p) (hp: p∈ X) (t) (ht: t∈ D.erase y) (ne: t≠ p) :
      valAt p (C (a t) * P t)=0:= by
    rw [map_mul,show valAt p (P t)=0 from (sep _ (mem_of_mem_erase ht)).2.2 p hp ne.symm,mul_zero]
  have hn: g - h≠0:= by
    have e: valAt y h=0:= by
      unfold h
      rw [map_sum]
      exact sum_eq_zero fun t ht => off y (sub hy) t ht (mem_erase.mp ht).1
    intro eq
    exact nz ((congrArg (valAt y) (sub_eq_zero.mp eq)).trans e)
  have hz (p) (hp: p∈ X) (ne: p≠ y): valAt p (g - h)=0:= by
    unfold h
    rw [map_sub,map_sum,sub_eq_zero]
    by_cases pd: p∈ D
    · rw [sum_eq_single_of_mem p (mem_erase.mpr ⟨ne,pd⟩) (off p hp),map_mul,
        show valAt p (C (a p))= a p by simp [valAt]]
      exact (div_mul_cancel₀ _ (sep _ pd).2.1).symm
    rw [zero p hp pd,sum_eq_zero (fun t ht => off p hp t ht (fun e => pd (e ▸ mem_of_mem_erase ht)))]
  have d: lin X m ∣ P y:= (dvd_sub part hdv).trans (gc_separator_multiple gc
    (sep _ hy).1 ((totalDegree_sub ..).trans (max_le dg hd)) hn (sep _ hy).2.2 hz)
  obtain ⟨l,hl,e⟩:= cp_factor (lin_prime (linDegree (X:= X) (l:= m) lm)) (T y) (lin X) d
  exact mem_who.mpr ⟨hy,T y,ct _ hy,(linEq (X:= X) (l:= m) (t:= l) lm ((ct _ hy).2.1 _ hl) e).symm ▸ hl⟩
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
variable {u₁ u₂ : Pt}
theorem who_out (hy: y∈ who X A m): y∈ A \ m:= by
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  exact mem_sdiff.mpr ⟨ya,ct.avoid mt⟩
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem mixed_line (hy: y∈ who X A m): L X m∧ m∉ R∧ m∈ active X (A∪ B):= by
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  exact ⟨ct.2.1 _ mt,disjoint_left.mp (s.off ya ct) mt,mem_active.mpr ⟨_,mem_union_left _ ya,T,ct,mt⟩⟩
theorem four_left (lm: L X m) (mr: m∉ R) (hit: ¬ Disjoint m A): (A \ m).card=4:= by
  obtain ⟨p,pm,pa⟩:= not_disjoint_iff.mp hit
  have r:= (mem_sdiff.mp s.a).1
  have le:= (s.line r).meet lm (fun e => mr (e ▸ r))
  have lo:= card_pos.mpr (show (A∩ m).Nonempty from ⟨p,mem_inter.mpr ⟨pa,pm⟩⟩)
  have a:= card_sdiff_add_card_inter A m
  rw [s.a5] at a
  omega
theorem two_quad (hy: y∈ who X A m) (hu: u₁∈ who X A m) (ne: y≠ u₁) :
    ∃ f: Curve,f.totalDegree≤ 2∧ valAt y f≠0 ∧
      (∀ t∈ A \ m,t≠ y→ t≠ u₁→ valAt t f=0) ∧
      (∀ t∈ M X R \ m,valAt t f=0):= by
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp hy
  obtain ⟨ua,T',cu,mt'⟩:= mem_who.mp hu
  obtain ⟨f,df,ny,va,vm⟩:= s.grid_det s.v s.xv s.a s.av (s.gridA.symm ▸ ya)
    (s.gridA.symm ▸ ua) ne cy cu (singleton_subset_iff.mpr (mem_inter.mpr ⟨mt,mt'⟩))
    (disjoint_singleton_left.mpr (disjoint_left.mp (s.off ya cy) mt))
  rw [card_singleton] at df
  have e: U {m}= m:= by simp [U]
  rw [s.gridA,e] at va
  rw [e] at vm
  exact ⟨f,by omega,ny,fun t h a b => va t (mem_sdiff.mp h).1 a b (mem_sdiff.mp h).2,vm⟩
theorem subAB {t} (ht: t∈ A∪ B): t∈ X:= s.node ((mem_union.mp ht).elim
  (fun e => memU (mem_sdiff.mp s.a).1 e) (fun e => memU (mem_sdiff.mp s.b).1 e))
theorem propagate (lm: L X m) (hy: y∈(A∪ B) \ m)
    {f: Curve} (df: f.totalDegree≤ 3) (ny: valAt y f≠0)
    (vz: ∀ t∈ M X R \ m,valAt t f=0)
    (vo: ∀ t∈(A∪ B) \ m,t≠ y→ t∉ who X (A∪ B) m→ valAt t f=0) :
    y∈ who X (A∪ B) m:= by
  let D:= insert y (who X (A∪ B) m)
  let K:= insert V (S∩ R)
  obtain ⟨hu,ym⟩:= mem_sdiff.mp hy
  have sub: D⊆ A∪ B:= insert_subset hu (filter_subset _ _)
  have cv (t) (ht: t∈ D): ∃ T,Cov X t T:= (mem_union.mp (sub ht)).elim s.cov s.swap.cov
  have il: ∀ l∈ K,L X l:= fun _ h =>
    s.line ((insert_subset (mem_sdiff.mp s.v).1 inter_subset_right: K⊆ R) h)
  have rest (t) (ht: t∈ D) (ne: t≠ y): t∈ who X D m:= by
    have h:= (mem_insert.mp ht).resolve_left ne
    exact mem_who.mpr ⟨ht,(mem_who.mp h).2⟩
  have k: K.card=3:= by
    rw [show K= insert V (S∩ R) from rfl,card_insert_of_notMem (fun h =>
      (mem_sdiff.mp s.v).2 (mem_inter.mp h).1),s.two]
  have no: y∉ U K:= by
    rw [show K= insert V (S∩ R) from rfl,U,biUnion_insert]
    exact fun h => (s.as_off hu).2 ((mem_union.mp h).elim
      (fun v => mem_union_left _ (mem_union_left _ v)) (mem_union_right _))
  have yx:= s.subAB hu
  refine mem_who.mpr ⟨hu,(mem_who.mp (force_user s.gc lm (mem_insert_self y _) (fun _ h => s.subAB (sub h))
    cv rest (lin X m * (Paired.pencil X K * f)) ?_ (dvd_mul_right ..) ?_ ?_)).2⟩
  · refine (totalDegree_mul ..).trans ((Nat.add_le_add_left (totalDegree_mul ..) _).trans ?_)
    rw [linDegree lm,pencilDegree il,k]
    omega
  · rw [map_mul,map_mul]
    exact mul_ne_zero (mt (linValue lm yx).mp ym) (mul_ne_zero (mt (pencilZero il yx).mp no) ny)
  intro t tx td
  rw [map_mul,map_mul]
  by_cases tm: t∈ m
  · rw [(linValue lm tx).mpr tm,zero_mul]
  by_cases tk: t∈ U K
  · rw [(pencilZero il tx).mpr tk,zero_mul,mul_zero]
  have h: valAt t f=0:= by
    have h:= s.cover_three tx tk
    rcases or_assoc.symm.mp h with h|h
    · exact vo t (mem_sdiff.mpr ⟨mem_union.mpr h,tm⟩)
        (fun e => td (mem_insert.mpr (.inl e))) (fun e => td (mem_insert.mpr (.inr e)))
    exact vz t (mem_sdiff.mpr ⟨h,tm⟩)
  rw [h,mul_zero,mul_zero]
theorem one_propagate (r: (m∩ M X R).card=1)
    (hy: y∈ who X A m) (hu: u₁∈ who X A m) (ne: y≠ u₁)
    (hz: z∈ who X B m)
    {q: Curve} (dq: q.totalDegree≤ 2) (ny: valAt y q≠0)
    (qa: ∀ t∈ A \ m,t≠ y→ t≠ u₁→ valAt t q=0)
    (qm: ∀ t∈ M X R \ m,valAt t q=0) :
    valAt z q≠0∧ ∀ t∈ B \ m,valAt t q≠0→ t∈ who X B m:= by
  obtain ⟨lm,mr,_⟩:= s.mixed_line hy
  have four:= s.four_left lm mr (s.mixed (card_pos.mpr ⟨_,hy⟩) (card_pos.mpr ⟨_,hz⟩)).1
  obtain ⟨f,df,_,nz,fa,fb,fm⟩:= s.mixed_cubic hy hz
  have ar:= (mem_sdiff.mp s.a).1
  have da: Disjoint (M X R) A:= disjoint_left.mpr fun _ e h => (mem_sdiff.mp e).2 (memU ar h)
  obtain ⟨p,ep⟩:= card_eq_one.mp r
  have pd:= (mem_inter.mp (show p∈ m∩ M X R by rw [ep];exact mem_singleton_self _)).2
  have out (t) (ht:t∈ M X R) (pt:t≠ p): t∈ M X R \ m :=
    mem_sdiff.mpr ⟨ht,fun tm => pt (mem_singleton.mp (ep ▸ (mem_inter.mpr ⟨tm,ht⟩: t∈ m∩ M X R)))⟩
  obtain ⟨H,dh,rfl⟩:= cubic_restrict (s.line ar) sdiff_subset four
    (fun _ h => (mem_sdiff.mp h).1) da (s.small _ s.hr).1 (who_out hy) (who_out hu) ne pd
    df dq fa qa (fun t h e => fm t (out t h e)) (fun t h e => qm t (out t h e)) ny
  rw [map_mul] at nz
  refine ⟨left_ne_zero_of_mul nz,?_⟩
  intro t ht nt
  by_cases h: t= z
  · exact h.symm ▸ hz
  have zero (w) (hw: w∈ B \ m) (nw: valAt w q≠0) (wz: w≠ z): valAt w H=0:= by
    have e:= fb w hw wz
    rw [map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left nw
  have tb:= (mem_sdiff.mp ht).1
  have tmem: t∈(A∪ B) \ m:= mem_sdiff.mpr ⟨mem_union_right A tb,(mem_sdiff.mp ht).2⟩
  refine mem_who.mpr ⟨tb,(mem_who.mp (s.propagate lm tmem (by omega: q.totalDegree≤ 3) nt qm ?_)).2⟩
  intro w hw wt wn
  obtain ⟨wab,wm⟩:= mem_sdiff.mp hw
  have zb:= (mem_who.mp hz).1
  rw [who_union] at wn
  rcases mem_union.mp wab with wa|wb
  · exact qa w (mem_sdiff.mpr ⟨wa,wm⟩) (fun e => wn (mem_union_left _ (e.symm ▸ hy)))
      (fun e => wn (mem_union_left _ (e.symm ▸ hu)))
  by_contra nw
  have wz: w≠ z:= fun e => wn (mem_union_right _ (e.symm ▸ hz))
  have both: ({w,t}: N)⊆ B:= insert_subset wb (singleton_subset_iff.mpr tb)
  have c:= zero_cap (s.line (mem_sdiff.mp s.b).1) zb both H (right_ne_zero_of_mul nz) (by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact zero a (mem_sdiff.mpr ⟨wb,wm⟩) nw wz
    rw [mem_singleton.mp ha]
    exact zero t ht nt h)
  rw [card_pair wt] at c
  omega
theorem mixed_one (r: (m∩ M X R).card=1)
    (a: 2≤ (who X A m).card) (b: 0 < (who X B m).card): (who X B m).card=2:= by
  obtain ⟨y,hy,u,hu,ne⟩:= one_lt_card.mp a
  obtain ⟨z,hz⟩:= card_pos.mp b
  obtain ⟨q,dq,ny,qa,qm⟩:= s.two_quad hy hu ne
  obtain ⟨nz,use⟩:= s.one_propagate r hy hu ne hz dq ny qa qm
  obtain ⟨lm,mr,act⟩:= s.mixed_line hy
  have n:= s.swap.four_left lm mr (s.mixed (card_pos.mpr ⟨_,hy⟩) b).2
  have c:= zero_cap (s.line (mem_sdiff.mp s.b).1) (mem_who.mp hz).1
    (show (B \ m) \ who X B m⊆ B from sdiff_subset.trans sdiff_subset) q nz (by
      intro t ht
      by_contra h
      exact (mem_sdiff.mp ht).2 (use t (mem_sdiff.mp ht).1 h))
  rw [card_sdiff_of_subset (fun _ h => who_out h)] at c
  rw [union_comm] at act
  have le:= s.swap.boundA act
  omega
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem not_sepA (lm: L X m) (hp: p∈(A \ m) \ who X A m) (g: Curve)
    (sep: Separates 3 ((((A∪ B) \ m) \ who X (A∪ B) m)∪(M X R \ m)) p g): False:= by
  obtain ⟨pam,pn⟩:= mem_sdiff.mp hp
  obtain ⟨pa,pm⟩:= mem_sdiff.mp pam
  have pab: p∈ A∪ B:= mem_union_left B pa
  have pw: p∉ who X (A∪ B) m:= fun h => pn (mem_who.mpr ⟨pa,(mem_who.mp h).2⟩)
  let K:= insert V (S∩ R)
  have kr: K⊆ R:= insert_subset (mem_sdiff.mp d.v).1 inter_subset_right
  have ls: ∀ l∈ K,IsLine X l:= fun _ h => d.line (kr h)
  have noc: p∉ U K:= by
    rw [U,show K= insert V (S∩ R) from rfl,biUnion_insert]
    exact fun h => (mem_union.mp h).elim (disjoint_left.mp d.da pa) (disjoint_left.mp d.ca pa)
  let E:= insert p (who X (A∪ B) m)
  have sub: E⊆ A∪ B:= insert_subset pab (filter_subset _ _)
  have subx: E⊆ X:= fun _ h => d.node (d.as_off (sub h)).1
  have cov (t) (ht: t∈ E): ∃ T,Cov X t T:= (mem_union.mp (sub ht)).elim d.cov d.swap.cov
  have rest (t) (ht: t∈ E) (ne: t≠ p): t∈ who X E m :=
    mem_who.mpr ⟨ht,(mem_who.mp ((mem_insert.mp ht).resolve_left ne)).2⟩
  apply pw
  suffices hh: p∈ who X E m from mem_who.mpr ⟨pab,(mem_who.mp hh).2⟩
  refine force_user d.gc lm (mem_insert_self ..) subx cov rest
    (lin X m * (Paired.pencil X K * g)) ?_ (dvd_mul_right ..) ?_ ?_
  · have ck: K.card≤ 3:= (card_insert_le ..).trans (by rw [d.two])
    have dk: (Paired.pencil X K).totalDegree≤ 3:= by rw [pencilDegree ls]; exact ck
    exact (totalDegree_mul ..).trans (Nat.add_le_add (linDegree (X:= X) (l:= m) lm).le
      ((totalDegree_mul ..).trans (Nat.add_le_add dk sep.1)))
  · have px:= subx (mem_insert_self ..)
    rw [map_mul,map_mul]
    exact mul_ne_zero ((linValue (X:= X) (l:= m) lm px).not.mpr pm)
      (mul_ne_zero ((pencilZero ls px).not.mpr noc) sep.2.1)
  intro t tx tn
  rw [map_mul,map_mul,mul_eq_zero,mul_eq_zero,linValue (X:= X) (l:= m) lm tx,pencilZero ls tx]
  by_cases tm: t∈ m
  · exact Or.inl tm
  by_cases tk: t∈ U K
  · exact Or.inr (Or.inl tk)
  refine Or.inr (Or.inr (sep.2.2 t ?_ (fun h => tn (mem_insert.mpr (Or.inl h)))))
  by_cases tr: t∈ U R
  · apply mem_union_left
    apply mem_sdiff.mpr
    refine ⟨mem_sdiff.mpr ⟨?_,tm⟩,fun h => tn (mem_insert_of_mem h)⟩
    obtain ⟨l,hl,tl⟩:= mem_biUnion.mp tr
    rw [d.eq,mem_insert,mem_insert] at hl
    rcases hl with rfl|rfl|h
    · exact mem_union_right _ tl
    · exact mem_union_left _ tl
    exact (tk (memU h tl)).elim
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨tx,tr⟩,tm⟩)
theorem not_freeA (lm: L X m) (hp: p∈(A \ m) \ who X A m) :
    ¬ Free ((((A∪ B) \ m) \ who X (A∪ B) m)∪(M X R \ m)) 3:= by
  intro free
  obtain ⟨w,ew⟩:= free (fun t => if t= p then 1 else 0)
  refine d.not_sepA lm hp w.val ⟨(mem_restrictTotalDegree _ _ _).mp w.property,?_,?_⟩
  · obtain ⟨pam,pn⟩:= mem_sdiff.mp hp
    obtain ⟨pa,pm⟩:= mem_sdiff.mp pam
    have pw: p∉ who X (A∪ B) m:= fun h => pn (mem_who.mpr ⟨pa,(mem_who.mp h).2⟩)
    rw [ew p (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ pa,pm⟩,pw⟩)),if_pos rfl]
    exact one_ne_zero
  intro q hq ne
  exact (ew q hq).trans (if_neg ne)
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
namespace Clean
theorem two_on_line (sub: D⊆ X) (sz: 2≤ D.card) :
    ∃ H,L X H∧ 2≤ (D∩ H).card:= by
  obtain ⟨p,hp,q,hq,ne⟩:= one_lt_card.mp sz
  let u:= (p.2-q.2,q.1-p.1,p.1*q.2-p.2*q.1)
  refine ⟨lineSet X u,⟨u,?_,rfl⟩,one_lt_card.mpr ⟨p,mem_inter.mpr ⟨hp,mem_filter.mpr
    ⟨sub hp,?_⟩⟩,q,mem_inter.mpr ⟨hq,mem_filter.mpr ⟨sub hq,?_⟩⟩,ne⟩⟩
  · dsimp only [u]
    by_contra! b
    exact ne (Prod.ext (sub_eq_zero.mp b.2).symm (sub_eq_zero.mp b.1))
  · simp only [through,u]; ring
  · simp only [through,u]; ring
theorem free_quad (sub: D⊆ X) (sz: D.card≤ 5)
    (short: ∀ H,L X H→ (D∩ H).card≤ 3): Free D 2:= by
  by_cases sm: D.card≤ 3
  · exact Free.small sm
  by_cases triple: ∃ H,L X H∧ 3≤ (D∩ H).card
  · obtain ⟨H,lh,ch⟩:= triple
    apply Free.layer sub lh (short H lh)
    apply Free.small
    have t:= card_sdiff_add_card_inter D H
    omega
  push Not at triple
  obtain ⟨H,lh,ch⟩:= two_on_line sub (by omega)
  apply Free.layer sub lh (short H lh)
  have t:= card_sdiff_add_card_inter D H
  by_cases small: (D \ H).card≤ 2
  · exact Free.small small
  have sub': D \ H⊆ X:= sdiff_subset.trans sub
  obtain ⟨J,lj,cj⟩:= two_on_line sub' (by omega)
  have le:= (card_le_card (show (D \ H)∩ J⊆ D∩ J from
    inter_subset_inter sdiff_subset Subset.rfl)).trans (Nat.le_of_lt_succ (triple J lj))
  apply Free.layer sub' lj le
  apply Free.small
  have t':= card_sdiff_add_card_inter (D \ H) J
  omega
private def leftOn (X A m: N):= (A \ m) \ who X A m
theorem left_join: leftOn X (A∪ B) m= leftOn X A m∪ leftOn X B m:= by
  ext p
  simp only [leftOn,mem_sdiff,mem_who,mem_union]
  constructor
  · rintro ⟨⟨h,n⟩,u⟩
    rcases h with a|b
    · exact Or.inl ⟨⟨a,n⟩,fun w => u ⟨Or.inl a,w.2⟩⟩
    exact Or.inr ⟨⟨b,n⟩,fun w => u ⟨Or.inr b,w.2⟩⟩
  rintro (⟨⟨a,n⟩,u⟩|⟨⟨b,n⟩,u⟩)
  · exact ⟨⟨Or.inl a,n⟩,fun w => u ⟨a,w.2⟩⟩
  exact ⟨⟨Or.inr b,n⟩,fun w => u ⟨b,w.2⟩⟩
theorem left_sub: leftOn X A m⊆ A:= sdiff_subset.trans sdiff_subset
theorem left_count (la: L X A) (lm: L X m) (ne: A≠ m) (hit: ¬ Disjoint m A) :
    (leftOn X A m).card + (who X A m).card + 1= A.card:= by
  have sub: who X A m⊆ A \ m:= by
    intro p hp
    obtain ⟨pa,T,ct,mt⟩:= mem_who.mp hp
    refine mem_sdiff.mpr ⟨pa,fun pm => ?_⟩
    have e: p∈ U T:= memU mt pm
    rw [ct.2.2] at e
    exact (mem_erase.mp e).1 rfl
  obtain ⟨p,pm,pa⟩:= not_disjoint_iff.mp hit
  have h:= le_antisymm (la.meet lm ne) (card_pos.mpr ⟨p,mem_inter.mpr ⟨pa,pm⟩⟩)
  unfold leftOn
  rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub),← h,card_sdiff_add_card_inter]
theorem trap {E: N} (sub: D⊆ E) (lh: L X H) (free: Free (E \ H) 2) (dx: D⊆ X)
    (pd: p∈ D) (no: ∀ g,Separates 3 D p g→ False): p∈ H:= by
  by_contra off
  obtain ⟨w,ew⟩:= free (fun t => if t= p then 1 else 0)
  have dw: w.val.totalDegree≤ 2:= (mem_restrictTotalDegree _ _ _).mp w.property
  refine no (lin X H * w.val) ⟨(totalDegree_mul ..).trans
    (Nat.add_le_add (linDegree (X:= X) (l:= H) lh).le dw),?_,?_⟩
  · rw [map_mul,ew p (mem_sdiff.mpr ⟨sub pd,off⟩),if_pos rfl,mul_one]
    exact (linValue (X:= X) (l:= H) lh (dx pd)).not.mpr off
  intro t ht ne
  rw [map_mul]
  by_cases h: t∈ H
  · rw [(linValue (X:= X) (l:= H) lh (dx ht)).mpr h,zero_mul]
  rw [ew t (mem_sdiff.mpr ⟨sub ht,h⟩),if_neg ne,mul_zero]
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem mixed_two (r: (m∩ M X R).card=2) (a: (who X A m).card=3)
    (b: 0 < (who X B m).card): (who X B m).card=3:= by
  obtain ⟨y,hy⟩:= card_pos.mp b
  obtain ⟨yb,T,ct,mt⟩:= mem_who.mp hy
  have lm: L X m:= ct.2.1 _ mt
  have mr: m∉ R:= disjoint_left.mp (d.swap.off yb ct) mt
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  have la:= d.line ar
  have lb:= d.line br
  obtain ⟨ha,hb⟩:= d.mixed (m:= m) (by omega) b
  have ca:= left_count la lm (fun e => mr (e ▸ ar)) ha
  have cb:= left_count lb lm (fun e => mr (e ▸ br)) hb
  rw [a,d.a5] at ca
  rw [d.b5] at cb
  have upper:= d.swap.boundA (m:= m) (mem_active.mpr ⟨y,mem_union_left _ yb,T,ct,mt⟩)
  rw [r] at upper
  let P:= leftOn X A m
  let Q:= leftOn X B m
  let Z:= M X R \ m
  let C:= P∪ Z
  let D:= Q∪ C
  have pa: P⊆ A:= left_sub
  have qb: Q⊆ B:= left_sub
  have pc: P.card=1:= by unfold P; omega
  have qc: Q.card≤ 3:= by unfold Q; omega
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < P.card by omega)
  have zz: (M X R).card=6:= (d.small _ d.hr).1.1
  have zc: Z.card=4:= by
    have n:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,r] at n
    unfold Z
    omega
  have cc: C.card≤ 5:= (card_union_le P Z).trans (by omega)
  have cx: C⊆ X:= union_subset (pa.trans la.sub) (sdiff_subset.trans sdiff_subset)
  have dx: D⊆ X:= union_subset (qb.trans lb.sub) cx
  have gap: Disjoint C B:= by
    refine disjoint_union_left.mpr ⟨d.dab.mono_left pa,disjoint_left.mpr fun t ht tb => ?_⟩
    exact (mem_sdiff.mp (mem_sdiff.mp ht).1).2 (memU br tb)
  have ib: D∩ B= Q:= by
    unfold D
    rw [union_inter_distrib_right,inter_eq_left.mpr qb,disjoint_iff_inter_eq_empty.mp gap,union_empty]
  have db: D \ B= C:= by
    unfold D
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr qb,empty_union,sdiff_eq_self_of_disjoint gap]
  have notfree: ¬ Free C 2:= by
    intro f
    have fr: Free D 3:= Free.layer dx lb (by rw [ib]; omega) (by rwa [db])
    apply d.not_freeA lm hp
    change Free (leftOn X (A∪ B) m∪ Z) 3
    rw [left_join,union_comm (leftOn X A m),union_assoc]
    exact fr
  have four: ∃ H,L X H∧ 4≤ (C∩ H).card:= by
    by_contra! h
    exact notfree (free_quad cx cc fun H lh => Nat.le_of_lt_succ (h H lh))
  obtain ⟨H,lh,ch⟩:= four
  have ne: H≠ B:= by
    intro e
    rw [e,disjoint_iff_inter_eq_empty.mp gap,card_empty] at ch
    omega
  have free: Free (D \ H) 2:= by
    apply Free.layer (sdiff_subset.trans dx) lb
    · exact (card_le_card (show (D \ H)∩ B⊆ D∩ B from
        inter_subset_inter sdiff_subset Subset.rfl)).trans (by rw [ib]; exact qc)
    apply Free.small
    have sub: (D \ H) \ B⊆ C \ H:= by
      intro t ht
      obtain ⟨u,v⟩:= mem_sdiff.mp ht
      obtain ⟨w,z⟩:= mem_sdiff.mp u
      exact mem_sdiff.mpr ⟨db ▸ (mem_sdiff.mpr ⟨w,v⟩: t∈ D \ B),z⟩
    have cost:= card_sdiff_add_card_inter C H
    exact (card_le_card sub).trans (by omega)
  have all: Q⊆ H:= by
    intro t ht
    apply trap (D:= D) Subset.rfl lh free dx (mem_union_left _ ht)
    intro g sep
    apply d.swap.not_sepA lm ht g
    change Separates 3 (leftOn X (B∪ A) m∪ Z) t g
    rw [left_join,union_assoc]
    exact sep
  have bound: Q.card≤ 1:= (card_le_card (subset_inter qb all)).trans (lb.meet lh ne.symm)
  unfold Q at bound
  omega
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
theorem triple_complement {D: N} (dx: D⊆ X) (gc: IsGC 2 D)
    (lm: L X m) (r: (m∩ D).card=3): Free (D \ m) 1:= by
  have n: (D \ m).card=3:= by
    have h:= card_sdiff_add_card_inter D m
    rw [inter_comm,r,gc.1] at h
    omega
  have inj: Function.Injective (samples (D \ m) 1):= by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro g eg
    have dz: (lin X m * g.val).totalDegree≤ 2:= (totalDegree_mul ..).trans
      (Nat.add_le_add (linDegree (X:= X) (l:= m) lm).le ((mem_restrictTotalDegree _ _ _).mp g.property))
    have z:= vanishing_zero gc (lin X m * g.val) dz (by
      intro p hp
      rw [map_mul,mul_eq_zero,linValue lm (dx hp)]
      by_cases h: p∈ m
      · exact Or.inl h
      exact Or.inr (congrFun eg ⟨p,mem_sdiff.mpr ⟨hp,h⟩⟩))
    have nz: lin X m≠0:= (lin_prime (linDegree (X:= X) (l:= m) lm)).ne_zero
    exact Subtype.ext ((mul_eq_zero.mp z).resolve_left nz)
  have surj:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (DSpace 1)= Module.finrank ℝ (↥(D \ m)→ ℝ) by
      rw [dim_space,Module.finrank_pi,Fintype.card_coe,n])).mp inj
  intro f
  obtain ⟨g,e⟩:= surj (fun t => f t.val)
  exact ⟨g,fun _ ht => congrFun e ⟨_,ht⟩⟩
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem three_full (r: (m∩ M X R).card=3)
    (a: 0 < (who X A m).card) (hit: ¬ Disjoint m A) :
    (who X A m).card=4:= by
  obtain ⟨y,hy⟩:= card_pos.mp a
  obtain ⟨lm,mr,_⟩:= s.mixed_line hy
  have ar:= (mem_sdiff.mp s.a).1
  have br:= (mem_sdiff.mp s.b).1
  have la:= s.line ar
  have lb:= s.line br
  have ca:= left_count la lm (fun e => mr (e ▸ ar)) hit
  rw [s.a5] at ca
  by_contra no
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (leftOn X A m).card by omega)
  let P:= leftOn X A m
  let Q:= leftOn X B m
  let Z:= M X R \ m
  let D:= (P∪ Q)∪ Z
  have zx: Z⊆ X:= sdiff_subset.trans sdiff_subset
  have da: Disjoint Z A:= disjoint_left.mpr fun _ ht ha => (mem_sdiff.mp
    (mem_sdiff.mp ht).1).2 (memU ar ha)
  have db: Disjoint Z B:= disjoint_left.mpr fun _ ht hb => (mem_sdiff.mp
    (mem_sdiff.mp ht).1).2 (memU br hb)
  have fr:= free_add_row la (show P⊆ A from left_sub) zx da
    (triple_complement sdiff_subset (s.small _ s.hr).1 lm r) (by unfold P; omega)
  have dx: D⊆ X:= union_subset (union_subset
    (left_sub.trans la.sub) (left_sub.trans lb.sub)) zx
  have eq: D \ B= P∪ Z:= by
    unfold D
    rw [union_sdiff_distrib,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr
      (show Q⊆ B from left_sub),union_empty,sdiff_eq_self_of_disjoint
      (s.dab.mono_left (show P⊆ A from left_sub)),sdiff_eq_self_of_disjoint db]
  have pb:= trap (D:= D) Subset.rfl lb (by rwa [eq]) dx
    (mem_union_left _ (mem_union_left _ hp)) (by
      intro g sep
      apply s.not_sepA lm hp g
      change Separates 3 (leftOn X (A∪ B) m∪ Z) p g
      rw [left_join]
      exact sep)
  exact disjoint_left.mp s.dab (left_sub hp) pb
theorem profile (hm: m∈ active X (A∪ B)) :
    let a:= (who X A m).card
    let b:= (who X B m).card
    let r:= (m∩ M X R).card
    a≤ r+1∧ b≤ r+1∧ r≤ 3 ∧
    (r=1→ 3≤ a+b→ a=2∧ b=2) ∧
    (r=2→ 4≤ a+b→ (a=2∧ b=2)∨ (a=3∧ b=3)) ∧
    (r=3→ 2≤ a+b→ (a=4∨ a=0)∧ (b=4∨ b=0)):= by
  have la:= s.boundA hm
  have lb:= s.swap.boundA (union_comm A B ▸ hm: m∈ active X (B∪ A))
  obtain ⟨y,_,T,ct,mt⟩:= mem_active.mp hm
  have lt:= (s.small _ s.hr).2 m (ct.2.1 _ mt)
  refine ⟨la,lb,lt,?_,?_,?_⟩
  · intro r h
    by_cases a: 2≤ (who X A m).card
    · exact ⟨by omega,s.mixed_one r a (by omega)⟩
    have q:= s.swap.mixed_one r (by omega) (by omega)
    omega
  · intro r h
    by_cases a: (who X A m).card=3
    · exact Or.inr ⟨a,s.mixed_two r a (by omega)⟩
    by_cases b: (who X B m).card=3
    · exact Or.inr ⟨s.swap.mixed_two r b (by omega),b⟩
    left; omega
  intro r h
  by_cases a: 0 < (who X A m).card
  · by_cases b: 0 < (who X B m).card
    · obtain ⟨ha,hb⟩:= s.mixed a b
      exact ⟨.inl (s.three_full r a ha),.inl (s.swap.three_full r b hb)⟩
    exact ⟨.inl (s.three_full r a (s.hitA (by omega)).1),.inr (by omega)⟩
  exact ⟨.inr (by omega),.inl (s.swap.three_full r (by omega) (s.swap.hitA (by omega)).1)⟩
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
variable {D : N} {e : N}
namespace Clean
variable (s : Clean X G R x S V A B)
theorem linear_zeros (dx: D⊆ X) (three: D.card=3)
    {f: Curve} (nz: valAt y f≠0) (df: f.totalDegree≤ 1)
    (van: ∀ z∈ D,valAt z f=0): ∃ H,L X H∧ D⊆ H:= by
  obtain ⟨H,lh,hi⟩:= two_on_line dx (by omega)
  by_cases h: D⊆ H
  · exact ⟨H,lh,h⟩
  have low: 0 < (D \ H).card:= card_pos.mpr (sdiff_nonempty.mpr h)
  have t:= card_sdiff_add_card_inter D H
  have fr:= Free.layer (n:=0) dx lh (by omega) (Free.small (by omega))
  exact (nz (by rw [fr.zero three df van,map_zero])).elim
include s
theorem another_slot (a: (who X A m).card=4) :
    ∃ y∈ A,∃ z∈ A,y≠ z∧ ∃ T T',Cov X y T∧ Cov X z T' ∧
      m∈ T∩ T'∧ ∃ e∈ T∩ T',e≠ m:= by
  choose! g hg mg using fun y (hy: y∈ who X A m) => (mem_who.mp hy).2
  have inj: Set.InjOn g ↑(who X A m):= by
    intro y hy z hz eq
    have t:= (hg y hy).2.2
    rw [eq,(hg z hz).2.2] at t
    by_contra ne
    have yx:= (s.line (mem_sdiff.mp s.a).1).sub (mem_who.mp hy).1
    exact (mem_erase.mp (show y∈ X.erase y from t ▸ mem_erase.mpr ⟨ne,yx⟩)).1 rfl
  let D:= (who X A m).image g
  have n: D.card=4:= (card_image_of_injOn inj).trans a
  obtain ⟨k,l,ne,eq⟩:= card_eq_two.mp s.two
  have hk: k∈ S∩ R:= by simp [eq]
  have hl: l∈ S∩ R:= by simp [eq]
  have slab:= s.slab hk hl ne
  have hf (T) (ht: T∈ D): TripleFit X k l V T∧ m∈ T:= by
    obtain ⟨y,hy,rfl⟩:= mem_image.mp ht
    exact ⟨s.fit hk hl (mem_union_left _ (mem_who.mp hy).1) (hg _ hy),mg _ hy⟩
  by_contra no
  apply no_four_erase X k l V m D slab.lk slab.ll slab.lv slab.kl slab.kv slab.lv'
    slab.nk slab.nl slab.nv n hf
  intro T ht T' ht' tt
  obtain ⟨y,hy,rfl⟩:= mem_image.mp ht
  obtain ⟨z,hz,rfl⟩:= mem_image.mp ht'
  refine disjoint_left.mpr ?_
  intro e ey ez
  exact no ⟨y,(mem_who.mp hy).1,z,(mem_who.mp hz).1,fun u => tt (congrArg g u),
    _,_,hg _ hy,hg _ hz,mem_inter.mpr ⟨mg _ hy,mg _ hz⟩,e,
    mem_inter.mpr ⟨mem_of_mem_erase ey,mem_of_mem_erase ez⟩,(mem_erase.mp ey).1⟩
theorem triangle_side (r: (m∩ M X R).card=3) (a: 2≤ (who X A m).card) :
    ∃ H,L X H∧ 2≤ ((M X R \ m)∩ H).card∧ ¬ Disjoint H (A \ m):= by
  have hit:= (s.hitA a).1
  have n:= s.three_full r (by omega) hit
  obtain ⟨y,ya,z,za,ne,T,T',cy,cz,hm,e,he,em⟩:= s.another_slot n
  obtain ⟨mt,mt'⟩:= mem_inter.mp hm
  obtain ⟨et,et'⟩:= mem_inter.mp he
  have lm:= cy.2.1 _ mt
  have le:= cy.2.1 _ et
  have mr:= disjoint_left.mp (s.off ya cy) mt
  have er:= disjoint_left.mp (s.off ya cy) et
  have ar:= (mem_sdiff.mp s.a).1
  have la:= s.line ar
  have ns:= s.four_left lm mr hit
  have ys: y∈ A \ m:= mem_sdiff.mpr ⟨ya,cy.avoid mt⟩
  have zs: z∈ A \ m:= mem_sdiff.mpr ⟨za,cz.avoid mt'⟩
  have sub: ({e,m}: F)⊆ T∩ T':= insert_subset he (singleton_subset_iff.mpr hm)
  obtain ⟨h,dh,ny,ha,hM⟩:= s.grid_det s.v s.xv s.a s.av (s.gridA.symm ▸ ya)
    (s.gridA.symm ▸ za) ne cy cz sub ((s.off ya cy).mono_left (sub.trans inter_subset_left))
  rw [card_pair em] at dh
  have eq: U {e,m}= e∪ m:= by simp [U]
  rw [s.gridA,eq] at ha
  rw [eq] at hM
  let C:= ((A \ m).erase y).erase z
  have ca: C⊆ A:= (erase_subset ..).trans ((erase_subset ..).trans sdiff_subset)
  have cn: C.card=2:= by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,zs⟩),card_erase_of_mem ys,ns]
  have ux (t) (ht: t∈ C \ e): valAt t h=0:= by
    obtain ⟨tc,te⟩:= mem_sdiff.mp ht
    obtain ⟨tz,tp⟩:= mem_erase.mp tc
    obtain ⟨ty,tm⟩:= mem_erase.mp tp
    exact ha t (ca tc) ty tz (fun w => (mem_union.mp w).elim te (mem_sdiff.mp tm).2)
  have low:= zero_cap la ya (show C \ e⊆ A from sdiff_subset.trans ca) h ny ux
  have cc:= card_sdiff_add_card_inter C e
  have ub:= (card_le_card (show C∩ e⊆ A∩ e from inter_subset_inter ca Subset.rfl)).trans
    (la.meet le (fun t => er (t ▸ ar)))
  let Z:= M X R \ m
  by_cases large: 2≤ (Z∩ e).card
  · obtain ⟨t,ht⟩:= card_pos.mp (show 0 < (C∩ e).card by omega)
    obtain ⟨tc,te⟩:= mem_inter.mp ht
    exact ⟨e,le,large,not_disjoint_iff.mpr ⟨t,te,mem_of_mem_erase (mem_of_mem_erase tc)⟩⟩
  have zn: Z.card=3:= by
    have t:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,r,(s.small _ s.hr).1.1] at t
    unfold Z
    omega
  have t:= card_sdiff_add_card_inter Z e
  obtain ⟨u,hu⟩:= card_pos.mp (show 0 < (C \ e).card by omega)
  have ua:= ca (mem_sdiff.mp hu).1
  obtain ⟨v,hv,w,hw,vw⟩:= one_lt_card.mp (by omega: 1 < (Z \ e).card)
  let D: N:= {v,w}
  have ds: D⊆ Z \ e:= insert_subset hv (singleton_subset_iff.mpr hw)
  have dn: D.card=2:= card_pair vw
  have du: u∉ D:= fun q => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (ds q)).1).1).2 (memU ar ua)
  have dx: D⊆ X:= ds.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  obtain ⟨H,lh,ih⟩:= linear_zeros (insert_subset (la.sub ua) dx)
    (by rw [card_insert_of_notMem du,dn]) ny (by omega) (by
      intro w hw
      rcases mem_insert.mp hw with e'|wD
      · rw [e']; exact ux _ hu
      obtain ⟨wZ,we⟩:= mem_sdiff.mp (ds wD)
      obtain ⟨wM,wm⟩:= mem_sdiff.mp wZ
      exact hM w (mem_sdiff.mpr ⟨wM,fun a => (mem_union.mp a).elim we wm⟩))
  exact ⟨H,lh,dn.ge.trans (card_le_card (subset_inter (ds.trans sdiff_subset)
    ((subset_insert ..).trans ih))),not_disjoint_iff.mpr ⟨u,ih (mem_insert_self ..),
      mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp hu).1)⟩⟩
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem miss_trip (hy: y∈ M X R) :
    ∃ k,L X k∧ (k∩ M X R).card=3∧ y∉ k:= by
  obtain ⟨r,g,c⟩:= (s.small _ s.hr).1.2 y hy
  let f:= fun i => X.filter fun p => (r i).1*p.1+(r i).2.1*p.2+(r i).2.2=0
  have lf (i): L X (f i):= ⟨r i,g i,rfl⟩
  have no (i): y∉ f i:= fun h => (c y hy).mp ⟨i,(mem_filter.mp h).2⟩ rfl
  have sub: (M X R).erase y⊆ f 0∩ M X R∪ f 1∩ M X R:= by
    intro t ht
    obtain ⟨ty,tm⟩:= mem_erase.mp ht
    obtain ⟨i,ih⟩:= (c t tm).mpr ty
    have u: t∈ f i∩ M X R:= mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp tm).1,ih⟩,tm⟩
    fin_cases i
    · exact mem_union_left _ u
    exact mem_union_right _ u
  have n:= (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem hy,(s.small _ s.hr).1.1] at n
  by_cases h: (f 0∩ M X R).card=3
  · exact ⟨f 0,lf 0,h,no 0⟩
  have t:= (s.small _ s.hr).2 _ (lf 0)
  have v:= (s.small _ s.hr).2 _ (lf 1)
  exact ⟨f 1,lf 1,by omega,no 1⟩
theorem three_trips: ∃ J: F,J.card=3∧ ∀ m∈ J,L X m∧ (m∩ M X R).card=3:= by
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (M X R).card by rw [(s.small _ s.hr).1.1];decide)
  obtain ⟨k,lk,nk,_⟩:= s.miss_trip hy
  obtain ⟨z,hz⟩:= card_pos.mp (show 0 < (k∩ M X R).card by omega)
  obtain ⟨l,ll,nl,zl⟩:= s.miss_trip (mem_inter.mp hz).2
  have ne: k≠ l:= fun e => zl (e ▸ (mem_inter.mp hz).1)
  have d: ¬ Disjoint (k∩ M X R) (l∩ M X R):= by
    intro w
    have sub: k∩ M X R∪ l∩ M X R⊆ M X R:= union_subset inter_subset_right inter_subset_right
    have eq:= eq_of_subset_of_card_le sub (by
      rw [card_union_of_disjoint w,nk,nl,(s.small _ s.hr).1.1])
    have v:= vanishing_zero (s.small _ s.hr).1 (lin X k * lin X l)
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
        (linDegree (X:= X) (l:= k) lk).le (linDegree (X:= X) (l:= l) ll).le)) (by
      intro p hp
      rw [map_mul,mul_eq_zero,linValue lk (mem_sdiff.mp hp).1,linValue ll (mem_sdiff.mp hp).1]
      rw [← eq] at hp
      exact (mem_union.mp hp).imp (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1))
    exact mul_ne_zero (lin_prime (linDegree lk)).ne_zero (lin_prime (linDegree ll)).ne_zero v
  obtain ⟨p,hk,hl⟩:= not_disjoint_iff.mp d
  obtain ⟨m,lm,nm,pm⟩:= s.miss_trip (mem_inter.mp hk).2
  have km: k≠ m:= fun e => pm (e ▸ (mem_inter.mp hk).1)
  have lm': l≠ m:= fun e => pm (e ▸ (mem_inter.mp hl).1)
  refine ⟨{k,l,m},card_eq_three.mpr ⟨_,_,_,ne,km,lm',rfl⟩,?_⟩
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨lk,nk⟩
  · exact ⟨ll,nl⟩
  exact ⟨lm,nm⟩
theorem hits_total {D: F} (inc: active X (A∪ B)⊆ D) :
    70≤ ∑ m∈ D,(who X (A∪ B) m).card:= by
  calc
    _=∑ _t∈ A∪ B,7:= by
      rw [sum_const,smul_eq_mul,card_union_of_disjoint s.dab,s.a5,s.b5]
    _≤ _:= by
      simp only [who,card_filter]
      rw [sum_comm (s:= D)]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨T,ct⟩:= (mem_union.mp ht).elim s.cov s.swap.cov
      rw [← card_filter]
      exact ct.1.ge.trans (card_le_card (fun m hm =>
        mem_filter.mpr ⟨inc (mem_active.mpr ⟨t,ht,T,ct,hm⟩),T,ct,hm⟩))
theorem pair_cost {D: F} (ls: ∀ m∈ D,L X m) :
    ∑ m∈ D,(m∩ M X R).card.choose 2≤ 15:= by
  let P:= fun m: N => powersetCard 2 (m∩ M X R)
  have sub: D.biUnion P⊆ powersetCard 2 (M X R):= by
    intro t ht
    obtain ⟨m,_,u⟩:= mem_biUnion.mp ht
    obtain ⟨i,n⟩:= mem_powersetCard.mp u
    exact mem_powersetCard.mpr ⟨i.trans inter_subset_right,n⟩
  have dis: Set.PairwiseDisjoint ↑D P:= by
    intro m hm l hl ne
    refine disjoint_left.mpr fun t tm tl => ?_
    obtain ⟨u,n⟩:= mem_powersetCard.mp tm
    have v:= (mem_powersetCard.mp tl).1
    have h:= (card_le_card (subset_inter (u.trans inter_subset_left) (v.trans inter_subset_left))).trans
      ((ls _ hm).meet (ls _ hl) ne)
    omega
  have cost:= card_le_card sub
  rw [card_biUnion dis,card_powersetCard,(s.small _ s.hr).1.1] at cost
  simp only [P,card_powersetCard] at cost
  exact cost
theorem per_slot (hm: m∈ active X (A∪ B))
    (no: ¬ (2≤ (who X A m).card∧ 2≤ (who X B m).card)) :
    (who X (A∪ B) m).card + (if (who X (A∪ B) m).card=1 then 1 else 0) +
      (if (m∩ M X R).card=3 then 1 else 0)≤ 2 + (m∩ M X R).card.choose 2:= by
  obtain ⟨a,b,r,u,v,w⟩:= s.profile hm
  rw [who_union,card_union_of_disjoint (who_disjoint X m s.dab)]
  generalize (m∩ M X R).card= k at *
  interval_cases k <;> norm_num [Nat.choose] <;> split_ifs <;> omega
theorem slot_count (no: ∀ m∈ active X (A∪ B),
    ¬ (2≤ (who X A m).card∧ 2≤ (who X B m).card)) :
    58 + ((active X (A∪ B)).filter fun m => (who X (A∪ B) m).card=1).card ≤
      2 * (active X (A∪ B)).card:= by
  obtain ⟨J,nj,ls⟩:= s.three_trips
  let D:= active X (A∪ B)
  let Y:= D.filter fun m => (who X (A∪ B) m).card=1
  let F':= D∪ J
  have ld: ∀ m∈ F',L X m:= by
    intro m hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨_,_,T,ct,mt⟩:= mem_active.mp h
      exact ct.2.1 _ mt
    exact (ls _ h).1
  have cost:= s.pair_cost ld
  have total:= s.hits_total (show active X (A∪ B)⊆ F' from subset_union_left)
  have counts {E: F} (sub: E⊆ F') :
      (∑ m∈ F',if m∈ E then 1 else 0)= E.card:= by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have per (m) (hm:m∈ F') :
      (who X (A∪ B) m).card + (if m∈ Y then 1 else 0) + (if m∈ J then 1 else 0) ≤
        (if m∈ D then 1 else 0) * 2 + (m∩ M X R).card.choose 2:= by
    by_cases h: m∈ D
    · have t:= s.per_slot h (no m h)
      unfold Y
      simp only [mem_filter,and_iff_right h,if_pos h,one_mul]
      by_cases j: m∈ J
      · rw [if_pos j]
        rwa [if_pos (ls _ j).2] at t
      rw [if_neg j]
      omega
    have j:= (mem_union.mp hm).resolve_left h
    have ny: m∉ Y:= fun y => h (mem_filter.mp y).1
    have n: (who X (A∪ B) m).card=0:= by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro t ht
      exact h (mem_active.mpr ⟨t,mem_who.mp ht⟩)
    rw [if_neg h,if_neg ny,if_pos j,n,(ls _ j).2]
    decide
  have all:= sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,
    counts ((filter_subset _ D).trans subset_union_left),
    counts subset_union_right,counts subset_union_left,nj] at all
  change 58 + (D.filter fun m => (who X (A∪ B) m).card=1).card≤ 2 * D.card
  omega
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
theorem combine_one {D E: N} (gc: IsGC 7 X) (lm: L X m)
    (sub: D⊆ X) (cov: ∀ t∈ D,∃ T,Cov X t T) {g: Curve}
    (dg: g.totalDegree≤ 6) (dv: lin X m ∣ g)
    (supp: ∀ t∈ X,valAt t g≠0↔ t∈ D)
    (few: D.card≤ 4) (known: E⊆ D) (use: E⊆ who X D m) (two: 2≤ E.card) :
    D⊆ who X D m:= by
  intro t ht
  by_cases h: t∈ E
  · exact use h
  have diff: (D \ E).card≤ 1+1:= by rw [card_sdiff_of_subset known]; omega
  obtain ⟨H,e⟩:= Free.small diff (fun w => if w= t then 1 else 0)
  have dh: H.val.totalDegree≤ 1:= (mem_restrictTotalDegree _ _ _).mp H.property
  have tu: t∈ insert t E:= mem_insert_self ..
  have em:= insert_subset ht known
  refine mem_who.mpr ⟨ht,(mem_who.mp (force_user gc lm tu (em.trans sub)
    (fun _ q => cov _ (em q)) ?_ (g * H.val) ((totalDegree_mul ..).trans (Nat.add_le_add dg dh))
    (dvd_mul_of_dvd_left dv _) ?_ ?_)).2⟩
  · intro a ha at'
    exact mem_who.mpr ⟨ha,(mem_who.mp (use ((mem_insert.mp ha).resolve_left at'))).2⟩
  · rw [map_mul,e t (mem_sdiff.mpr ⟨ht,h⟩),if_pos rfl,mul_one]
    exact (supp _ (sub ht)).mpr ht
  intro p px pn
  rw [map_mul]
  by_cases pd: p∈ D
  · rw [mem_insert,not_or] at pn
    rw [e p (mem_sdiff.mpr ⟨pd,pn.2⟩),if_neg pn.1,mul_zero]
  have z:= not_not.mp (mt (supp _ px).mp pd)
  rw [z,zero_mul]
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem two_exact {g: Curve} (u: y∈ who X A m) (dg: g.totalDegree≤ 2)
    (ny: valAt y g≠0) (n: (who X A m).card=2)
    (off: ∀ t∈ A \ m,t∉ who X A m→ valAt t g=0) :
    ∀ t∈ A,valAt t g≠0∧ t∉ m↔ t∈ who X A m:= by
  obtain ⟨lm,mr,_⟩:= s.mixed_line u
  have ns:= s.four_left lm mr (s.hitA n.ge).1
  have sub: who X A m⊆ A \ m:= fun _ h => who_out h
  let P:= (A \ m) \ who X A m
  have np: P.card=2:= by unfold P; rw [card_sdiff_of_subset sub,ns,n]
  intro t ta
  constructor
  · exact fun h => Classical.byContradiction fun bad => h.1 (off t (mem_sdiff.mpr ⟨ta,h.2⟩) bad)
  intro ht
  refine ⟨?_,(mem_sdiff.mp (sub ht)).2⟩
  intro hz
  have c:= zero_cap (s.line (mem_sdiff.mp s.a).1) (mem_who.mp u).1
    (insert_subset ta (show P⊆ A from sdiff_subset.trans sdiff_subset)) g ny (by
      intro v hv
      rcases mem_insert.mp hv with eq|w
      · exact eq.symm ▸ hz
      exact off _ (mem_sdiff.mp w).1 (mem_sdiff.mp w).2)
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 ht),np] at c
  omega
theorem quad_support {g: Curve} (hy: y∈ who X A m)
    (dg: g.totalDegree≤ 2) (qm: ∀ t∈ M X R \ m,valAt t g=0)
    (four: (who X (A∪ B) m).card=4)
    (exactly: ∀ t∈ A∪ B,valAt t g≠0∧ t∉ m↔ t∈ who X (A∪ B) m)
    : ∃ f: Curve,f.totalDegree≤ 6∧ (∀ t∈ X,valAt t f≠0↔ t∈ who X (A∪ B) m)
      ∧ (who X (A∪ B) m).card=4:= by
  obtain ⟨lm,_,_⟩:= s.mixed_line hy
  let K:= insert V (S∩ R)
  have il: ∀ l∈ K,L X l:= fun _ h =>
    s.line ((insert_subset (mem_sdiff.mp s.v).1 inter_subset_right: K⊆ R) h)
  have n: K.card≤ 3:= (card_insert_le ..).trans (by rw [s.two])
  let f:= Paired.pencil X K * lin X m * g
  have df: f.totalDegree≤ 6:= by
    unfold f
    refine (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_mul ..).trans ?_) dg)
    rw [pencilDegree il,linDegree lm]
    exact Nat.add_le_add_right n _
  let D:= who X (A∪ B) m
  have sub: D⊆ A∪ B:= filter_subset _ _
  have supp (t) (tx:t∈ X): valAt t f≠0↔ t∈ D:= by
    unfold f
    rw [map_mul,map_mul,Ne,mul_eq_zero,mul_eq_zero,pencilZero il tx,linValue lm tx,not_or,not_or]
    constructor
    · rintro ⟨⟨tk,tm⟩,ng⟩
      rcases or_assoc.symm.mp (s.cover_three tx tk) with hab|hd
      · exact (exactly _ (mem_union.mpr hab)).mp ⟨ng,tm⟩
      exact (ng (qm t (mem_sdiff.mpr ⟨hd,tm⟩))).elim
    intro h
    obtain ⟨ng,tm⟩:= (exactly t (sub h)).mpr h
    refine ⟨⟨?_,tm⟩,ng⟩
    rw [show K= insert V (S∩ R) from rfl,biUnion_insert]
    exact fun w => (s.as_off (sub h)).2 ((mem_union.mp w).elim
      (fun v => mem_union_left _ (mem_union_left _ v)) (mem_union_right _))
  exact ⟨f,df,supp,four⟩
end Clean
theorem four_dichotomy {D: N} (gc: IsGC 7 X)
    (sub: D⊆ X) (cov: ∀ t∈ D,∃ T,Cov X t T)
    {f: Curve} (df: f.totalDegree≤ 6) (supp: ∀ t∈ X,valAt t f≠0↔ t∈ D) (n: D.card=4)
    (hy: y∈ who X D l) (hz: z∈ who X D l) (ne: y≠ z) :
    D⊆ who X D l∨ D \ {y,z}⊆ l:= by
  obtain ⟨yd,T,cy,yt⟩:= mem_who.mp hy
  obtain ⟨zd,T',cz,zt⟩:= mem_who.mp hz
  have ll:= cy.2.1 _ yt
  have iw: ({y,z}: N)⊆ who X D l:= insert_subset hy (singleton_subset_iff.mpr hz)
  have id': ({y,z}: N)⊆ D:= insert_subset yd (singleton_subset_iff.mpr zd)
  by_cases dvd: lin X l ∣ f
  · exact Or.inl (combine_one gc ll sub cov df dvd supp n.le id' iw (card_pair ne).ge)
  right
  have small: (D \ {y,z}).card < (1+2)*(1+1)/2:= by
    rw [card_sdiff_of_subset id',card_pair ne,n]; decide
  obtain ⟨H,nh,dh,vh⟩:= small_vanishing 1 (D \ {y,z}) small
  have pri:= lin_prime (linDegree (X:= X) (l:= l) ll)
  have div: lin X l ∣ f*H:= divisor_of_pair gc
    (pencilSeparates (T:= T) cy (sub yd)) (pencilSeparates (T:= T') cz (sub zd))
    (dvd_prod_of_mem (lin X) yt) (dvd_prod_of_mem (lin X) zt)
    ((totalDegree_mul ..).trans (Nat.add_le_add df dh)) (by
      intro t tx ty tz
      rw [map_mul]
      by_cases td: t∈ D
      · rw [vh _ (mem_sdiff.mpr ⟨td,by simp [ty,tz]⟩),mul_zero]
      rw [not_not.mp (mt (supp _ tx).mp td),zero_mul])
  have lh:= (pri.dvd_or_dvd div).resolve_left dvd
  have eq: H.totalDegree=1:= by
    obtain ⟨w,hw⟩:= lh
    have nz: lin X l * w≠0:= hw ▸ nh
    rw [hw,totalDegree_mul_of_isDomain pri.ne_zero (right_ne_zero_of_mul nz),linDegree ll] at dh ⊢
    omega
  have back:= pri.irreducible.dvd_symm (lin_prime eq).irreducible lh
  intro t ht
  have d:= map_dvd (valAt t) back
  rw [vh t ht,zero_dvd_iff] at d
  exact (linValue ll (sub (mem_sdiff.mp ht).1)).mp d
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem outside_triple (r: (m∩ M X R).card≤2) :
    ∃ E⊆ M X R \ m,E.card=3∧ Free E 1:= by
  let D:= M X R \ m
  have dx: D⊆ X:= sdiff_subset.trans sdiff_subset
  have lo: 4≤ D.card:= by
    have t:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,(s.small _ s.hr).1.1] at t
    unfold D
    omega
  obtain ⟨H,lh,hi⟩:= two_on_line dx (by omega)
  obtain ⟨u,hu,v,hv,ne⟩:= one_lt_card.mp hi
  have cap: (D∩ H).card≤ 3:= (card_le_card (show D∩ H⊆ M X R∩ H from inter_subset_inter
    sdiff_subset Subset.rfl)).trans (by rw [inter_comm]; exact (s.small _ s.hr).2 H lh)
  have t:= card_sdiff_add_card_inter D H
  obtain ⟨w,hw⟩:= card_pos.mp (show 0 < (D\H).card by omega)
  obtain ⟨ud,uh⟩:= mem_inter.mp hu
  obtain ⟨vd,vh⟩:= mem_inter.mp hv
  obtain ⟨wd,wh⟩:= mem_sdiff.mp hw
  have sub: ({u,v}: N)⊆ H:= insert_subset uh (singleton_subset_iff.mpr vh)
  have gap: Disjoint ({w}: N) H:= disjoint_singleton_left.mpr wh
  refine ⟨{u,v}∪{w},union_subset (insert_subset ud (singleton_subset_iff.mpr vd))
    (singleton_subset_iff.mpr wd),?_,free_add_row lh sub (singleton_subset_iff.mpr (dx wd)) gap
      (Free.small (n:=0) (by simp)) (card_pair ne).le⟩
  rw [card_union_of_disjoint (gap.symm.mono_left sub),card_pair ne,card_singleton]
theorem quad_not_zero (r: (m∩ M X R).card≤2) {g: Curve} (dg: g.totalDegree≤ 2)
    (ny: valAt y g≠0) (qm: ∀ t∈ M X R \ m,valAt t g=0)
    {C: N} (cb: C⊆ B) (nc: C.card=2)
    (zc: ∀ t∈ C,valAt t g=0) (zb: z∈ B) (out: z∉ C): valAt z g≠0:= by
  obtain ⟨E,es,ne,fr⟩:= s.outside_triple r
  have br:= (mem_sdiff.mp s.b).1
  have d: Disjoint E B:= disjoint_left.mpr fun _ h b =>
    (mem_sdiff.mp (mem_sdiff.mp (es h)).1).2 (memU br b)
  have ex:= es.trans (sdiff_subset.trans (show M X R⊆ X from sdiff_subset))
  have sub:= insert_subset zb cb
  have n: (insert z C).card=3:= by rw [card_insert_of_notMem out,nc]
  have free:= free_add_row (s.line br) sub ex d fr n.le
  intro u
  have g0:= free.zero (by rw [card_union_of_disjoint (d.symm.mono_left sub),n,ne]) dg (by
    intro t ht
    rcases mem_union.mp ht with h|h
    · rcases mem_insert.mp h with e|e
      · exact e.symm ▸ u
      exact zc t e
    exact qm t (es h))
  exact ny (by rw [g0,map_zero])
theorem support_four (a: (who X A m).card=2) (b: (who X B m).card=2) :
    ∃ f: Curve,f.totalDegree≤ 6∧ (∀ t∈ X,valAt t f≠0↔ t∈ who X (A∪ B) m)
      ∧ (who X (A∪ B) m).card=4:= by
  obtain ⟨y,z,ne,eq⟩:= card_eq_two.mp a
  have hy: y∈ who X A m:= by simp [eq]
  have hz: z∈ who X A m:= by simp [eq]
  obtain ⟨lm,mr,_⟩:= s.mixed_line hy
  have r: (m∩ M X R).card≤ 2:= by
    by_contra! hi
    have t:= (s.small _ s.hr).2 m lm
    have f:= s.three_full (by omega: (m∩ M X R).card=3) (by omega) (s.hitA a.ge).1
    omega
  obtain ⟨g,dg,ny,qa,qm⟩:= s.two_quad hy hz ne
  have oa: ∀ t∈ A \ m,t∉ who X A m→ valAt t g=0:= by
    intro t ht tn
    rw [eq,mem_insert,mem_singleton,not_or] at tn
    exact qa t ht tn.1 tn.2
  have ea:= s.two_exact hy dg ny a oa
  have n:= s.swap.four_left lm mr (s.swap.hitA b.ge).1
  let C:= (B \ m) \ who X B m
  have cb: C⊆ B:= sdiff_subset.trans sdiff_subset
  have nc: C.card=2:= by unfold C; rw [card_sdiff_of_subset (fun _ h => who_out h),n,b]
  have zc (p) (hp: p∈ C): valAt p g=0:= by
    by_contra np
    obtain ⟨pbm,pn⟩:= mem_sdiff.mp hp
    obtain ⟨pb,pm⟩:= mem_sdiff.mp pbm
    obtain ⟨H,e⟩:= Free.small (n:=1) nc.le (fun w => if w= p then 1 else 0)
    have dh: H.val.totalDegree≤ 1:= (mem_restrictTotalDegree _ _ _).mp H.property
    have pn': p∉ who X (A∪ B) m:= fun h => pn (mem_who.mpr ⟨pb,(mem_who.mp h).2⟩)
    apply pn'
    apply s.propagate lm (mem_sdiff.mpr ⟨mem_union_right A pb,pm⟩)
      ((totalDegree_mul g H.val).trans (Nat.add_le_add dg dh))
    · rw [map_mul,e p hp,if_pos rfl,mul_one]
      exact np
    · intro t ht
      rw [map_mul,qm t ht,zero_mul]
    intro t ht tp tn
    obtain ⟨tu,tm⟩:= mem_sdiff.mp ht
    rw [who_union] at tn
    rcases mem_union.mp tu with ta|tb
    · rw [map_mul,oa _ (mem_sdiff.mpr ⟨ta,tm⟩) (fun h => tn (mem_union_left _ h)),zero_mul]
    have tc: t∈ C:= mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨tb,tm⟩,fun h => tn (mem_union_right _ h)⟩
    rw [map_mul,e t tc,if_neg tp,mul_zero]
  have four: (who X (A∪ B) m).card=4:= by
    rw [who_union,card_union_of_disjoint (who_disjoint X m s.dab),a,b]
  apply s.quad_support hy dg qm four
  intro t tu
  rcases mem_union.mp tu with ta|tb
  · rw [ea t ta]
    exact ⟨fun h => mem_who.mpr ⟨tu,(mem_who.mp h).2⟩,
      fun h => mem_who.mpr ⟨ta,(mem_who.mp h).2⟩⟩
  constructor
  · intro h
    by_contra no
    exact h.1 (zc _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨tb,h.2⟩,
      fun e => no (mem_who.mpr ⟨tu,(mem_who.mp e).2⟩)⟩))
  intro h
  have ht:= mem_who.mpr (show t∈ B∧ ∃ T,Cov X t T∧ m∈ T from ⟨tb,(mem_who.mp h).2⟩)
  exact ⟨s.quad_not_zero r dg ny qm cb nc zc tb (fun e => (mem_sdiff.mp e).2 ht),
    (mem_sdiff.mp (who_out h)).2⟩
theorem four_split (a: (who X A m).card=2) (b: (who X B m).card=2)
    (hy: y∈ who X (who X (A∪ B) m) l) (hz: z∈ who X (who X (A∪ B) m) l) (ne: y≠ z) :
    who X (A∪ B) m⊆ who X (A∪ B) l∨ who X (A∪ B) m \ {y,z}⊆ l:= by
  obtain ⟨f,df,supp,four⟩:= s.support_four a b
  have sub: who X (A∪ B) m⊆ A∪ B:= filter_subset _ _
  have cov (t) (ht:t∈ who X (A∪ B) m): ∃ T,Cov X t T:= (mem_union.mp (sub ht)).elim s.cov s.swap.cov
  rcases four_dichotomy s.gc (fun _ h => s.subAB (sub h)) cov df supp four hy hz ne with v|v
  · exact .inl (fun _ h => mem_who.mpr ⟨sub h,(mem_who.mp (v h)).2⟩)
  exact .inr v
theorem four_same (a: (who X A m).card=2) (b: (who X B m).card=2)
    (hy: y∈ who X (who X A m) l) (hz: z∈ who X (who X A m) l) (ne: y≠ z) :
    who X (A∪ B) m⊆ who X (A∪ B) l:= by
  have lift {t} (ht: t∈ who X (who X A m) l): t∈ who X (who X (A∪ B) m) l:= by
    rw [who_union]; exact mem_who.mpr ⟨mem_union_left _ (mem_who.mp ht).1,(mem_who.mp ht).2⟩
  rcases s.four_split a b (lift hy) (lift hz) ne with u|u
  · exact u
  obtain ⟨yu,T,ct,lt⟩:= mem_who.mp hy
  have ya:= (mem_who.mp yu).1
  have za:= (mem_who.mp (mem_who.mp hz).1).1
  have br:= (mem_sdiff.mp s.b).1
  have off:= disjoint_left.mp (s.off ya ct) lt
  have sub: who X B m⊆ B∩ l:= by
    intro t ht
    have tb:= (mem_who.mp ht).1
    refine mem_inter.mpr ⟨tb,u (mem_sdiff.mpr ⟨?_,?_⟩)⟩
    · rw [who_union]
      exact mem_union_right _ ht
    rw [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => disjoint_right.mp s.dab tb (e.symm ▸ ya),
      fun e => disjoint_right.mp s.dab tb (e.symm ▸ za)⟩
  have h:= (card_le_card sub).trans ((s.line br).meet (ct.2.1 _ lt) (fun e => off (e ▸ br)))
  omega
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
namespace Clean
variable (s : Clean X G R x S V A B)
include s
private def thin (X A B: N) :=
  ∀ m∈ active X (A∪ B),¬ (2≤ (who X A m).card∧ 2≤ (who X B m).card)
theorem light (u: thin X A B) (hm: m∈ active X (A∪ B)) :
    2*(who X (A∪ B) m).card≤ 4+(m∩ M X R).card+(if (m∩ M X R).card=3 then 1 else 0):= by
  have no:= u m hm
  obtain ⟨a,b,r,i,j,h⟩:= s.profile hm
  rw [who_union,card_union_of_disjoint (who_disjoint X m s.dab)]
  split_ifs <;> omega
theorem overlap (lk: L X k) (nk: (k∩ M X R).card=3)
    (ll: L X l) (nl: (l∩ M X R).card=3): ¬ Disjoint (k∩ M X R) (l∩ M X R):= by
  intro w
  have sub: k∩ M X R∪ l∩ M X R⊆ M X R:= union_subset inter_subset_right inter_subset_right
  have eq:= eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint w,nk,nl,(s.small _ s.hr).1.1])
  have v:= vanishing_zero (s.small _ s.hr).1 (lin X k * lin X l)
    ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
      (linDegree (X:= X) (l:= k) lk).le (linDegree (X:= X) (l:= l) ll).le)) (by
    intro p hp
    rw [map_mul,mul_eq_zero,linValue lk (mem_sdiff.mp hp).1,linValue ll (mem_sdiff.mp hp).1]
    rw [← eq] at hp
    exact (mem_union.mp hp).imp (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1))
  exact mul_ne_zero (lin_prime (linDegree lk)).ne_zero (lin_prime (linDegree ll)).ne_zero v
theorem four_fan {D: F} (u: thin X A B) (sub: D⊆ active X (A∪ B))
    (dis: Set.PairwiseDisjoint ↑D (fun m => m∩ M X R))
    (cov: ∀ y∈ A∪ B,∃ m∈ D,y∈ who X (A∪ B) m): 4≤ D.card:= by
  have line (m) (h:m∈ D): L X m:= by
    obtain ⟨_,_,T,ct,mt⟩:= mem_active.mp (sub h)
    exact ct.2.1 _ mt
  have few: (D.filter fun m => (m∩ M X R).card=3).card≤ 1:= by
    apply card_le_one.mpr
    intro k hk l hl
    obtain ⟨kd,nk⟩:= mem_filter.mp hk
    obtain ⟨ld,nl⟩:= mem_filter.mp hl
    by_contra ne
    exact s.overlap (line _ kd) nk (line _ ld) nl (dis kd ld ne)
  have cost: ∑ m∈ D,(m∩ M X R).card≤ 6:= by
    rw [← card_biUnion dis]
    exact (card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_right))).trans
      (show (M X R).card≤ 6 from (s.small _ s.hr).1.1.le)
  have total:= (card_le_card (show A∪ B⊆ D.biUnion (who X (A∪ B)) from
    fun _ h => mem_biUnion.mpr (cov _ h))).trans card_biUnion_le
  rw [card_union_of_disjoint s.dab,s.a5,s.b5] at total
  have c:= sum_le_sum fun m hm => s.light u (sub hm)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,← mul_sum] at c
  omega
theorem mark_lb (u: thin X A B) (hp: p∈ V∪ U (S∩ R)) :
    4≤ (fanD (active X (A∪ B)) p).card:= by
  have pr: p∈ U R:= (mem_union.mp hp).elim (memU (mem_sdiff.mp s.v).1)
    (fun e => biUnion_subset_biUnion_of_subset_left _ inter_subset_right e)
  apply s.four_fan u (filter_subset ..)
  · intro k hk l hl ne
    obtain ⟨ka,pk⟩:= mem_filter.mp hk
    obtain ⟨la,pl⟩:= mem_filter.mp hl
    obtain ⟨_,_,T,ct,kt⟩:= mem_active.mp ka
    obtain ⟨_,_,T',ct',lt⟩:= mem_active.mp la
    refine disjoint_left.mpr fun y hy h' => ?_
    have e:= card_le_one.mp ((ct.2.1 _ kt).meet (ct'.2.1 _ lt) ne)
      _ (mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_inter.mp h').1⟩) _ (mem_inter.mpr ⟨pk,pl⟩)
    exact (mem_sdiff.mp (mem_inter.mp hy).2).2 (e.symm ▸ pr)
  intro y hy
  have py: p≠ y:= by
    intro e
    apply (s.as_off hy).2
    rw [← e]
    exact (mem_union.mp hp).elim (fun h => mem_union_left _ (mem_union_left _ h)) (mem_union_right _)
  obtain ⟨T,ct⟩:= (mem_union.mp hy).elim s.cov s.swap.cov
  obtain ⟨m,mt,pm⟩:= mem_biUnion.mp (show p∈ U T by rw [ct.2.2];exact mem_erase.mpr ⟨py,s.node pr⟩)
  exact ⟨m,mem_filter.mpr ⟨mem_active.mpr ⟨_,hy,T,ct,mt⟩,pm⟩,mem_who.mpr ⟨hy,T,ct,mt⟩⟩
theorem spare_lb (u: thin X A B): 4≤ (spares (active X (A∪ B)) V).card:= by
  apply s.four_fan u (filter_subset ..)
  · intro k hk l hl ne
    exact (s.spare_cluster k hk l hl ne).mono inter_subset_left inter_subset_left
  intro y hy
  obtain ⟨T,ct⟩:= (mem_union.mp hy).elim s.cov s.swap.cov
  obtain ⟨m,ms⟩:= card_pos.mp (show 0 < (spares T V).card by rw [(s.split hy ct).1];decide)
  obtain ⟨mt,mv⟩:= mem_filter.mp ms
  exact ⟨m,mem_filter.mpr ⟨mem_active.mpr ⟨_,hy,T,ct,mt⟩,mv⟩,mem_who.mpr ⟨hy,T,ct,mt⟩⟩
theorem pure_four (u: thin X A B) (a: (who X A m).card=4) :
    Disjoint m B:= by
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (who X A m).card by omega)
  obtain ⟨lm,mr,act⟩:= s.mixed_line hy
  have g:= s.boundA act
  have c:= (s.small _ s.hr).2 _ lm
  have r: (m∩ M X R).card=3:= by omega
  have no:= u m act
  obtain ⟨_,_,_,_,_,fin⟩:= s.profile act
  have b: (who X B m).card=0:= by
    have d:= fin r (by omega)
    omega
  have ar:= (mem_sdiff.mp s.a).1
  have br:= (mem_sdiff.mp s.b).1
  have ca:= left_count (s.line ar) lm (fun e => mr (e ▸ ar)) (s.hitA (m:= m) (by omega)).1
  rw [s.a5] at ca
  have empty:= card_eq_zero.mp (show (leftOn X A m).card=0 by omega)
  by_contra h
  have cb:= left_count (s.line br) lm (fun e => mr (e ▸ br)) h
  rw [s.b5] at cb
  obtain ⟨t,ht⟩:= card_pos.mp (show 0 < (leftOn X B m).card by omega)
  apply s.swap.not_freeA lm ht
  change Free (leftOn X (B∪ A) m∪(M X R \ m)) 3
  rw [left_join,empty,union_empty]
  have zx: M X R \ m⊆ X:= sdiff_subset.trans sdiff_subset
  have zb: Disjoint (M X R \ m) B:= disjoint_left.mpr fun _ q k =>
    (mem_sdiff.mp (mem_sdiff.mp q).1).2 (memU br k)
  have t:= card_sdiff_add_card_inter (M X R) m
  rw [inter_comm,r,(s.small _ s.hr).1.1] at t
  exact free_add_row (s.line br) left_sub zx zb (Free.small (n:=2) (by omega)) (by omega)
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
theorem once_match (ct: Matches T D) (pd: p∈ D) :
    (T.filter fun l => p∈ l).card=1:= by
  obtain ⟨m,hm,pm⟩:= mem_biUnion.mp (ct.1 pd)
  apply le_antisymm _ (card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,pm⟩⟩)
  refine (card_le_card (show T.filter (fun l => p∈ l)⊆{m} from ?_)).trans (card_singleton _).le
  intro n hn
  obtain ⟨nt,pn⟩:= mem_filter.mp hn
  rw [mem_singleton]
  by_contra ne
  have sub: D⊆(T.erase n).biUnion fun l => D∩ l:= by
    intro t ht
    obtain ⟨k,hk,tk⟩:= mem_biUnion.mp (ct.1 ht)
    by_cases e: k= n
    · subst k
      have u:= card_le_one.mp (ct.2.2 _ nt).le _ (mem_inter.mpr ⟨ht,tk⟩)
        _ (mem_inter.mpr ⟨pd,pn⟩)
      exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨Ne.symm ne,hm⟩,mem_inter.mpr ⟨ht,u.symm ▸ pm⟩⟩
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨e,hk⟩,mem_inter.mpr ⟨ht,tk⟩⟩
  have c: D.card≤ (T.erase n).card:= by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun k hk => (ct.2.2 k (mem_of_mem_erase hk)).le
  exact (card_erase_lt_of_mem nt).not_ge (ct.2.1.le.trans c)
theorem once_row (d: Clean X G R x S V A B) (hy: y∈ A) (cy: Cov X y T)
    (hp: p∈ U (R.erase A)): (T.filter fun l => p∈ l).card=1:= by
  obtain ⟨l,h,pl⟩:= mem_biUnion.mp hp
  obtain ⟨ne,hl⟩:= mem_erase.mp h
  rw [d.eq,mem_insert,mem_insert,mem_insert] at hl
  rcases hl with rfl|e|rfl|s
  · exact d.matchB hy cy _ pl
  · exact (ne e).elim
  · exact d.matchV hy cy _ pl
  exact once_match (d.matchK hy cy s) pl
theorem lin_delta (X l: N) (p t: Pt) :
    valAt t (lin X l) - valAt p (lin X l) =
      (t.1-p.1)*valAt p (pderiv 0 (lin X l)) + (t.2-p.2)*valAt p (pderiv 1 (lin X l)):= by
  simp [lin,form,valAt,pderiv_X]
  ring
theorem jet_factor (ls: ∀ l∈ T,L X l) (px: p∈ X)
    (one: (T.filter fun l => p∈ l).card=1) (nz: a≠0) :
    ∃ l∈ T,p∈ l∧ ∃ c: ℝ,c≠0∧ ∀ i: Fin 2,
      valAt p (pderiv i (C a * Paired.pencil X T))= c * valAt p (pderiv i (lin X l)):= by
  obtain ⟨l,e⟩:= card_eq_one.mp one
  obtain ⟨lt,pl⟩:= mem_filter.mp (show l∈ T.filter (fun n => p∈ n) by simp [e])
  have no: p∉ U (T.erase l):= by
    intro h
    obtain ⟨n,hn,pn⟩:= mem_biUnion.mp h
    have t: n∈ T.filter (fun u => p∈ u):= mem_filter.mpr ⟨mem_of_mem_erase hn,pn⟩
    rw [e,mem_singleton] at t
    exact (mem_erase.mp hn).1 t
  have ls': ∀ n∈ T.erase l,IsLine X n:= fun _ h => ls _ (mem_of_mem_erase h)
  refine ⟨l,lt,pl,a * valAt p (Paired.pencil X (T.erase l)),
    mul_ne_zero nz ((pencilZero ls' px).not.mpr no),?_⟩
  intro i
  have eq: Paired.pencil X T= lin X l * Paired.pencil X (T.erase l):= (mul_prod_erase T (lin X) lt).symm
  rw [eq,pderiv_C_mul,pderiv_mul,map_mul,map_add,map_mul,map_mul,
    (linValue (X:= X) (l:= l) (ls _ lt) px).mpr pl,show valAt p (C a)= a by simp [valAt]]
  ring
theorem jet_match (ls: ∀ l∈ T,L X l) (ls': ∀ l∈ T',L X l) (px: p∈ X)
    (one: (T.filter fun l => p∈ l).card=1)
    (two: (T'.filter fun l => p∈ l).card=1) (na: a≠0) (nb: b≠0)
    (eq: ∀ i: Fin 2,valAt p (pderiv i (C a * Paired.pencil X T - C b * Paired.pencil X T'))=0) :
    ∃ l∈ T∩ T',p∈ l:= by
  obtain ⟨l,lt,pl,c,nc,jc⟩:= jet_factor ls px one na
  obtain ⟨n,nt,pn,d,nd,jd⟩:= jet_factor ls' px two nb
  have same (i: Fin 2): c * valAt p (pderiv i (lin X l))= d * valAt p (pderiv i (lin X n)):= by
    have h:= eq i
    rwa [map_sub,map_sub,sub_eq_zero,jc,jd] at h
  have ll:= ls _ lt
  have ln:= ls' _ nt
  have v (t: Pt): c * valAt t (lin X l)= d * valAt t (lin X n):= by
    have hl:= lin_delta X l p t
    have hn:= lin_delta X n p t
    rw [(linValue (X:= X) (l:= l) ll px).mpr pl,sub_zero] at hl
    rw [(linValue (X:= X) (l:= n) ln px).mpr pn,sub_zero] at hn
    rw [hl,hn]
    linear_combination (t.1-p.1) * same 0 + (t.2-p.2) * same 1
  have e: l= n:= by
    ext t
    constructor
    · intro h
      have a':= v t
      rw [(linValue (X:= X) (l:= l) ll (ll.sub h)).mpr h,mul_zero] at a'
      exact (linValue (X:= X) (l:= n) ln (ll.sub h)).mp ((mul_eq_zero.mp a'.symm).resolve_left nd)
    intro h
    have a':= v t
    rw [(linValue (X:= X) (l:= n) ln (ln.sub h)).mpr h,mul_zero] at a'
    exact (linValue (X:= X) (l:= l) ll (ln.sub h)).mp ((mul_eq_zero.mp a').resolve_left nc)
  exact ⟨l,mem_inter.mpr ⟨lt,e.symm ▸ nt⟩,pl⟩
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
theorem proj_deg (ls: ∀ l∈ K,IsLine X l) (ck: K.card=4) (ln: L X n) (nk: n∉ K)
    (yn: n∈ T) (zn: n∈ T') (cy: Cov X y T) (cz: Cov X z T')
    (yx: y∈ X) (zx: z∈ X) (ne: y≠ z) (na: a≠0)
    {w: Curve} (eq: C a * Paired.pencil X T - C b * Paired.pencil X T'= Paired.pencil X K * w) :
    ∃ f: Curve,w= lin X n * f∧ f.totalDegree≤ 2:= by
  have sy:= pencilSeparates (X:= X) (T:= T) cy yx
  have sz:= pencilSeparates (X:= X) (T:= T') cz zx
  have nw: w≠0:= by
    intro e
    have v:= congrArg (valAt y) eq
    rw [map_sub,map_mul,map_mul,sz.2.2 _ yx ne,mul_zero,sub_zero,e,mul_zero,map_zero,
      show valAt y (C a)= a by simp [valAt]] at v
    exact mul_ne_zero na sy.2.1 v
  have dvd: lin X n ∣ Paired.pencil X K * w:= by
    rw [← eq]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_prod_of_mem (lin X) yn) _)
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (lin X) zn) _)
  have ni:= (lin_prime (linDegree (X:= X) (l:= n) ln))
  have no: ¬ lin X n ∣ Paired.pencil X K:= by
    intro bad
    obtain ⟨l,hl,u⟩:= cp_factor ni K (lin X) bad
    exact nk ((linEq (X:= X) (l:= n) (t:= l) ln (ls _ hl) u).symm ▸ hl)
  obtain ⟨f,hf⟩:= (ni.dvd_mul.mp dvd).resolve_left no
  refine ⟨f,hf,?_⟩
  have nf: f≠0:= fun e => nw (by rw [hf,e,mul_zero])
  have deg: (Paired.pencil X K * w).totalDegree≤ 7:= by
    rw [← eq]
    exact (totalDegree_sub ..).trans (max_le
      ((totalDegree_mul ..).trans (by simpa using sy.1)) ((totalDegree_mul ..).trans (by simpa using sz.1)))
  rw [totalDegree_mul_of_isDomain (pencilNonzero ls) nw,pencilDegree ls,ck,hf,
    totalDegree_mul_of_isDomain ni.ne_zero nf,linDegree ln] at deg
  omega
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
open MvPolynomial
variable {T' : F}
theorem two_jets {g: Curve} (gc: IsGC 7 X)
    (yx: y∈ X) (zx: z∈ X) (ne: y≠ z) (cy: Cov X y T) (cz: Cov X z T')
    (dg: g.totalDegree≤ 7) (ny: valAt y g≠0) (nz: valAt z g≠0)
    (van: ∀ t∈ X,t≠ y→ t≠ z→ valAt t g=0)
    (qx: q∈ X) (jets: ∀ i: Fin 2,valAt q (pderiv i g)=0)
    (oy: (T.filter fun l => q∈ l).card=1)
    (oz: (T'.filter fun l => q∈ l).card=1) :
    ∃ l∈ T∩ T',q∈ l:= by
  have ey:= pencilSeparates (T:= T) cy yx
  have ez:= pencilSeparates (T:= T') cz zx
  let a:= valAt y g / valAt y (Paired.pencil X T)
  let b:= -(valAt z g / valAt z (Paired.pencil X T'))
  have na: a≠0:= div_ne_zero ny ey.2.1
  have nb: b≠0:= neg_ne_zero.mpr (div_ne_zero nz ez.2.1)
  have e: C a * Paired.pencil X T - C b * Paired.pencil X T'= g:= by
    apply sub_eq_zero.mp
    apply vanishing_zero gc
    · exact (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans (max_le
        ((totalDegree_mul ..).trans (by simpa using ey.1))
        ((totalDegree_mul ..).trans (by simpa using ez.1)))) dg)
    intro t ht
    rw [map_sub,map_sub,map_mul,map_mul,show valAt t (C a)= a by simp [valAt],
      show valAt t (C b)= b by simp [valAt]]
    by_cases ty: t= y
    · unfold a
      rw [ty,ez.2.2 _ yx ne,mul_zero,sub_zero,div_mul_cancel₀ _ ey.2.1,sub_self]
    rw [ey.2.2 _ ht ty,mul_zero,zero_sub]
    by_cases tz: t= z
    · unfold b
      rw [tz,neg_mul,neg_neg,div_mul_cancel₀ _ ez.2.1,sub_self]
    rw [ez.2.2 _ ht tz,mul_zero,neg_zero,van t ht ty tz,sub_self]
  exact Clean.jet_match cy.2.1 cz.2.1 qx oy oz na nb (fun i => by rw [e];exact jets i)
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem four_common (a: (who X A m).card=2) (b: (who X B m).card=2) :
    ∃ J: F,J.card=3∧ m∈ J∧ (M X R⊆ U J) ∧
      ∀t∈ who X (A∪ B) m,∀T,Cov X t T→ J⊆ T:= by
  obtain ⟨y,z,ne,eq⟩:= card_eq_two.mp a
  have hy: y∈ who X A m:= by simp [eq]
  have hz: z∈ who X A m:= by simp [eq]
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp hy
  obtain ⟨za,T',cz,mt'⟩:= mem_who.mp hz
  obtain ⟨f,df,supp,_⟩:= s.support_four a b
  have lb:= s.line (mem_sdiff.mp s.b).1
  have la:= s.line (mem_sdiff.mp s.a).1
  let g:= lin X B * f
  have dg: g.totalDegree≤ 7:= (totalDegree_mul ..).trans
    (Nat.add_le_add (linDegree (X:= X) (l:= B) lb).le df)
  have nz {t} (h: t∈ who X A m): valAt t g≠0:= by
    have ta:= (mem_who.mp h).1
    unfold g
    rw [map_mul]
    exact mul_ne_zero ((linValue lb (la.sub ta)).not.mpr (disjoint_left.mp s.dab ta)) ((supp t (la.sub ta)).mpr
      (by rw [who_union];exact mem_union_left _ h))
  have van (t) (tx:t∈ X) (ty:t≠ y) (tz:t≠ z): valAt t g=0:= by
    unfold g
    rw [map_mul]
    by_cases tb: t∈ B
    · rw [(linValue lb tx).mpr tb,zero_mul]
    have v: valAt t f=0:= by
      by_contra h
      have u:= (supp t tx).mp h
      rw [who_union,eq] at u
      rcases mem_union.mp u with e|e
      · exact (mem_insert.mp e).elim ty (fun t => tz (mem_singleton.mp t))
      exact tb (mem_who.mp e).1
    rw [v,mul_zero]
  let J:= T∩ T'
  have off:= (s.off ya cy).mono_left (show J⊆ T from inter_subset_left)
  have sub: B \ who X B m⊆ J.biUnion (fun l => l∩ B):= by
    intro q hq
    obtain ⟨qb,qn⟩:= mem_sdiff.mp hq
    have qx:= lb.sub qb
    have fq: valAt q f=0:= by
      by_contra e
      exact qn (mem_who.mpr ⟨qb,(mem_who.mp ((supp q qx).mp e)).2⟩)
    have jet (i: Fin 2): valAt q (pderiv i g)=0:= by
      unfold g
      rw [pderiv_mul,map_add,map_mul,map_mul,(linValue lb qx).mpr qb,fq]
      ring
    obtain ⟨l,hl,ql⟩:= two_jets s.gc (la.sub ya) (la.sub za) ne cy cz dg
      (nz hy) (nz hz) van qx jet (s.matchB ya cy _ qb) (s.matchB za cz _ qb)
    exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨ql,qb⟩⟩
  have count: (B \ who X B m).card≤ ∑ _l∈ J,1:= by
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun l hl => ?_))
    exact (cy.2.1 _ (mem_inter.mp hl).1).meet lb (fun e =>
      disjoint_left.mp off hl (e.symm ▸ (mem_sdiff.mp s.b).1))
  rw [card_sdiff_of_subset (show who X B m⊆ B from filter_subset _ _),s.b5,b,
    sum_const,smul_eq_mul,mul_one] at count
  have n: 3≤ J.card:= count
  obtain ⟨up,_,six⟩:= s.common_rank s.v s.xv s.a s.av (s.gridA.symm ▸ ya)
    (s.gridA.symm ▸ za) ne cy cz (show J⊆ T∩ T' from Subset.rfl) off (by omega)
  have j3: J.card=3:= le_antisymm up n
  rw [j3] at six
  have incl: M X R⊆ U J:= by
    have h: M X R∩ U J= M X R:= eq_of_subset_of_card_le inter_subset_left (by
      rw [(s.small _ s.hr).1.1]
      exact six)
    exact inter_eq_left.mp h
  refine ⟨J,j3,mem_inter.mpr ⟨mt,mt'⟩,incl,?_⟩
  intro t ht W cw l hl
  have ly: y∈ who X (who X A m) l:= mem_who.mpr ⟨hy,T,cy,(mem_inter.mp hl).1⟩
  have lz: z∈ who X (who X A m) l:= mem_who.mpr ⟨hz,T',cz,(mem_inter.mp hl).2⟩
  obtain ⟨tu,Q,cq,lq⟩:= mem_who.mp (s.four_same a b ly lz ne ht)
  exact supports_eq s.gc (s.subAB tu) cq cw ▸ lq
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
theorem free_cubic (sub: D⊆ X) (sz: D.card≤ 6)
    (short: ∀ H,L X H→ (D∩ H).card≤ 4): Free D 3:= by
  by_cases sm: D.card≤ 4
  · exact Free.small sm
  by_cases triple: ∃ H,L X H∧ 3≤ (D∩ H).card
  · obtain ⟨H,lh,ch⟩:= triple
    apply Free.layer sub lh (short H lh)
    apply Free.small
    have t:= card_sdiff_add_card_inter D H
    omega
  push Not at triple
  obtain ⟨H,lh,ch⟩:= two_on_line sub (by omega)
  apply Free.layer sub lh (short H lh)
  have t:= card_sdiff_add_card_inter D H
  refine free_quad (sdiff_subset.trans sub) (by omega) fun J lj => ?_
  exact (card_le_card (show (D \ H)∩ J⊆ D∩ J from
    inter_subset_inter sdiff_subset Subset.rfl)).trans (triple _ lj).le
theorem mixed_two_line (d: Clean X G R x S V A B)
    (a: (who X A m).card=3) (b: (who X B m).card=3) (r: (m∩ M X R).card=2) :
    ∃ H,L X H∧ leftOn X A m⊆ H∧ leftOn X B m⊆ H∧ ((M X R \ m)∩ H).card=3:= by
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (who X A m).card by omega)
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  have lm: L X m:= ct.2.1 _ mt
  have mr: m∉ R:= disjoint_left.mp (d.off ya ct) mt
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  have la:= d.line ar
  have lb:= d.line br
  obtain ⟨ha,hb⟩:= d.mixed (m:= m) (by omega) (by omega)
  have ca:= left_count la lm (fun e => mr (e ▸ ar)) ha
  have cb:= left_count lb lm (fun e => mr (e ▸ br)) hb
  rw [a,d.a5] at ca
  rw [b,d.b5] at cb
  let P:= leftOn X A m
  let Q:= leftOn X B m
  let Z:= M X R \ m
  let D:= P∪ Q∪ Z
  have pa: P⊆ A:= left_sub
  have qb: Q⊆ B:= left_sub
  have pc: P.card=1:= by unfold P; omega
  have qc: Q.card=1:= by unfold Q; omega
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < P.card by omega)
  have zz: (M X R).card=6:= (d.small _ d.hr).1.1
  have zc: Z.card=4:= by
    have n:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,r] at n
    unfold Z
    omega
  have dc: D.card≤ 6:= (card_union_le (P∪ Q) Z).trans
    ((Nat.add_le_add (card_union_le P Q) zc.le).trans (by omega))
  have dx: D⊆ X:= union_subset (union_subset (pa.trans la.sub) (qb.trans lb.sub))
    (sdiff_subset.trans sdiff_subset)
  have five: ∃ H,L X H∧ 5≤ (D∩ H).card:= by
    by_contra! h
    apply d.not_freeA lm hp
    change Free (leftOn X (A∪ B) m∪ Z) 3
    rw [left_join]
    exact free_cubic dx dc fun H lh => Nat.le_of_lt_succ (h H lh)
  obtain ⟨H,lh,ch⟩:= five
  have ph: (P∩ H).card≤ P.card:= card_le_card inter_subset_left
  have qh: (Q∩ H).card≤ Q.card:= card_le_card inter_subset_left
  have zh: (Z∩ H).card≤ 3:= by
    have s:= (d.small _ d.hr).2 H lh
    rw [inter_comm] at s
    exact (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans s
  unfold D at ch
  rw [union_inter_distrib_right,union_inter_distrib_right] at ch
  have h:= card_union_le ((P∩ H)∪(Q∩ H)) (Z∩ H)
  have k:= card_union_le (P∩ H) (Q∩ H)
  have e: P∩ H= P:= eq_of_subset_of_card_le inter_subset_left (by omega)
  have f: Q∩ H= Q:= eq_of_subset_of_card_le inter_subset_left (by omega)
  exact ⟨H,lh,inter_eq_left.mp e,inter_eq_left.mp f,show (Z∩ H).card=3 by omega⟩
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
theorem Block.exact_clean (d: Block X G R x S) (a: A∈ R\S) (b: B∈ R\S)
    (ab: A≠ B) (xa: x∉ A) (xb: x∉ B) (b5: B.card=5) (a5: A.card=5) :
    ∃ V,Clean X G R x S V A B:= by
  obtain ⟨V,v,xv⟩:= d.exists_v
  have clean {t: N} (h: t∈ R\S) (u: x∉ t) (n: t.card=5): Disjoint t (U (S∩ R)):= by
    have p:= d.small_size h u
    have c:= card_sdiff_add_card_inter t (U (S∩ R))
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have da:= clean a xa a5
  have db:= clean b xb b5
  have av: A≠ V:= fun e => xa (e.symm ▸ xv)
  have bv: B≠ V:= fun e => xb (e.symm ▸ xv)
  obtain ⟨v6,dv,_⟩:= d.cond.1 _ (mem_sdiff.mp v).1 xv
  have dab: Disjoint A B:= disjoint_right.mpr fun p pb =>
    d.grid_private b a ab.symm (mem_grid.mpr ⟨pb,disjoint_left.mp db pb,fun e => xb (e ▸ pb)⟩)
  refine ⟨V,⟨d,v,a,b,xv,xa,xb,av,bv,ab,b5,db,v6,dv,d.six_private v xv a xa,
    d.six_private v xv b xb,dab,?_⟩,a5,da⟩
  have ns: ∀ l∈ R \ S,l∉ S∩ R:= fun _ h t => (mem_sdiff.mp h).2 (mem_inter.mp t).1
  refine (eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp b).1
    (insert_subset (mem_sdiff.mp a).1 (insert_subset (mem_sdiff.mp v).1 inter_subset_right))) ?_).symm
  rw [card_insert_of_notMem (by simp [ab.symm,bv,ns _ b]),
    card_insert_of_notMem (by simp [av,ns _ a]),card_insert_of_notMem (ns _ v),
    d.two,((d.fam R).mp d.hr).2.1]
private def AtLeast (X A B m: N) (r: ℕ) :=
  r≤ (who X A m).card∧ r≤ (who X B m).card
private def FourCase: Prop :=
  ∀ {X G R x S V A B m},Clean X G R x S V A B →
    (∀ l,¬ AtLeast X A B l 3) →
    (who X A m).card=2→ (who X B m).card=2 →
    let D:= who X (A∪ B) m
    (∃ f: Curve,f.totalDegree≤ 6∧ (∀ t∈ X,valAt t f≠0↔ t∈ D)∧ D.card=4) →
    (∃ J: F,J.card=3∧ m∈ J∧ (M X R⊆ U J)∧ ∀ t∈ D,∀ T,Cov X t T→ J⊆ T) →
    (∀ {l y z},y∈ who X D l→ z∈ who X D l→ y≠ z →
      D⊆ who X (A∪ B) l∨ D \ {y,z}⊆ l)→ False
private def SixCase: Prop :=
  ∀ {X G R x S V A B m},Clean X G R x S V A B →
    (∀ l,¬ AtLeast X A B l 4) →
    (who X A m).card=3→ (who X B m).card=3→ (m∩ M X R).card=2 →
    (∃ H,L X H∧ Clean.leftOn X A m⊆ H∧ Clean.leftOn X B m⊆ H∧ ((M X R \ m)∩ H).card=3)→ False
private def EightCase: Prop :=
  ∀ {X G R x S V A B m},Clean X G R x S V A B →
    (who X A m).card=4→ (who X B m).card=4→ (m∩ M X R).card=3 →
    (∃ H,L X H∧ 2≤ ((M X R \ m)∩ H).card∧ ¬ Disjoint H (A \ m)) →
    (∃ H,L X H∧ 2≤ ((M X R \ m)∩ H).card∧ ¬ Disjoint H (B \ m))→ False
private def ThinCase: Prop :=
  ∀ {X G R x S V A B},Clean X G R x S V A B→ Clean.thin X A B →
    let D:= active X (A∪ B)
    58 + (D.filter fun m => (who X (A∪ B) m).card=1).card≤ 2*D.card →
    (∀ p∈ V∪ U (S∩ R),4≤ (fanD D p).card) →
    (∃ p∈ U (S∩ R),(fanD D p).card=4) →
    4≤ (spares D V).card →
    (∀ m,(who X A m).card=4→ Disjoint m B) →
    (∀ m,(who X B m).card=4→ Disjoint m A)→ False
theorem Clean.finish (s: Clean X G R x S V A B) (four: FourCase) (six: SixCase)
    (eight: EightCase) (thin: ThinCase): False:= by
  have active' {m} (h: 2≤ (who X A m).card): m∈ active X (A∪ B):= by
    obtain ⟨_,hy⟩:= card_pos.mp (show 0 < (who X A m).card by omega)
    exact (s.mixed_line hy).2.2
  have no8 (m): ¬ AtLeast X A B m 4:= by
    rintro ⟨ma,mb⟩
    obtain ⟨u,v,r,_⟩:= s.profile (active' (m:= m) (by omega))
    have a: (who X A m).card=4:= by omega
    have b: (who X B m).card=4:= by omega
    have t: (m∩ M X R).card=3:= by omega
    exact eight s a b t (s.triangle_side t (by omega)) (s.swap.triangle_side t (by omega))
  have no6 (m): ¬ AtLeast X A B m 3:= by
    rintro ⟨ma,mb⟩
    obtain ⟨u,v,r,_,_,w⟩:= s.profile (active' (m:= m) (by omega))
    have h:= no8 m
    unfold AtLeast at h
    have t: (m∩ M X R).card=2:= by omega
    have a: (who X A m).card=3:= by omega
    have b: (who X B m).card=3:= by omega
    exact six s no8 a b t (s.mixed_two_line a b t)
  have u: Clean.thin X A B:= by
    intro m hm
    rintro ⟨ma,mb⟩
    obtain ⟨u,v,r,_,i,j⟩:= s.profile hm
    have no:= no6 m
    unfold AtLeast at no
    have a: (who X A m).card=2:= by omega
    have b: (who X B m).card=2:= by omega
    exact four s no6 a b (s.support_four a b) (s.four_common a b) (fun h k n => s.four_split a b h k n)
  have u': Clean.thin X B A:= by
    intro m hm h
    rw [union_comm] at hm
    exact u m hm h.symm
  obtain ⟨p,hp,le⟩:= s.low_column
  exact thin s u (s.slot_count u) (fun _ h => s.mark_lb u h)
    ⟨p,hp,le.antisymm (s.mark_lb u (mem_union_right _ hp))⟩ (s.spare_lb u)
    (fun _ h => s.pure_four u h) (fun _ h => s.swap.pure_four u' h)
theorem clean_finish (four: FourCase) (six: SixCase) (eight: EightCase) (thin: ThinCase) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2:= by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2
  intro P U X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used x xZ S cover
    R hr two full uniq others cond bound cert force A a B b ab xa xb b5 a5
  have d: Block X G R x S :=
    ⟨gc,cap,flat,low,g,fam,sep,priv,small,zs,lim,pair,total,per,used,xZ,cover,hr,
      two,full,uniq,others,cond,bound,cert,force⟩
  obtain ⟨V,v⟩:= d.exact_clean a b ab xa xb b5 a5
  exact v.finish four six eight thin
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
theorem flow_residual (d: Clean X G R x S V A B)
    (lm: L X m) (hi: 3≤ ((m \ U (R.erase A)) \ n).card) (hy: y∈ A) (hz: z∈ A)
    (cy: Cov X y T) (cz: Cov X z T') (yn: n∈ T) (zn: n∈ T')
    (ny: y∉ m) (nz: z∉ m) (ne: y≠ z) :
    ∀ q∈ m∩ U (R.erase A),∃ l∈ T∩ T',q∈ l:= by
  let J:= R.erase A
  have ar:= (mem_sdiff.mp d.a).1
  have la:= d.line ar
  have ls: ∀ l∈ J,IsLine X l:= fun _ h => d.line (mem_of_mem_erase h)
  have ck: J.card=4:= by unfold J; rw [card_erase_of_mem ar,((d.fam R).mp d.hr).2.1]
  have size: (U J).card=25:= by
    have u: U R= A∪ U J:= by
      conv_lhs => rw [← insert_erase ar]
      rw [U,biUnion_insert]
      rfl
    have t:= ((d.fam R).mp d.hr).2.2
    have g: A \ U J= A:= d.ownA
    rw [u,← card_sdiff_add_card,g,d.a5] at t
    omega
  have yx:= la.sub hy
  have zx:= la.sub hz
  have yo: y∉ U J:= (mem_sdiff.mp (d.ownA.symm ▸ hy: y∈ Own R A)).2
  have zo: z∉ U J:= (mem_sdiff.mp (d.ownA.symm ▸ hz: z∈ Own R A)).2
  obtain ⟨l,hl⟩:= card_pos.mp (show 0 < J.card by omega)
  obtain ⟨a,b,na,nb,w,eq⟩:= project (K:= J) d.gc 3 (by omega)
    (by change (U J).card + _ + 1= _;rw [size]) ls yx zx ne yo zo cy cz hl
    (disjoint_right.mp (d.off hy cy) (mem_of_mem_erase hl))
    (disjoint_right.mp (d.off hz cz) (mem_of_mem_erase hl))
  have ln: L X n:= cy.2.1 _ yn
  have nk: n∉ J:= fun h => disjoint_left.mp (d.off hy cy) yn (mem_of_mem_erase h)
  obtain ⟨f,hf,df⟩:= proj_deg ls ck ln nk yn zn cy cz yx zx ne na eq
  have vanish (t) (ht: t∈(m \ U J) \ n): valAt t f=0:= by
    obtain ⟨h,tn⟩:= mem_sdiff.mp ht
    obtain ⟨tm,tj⟩:= mem_sdiff.mp h
    have tx:= lm.sub tm
    have val:= congrArg (valAt t) eq
    rw [hf,map_sub,map_mul,map_mul,map_mul,map_mul,
      (pencilSeparates (T:= T) cy yx).2.2 t tx (fun e => ny (e ▸ tm)),
      (pencilSeparates (T:= T') cz zx).2.2 t tx (fun e => nz (e ▸ tm)),
      mul_zero,mul_zero,sub_zero] at val
    exact (mul_eq_zero.mp ((mul_eq_zero.mp val.symm).resolve_left
      ((pencilZero ls tx).not.mpr tj))).resolve_left ((linValue (X:= X) (l:= n) ln tx).not.mpr tn)
  intro q hq
  obtain ⟨qm,qj⟩:= mem_inter.mp hq
  have qx:= lm.sub qm
  have zf: valAt q f=0:= by
    by_contra no
    have t:= zero_cap lm qm (sdiff_subset.trans sdiff_subset) f no vanish
    change 3≤ ((m \ U J) \ n).card at hi
    omega
  apply jet_match cy.2.1 cz.2.1 qx (d.once_row hy cy qj) (d.once_row hz cz qj) na nb
  intro i
  rw [eq,hf,pderiv_mul,map_add,map_mul,map_mul,map_mul,(pencilZero ls qx).mpr qj,zf]
  ring
theorem jump_row (d: Clean X G R x S V A B)
    (a: (who X A m).card=3) (lh: L X H) (sa: leftOn X A m⊆ H)
    (ch: ((M X R \ m)∩ H).card=3) (ph: p∈ H) (po: p∉ m) (pr: p∈ U (R.erase A)) :
    (who X A H).card=4:= by
  let D:= who X A m
  obtain ⟨y,hy,z,hz,yz⟩:= one_lt_card.mp (show 1 < D.card by unfold D; omega)
  have count: ((D.erase y).erase z).card=1:= by
    rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,hz⟩),card_erase_of_mem hy]
    unfold D
    omega
  obtain ⟨u,hu⟩:= card_pos.mp (show 0 < ((D.erase y).erase z).card by omega)
  obtain ⟨uz,hu⟩:= mem_erase.mp hu
  obtain ⟨uy,hu⟩:= mem_erase.mp hu
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  obtain ⟨za,T',ct',mt'⟩:= mem_who.mp hz
  obtain ⟨ua,S',cs,ms⟩:= mem_who.mp hu
  have lm: L X m:= ct.2.1 _ mt
  have ar:= (mem_sdiff.mp d.a).1
  have la:= d.line ar
  have ca:= left_count la lm (fun e => disjoint_left.mp (d.off ya ct) mt (e ▸ ar))
    (d.hitA (m:= m) (by omega)).1
  rw [a,d.a5] at ca
  obtain ⟨v,hv⟩:= card_pos.mp (show 0 < (leftOn X A m).card by omega)
  have ha: H≠ A:= by
    obtain ⟨w,hw⟩:= card_pos.mp (show 0 < ((M X R \ m)∩ H).card by omega)
    obtain ⟨wm,wh⟩:= mem_inter.mp hw
    exact fun e => (mem_sdiff.mp (mem_sdiff.mp wm).1).2 (memU ar (e ▸ wh))
  have off {t: Pt} (h: t∈ D): t∉ H:= by
    intro th
    have e:= card_le_one.mp (lh.meet la ha) _ (mem_inter.mpr ⟨th,(mem_who.mp h).1⟩)
      _ (mem_inter.mpr ⟨sa hv,left_sub hv⟩)
    exact (mem_sdiff.mp hv).2 (e ▸ h)
  let Z:= (M X R \ m)∩ H
  have sub: Z⊆(H \ U (R.erase A)) \ m:= by
    intro t ht
    obtain ⟨wm,wh⟩:= mem_inter.mp ht
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨wh,?_⟩,(mem_sdiff.mp wm).2⟩
    intro a'
    exact (mem_sdiff.mp (mem_sdiff.mp wm).1).2
      (biUnion_subset_biUnion_of_subset_left id (erase_subset _ _) a')
  have hi:= ch.ge.trans (card_le_card sub)
  have hp: p∈ H∩ U (R.erase A):= mem_inter.mpr ⟨ph,pr⟩
  obtain ⟨n,nt,pn⟩:= d.flow_residual lh hi ya za ct ct' mt mt' (off hy) (off hz) yz p hp
  obtain ⟨l,lt,pl⟩:= d.flow_residual lh hi ya ua ct cs mt ms (off hy) (off hu) uy.symm p hp
  have nl:= card_le_one.mp (d.once_row ya ct pr).le _ (mem_filter.mpr ⟨(mem_inter.mp nt).1,pn⟩)
    _ (mem_filter.mpr ⟨(mem_inter.mp lt).1,pl⟩)
  have un: u∉ n:= cs.avoid (nl.symm ▸ (mem_inter.mp lt).2)
  have ln: L X n:= ct.2.1 _ (mem_inter.mp nt).1
  have nm: n≠ m:= fun e => po (e ▸ pn)
  have nh: n= H:= by
    by_contra no
    let I: F:= {n,m}
    have it: I⊆ T∩ T':= insert_subset nt (singleton_subset_iff.mpr (mem_inter.mpr ⟨mt,mt'⟩))
    obtain ⟨f,df,nf,va,vm⟩:= d.grid_det d.v d.xv d.a d.av (d.gridA.symm ▸ ya) (d.gridA.symm ▸ za)
      yz ct ct' it ((d.off ya ct).mono_left (it.trans inter_subset_left))
    have ic: I.card=2:= card_pair nm
    have ie: U I= n∪ m:= by simp [I,U]
    have vu:= va u (d.gridA.symm ▸ ua) uy uz (by
      rw [ie]
      exact fun e => (mem_union.mp e).elim un (cs.avoid ms))
    have small:= (card_le_card (show Z∩ n⊆ H∩ n from inter_subset_inter inter_subset_right
      Subset.rfl)).trans (lh.meet ln (Ne.symm no))
    have zsize: Z.card=3:= ch
    have cost:= card_sdiff_add_card_inter Z n
    obtain ⟨P,sp,cp⟩:= exists_subset_card_eq (show 2≤ (Z \ n).card by omega)
    have ph': P⊆ H:= sp.trans (sdiff_subset.trans inter_subset_right)
    have up: u∉ P:= fun e => off hu (ph' e)
    obtain ⟨J,lj,ij⟩:= linear_zeros (insert_subset (la.sub ua) (ph'.trans lh.sub))
      (by rw [card_insert_of_notMem up,cp]) nf (by omega) (by
        intro w hw
        rcases mem_insert.mp hw with rfl|wp
        · exact vu
        obtain ⟨wz,wn⟩:= mem_sdiff.mp (sp wp)
        obtain ⟨wx,wm⟩:= mem_sdiff.mp (mem_inter.mp wz).1
        exact vm _ (mem_sdiff.mpr ⟨wx,by rw [ie]; exact fun e => (mem_union.mp e).elim wn wm⟩))
    have jh: J= H:= by
      by_contra diff
      have h:= (card_le_card (subset_inter ((subset_insert _ _).trans ij) ph')).trans (lj.meet lh diff)
      omega
    exact off hu (jh ▸ ij (mem_insert_self ..))
  have hc: (H∩ M X R).card=3:= by
    apply le_antisymm ((d.small _ d.hr).2 _ lh)
    rw [inter_comm]
    exact ch.ge.trans (card_le_card (inter_subset_inter sdiff_subset Subset.rfl))
  exact d.three_full hc (card_pos.mpr ⟨y,mem_who.mpr ⟨ya,T,ct,nh ▸ (mem_inter.mp nt).1⟩⟩)
    (not_disjoint_iff.mpr ⟨v,sa hv,left_sub hv⟩)
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem mixed_triple_spare (a: 0 < (who X A m).card) (b: 0 < (who X B m).card)
    (r: (m∩ M X R).card=3): m.card=7∧ m∈ spares (active X (A∪ B)) V:= by
  obtain ⟨y,hy⟩:= card_pos.mp a
  obtain ⟨lm,mr,act⟩:= d.mixed_line hy
  obtain ⟨K,J,ne,eq⟩:= card_eq_two.mp d.two
  have hk: K∈ S∩ R:= by simp [eq]
  have hj: J∈ S∩ R:= by simp [eq]
  have s:= d.slab hk hj ne
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  obtain ⟨ha,hb⟩:= d.mixed a b
  obtain ⟨u,um,ua⟩:= not_disjoint_iff.mp ha
  obtain ⟨v,vm,vb⟩:= not_disjoint_iff.mp hb
  have ac:= le_antisymm ((d.line ar).meet lm (fun e => mr (e ▸ ar)))
    (card_pos.mpr ⟨u,mem_inter.mpr ⟨ua,um⟩⟩)
  have bc:= le_antisymm ((d.line br).meet lm (fun e => mr (e ▸ br)))
    (card_pos.mpr ⟨v,mem_inter.mpr ⟨vb,vm⟩⟩)
  let D:= U (S∩ R)
  have dc: (D∩ m).card=2:= by
    have de: D= K∪ J:= by simp [D,U,eq]
    rw [de,union_inter_distrib_right,card_union_of_disjoint
      (s.kl.mono inter_subset_left inter_subset_left),s.k1 _ act,s.l1 _ act]
  let E:= D∪(A∪ B)
  have ec: (E∩ m).card=4:= by
    have gap: Disjoint D (A∪ B):= disjoint_union_right.mpr ⟨d.ca.symm,d.db.symm⟩
    unfold E
    rw [union_inter_distrib_right,card_union_of_disjoint
      (gap.mono inter_subset_left inter_subset_left),union_inter_distrib_right,
      card_union_of_disjoint (d.dab.mono inter_subset_left inter_subset_left),dc,ac,bc]
  have er: E⊆ U R:= union_subset (biUnion_subset_biUnion_of_subset_left id inter_subset_right)
    (union_subset (fun _ h => memU ar h) (fun _ h => memU br h))
  have em: Disjoint E (M X R):= disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (er h)
  have n: ((E∩ m)∪(m∩ M X R)).card=7:= by
    rw [card_union_of_disjoint (em.mono inter_subset_left inter_subset_right),ec,r]
  have e: (E∩ m)∪(m∩ M X R)= m :=
    eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_left) ((d.cap _ lm).trans n.ge)
  refine ⟨(congrArg card e).symm.trans n,mem_filter.mpr ⟨act,disjoint_left.mpr ?_⟩⟩
  intro p pm pv
  have ev: Disjoint E V:= disjoint_union_left.mpr ⟨d.dv.symm,disjoint_union_left.mpr ⟨d.da,d.dB⟩⟩
  have pe: p∈(E∩ m)∪(m∩ M X R):= by rw [e]; exact pm
  rcases mem_union.mp pe with h|h
  · exact disjoint_left.mp ev (mem_inter.mp h).1 pv
  exact (mem_sdiff.mp (mem_inter.mp h).2).2 (memU (mem_sdiff.mp d.v).1 pv)
theorem mixed_triple_unique (a: 0 < (who X A m).card) (b: 0 < (who X B m).card)
    (r: (m∩ M X R).card=3) (a': 0 < (who X A n).card) (b': 0 < (who X B n).card)
    (r': (n∩ M X R).card=3): m= n:= by
  by_contra diff
  have dm:= (d.mixed_triple_spare a b r).2
  have dn:= (d.mixed_triple_spare a' b' r').2
  have apart:= d.spare_cluster m dm n dn diff
  obtain ⟨y,hy⟩:= card_pos.mp a
  obtain ⟨z,hz⟩:= card_pos.mp a'
  have lm:= (d.mixed_line hy).1
  have ln:= (d.mixed_line hz).1
  have sub: (m∩ M X R)∪(n∩ M X R)= M X R:= by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (apart.mono inter_subset_left inter_subset_left),r,r',(d.small _ d.hr).1.1]
  have md:= linDegree (X:= X) (l:= m) lm
  have nd:= linDegree (X:= X) (l:= n) ln
  apply mul_ne_zero (lin_prime md).ne_zero (lin_prime nd).ne_zero
  refine vanishing_zero (d.small _ d.hr).1 _ ((totalDegree_mul ..).trans (Nat.add_le_add md.le nd.le)) ?_
  intro p hp
  have px:= (mem_sdiff.mp hp).1
  rw [map_mul,mul_eq_zero,linValue (X:= X) (l:= m) lm px,linValue (X:= X) (l:= n) ln px]
  rw [← sub,mem_union] at hp
  exact hp.imp (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
variable {P Q : F}
theorem cut_count (lh: L X H) (ls: ∀ l∈ K,L X l) (no: H∉ K) :
    (H∩ U K).card≤ K.card:= by
  have sub: H∩ U K⊆ K.biUnion fun l => H∩ l:= by
    intro t ht
    obtain ⟨th,tr⟩:= mem_inter.mp ht
    obtain ⟨l,hl,tl⟩:= mem_biUnion.mp tr
    exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨th,tl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun l hl => lh.meet (ls _ hl) (fun e => no (e.symm ▸ hl))
variable (d : Clean X G R x S V A B)
include d
theorem one_out (hq: Q∈ G) (rq: R≠ Q) :
    (M X Q \ U (insert V (S∩ R))).card≤ 1:= by
  let I:= insert V (S∩ R)
  let D:= U I
  have ir: I⊆ R:= insert_subset (mem_sdiff.mp d.v).1 inter_subset_right
  have ds: D⊆ X:= fun _ h => d.node (biUnion_subset_biUnion_of_subset_left id ir h)
  have ic: I.card≤ 3:= (card_insert_le ..).trans (by rw [d.two])
  have ql:= ((d.fam Q).mp hq).1
  have cap: (D∩ U Q).card≤ 15:= by
    have sub: D∩ U Q⊆ Q.biUnion fun l => l∩ D:= by
      intro t ht
      obtain ⟨td,tq⟩:= mem_inter.mp ht
      obtain ⟨l,hl,tl⟩:= mem_biUnion.mp tq
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨tl,td⟩⟩
    have four: ∑ l∈ Q,(l∩ D).card≤ ∑ _l∈ Q,3:= by
      refine sum_le_sum fun l hl => (cut_count (K:= I) (ql _ hl) (fun _ h => d.line (ir h))
        (fun h => disjoint_left.mp (d.sep _ d.hr _ hq rq).1 (ir h) hl)).trans ic
    rw [sum_const,smul_eq_mul,((d.fam _).mp hq).2.1] at four
    exact (card_le_card sub).trans (card_biUnion_le.trans four)
  have eq: D \ U Q= M X Q∩ D:= by
    ext t
    simp only [M,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨⟨ds h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have u:= card_sdiff_add_card_inter D (U Q)
  have v:= card_sdiff_add_card_inter (M X Q) D
  have dc: D.card=20:= d.twenty (mem_sdiff.mp d.v).1 d.xv
  have mq: (M X Q).card=6:= (d.small _ hq).1.1
  rw [eq] at u
  change (M X Q \ D).card≤ 1
  omega
theorem external_three (a: 3≤ (who X A H).card)
    (sz: H.card=7) (r: (H∩ M X R).card=3) :
    ∀ Q∈ G,H∉ Q:= by
  let D:= U (insert V (S∩ R))
  have o: ∀ y∈ A,y∉ D:= by
    intro t ht
    unfold D
    rw [U,biUnion_insert]
    exact fun h => (mem_union.mp h).elim (disjoint_left.mp d.da ht) (disjoint_left.mp d.ca ht)
  obtain ⟨Q,P,_,e⟩:= card_eq_two.mp (show (G.erase R).card=2 by rw [card_erase_of_mem d.hr,d.three])
  obtain ⟨qr,qg⟩:= mem_erase.mp (show Q∈ G.erase R by simp [e])
  obtain ⟨pr,pg⟩:= mem_erase.mp (show P∈ G.erase R by simp [e])
  have core: ∃ y∈ who X A H,y∈ Z X G:= by
    by_contra! no
    have sub: who X A H⊆(M X Q \ D)∪(M X P \ D):= by
      intro t ht
      have ta:= (mem_who.mp ht).1
      have tr:= memU (mem_sdiff.mp d.a).1 ta
      have bad: t∈ G.biUnion (M X):= by
        by_contra b
        exact no t ht (mem_sdiff.mpr ⟨d.node tr,b⟩)
      obtain ⟨L,lg,tl⟩:= mem_biUnion.mp bad
      have le: L∈ G.erase R:= mem_erase.mpr ⟨fun h => (mem_sdiff.mp tl).2 (h.symm ▸ tr),lg⟩
      rw [e,mem_insert,mem_singleton] at le
      rcases le with rfl|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨tl,o t ta⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨tl,o t ta⟩)
    have c:= (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add (d.one_out qg qr.symm) (d.one_out pg pr.symm)))
    omega
  obtain ⟨y,hy,yz⟩:= core
  obtain ⟨ya,T,ct,ht⟩:= mem_who.mp hy
  have hr:= disjoint_left.mp (d.off ya ct) ht
  intro L lg hl
  have n:= (d.used _ yz _ ct _ lg _ (mem_inter.mpr ⟨ht,hl⟩)).2.2 R d.hr (fun h => hr (h.symm ▸ hl))
  have eq: H \ U R= H∩ M X R:= by
    ext t
    simp only [M,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,(ct.2.1 _ ht).sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have c:= card_sdiff_add_card_inter H (U R)
  rw [eq] at c
  omega
theorem external_pair (lh: L X H) (sz: H.card=7) (r: (H∩ M X R).card=3)
    (no: ∀ Q∈ G,H∉ Q) (hv: Disjoint H V) (lm: L X m)
    (mr: m∉ R) (ms: m.card=7) (away: Disjoint H m): False:= by
  let I:= insert V (S∩ R)
  let D:= U I
  have ir: I⊆ R:= insert_subset (mem_sdiff.mp d.v).1 inter_subset_right
  have ic: I.card≤ 3:= (card_insert_le ..).trans (by rw [d.two])
  have hm: (H∩ D).card≤ 2:= by
    have t:= cut_count (K:= S∩ R) lh (fun _ h => d.line (mem_inter.mp h).2)
      (fun h => no R d.hr (mem_inter.mp h).2)
    rw [d.two] at t
    unfold D I
    rw [U,biUnion_insert,id_eq,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hv,empty_union]
    exact t
  have mm: (m∩ D).card≤ 3:= (cut_count (K:= I) lm
    (fun _ h => d.line (ir h)) (fun h => mr (ir h))).trans ic
  obtain ⟨Q,P,qp,e⟩:= card_eq_two.mp (show (G.erase R).card=2 by rw [card_erase_of_mem d.hr,d.three])
  obtain ⟨qr,qg⟩:= mem_erase.mp (show Q∈ G.erase R by simp [e])
  obtain ⟨pr,pg⟩:= mem_erase.mp (show P∈ G.erase R by simp [e])
  have split (k: N) (lk: DisjointRows.L X k) (s: k.card=7) (L: F) :
      (k∩ M X L).card + (k∩ U L).card=7:= by
    have eq: k \ U L= k∩ M X L:= by
      ext t
      simp only [M,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,lk.sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [← eq,card_sdiff_add_card_inter,s]
  have lb (L: F) (lg: L∈ G) (k: N) (lk: DisjointRows.L X k) (s: k.card=7) (kn: k∉ L) :
      2≤ (k∩ M X L).card:= by
    have u:= cut_count lk ((d.fam _).mp lg).1 kn
    rw [((d.fam _).mp lg).2.1] at u
    have v:= split _ lk s L
    omega
  have qh:= lb _ qg H lh sz (no _ qg)
  have ph:= lb _ pg H lh sz (no _ pg)
  let W:= M X Q∪ M X P
  have dd:= (d.sep _ qg _ pg qp).2
  have wh: (H∩ W).card=4:= by
    have gap: Disjoint (M X R) W:= disjoint_union_right.mpr
      ⟨(d.sep _ d.hr _ qg qr.symm).2,(d.sep _ d.hr _ pg pr.symm).2⟩
    have cap: ((H∩ M X R)∪(H∩ W)).card≤ H.card:= card_le_card
      (union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (gap.mono inter_subset_right inter_subset_right)] at cap
    have n: (H∩ W).card=(H∩ M X Q).card + (H∩ M X P).card:= by
      unfold W
      rw [inter_union_distrib_left,card_union_of_disjoint (dd.mono inter_subset_right inter_subset_right)]
    omega
  have m_out (L: F) (lg: L∈ G) (bound: (H∩ M X L).card≤ 2): m∉ L:= by
    intro ml
    have sub: H∩ U L⊆ H∩ U (L.erase m):= by
      intro t ht
      obtain ⟨th,tu⟩:= mem_inter.mp ht
      obtain ⟨k,hk,tk⟩:= mem_biUnion.mp tu
      exact mem_inter.mpr ⟨th,memU (mem_erase.mpr ⟨fun e => disjoint_left.mp away th (e ▸ tk),hk⟩) tk⟩
    have c:= (card_le_card sub).trans (cut_count lh
      (fun _ h => ((d.fam _).mp lg).1 _ (mem_of_mem_erase h))
      (fun h => no _ lg (mem_of_mem_erase h)))
    rw [card_erase_of_mem ml,((d.fam _).mp lg).2.1] at c
    have n:= split _ lh sz L
    omega
  have wm: 4≤ (m∩ W).card:= by
    have u:= wh
    unfold W at u ⊢
    rw [inter_union_distrib_left,card_union_of_disjoint (dd.mono inter_subset_right inter_subset_right)] at u ⊢
    exact Nat.add_le_add (lb _ qg _ lm ms (m_out _ qg (by omega))) (lb _ pg _ lm ms (m_out _ pg (by omega)))
  have sub: (H∩ W)∪(m∩ W)⊆((H∩ D)∪(m∩ D))∪(W \ D):= by
    intro t ht
    by_cases td: t∈ D
    · apply mem_union_left
      rcases mem_union.mp ht with h|h
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp h).1,td⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp h).1,td⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp ht).elim
      (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2),td⟩)
  have wd: (W \ D).card≤ 2:= by
    unfold W
    rw [union_sdiff_distrib]
    exact (card_union_le ..).trans (Nat.add_le_add (d.one_out qg qr.symm) (d.one_out pg pr.symm))
  have cap:= (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hm mm)) wd))
  rw [card_union_of_disjoint (away.mono inter_subset_left inter_subset_left)] at cap
  omega
theorem full_seven (a: 0 < (who X A m).card) (b: 0 < (who X B m).card)
    (r: (m∩ M X R).card=2) (vh: ¬ Disjoint m V): m.card=7:= by
  obtain ⟨y,hy⟩:= card_pos.mp a
  obtain ⟨lm,mr,act⟩:= d.mixed_line hy
  obtain ⟨K,J,ne,eq⟩:= card_eq_two.mp d.two
  have hk: K∈ S∩ R:= by simp [eq]
  have hj: J∈ S∩ R:= by simp [eq]
  have s:= d.slab hk hj ne
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  obtain ⟨ha,hb⟩:= d.mixed a b
  obtain ⟨u,um,ua⟩:= not_disjoint_iff.mp ha
  obtain ⟨v,vm,vb⟩:= not_disjoint_iff.mp hb
  have ac:= le_antisymm ((d.line ar).meet lm (fun e => mr (e ▸ ar)))
    (card_pos.mpr ⟨u,mem_inter.mpr ⟨ua,um⟩⟩)
  have bc:= le_antisymm ((d.line br).meet lm (fun e => mr (e ▸ br)))
    (card_pos.mpr ⟨v,mem_inter.mpr ⟨vb,vm⟩⟩)
  let D:= U (S∩ R)
  have dc: (D∩ m).card=2:= by
    have de: D= K∪ J:= by simp [D,U,eq]
    rw [de,union_inter_distrib_right,card_union_of_disjoint
      (s.kl.mono inter_subset_left inter_subset_left),s.k1 _ act,s.l1 _ act]
  let E:= D∪(A∪ B)
  have ec: (E∩ m).card=4:= by
    have gap: Disjoint D (A∪ B):= disjoint_union_right.mpr ⟨d.ca.symm,d.db.symm⟩
    unfold E
    rw [union_inter_distrib_right,card_union_of_disjoint
      (gap.mono inter_subset_left inter_subset_left),union_inter_distrib_right,
      card_union_of_disjoint (d.dab.mono inter_subset_left inter_subset_left),dc,ac,bc]
  have er: E⊆ U R:= union_subset (biUnion_subset_biUnion_of_subset_left id inter_subset_right)
    (union_subset (fun _ h => memU ar h) (fun _ h => memU br h))
  have em: Disjoint E (M X R):= disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (er h)
  have ev: Disjoint E V:= disjoint_union_left.mpr ⟨d.dv.symm,disjoint_union_left.mpr ⟨d.da,d.dB⟩⟩
  have gap: Disjoint (E∪ V) (M X R):= disjoint_union_left.mpr ⟨em,disjoint_left.mpr
    (fun _ t h => (mem_sdiff.mp h).2 (memU (mem_sdiff.mp d.v).1 t))⟩
  obtain ⟨p,pm,pv⟩:= not_disjoint_iff.mp vh
  have pos:= card_pos.mpr (show (V∩ m).Nonempty from ⟨p,mem_inter.mpr ⟨pv,pm⟩⟩)
  have u: (((E∪ V)∩ m)∪(m∩ M X R)).card≤ m.card:= card_le_card
    (union_subset inter_subset_right inter_subset_left)
  rw [card_union_of_disjoint (gap.mono inter_subset_left inter_subset_right),
    union_inter_distrib_right,card_union_of_disjoint (ev.mono inter_subset_left inter_subset_left),
    ec,r] at u
  exact le_antisymm (d.cap _ lm) (by omega)
theorem jump_other (a: (who X A m).card=3) (b: (who X B m).card=3)
    (lh: L X H) (sa: leftOn X A m⊆ H) (sb: leftOn X B m⊆ H)
    (ch: ((M X R \ m)∩ H).card=3): (who X A H).card=4:= by
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (who X A m).card by omega)
  obtain ⟨lm,mr,_⟩:= d.mixed_line hy
  have br:= (mem_sdiff.mp d.b).1
  have cb:= left_count (d.line br) lm (fun e => mr (e ▸ br)) (d.swap.hitA (m:= m) (by omega)).1
  rw [b,d.b5] at cb
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (leftOn X B m).card by omega)
  exact d.jump_row a lh sa ch (sb hp) (mem_sdiff.mp (mem_sdiff.mp hp).1).2
    (memU (mem_erase.mpr ⟨d.ab.symm,br⟩) (left_sub hp))
theorem no_three_both (a: (who X A m).card=3) (b: (who X B m).card=3)
    (r: (m∩ M X R).card=2): False:= by
  obtain ⟨H,lh,sa,sb,ch⟩:= d.mixed_two_line a b r
  have ah:= d.jump_other a b lh sa sb ch
  have bh:= d.swap.jump_other b a lh sb sa ch
  have hc: (H∩ M X R).card=3:= by
    apply le_antisymm ((d.small _ d.hr).2 _ lh)
    rw [inter_comm]
    exact ch.ge.trans (card_le_card (inter_subset_inter sdiff_subset Subset.rfl))
  obtain ⟨sz,hs⟩:= d.mixed_triple_spare (m:= H) (by omega) (by omega) hc
  have hv:= (mem_filter.mp hs).2
  have no:= d.external_three (H:= H) (by omega) sz hc
  have diff: m≠ H:= fun e => by rw [e,hc] at r; contradiction
  have shared: 0 < (who X A m∩ who X A H).card:= by
    have u: (who X A m∪ who X A H).card≤ A.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have c:= card_union_add_card_inter (who X A m) (who X A H)
    rw [d.a5] at u
    omega
  obtain ⟨y,hy⟩:= card_pos.mp shared
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp (mem_inter.mp hy).1
  obtain ⟨_,T',ct',ht'⟩:= mem_who.mp (mem_inter.mp hy).2
  have ht: H∈ T:= (supports_eq d.gc (d.node (memU (mem_sdiff.mp d.a).1 ya)) ct' ct) ▸ ht'
  have lm: L X m:= ct.2.1 _ mt
  have mr:= disjoint_left.mp (d.off ya ct) mt
  have mv: ¬ Disjoint m V:= fun v => diff (card_le_one.mp (d.one_spare ya ct).le
    _ (mem_filter.mpr ⟨mt,v⟩) _ (mem_filter.mpr ⟨ht,hv⟩))
  have ms:= d.full_seven (m:= m) (by omega) (by omega) r mv
  refine d.external_pair lh sz hc no hv lm mr ms (disjoint_left.mpr ?_)
  intro t th tm
  have ar:= (mem_sdiff.mp d.a).1
  have ta: t∉ A:= by
    intro ta
    have ca:= left_count (d.line ar) lm (fun e => mr (e ▸ ar)) (d.hitA (m:= m) (by omega)).1
    rw [a,d.a5] at ca
    obtain ⟨u,hu⟩:= card_pos.mp (show 0 < (leftOn X A m).card by omega)
    have e:= card_le_one.mp (lh.meet (d.line ar) (fun e => no R d.hr (e.symm ▸ ar)))
      _ (mem_inter.mpr ⟨th,ta⟩) _ (mem_inter.mpr ⟨sa hu,left_sub hu⟩)
    exact (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (e ▸ tm)
  by_cases tr: t∈ U R
  · obtain ⟨l,hl,tl⟩:= mem_biUnion.mp tr
    have p: t∈ U (R.erase A):= memU (mem_erase.mpr ⟨fun e => ta (e ▸ tl),hl⟩) tl
    exact diff (card_le_one.mp (d.once_row ya ct p).le _
      (mem_filter.mpr ⟨mt,tm⟩) _ (mem_filter.mpr ⟨ht,th⟩))
  have sub: ((M X R \ m)∩ H)=(M X R∩ H):= by
    apply eq_of_subset_of_card_le (inter_subset_inter sdiff_subset Subset.rfl)
    rw [inter_comm,hc,ch]
  have h: t∈(M X R \ m)∩ H:= by
    rw [sub]
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨lh.sub th,tr⟩,th⟩
  exact (mem_sdiff.mp (mem_inter.mp h).1).2 tm
theorem no_four_overlap (a: (who X A m).card=4) (b: (who X B m).card=4)
    (r: (m∩ M X R).card=3) (aa: 0 < (who X A m∩ who X A l).card)
    (bb: 0 < (who X B m∩ who X B l).card) (r2: (l∩ M X R).card=2)
    (dd: Disjoint (l∩ M X R) (m∩ M X R)): False:= by
  obtain ⟨sz,hs⟩:= d.mixed_triple_spare (m:= m) (by omega) (by omega) r
  have hv:= (mem_filter.mp hs).2
  have no:= d.external_three (H:= m) (by omega) sz r
  have diff: l≠ m:= fun e => by rw [e,r] at r2; contradiction
  obtain ⟨y,hy⟩:= card_pos.mp aa
  obtain ⟨z,hz⟩:= card_pos.mp bb
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp (mem_inter.mp hy).1
  obtain ⟨_,T',ct',lt'⟩:= mem_who.mp (mem_inter.mp hy).2
  obtain ⟨zb,P,cp,mp⟩:= mem_who.mp (mem_inter.mp hz).1
  obtain ⟨_,P',cp',lp'⟩:= mem_who.mp (mem_inter.mp hz).2
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  have lt: l∈ T:= (supports_eq d.gc (d.node (memU ar ya)) ct' ct) ▸ lt'
  have lp: l∈ P:= (supports_eq d.gc (d.node (memU br zb)) cp' cp) ▸ lp'
  have lm: L X m:= ct.2.1 _ mt
  have ll: L X l:= ct.2.1 _ lt
  have lr:= disjoint_left.mp (d.off ya ct) lt
  have lv: ¬ Disjoint l V:= fun v => diff (card_le_one.mp (d.one_spare ya ct).le
    _ (mem_filter.mpr ⟨lt,v⟩) _ (mem_filter.mpr ⟨mt,hv⟩))
  have ls:= d.full_seven (m:= l) (card_pos.mpr ⟨y,(mem_inter.mp hy).2⟩)
    (card_pos.mpr ⟨z,(mem_inter.mp hz).2⟩) r2 lv
  refine d.external_pair lm sz r no hv ll lr ls (disjoint_left.mpr ?_)
  intro t tm tl
  by_cases tr: t∈ U R
  · obtain ⟨k,hk,tk⟩:= mem_biUnion.mp tr
    by_cases e: k= A
    · have p: t∈ U (R.erase B):= memU (mem_erase.mpr ⟨d.ab,ar⟩) (e ▸ tk)
      exact diff (card_le_one.mp (d.swap.once_row zb cp p).le _
        (mem_filter.mpr ⟨lp,tl⟩) _ (mem_filter.mpr ⟨mp,tm⟩))
    have p: t∈ U (R.erase A):= memU (mem_erase.mpr ⟨e,hk⟩) tk
    exact diff (card_le_one.mp (d.once_row ya ct p).le _
      (mem_filter.mpr ⟨lt,tl⟩) _ (mem_filter.mpr ⟨mt,tm⟩))
  have h: t∈ M X R:= mem_sdiff.mpr ⟨lm.sub tm,tr⟩
  exact disjoint_left.mp dd (mem_inter.mpr ⟨tl,h⟩) (mem_inter.mpr ⟨tm,h⟩)
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {A B C : Row}
variable {D : Finset F} {slots : F → F} {x y z : N → H}
private def Family (D: Finset F) (slots: F→ F) (x y z: N→ H) (A B C: Row): Prop :=
  (∀ i∈ D,(slots i).image x= A∧ (slots i).image y= B∧ (slots i).image z= C ∧
    ∀ a∈ slots i,x a + y a + z a=0) ∧
  ∀ i∈ D,∀ j∈ D,∀ a∈ slots i,∀ b∈ slots j,
    x a= x b→ y a= y b→ z a= z b→ a= b
theorem Family.turn (s: Family D slots x y z A B C): Family D slots y z x B C A:= by
  refine ⟨?_,fun i hi j hj a ha b hb ey ez ex => s.2 i hi j hj a ha b hb ex ey ez⟩
  intro i hi
  obtain ⟨a,b,c,h⟩:= s.1 i hi
  refine ⟨b,c,a,fun t ht => ?_⟩
  rw [add_comm,← add_assoc]
  exact h t ht
private def Small (D: Finset F) (slots: F→ F): Prop :=
  ∃ E⊆ D.biUnion slots,E.card≤ 3∧ ∀ i∈ D,¬ Disjoint (slots i) E
theorem Family.rich (s: Family D slots x y z A B C) (no: ¬ Small D slots): Rich A B C:= by
  intro a ha
  let U:= D.biUnion slots
  let E:= U.filter (fun m => x m= a)
  have many: 4≤ E.card:= by
    by_contra! h
    apply no
    refine ⟨E,filter_subset ..,by omega,?_⟩
    intro i hi
    obtain ⟨m,hm,t⟩:= mem_image.mp ((s.1 i hi).1.symm ▸ ha: a∈(slots i).image x)
    exact not_disjoint_iff.mpr ⟨m,hm,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hm⟩,t⟩⟩
  refine many.trans (card_le_card_of_injOn z ?_ ?_)
  · intro m hm
    obtain ⟨hu,t⟩:= mem_filter.mp hm
    obtain ⟨i,hi,mi⟩:= mem_biUnion.mp hu
    obtain ⟨_,b,c,h⟩:= s.1 i hi
    have e: -(a+z m)= y m :=
      (eq_neg_of_add_eq_zero_left (by rw [add_left_comm,← add_assoc,← t]; exact h _ mi)).symm
    exact mem_filter.mpr ⟨c ▸ mem_image_of_mem z mi,e.symm ▸ b ▸ mem_image_of_mem y mi⟩
  intro m hm q hq eq
  obtain ⟨mu,t⟩:= mem_filter.mp hm
  obtain ⟨qu,u⟩:= mem_filter.mp hq
  obtain ⟨i,hi,mi⟩:= mem_biUnion.mp mu
  obtain ⟨j,hj,qj⟩:= mem_biUnion.mp qu
  have ex:= t.trans u.symm
  refine s.2 i hi j hj _ mi _ qj ex ?_ eq
  have w:= (s.1 i hi).2.2.2 _ mi
  rw [ex,eq] at w
  exact add_left_cancel (add_right_cancel (w.trans ((s.1 j hj).2.2.2 _ qj).symm))
theorem Family.small (s: Family D slots x y z A B C) (n: D.Nonempty)
    (six: ∀ i∈ D,(slots i).card=6): Small D slots:= by
  by_contra no
  obtain ⟨i,hi⟩:= n
  obtain ⟨a,b,c,h⟩:= s.1 i hi
  have m:= six i hi
  have ne:= card_pos.mp (show 0 < (slots i).card by omega)
  have na: A.Nonempty:= a ▸ ne.image x
  have nb: B.Nonempty:= b ▸ ne.image y
  have nc: C.Nonempty:= c ▸ ne.image z
  have ra:= s.rich no
  have rb:= s.turn.rich no
  have rc:= s.turn.turn.rich no
  have ca: A.card≤ 6:= by rw [← a]; exact card_image_le.trans m.le
  have cb: B.card≤ 6:= by rw [← b]; exact card_image_le.trans m.le
  have cc: C.card≤ 6:= by rw [← c]; exact card_image_le.trans m.le
  have sa:= odd rb rc ra cb cc ca nb nc na
  have sb:= odd rc ra rb cc ca cb nc na nb
  have sc:= odd ra rb rc ca cb cc na nb nc
  have sum (f: N→ H) (Y: Row) (e: (slots i).image f= Y)
      (low: 6≤ Y.card) (odd: (∑ t∈ Y,t.2)=1) :
      (∑ w∈ slots i,(f w).2)=1:= by
    have inj: Set.InjOn f ↑(slots i):= card_image_iff.mp
      (card_image_le.antisymm (by rw [e,m];exact low))
    rw [← e,sum_image inj] at odd
    exact odd
  have t: (∑ w∈ slots i,((x w).2 + (y w).2 + (z w).2))=0 :=
    sum_eq_zero fun w hw => congrArg Prod.snd (h w hw)
  rw [sum_add_distrib,sum_add_distrib,
    sum x A a (capacity rb rc.flip nb nc) sa,
    sum y B b (capacity rc ra.flip nc na) sb,
    sum z C c (capacity ra rb.flip na nb) sc] at t
  exact (by decide: ¬ ((1:ZMod 2)+1+1=0)) t
end Four
open Four
end
end DisjointRows
end
section
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
namespace Four
variable {A B C : Row}
variable {D : Finset F} {slots : F → F} {x y z : N → H}
private def Slim (D: Finset F) (slots: F→ F) (Y: N): Prop :=
  ∃ E⊆ D.biUnion slots,E.card≤ 3∧ (∀ i∈ D,¬ Disjoint (slots i) E) ∧
    ∃ p∈ Y,∀ n∈ E,p∈ n
private def EqualOn (D: Finset F) (slots: F→ F) (x: N→ H) (Y: N): Prop :=
  ∀ m∈ D.biUnion slots,∃ p∈ Y,∀ n∈ D.biUnion slots,x n= x m→ p∈ n
variable {Y : N}
theorem Family.richLow (s: Family D slots x y z A B C) (non: D.Nonempty) (same: EqualOn D slots x Y) (no: ¬ Slim D slots Y): Rich A B C:= by
  intro a ha
  let U:= D.biUnion slots
  let E:= U.filter (fun m => x m= a)
  have many: 4≤ E.card:= by
    by_contra! h
    apply no
    refine ⟨E,filter_subset ..,by omega,?_,?_⟩
    swap
    · obtain ⟨i,hi⟩:= non
      obtain ⟨m,hm,t⟩:= mem_image.mp ((s.1 i hi).1.symm ▸ ha: a∈(slots i).image x)
      obtain ⟨p,hp,h⟩:= same m (mem_biUnion.mpr ⟨i,hi,hm⟩)
      exact ⟨p,hp,fun n hn => h n (mem_filter.mp hn).1 ((mem_filter.mp hn).2.trans t.symm)⟩
    intro i hi
    obtain ⟨m,hm,t⟩:= mem_image.mp ((s.1 i hi).1.symm ▸ ha: a∈(slots i).image x)
    exact not_disjoint_iff.mpr ⟨m,hm,mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hm⟩,t⟩⟩
  refine many.trans (card_le_card_of_injOn z ?_ ?_)
  · intro m hm
    obtain ⟨hu,t⟩:= mem_filter.mp hm
    obtain ⟨i,hi,mi⟩:= mem_biUnion.mp hu
    obtain ⟨_,b,c,h⟩:= s.1 i hi
    have e: -(a+z m)= y m :=
      (eq_neg_of_add_eq_zero_left (by rw [add_left_comm,← add_assoc,← t]; exact h _ mi)).symm
    exact mem_filter.mpr ⟨c ▸ mem_image_of_mem z mi,e.symm ▸ b ▸ mem_image_of_mem y mi⟩
  intro m hm q hq eq
  obtain ⟨mu,t⟩:= mem_filter.mp hm
  obtain ⟨qu,u⟩:= mem_filter.mp hq
  obtain ⟨i,hi,mi⟩:= mem_biUnion.mp mu
  obtain ⟨j,hj,qj⟩:= mem_biUnion.mp qu
  have ex:= t.trans u.symm
  refine s.2 i hi j hj _ mi _ qj ex ?_ eq
  have w:= (s.1 i hi).2.2.2 _ mi
  rw [ex,eq] at w
  exact add_left_cancel (add_right_cancel (w.trans ((s.1 j hj).2.2.2 _ qj).symm))
theorem Family.slim (s: Family D slots x y z A B C) (n: D.Nonempty)
    (six: ∀ i∈ D,(slots i).card=6) (sx: EqualOn D slots x Y)
    (sy: EqualOn D slots y Y) (sz: EqualOn D slots z Y): Slim D slots Y:= by
  have non:= n
  by_contra no
  obtain ⟨i,hi⟩:= n
  obtain ⟨a,b,c,h⟩:= s.1 i hi
  have m:= six i hi
  have ne:= card_pos.mp (show 0 < (slots i).card by omega)
  have na: A.Nonempty:= a ▸ ne.image x
  have nb: B.Nonempty:= b ▸ ne.image y
  have nc: C.Nonempty:= c ▸ ne.image z
  have ra:= s.richLow non sx no
  have rb:= s.turn.richLow non sy no
  have rc:= s.turn.turn.richLow non sz no
  have ca: A.card≤ 6:= by rw [← a]; exact card_image_le.trans m.le
  have cb: B.card≤ 6:= by rw [← b]; exact card_image_le.trans m.le
  have cc: C.card≤ 6:= by rw [← c]; exact card_image_le.trans m.le
  have sa:= odd rb rc ra cb cc ca nb nc na
  have sb:= odd rc ra rb cc ca cb nc na nb
  have sc:= odd ra rb rc ca cb cc na nb nc
  have sum (f: N→ H) (Y: Row) (e: (slots i).image f= Y)
      (low: 6≤ Y.card) (odd: (∑ t∈ Y,t.2)=1) :
      (∑ w∈ slots i,(f w).2)=1:= by
    have inj: Set.InjOn f ↑(slots i):= card_image_iff.mp
      (card_image_le.antisymm (by rw [e,m];exact low))
    rw [← e,sum_image inj] at odd
    exact odd
  have t: (∑ w∈ slots i,((x w).2 + (y w).2 + (z w).2))=0 :=
    sum_eq_zero fun w hw => congrArg Prod.snd (h w hw)
  rw [sum_add_distrib,sum_add_distrib,
    sum x A a (capacity rb rc.flip nb nc) sa,
    sum y B b (capacity rc ra.flip nc na) sb,
    sum z C c (capacity ra rb.flip na nb) sc] at t
  exact (by decide: ¬ ((1:ZMod 2)+1+1=0)) t
end Four
open Four
theorem slim_erase (X k l V e: N) (D: Finset F)
    (lk: L X k) (ll: L X l) (lv: L X V)
    (kl: Disjoint k l) (kv: Disjoint k V) (lv': Disjoint l V)
    (nk: k.card=7) (nl: l.card=7) (nv: V.card=6) (n: D.Nonempty)
    (r: ∀ T∈ D,TripleFit X k l V T∧ e∈ T)
    (ev: Disjoint e V): ∃ E: F,E.card≤ 3∧ e∉ E∧ (∀ m∈ E,∃ T∈ D,m∈ T)∧ (∀ T∈ D,¬ Disjoint T E) ∧
      ∃ p∈ k∪ l∪ V,∀ n∈ E,p∈ n:= by
  obtain ⟨T,ht⟩:= n
  obtain ⟨ft,et⟩:= r T ht
  obtain ⟨f,g,h,fi,gi,hi,law⟩:= laws (card_pos.mp (by omega: 0 < k.card))
    (card_pos.mp (by omega: 0 < l.card)) (card_pos.mp (by omega: 0 < V.card))
    (Subset.refl _) (Subset.refl _) lk ll lv kl kv lv'
  let a:= readAt k f
  let b:= readAt l g
  let c:= fun m => -(a m + b m)
  let rem:= fun U: F => U.erase e
  have six (U) (hu: U∈ D): (rem U).card=6:= by
    obtain ⟨fu,eu⟩:= r U hu
    unfold rem
    rw [card_erase_of_mem eu,fu.2.1.2.1,nk]
  have bundle: Family D rem a b c ((rem T).image a) ((rem T).image b) ((rem T).image c):= by
    refine ⟨?_,?_⟩
    · intro U hu
      obtain ⟨fu,eu⟩:= r U hu
      refine ⟨same_image eu et ((map_match fu.2.1 f).trans (map_match ft.2.1 f).symm),
        same_image eu et ((map_match fu.2.2.1 g).trans (map_match ft.2.2.1 g).symm),
        same_image eu et ((missing fu law).trans (missing ft law).symm),?_⟩
      exact fun _ _ => add_neg_cancel _
    intro U hu P hp m hm q hq eq1 eq2 _
    have w:= separate kl fi gi (r _ hu).1 (r _ hp).1 (mem_of_mem_erase hm) (mem_of_mem_erase hq)
      eq1 eq2
    exact w
  have hits (q) (hq: q∈ D.biUnion rem) :
      (k∩ q).card=1∧ (l∩ q).card=1∧ (V∩ q).card=1∧ L X q:= by
    obtain ⟨i,ih,qi⟩:= mem_biUnion.mp hq
    obtain ⟨⟨li,ki,ui,s,si,vs⟩,ei⟩:= r i ih
    have eq: e= s:= by
      by_contra ne
      have bad:= vs.2.2 _ (mem_erase.mpr ⟨ne,ei⟩)
      rw [disjoint_iff_inter_eq_empty.mp ev.symm,card_empty] at bad
      contradiction
    subst s
    exact ⟨ki.2.2 _ (mem_of_mem_erase qi),ui.2.2 _ (mem_of_mem_erase qi),
      vs.2.2 _ qi,li _ (mem_of_mem_erase qi)⟩
  have same {A: N} (z: Pt→ Four.H) (inj: Set.InjOn z ↑A)
      (sub: A⊆ k∪ l∪ V)
      (hit: ∀ q∈ D.biUnion rem,(A∩ q).card=1): EqualOn D rem (readAt A z) (k∪ l∪ V):= by
    intro q hq
    have p:= mem_inter.mp (mark_mem (hit _ hq))
    refine ⟨_,sub p.1,?_⟩
    intro j hj eq
    have v:= mem_inter.mp (mark_mem (hit _ hj))
    exact inj v.1 p.1 eq ▸ v.2
  have wc:= same h hi (by intro p hp; simp [hp]) (fun q hq => (hits q hq).2.2.1)
  have known (q: N) (hq: q∈ D.biUnion rem): c q= readAt V h q:= by
    obtain ⟨kq,lq,vq,li⟩:= hits _ hq
    obtain ⟨aa,am⟩:= mem_inter.mp (mark_mem kq)
    obtain ⟨bb,bm⟩:= mem_inter.mp (mark_mem lq)
    obtain ⟨cc,cm⟩:= mem_inter.mp (mark_mem vq)
    exact (eq_neg_of_add_eq_zero_right (law _ aa _ bb _ cc q li am bm cm)).symm
  have sc: EqualOn D rem c (k∪ l∪ V):= by
    intro q hq
    obtain ⟨p,hp,w⟩:= wc _ hq
    exact ⟨p,hp,fun j hj eq => w _ hj ((known _ hj).symm.trans (eq.trans (known _ hq)))⟩
  obtain ⟨E,sub,cov,hit,p⟩:= bundle.slim ⟨T,ht⟩ six
    (same f fi (by intro p hp; simp [hp]) (fun q hq => (hits q hq).1))
    (same g gi (by intro p hp; simp [hp]) (fun q hq => (hits q hq).2.1)) sc
  refine ⟨E,cov,?_,?_,fun T ht => fun h => hit T ht (h.mono_left (erase_subset _ _)),p⟩
  · intro h
    obtain ⟨T,_,m⟩:= mem_biUnion.mp (sub h)
    exact (mem_erase.mp m).1 rfl
  intro m hm
  obtain ⟨T,ht,u⟩:= mem_biUnion.mp (sub hm)
  exact ⟨T,ht,mem_of_mem_erase u⟩
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X V A B m n : N} {G : Finset F} {R S : F} {x : Pt}
theorem pigeon {D: N} {E: F} (g: N→ N)
    (ns: D.card=8) (ne: E.card≤ 3) (cover: D⊆ E.biUnion g)
    (cap: ∀ n∈ E,(g n).card≤ 3)
    (one: ∀ n∈ E,∀ t∈ E,3≤ (g n).card→ 3≤ (g t).card→ n= t) :
    False:= by
  have bound: D.card≤ ∑ n∈ E,(g n).card:= (card_le_card cover).trans card_biUnion_le
  have low (Q: F) (le: ∀ n∈ Q,(g n).card≤ 2): (∑ n∈ Q,(g n).card)≤ Q.card * 2:= by
    calc
      _≤ ∑ _n∈ Q,(2: ℕ):= sum_le_sum le
      _= _:= by simp
  by_cases h: ∃ n∈ E,3≤ (g n).card
  · obtain ⟨n,hn,big⟩:= h
    have r:= cap n hn
    have t:= low (E.erase n) (by
      intro j hj
      by_contra! e
      exact (mem_erase.mp hj).1 (one j (mem_of_mem_erase hj) n hn e big))
    rw [card_erase_of_mem hn] at t
    rw [← add_sum_erase _ _ hn] at bound
    omega
  push Not at h
  have z:= low E (fun n hn => Nat.le_of_lt_succ (h _ hn))
  omega
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem off_three (r: (m∩ M X R).card=3): (M X R \ m).card=3:= by
  have t:= card_sdiff_add_card_inter (M X R) m
  rw [inter_comm,r,(d.small R d.hr).1.1] at t
  omega
theorem repeat_cap (a: (who X A m).card=4) (r: (m∩ M X R).card=3) (ne: n≠ m) :
    (who X A m∩ who X A n).card≤ 3:= by
  by_contra! big
  have eq: who X A m∩ who X A n= who X A m :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have sub: who X A m⊆ who X A n:= by
    intro p hp
    exact (mem_inter.mp (eq.symm ▸ hp: p∈ who X A m∩ who X A n)).2
  obtain ⟨y,ym⟩:= card_pos.mp (show 0 < (who X A m).card by omega)
  obtain ⟨lm,mr,_⟩:= d.mixed_line ym
  obtain ⟨ln,_,ac⟩:= d.mixed_line (sub ym)
  have aa:= card_le_card sub
  obtain ⟨p,pn,pa⟩:= not_disjoint_iff.mp (d.hitA (m:= n) (by omega)).1
  have pm: p∈ m:= by
    by_contra h
    have e: who X A m= A \ m:= eq_of_subset_of_card_le
      (fun _ hx => who_out hx) (by rw [d.four_left lm mr (d.hitA (by omega)).1,a])
    exact (mem_sdiff.mp (who_out (sub (e.symm ▸ mem_sdiff.mpr ⟨pa,h⟩)))).2 pn
  have sub': n∩ M X R⊆ M X R \ m:= by
    intro q hq
    obtain ⟨qn,qz⟩:= mem_inter.mp hq
    refine mem_sdiff.mpr ⟨qz,fun qm => ?_⟩
    have t:= card_le_one.mp (ln.meet lm ne) _ (mem_inter.mpr ⟨pn,pm⟩) _ (mem_inter.mpr ⟨qn,qm⟩)
    exact (mem_sdiff.mp qz).2 (memU (mem_sdiff.mp d.a).1 (t ▸ pa))
  have ct:= d.off_three r
  have bound:= d.boundA ac
  have e:= eq_of_subset_of_card_le sub' (by omega)
  have fr:= triple_complement sdiff_subset (d.small _ d.hr).1 lm r
  have dz:= linDegree (X:= X) (l:= n) ln
  apply (lin_prime dz).ne_zero
  apply fr.zero ct dz.le
  intro q hq
  exact (linValue ln (mem_sdiff.mp (mem_sdiff.mp hq).1).1).mpr
    (mem_inter.mp (e.symm ▸ hq: q∈ n∩ M X R)).1
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X V A B m n : N} {G : Finset F} {R S : F} {x : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem need_aux
    (a: (who X A m).card=4) (b: (who X B m).card=4)
    (r: (m∩ M X R).card=3) (ev: Disjoint m V)
    (small: ∀ n,n≠ m→ ¬ (3≤ (who X A n).card∧ 3≤ (who X B n).card))
    (pair: ∀ n,n≠ m→ (3≤ (who X A m∩ who X A n).card ∨
      3≤ (who X B m∩ who X B n).card)→ 2≤ ((M X R \ m)∩ n).card)
    (up: ∀ n,n≠ m→ 2≤ (who X A m∩ who X A n).card →
      1≤ (who X B m∩ who X B n).card→ ((M X R \ m)∩ n).card≤ 1 →
      2≤ (who X B m∩ who X B n).card)
    (down: ∀ n,n≠ m→ 2≤ (who X B m∩ who X B n).card →
      1≤ (who X A m∩ who X A n).card→ ((M X R \ m)∩ n).card≤ 1 →
      2≤ (who X A m∩ who X A n).card) :
    ∃ l,(who X A l).card=2∧ (who X B l).card=2∧ who X A l⊆ who X A m ∧
      who X B l⊆ who X B m:= by
  let D:= who X (A∪ B) m
  have nd: D.card=8:= by
    unfold D
    rw [who_union,card_union_of_disjoint (who_disjoint X m d.dab),a,b]
  choose! g hg mg using fun y (hy: y∈ D) => (mem_who.mp hy).2
  obtain ⟨k,l,ne,eq⟩:= card_eq_two.mp d.two
  have hk: k∈ S∩ R:= by simp [eq]
  have hl: l∈ S∩ R:= by simp [eq]
  have slab:= d.slab hk hl ne
  let C:= D.image g
  have hf (T) (ht: T∈ C): TripleFit X k l V T∧ m∈ T:= by
    obtain ⟨y,hy,rfl⟩:= mem_image.mp ht
    exact ⟨d.fit hk hl (mem_who.mp hy).1 (hg _ hy),mg _ hy⟩
  obtain ⟨E,sz,out,allE,hit,p,hp,common⟩ :=
    slim_erase X k l V m C slab.lk slab.ll slab.lv slab.kl slab.kv slab.lv'
      slab.nk slab.nl slab.nv ((card_pos.mp (by omega: 0 < D.card)).image g) hf ev
  have pr: p∈ U R:= by
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · exact memU (mem_inter.mp hk).2 h
      · exact memU (mem_inter.mp hl).2 h
    exact memU (mem_sdiff.mp d.v).1 h
  let u:= fun n => who X A m∩ who X A n
  let v:= fun n => who X B m∩ who X B n
  let f:= fun n => u n∪ v n
  have ct (n): (f n).card=(u n).card + (v n).card :=
    card_union_of_disjoint ((who_disjoint X m d.dab).mono inter_subset_left inter_subset_left)
  have cover: D⊆ E.biUnion f:= by
    intro y hy
    obtain ⟨n,ng,nn⟩:= not_disjoint_iff.mp (hit _ (mem_image_of_mem g hy))
    refine mem_biUnion.mpr ⟨n,nn,?_⟩
    obtain ⟨ya,t⟩:= mem_who.mp hy
    rcases mem_union.mp ya with ya|yb
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_who.mpr ⟨ya,t⟩,mem_who.mpr ⟨ya,_,hg _ hy,ng⟩⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_who.mpr ⟨yb,t⟩,mem_who.mpr ⟨yb,_,hg _ hy,ng⟩⟩)
  have act (n) (hn: n∈ E): L X n∧ n∈ active X (A∪ B):= by
    obtain ⟨T,ht,nt⟩:= allE n hn
    obtain ⟨y,hy,rfl⟩:= mem_image.mp ht
    exact ⟨(hg y hy).2.1 _ nt,mem_active.mpr ⟨_,(mem_who.mp hy).1,_,hg _ hy,nt⟩⟩
  have nm (n) (hn: n∈ E): n≠ m:= fun e => out (e ▸ hn)
  by_contra no
  have cap (n) (hn: n∈ E): (f n).card≤ 3:= by
    rw [ct]
    have za: (u n).card≤ (who X A n).card:= card_le_card inter_subset_right
    have zb: (v n).card≤ (who X B n).card:= card_le_card inter_subset_right
    have xa: (u n).card≤ 3:= d.repeat_cap a r (nm _ hn)
    have xb: (v n).card≤ 3:= d.swap.repeat_cap b r (nm _ hn)
    obtain ⟨ca,cb,c,e,t,z⟩:= d.profile (act n hn).2
    have sm:= small n (nm _ hn)
    by_contra! big
    have both: (who X A n).card=2∧ (who X B n).card=2:= by omega
    apply no
    refine ⟨n,both.1,both.2,?_,?_⟩
    · have ee: u n= who X A n:= eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← ee]
      exact inter_subset_left
    · have ee: v n= who X B n:= eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← ee]
      exact inter_subset_left
  have large (n) (hn: n∈ E) (big: 3≤ (f n).card) :
      2≤ ((M X R \ m)∩ n).card:= by
    have bn:= cap n hn
    rw [ct] at bn big
    by_contra! few
    have low: ((M X R \ m)∩ n).card≤ 1:= by omega
    have ru: 2≤ (u n).card→ 1≤ (v n).card→ 2≤ (v n).card :=
      fun x y => up _ (nm _ hn) x y low
    have rd: 2≤ (v n).card→ 1≤ (u n).card→ 2≤ (u n).card :=
      fun x y => down _ (nm _ hn) x y low
    have pa: 3≤ (u n).card∨ 3≤ (v n).card:= by omega
    exact few.not_ge (pair n (nm _ hn) pa)
  refine pigeon f nd sz cover cap ?_
  intro i hi j hj bi bj
  have ci:= large _ hi bi
  have cj:= large _ hj bj
  by_contra diff
  have ds: Disjoint ((M X R \ m)∩ i) ((M X R \ m)∩ j):= by
    refine disjoint_left.mpr ?_
    intro q qi qj
    have same:= card_le_one.mp ((act _ hi).1.meet (act _ hj).1 diff)
      _ (mem_inter.mpr ⟨common _ hi,common _ hj⟩)
      _ (mem_inter.mpr ⟨(mem_inter.mp qi).2,(mem_inter.mp qj).2⟩)
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp qi).1).1).2 (same ▸ pr)
  have le:= card_le_card (show ((M X R \ m)∩ i)∪((M X R \ m)∩ j)⊆ M X R \ m from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint ds,d.off_three r] at le
  omega
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X n m A B V : N} {R S : F} {G : Finset F} {x y z u : Pt}
open MvPolynomial
namespace Clean
variable (s : Clean X G R x S V A B)
include s
theorem rank_quad (hy: y∈ who X A m) (hz: z∈ who X B m)
    (j: y∈ who X A n) (k: z∈ who X B n) (ne: n≠ m) :
    ∃ f: Curve,f.totalDegree≤ 2∧ valAt y f≠0∧ valAt z f≠0 ∧
      (∀ t∈ A \ (n∪ m),t≠ y→ valAt t f=0) ∧
      (∀ t∈ B \ (n∪ m),t≠ z→ valAt t f=0) ∧
      (∀ t∈ M X R \ (n∪ m),valAt t f=0):= by
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  obtain ⟨zb,T',ct',mt'⟩:= mem_who.mp hz
  have vr:= (mem_sdiff.mp s.v).1
  have ar:= (mem_sdiff.mp s.a).1
  have br:= (mem_sdiff.mp s.b).1
  let K:= insert V (S∩ R)
  have ik: K⊆ R:= insert_subset vr inter_subset_right
  have nk: K.card+4=7:= by
    rw [show K= insert V (S∩ R) by rfl,card_insert_of_notMem
      (fun h => (mem_sdiff.mp s.v).2 (mem_inter.mp h).1),s.two]
  have avoid {t: Pt} (ht: t∈ A∪ B): t∉ U K:= by
    have e:= (s.as_off ht).2
    rw [show K= insert V (S∩ R) from rfl,U,biUnion_insert]
    exact fun h => e ((mem_union.mp h).elim (fun v => mem_union_left _ (mem_union_left _ v)) (mem_union_right _))
  have yR:= memU ar ya
  have zR:= memU br zb
  obtain ⟨_,Ty,cy,nt⟩:= mem_who.mp j
  obtain ⟨_,Tz,cz,nt'⟩:= mem_who.mp k
  have e: Ty= T:= supports_eq s.gc (s.node yR) cy ct
  have e': Tz= T':= supports_eq s.gc (s.node zR) cz ct'
  subst Ty
  subst Tz
  have sub: ({n,m}: F)⊆ T:= insert_subset nt (singleton_subset_iff.mpr mt)
  have sub': ({n,m}: F)⊆ T':= insert_subset nt' (singleton_subset_iff.mpr mt')
  obtain ⟨f,df,ny,nz,van⟩:= Paired.common (K:= K) s.gc 4 nk
    (by change (U (insert V (S∩ R))).card + _ + 1=36; rw [s.twenty vr s.xv])
    (fun _ h => s.line (ik h)) (s.node yR) (s.node zR)
    (fun e => disjoint_left.mp s.dab ya (e.symm ▸ zb)) (avoid (mem_union_left B ya))
    (avoid (mem_union_right A zb)) ct ct' (mem_insert_self V (S∩ R))
    (disjoint_right.mp (s.off ya ct) vr) (disjoint_right.mp (s.swap.off zb ct') vr)
    sub sub' (((s.off ya ct).mono_left sub).mono_right ik)
  rw [card_pair ne] at df
  have vv (t) (tx:t∈ X) (tk:t∉ U K) (ty:t≠ y) (tz:t≠ z) (tm:t∉ n∪ m): valAt t f=0 :=
    van t (mem_sdiff.mpr ⟨mem_rest.mpr ⟨tx,tk,ty,tz⟩,by simpa [U] using tm⟩)
  refine ⟨f,by omega,ny,nz,?_,?_,?_⟩
  · intro t ht ty
    obtain ⟨ta,tm⟩:= mem_sdiff.mp ht
    exact vv t (s.node (memU ar ta)) (avoid (mem_union_left _ ta)) ty
      (fun e => disjoint_left.mp s.dab ta (e.symm ▸ zb)) tm
  · intro t ht tz
    obtain ⟨tb,tm⟩:= mem_sdiff.mp ht
    exact vv t (s.node (memU br tb)) (avoid (mem_union_right _ tb))
      (fun e => disjoint_right.mp s.dab tb (e.symm ▸ ya)) tz tm
  intro t ht
  obtain ⟨td,tm⟩:= mem_sdiff.mp ht
  obtain ⟨tx,tr⟩:= mem_sdiff.mp td
  exact vv t tx (fun h => tr (biUnion_subset_biUnion_of_subset_left id ik h))
    (fun e => tr (e.symm ▸ yR)) (fun e => tr (e.symm ▸ zR)) tm
theorem rank_side (r: (m∩ M X R).card=3) (ne: n≠ m)
    (hy: y∈ who X A m) (hu: u∈ who X A m)
    (j: y∈ who X A n) (k: u∈ who X A n) (yu: y≠ u)
    (few: ((M X R \ m)∩ n).card≤ 1) :
    ∃ H D: N,L X H∧ D.card=3∧ D⊆ H∧ M X R \ (n∪ m)⊆ H ∧
      H≠ B∧ u∉ H ∧
      ∀ t∈ D,t∈ M X R \ (n∪ m)∨ (t∈ A \ (n∪ m)∧ t≠ y):= by
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp hy
  obtain ⟨ua,T',cu,mt'⟩:= mem_who.mp hu
  have ar:= (mem_sdiff.mp s.a).1
  have br:= (mem_sdiff.mp s.b).1
  have la:= s.line ar
  obtain ⟨_,Ty,cy',nt⟩:= mem_who.mp j
  obtain ⟨_,Tu,cu',nt'⟩:= mem_who.mp k
  have e: Ty= T:= supports_eq s.gc (la.sub ya) cy' cy
  have e': Tu= T':= supports_eq s.gc (la.sub ua) cu' cu
  subst Ty
  subst Tu
  have lm:= cy.2.1 _ mt
  have ln:= cy.2.1 _ nt
  have mr:= disjoint_left.mp (s.off ya cy) mt
  have nr:= disjoint_left.mp (s.off ya cy) nt
  have sub: ({n,m}: F)⊆ T∩ T' :=
    insert_subset (mem_inter.mpr ⟨nt,nt'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨mt,mt'⟩))
  obtain ⟨h,dh,ny,ha,hM⟩:= s.grid_det s.v s.xv s.a s.av (s.gridA.symm ▸ ya)
    (s.gridA.symm ▸ ua) yu cy cu sub ((s.off ya cy).mono_left (sub.trans inter_subset_left))
  rw [card_pair ne] at dh
  have eq: U {n,m}= n∪ m:= by simp [U]
  rw [s.gridA,eq] at ha
  rw [eq] at hM
  let Z:= M X R \ (n∪ m)
  have z3: (M X R \ m).card=3:= by
    have t:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,r,(s.small _ s.hr).1.1] at t
    omega
  have z2: Z.card=2:= by
    have eqZ: Z=(M X R \ m) \ n:= by ext; simp [Z]; tauto
    have c:= card_sdiff_add_card_inter (M X R \ m) n
    rw [eqZ]
    by_contra bad
    have t: (M X R \ m) \ n= M X R \ m:= eq_of_subset_of_card_le sdiff_subset (by omega)
    have fr: Free (M X R \ m) 1:= triple_complement sdiff_subset (s.small _ s.hr).1 lm r
    have vz: ∀ p∈ M X R \ m,valAt p h=0:= by rw [← t,← eqZ]; exact hM
    exact ny (by rw [fr.zero z3 (by omega: h.totalDegree≤ 1) vz,map_zero])
  have ub:= la.meet ln (fun e => nr (e ▸ ar))
  have ub':= la.meet lm (fun e => mr (e ▸ ar))
  have nc: (A∩(n∪ m)).card≤ 2:= by
    rw [inter_union_distrib_left]
    exact (card_union_le ..).trans (by omega)
  have t:= card_sdiff_add_card_inter A (n∪ m)
  rw [s.a5] at t
  have pick: ((A \ (n∪ m)) \ ({y,u}: N)).Nonempty:= by
    apply sdiff_nonempty.mpr
    intro sub'
    have hi:= card_le_card sub'
    rw [card_pair yu] at hi
    omega
  obtain ⟨w,hw⟩:= pick
  obtain ⟨wa,wn⟩:= mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at wn
  have wA:= (mem_sdiff.mp wa).1
  have wz: w∉ Z:= fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2 (memU ar wA)
  have dx: Z⊆ X:= sdiff_subset.trans sdiff_subset
  have dn: (insert w Z).card=3:= by rw [card_insert_of_notMem wz,z2]
  obtain ⟨H,lh,ih⟩:= linear_zeros (insert_subset (la.sub wA) dx) dn ny (by omega) (by
    intro p hp
    rcases mem_insert.mp hp with rfl|hz
    · exact ha _ wA wn.1 wn.2 (mem_sdiff.mp wa).2
    exact hM _ hz)
  have zh: Z⊆ H:= (subset_insert ..).trans ih
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < Z.card by omega)
  have pr:= (mem_sdiff.mp (mem_sdiff.mp hp).1).2
  have hb: H≠ B:= fun e => pr (memU br (e ▸ zh hp))
  have ah: A≠ H:= fun e => pr (memU ar (e.symm ▸ zh hp))
  have uh: u∉ H:= fun e => wn.2 (card_le_one.mp (la.meet lh ah) _
    (mem_inter.mpr ⟨wA,ih (mem_insert_self ..)⟩) _ (mem_inter.mpr ⟨ua,e⟩))
  refine ⟨H,insert w Z,lh,dn,ih,zh,hb,uh,?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl|h
  · exact Or.inr ⟨wa,wn.1⟩
  exact Or.inl h
theorem raise_mixed (a: (who X A m).card=4) (b: (who X B m).card=4)
    (r: (m∩ M X R).card=3) (ne: n≠ m)
    (aa: 2≤ (who X A m∩ who X A n).card)
    (bb: 1≤ (who X B m∩ who X B n).card)
    (few: ((M X R \ m)∩ n).card≤ 1) :
    2≤ (who X B m∩ who X B n).card:= by
  obtain ⟨y,hy,u,hu,yu⟩:= one_lt_card.mp aa
  obtain ⟨z,hz⟩:= card_pos.mp bb
  obtain ⟨ym,yn⟩:= mem_inter.mp hy
  obtain ⟨um,un⟩:= mem_inter.mp hu
  obtain ⟨zm,zn⟩:= mem_inter.mp hz
  obtain ⟨H,D,lh,dn,dh,zh,hb,uh,splitD⟩:= s.rank_side r ne ym um yn un yu few
  obtain ⟨q,dq,ny,_,qa,qb,qm⟩:= s.rank_quad ym zm yn zn ne
  obtain ⟨lm,mr,_⟩:= s.mixed_line ym
  obtain ⟨ln,nr,_⟩:= s.mixed_line yn
  have ar:= (mem_sdiff.mp s.a).1
  have br:= (mem_sdiff.mp s.b).1
  have la:= s.line ar
  have lb:= s.line br
  have ua:= (mem_who.mp um).1
  have uz: valAt u q=0:= qa u (mem_sdiff.mpr ⟨ua,fun h =>
    (mem_union.mp h).elim (mem_sdiff.mp (who_out un)).2 (mem_sdiff.mp (who_out um)).2⟩) yu.symm
  let C:= (B \ (n∪ m)).erase z
  have bc: C⊆ B:= (erase_subset ..).trans sdiff_subset
  have ub: (C \ H).card≤ 1:= by
    by_contra! h
    obtain ⟨v,hv,w,hw,vw⟩:= one_lt_card.mp h
    obtain ⟨vc,vh⟩:= mem_sdiff.mp hv
    obtain ⟨wc,wh⟩:= mem_sdiff.mp hw
    have bu: u∉ B:= disjoint_left.mp s.dab ua
    let P: N:= {v,w}
    have pb: P⊆ B:= insert_subset (bc vc) (singleton_subset_iff.mpr (bc wc))
    have pn: P.card=2:= card_pair vw
    have ph: Disjoint P H:= disjoint_insert_left.mpr ⟨vh,disjoint_singleton_left.mpr wh⟩
    have ip: Disjoint P {u}:= disjoint_singleton_right.mpr fun e => bu (pb e)
    have fr:= free_add_row lb pb (singleton_subset_iff.mpr (la.sub ua))
      (disjoint_singleton_left.mpr bu) (Free.small (n:=0) (by simp)) pn.le
    have ix: P∪{u}⊆ X:= union_subset (pb.trans lb.sub) (singleton_subset_iff.mpr (la.sub ua))
    have ih: Disjoint (P∪{u}) H:= disjoint_union_left.mpr ⟨ph,disjoint_singleton_left.mpr uh⟩
    have fr':= free_add_row lh dh ix ih fr dn.le
    have sz: (D∪(P∪{u})).card=6:= by
      rw [card_union_of_disjoint (ih.symm.mono_left dh),dn,card_union_of_disjoint ip,pn,card_singleton]
    have van: ∀ t∈ D∪(P∪{u}),valAt t q=0:= by
      intro t ht
      rcases mem_union.mp ht with hD|hP
      · rcases splitD t hD with hm|⟨ha,ty⟩
        · exact qm _ hm
        exact qa _ ha ty
      rcases mem_union.mp hP with hp|e
      · rcases mem_insert.mp hp with rfl|e
        · exact qb _ (mem_of_mem_erase vc) (mem_erase.mp vc).1
        rw [mem_singleton.mp e]
        exact qb _ (mem_of_mem_erase wc) (mem_erase.mp wc).1
      rw [mem_singleton.mp e]
      exact uz
    exact ny (by rw [fr'.zero sz dq van,map_zero])
  have bn:= lb.meet ln (fun e => nr (e ▸ br))
  have bm:= lb.meet lm (fun e => mr (e ▸ br))
  have cn: 2≤ C.card:= by
    have cap: (B∩(n∪ m)).card≤ 2:= by
      rw [inter_union_distrib_left]
      exact (card_union_le ..).trans (by omega)
    have ct:= card_sdiff_add_card_inter B (n∪ m)
    rw [s.b5] at ct
    unfold C
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨(mem_who.mp zm).1,fun h =>
      (mem_union.mp h).elim (mem_sdiff.mp (who_out zn)).2 (mem_sdiff.mp (who_out zm)).2⟩)]
    omega
  have small: (C∩ H).card≤ 1:= (card_le_card (inter_subset_inter bc Subset.rfl)).trans
    (lb.meet lh hb.symm)
  have ct:= card_sdiff_add_card_inter C H
  obtain ⟨t,ht⟩:= card_pos.mp (show 0 < (C \ H).card by omega)
  obtain ⟨tc,th⟩:= mem_sdiff.mp ht
  obtain ⟨tz,tt⟩:= mem_erase.mp tc
  obtain ⟨tb,tnm⟩:= mem_sdiff.mp tt
  have tn: t∉ n:= fun e => tnm (mem_union_left _ e)
  have tm: t∉ m:= fun e => tnm (mem_union_right _ e)
  have tx:= lb.sub tb
  have bz:= s.swap.four_left lm mr (s.mixed (by omega: 0 < (who X A m).card)
    (by omega: 0 < (who X B m).card)).2
  have wm: who X B m= B \ m :=
    eq_of_subset_of_card_le (fun _ h => who_out h) (by omega)
  have first: t∈ who X B m:= wm.symm ▸ mem_sdiff.mpr ⟨tb,tm⟩
  have second: t∈ who X B n:= by
    refine mem_who.mpr ⟨tb,(mem_who.mp (s.propagate ln
      (mem_sdiff.mpr ⟨mem_union_right A tb,tn⟩)
      (f:= lin X m * (lin X A * lin X H)) ?_ ?_ ?_ ?_)).2⟩
    · refine (totalDegree_mul ..).trans ((Nat.add_le_add_left (totalDegree_mul ..) _).trans ?_)
      rw [linDegree lm,linDegree la,linDegree lh]
    · rw [map_mul,map_mul]
      exact mul_ne_zero (mt (linValue lm tx).mp tm)
        (mul_ne_zero (mt (linValue la tx).mp (disjoint_right.mp s.dab tb)) (mt (linValue lh tx).mp th))
    · intro p hp
      obtain ⟨pr,pn⟩:= mem_sdiff.mp hp
      have px:= (mem_sdiff.mp pr).1
      rw [map_mul,map_mul]
      by_cases pm: p∈ m
      · rw [(linValue lm px).mpr pm,zero_mul]
      have ph:= zh (mem_sdiff.mpr ⟨pr,fun h => (mem_union.mp h).elim pn pm⟩)
      rw [(linValue lh px).mpr ph,mul_zero,mul_zero]
    intro p hp pt pw
    obtain ⟨pab,pn⟩:= mem_sdiff.mp hp
    have px:= s.subAB pab
    rw [map_mul,map_mul]
    by_cases pm: p∈ m
    · rw [(linValue lm px).mpr pm,zero_mul]
    rcases mem_union.mp pab with pa|pb
    · rw [(linValue la px).mpr pa,zero_mul,mul_zero]
    have pz: p≠ z:= fun e => pw (by rw [e,who_union]; exact mem_union_right _ zn)
    have pc: p∈ C:= mem_erase.mpr ⟨pz,mem_sdiff.mpr ⟨pb,fun h => (mem_union.mp h).elim pn pm⟩⟩
    have ph: p∈ H:= by
      by_contra h
      exact pt (card_le_one.mp ub _ (mem_sdiff.mpr ⟨pc,h⟩) _ ht)
    rw [(linValue lh px).mpr ph,mul_zero,mul_zero]
  exact one_lt_card.mpr ⟨t,mem_inter.mpr ⟨first,second⟩,z,hz,tz⟩
end Clean
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X V A B m : N} {G : Finset F} {R S : F} {x : Pt}
theorem Clean.need_balanced (d: Clean X G R x S V A B)
    (a: (who X A m).card=4) (b: (who X B m).card=4)
    (r: (m∩ M X R).card=3) (ev: Disjoint m V)
    (small: ∀ n,n≠ m→ ¬ (3≤ (who X A n).card∧ 3≤ (who X B n).card))
    (pair: ∀ n,n≠ m→ (3≤ (who X A m∩ who X A n).card ∨
      3≤ (who X B m∩ who X B n).card)→ 2≤ ((M X R \ m)∩ n).card) :
    ∃ l,(who X A l).card=2∧ (who X B l).card=2∧ who X A l⊆ who X A m ∧
      who X B l⊆ who X B m :=
  d.need_aux a b r ev small pair
    (fun _ ne => d.raise_mixed a b r ne)
    (fun _ ne => d.swap.raise_mixed b a r ne)
end
end DisjointRows
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem outer_pair (r: (m∩ M X R).card=3) (a: (who X A l).card=2)
    (b: (who X B l).card=2)
    (sa: who X A l⊆ who X A m) (sb: who X B l⊆ who X B m)
    (unique: ∀ n,0 < (who X A n).card→ 0 < (who X B n).card →
      (n∩ M X R).card=3→ m= n) :
    ∃ n,0 < (who X A m∩ who X A n).card∧ 0 < (who X B m∩ who X B n).card ∧
      (n∩ M X R).card=2∧ Disjoint (n∩ M X R) (m∩ M X R):= by
  obtain ⟨J,nj,_,cover,users⟩:= d.four_common a b
  obtain ⟨y,hy,z,hz,ne⟩:= one_lt_card.mp a.ge
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (who X B l).card by omega)
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp (sa hy)
  obtain ⟨za,T',cz,mt'⟩:= mem_who.mp (sa hz)
  obtain ⟨pb,Q,cp,_⟩:= mem_who.mp hp
  have ji: J⊆ T∩ T':= subset_inter
    (users y (by rw [who_union];exact mem_union_left _ hy) _ cy)
    (users z (by rw [who_union];exact mem_union_left _ hz) _ cz)
  have jq:= users p (by rw [who_union];exact mem_union_right _ hp) _ cp
  have sub:= insert_subset (mem_inter.mpr ⟨mt,mt'⟩) ji
  have mj: m∈ J:= by
    by_contra h
    have n: (insert m J).card=4:= by rw [card_insert_of_notMem h,nj]
    have u:= (d.common_rank d.v d.xv d.a d.av (d.gridA.symm ▸ ya)
      (d.gridA.symm ▸ za) ne cy cz sub ((d.off ya cy).mono_left (sub.trans inter_subset_left))
      (by omega)).1
    omega
  let Z:= M X R \ m
  have sz: Z.card=3:= by
    have e:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,r,(d.small _ d.hr).1.1] at e
    unfold Z
    omega
  have big: ∃ n∈ J.erase m,2≤ (n∩ Z).card:= by
    by_contra! no
    have c: Z⊆(J.erase m).biUnion (fun n => n∩ Z):= by
      intro t ht
      obtain ⟨tr,tm⟩:= mem_sdiff.mp ht
      obtain ⟨n,hn,tn⟩:= mem_biUnion.mp (cover tr)
      exact mem_biUnion.mpr ⟨n,mem_erase.mpr ⟨fun e => tm (e ▸ tn),hn⟩,mem_inter.mpr ⟨tn,ht⟩⟩
    have u: Z.card≤ ∑ _∈ J.erase m,1:= (card_le_card c).trans
      (card_biUnion_le.trans (sum_le_sum fun n hn => Nat.le_of_lt_succ (no n hn)))
    rw [sz,sum_const,smul_eq_mul,card_erase_of_mem mj,nj] at u
    contradiction
  obtain ⟨n,hn,h⟩:= big
  obtain ⟨nm,nj'⟩:= mem_erase.mp hn
  have nt:= (mem_inter.mp (ji nj')).1
  have yn: y∈ who X A n:= mem_who.mpr ⟨ya,T,cy,nt⟩
  have pn: p∈ who X B n:= mem_who.mpr ⟨pb,Q,cp,jq nj'⟩
  have le:= (d.small _ d.hr).2 n (cy.2.1 _ nt)
  have ne3: (n∩ M X R).card≠3:= fun e => nm (unique n
    (card_pos.mpr ⟨_,yn⟩) (card_pos.mpr ⟨_,pn⟩) e).symm
  have sub': n∩ Z⊆ n∩ M X R:= inter_subset_inter Subset.rfl sdiff_subset
  have t:= card_le_card sub'
  have e:= eq_of_subset_of_card_le sub' (by omega)
  refine ⟨n,card_pos.mpr ⟨y,mem_inter.mpr ⟨sa hy,yn⟩⟩,
    card_pos.mpr ⟨p,mem_inter.mpr ⟨sb hp,pn⟩⟩,by omega,?_⟩
  rw [← e]
  exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_inter.mp a).2).2 (mem_inter.mp b).1
theorem residual_axis {u: Pt}
    (hy: y∈ who X A m∩ who X A l)
    (hz: z∈ who X A m∩ who X A l)
    (hu: u∈ who X A m∩ who X A l)
    (yz: y≠ z) (uy: u≠ y) (uz: u≠ z) (lm: l≠ m)
    (hp: p∈(M X R \ m) \ l) (hq: q∈(M X R \ m) \ l) (pq:p≠ q) :
    ∃ H,L X H∧ p∈ H∧ q∈ H∧ u∈ H:= by
  obtain ⟨ya,T,cy,mt⟩:= mem_who.mp (mem_inter.mp hy).1
  obtain ⟨za,T',cz,mt'⟩:= mem_who.mp (mem_inter.mp hz).1
  obtain ⟨_,U',cu,lu⟩:= mem_who.mp (mem_inter.mp hy).2
  obtain ⟨_,V',cv,lv⟩:= mem_who.mp (mem_inter.mp hz).2
  have ar:= (mem_sdiff.mp d.a).1
  have la:= d.line ar
  have lt: l∈ T:= supports_eq d.gc (la.sub ya) cu cy ▸ lu
  have lt': l∈ T':= supports_eq d.gc (la.sub za) cv cz ▸ lv
  have sub: ({l,m}: F)⊆ T∩ T':= insert_subset (mem_inter.mpr ⟨lt,lt'⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨mt,mt'⟩))
  obtain ⟨f,df,ny,va,vm⟩:= d.grid_det d.v d.xv d.a d.av (d.gridA.symm ▸ ya)
    (d.gridA.symm ▸ za) yz cy cz sub ((d.off ya cy).mono_left (sub.trans inter_subset_left))
  have eq: U {l,m}= l∪ m:= by simp [U]
  rw [eq,d.gridA] at va
  rw [eq] at vm
  rw [card_pair lm] at df
  have a:= mem_sdiff.mp (who_out (mem_inter.mp hu).1)
  have b:= mem_sdiff.mp (who_out (mem_inter.mp hu).2)
  have uv:= va u a.1 uy uz (fun e => (mem_union.mp e).elim b.2 a.2)
  have marked (t) (ht:t∈(M X R \ m) \ l): t∈ X∧ u≠ t∧ valAt t f=0:= by
    obtain ⟨tm,tl⟩:= mem_sdiff.mp ht
    obtain ⟨td,nn⟩:= mem_sdiff.mp tm
    obtain ⟨tx,tr⟩:= mem_sdiff.mp td
    exact ⟨tx,fun e => tr (e ▸ memU ar a.1),vm t (mem_sdiff.mpr
      ⟨td,fun e => (mem_union.mp e).elim tl nn⟩)⟩
  obtain ⟨px,up,pv⟩:= marked p hp
  obtain ⟨qx,uq,qv⟩:= marked q hq
  have s: ({p,q,u}: N)⊆ X:= insert_subset px (insert_subset qx (singleton_subset_iff.mpr (la.sub a.1)))
  obtain ⟨H,lh,i⟩:= linear_zeros s (card_eq_three.mpr ⟨_,_,_,pq,up.symm,uq.symm,rfl⟩)
    ny (by omega) (by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact pv
      · exact qv
      exact uv)
  exact ⟨H,lh,i (by simp),i (by simp),i (by simp)⟩
theorem residual_pair (r: (m∩ M X R).card=3) (lm: l≠ m)
    (big: 3≤ (who X A m∩ who X A l).card) :
    2≤ ((M X R \ m)∩ l).card:= by
  by_contra! bad
  have n: (M X R \ m).card=3:= by
    have w:= card_sdiff_add_card_inter (M X R) m
    rw [inter_comm,r,(d.small _ d.hr).1.1] at w
    omega
  have h:= card_sdiff_add_card_inter (M X R \ m) l
  obtain ⟨p,hp,q,hq,pq⟩:= one_lt_card.mp (show 1 < ((M X R \ m) \ l).card by omega)
  let D:= who X A m∩ who X A l
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < D.card by unfold D;omega)
  obtain ⟨z,hz,u,hu,zu⟩:= one_lt_card.mp (show 1 < (D.erase y).card by
    rw [card_erase_of_mem hy];unfold D;omega)
  obtain ⟨zy,zd⟩:= mem_erase.mp hz
  obtain ⟨uy,ud⟩:= mem_erase.mp hu
  obtain ⟨H,lh,ph,qh,uh⟩:= d.residual_axis hy zd ud zy.symm uy zu.symm lm hp hq pq
  obtain ⟨I,li,pi,qi,zi⟩:= d.residual_axis hy ud zd uy.symm zy zu lm hp hq pq
  have eq: H= I:= by
    by_contra ne
    exact pq (card_le_one.mp (lh.meet li ne) _ (mem_inter.mpr ⟨ph,pi⟩) _ (mem_inter.mpr ⟨qh,qi⟩))
  subst I
  have ar:= (mem_sdiff.mp d.a).1
  have ne: H≠ A:= fun e => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).2
    (memU ar (e ▸ ph))
  exact zu (card_le_one.mp (lh.meet (d.line ar) ne)
    _ (mem_inter.mpr ⟨zi,(mem_who.mp (mem_inter.mp zd).1).1⟩)
    _ (mem_inter.mpr ⟨uh,(mem_who.mp (mem_inter.mp ud).1).1⟩))
end Clean
end
end DisjointRows
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem narrow_pack (no: ∀ l,¬ AtLeast X A B l 3)
    (a: (who X A m).card=2) (b: (who X B m).card=2) :
    ∃ J: F,J.card=3∧ m∈ J∧ (M X R⊆ U J)∧ Set.PairwiseDisjoint (J: Set N) (fun l: N => l) ∧
    ∀ n∈ J,L X n∧ (n∩ M X R).card=2 ∧
      who X A n= who X A m∧ who X B n= who X B m:= by
  obtain ⟨J,nj,mj,cover,users⟩:= d.four_common a b
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < (who X A m).card by omega)
  obtain ⟨z,hz⟩:= card_pos.mp (show 0 < (who X B m).card by omega)
  obtain ⟨ya,T,cy,_⟩:= mem_who.mp hy
  obtain ⟨zb,T',cz,_⟩:= mem_who.mp hz
  have ty:= users y (by rw [who_union];exact mem_union_left _ hy) _ cy
  have tz:= users z (by rw [who_union];exact mem_union_right _ hz) _ cz
  have profile' (n) (hn: n∈ J): (n∩ M X R).card≤2∧ who X A n= who X A m∧ who X B n= who X B m:= by
    have sa: who X A m⊆ who X A n:= by
      intro t ht
      obtain ⟨ta,U,ct,_⟩:= mem_who.mp ht
      exact mem_who.mpr ⟨ta,U,ct,users t (by rw [who_union];exact mem_union_left _ ht) _ ct hn⟩
    have sb: who X B m⊆ who X B n:= by
      intro t ht
      obtain ⟨tb,U,ct,_⟩:= mem_who.mp ht
      exact mem_who.mpr ⟨tb,U,ct,users t (by rw [who_union];exact mem_union_right _ ht) _ ct hn⟩
    have sa':= card_le_card sa
    have sb':= card_le_card sb
    have h:= no n
    unfold AtLeast at h
    obtain ⟨u,v,r,_,j,k⟩:= d.profile (d.mixed_line (sa hy)).2.2
    exact ⟨by omega,(eq_of_subset_of_card_le sa (by omega)).symm,
      (eq_of_subset_of_card_le sb (by omega)).symm⟩
  let P:= fun n: N => n∩ M X R
  have u: M X R⊆ J.biUnion P:= by
    intro p hp
    obtain ⟨l,hl,pl⟩:= mem_biUnion.mp (cover hp)
    exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,hp⟩⟩
  have bound: ∑ n∈ J,(P n).card≤ 6:= by
    have h: ∑ n∈ J,(P n).card≤ ∑ _∈ J,2:= sum_le_sum (fun n hn => (profile' n hn).1)
    rwa [sum_const,smul_eq_mul,nj] at h
  have each (n) (hn:n∈ J): (P n).card=2:= by
    by_contra h
    have small: ∑ n∈ J,(P n).card < ∑ _∈ J,2:= sum_lt_sum (fun i hi => (profile' i hi).1)
      ⟨n,hn,lt_of_le_of_ne (profile' n hn).1 h⟩
    rw [sum_const,smul_eq_mul,nj] at small
    have t:= (card_le_card u).trans card_biUnion_le
    rw [(d.small _ d.hr).1.1] at t
    omega
  have one (p) (hp:p∈ M X R): (J.filter fun n => p∈ n).card≤ 1:= by
    by_contra! h
    have full: ∑ _∈ M X R,1 < ∑ t∈ M X R,(J.filter fun n => t∈ n).card:= by
      refine sum_lt_sum (fun t ht => ?_) ⟨p,hp,h⟩
      obtain ⟨l,hl,tl⟩:= mem_biUnion.mp (cover ht)
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,tl⟩⟩
    rw [sum_const,smul_eq_mul,mul_one,(d.small _ d.hr).1.1] at full
    have num: ∑ t∈ M X R,(J.filter fun n => t∈ n).card=∑ n∈ J,(P n).card:= by
      simp only [P,inter_comm _ (M X R),← filter_mem_eq_inter,card_filter]
      rw [sum_comm]
    rw [num] at full
    exact (not_lt_of_ge bound) full
  refine ⟨J,nj,mj,cover,?_,fun n hn => ⟨cy.2.1 _ (ty hn),each _ hn,(profile' n hn).2⟩⟩
  intro k hk l hl ne
  refine disjoint_left.mpr fun t tk tl => ?_
  have tx:= (cy.2.1 _ (ty hk)).sub tk
  by_cases tr: t∈ U R
  · obtain ⟨r,hr,rt⟩:= mem_biUnion.mp tr
    by_cases ra: r= A
    · have e:= d.swap.matchB zb cz t (ra ▸ rt)
      exact ne (card_le_one.mp e.le _ (mem_filter.mpr ⟨tz hk,tk⟩) _ (mem_filter.mpr ⟨tz hl,tl⟩))
    have e:= d.once_row ya cy (memU (mem_erase.mpr ⟨ra,hr⟩) rt)
    exact ne (card_le_one.mp e.le _ (mem_filter.mpr ⟨ty hk,tk⟩) _ (mem_filter.mpr ⟨ty hl,tl⟩))
  exact ne (card_le_one.mp (one t (mem_sdiff.mpr ⟨tx,tr⟩))
    _ (mem_filter.mpr ⟨hk,tk⟩) _ (mem_filter.mpr ⟨hl,tl⟩))
end Clean
end
end DisjointRows
end
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
private def FourPack: Prop :=
  ∀ {X G R x S V A B m},Clean X G R x S V A B →
    (∀ l,¬ AtLeast X A B l 3) →
    (who X A m).card=2→ (who X B m).card=2 →
    (∃ J: F,J.card=3∧ m∈ J∧ (M X R⊆ U J)∧ Set.PairwiseDisjoint (J: Set N) (fun l: N => l) ∧
      ∀ n∈ J,L X n∧ (n∩ M X R).card=2 ∧
        who X A n= who X A m∧ who X B n= who X B m)→ False
private def NeedPair: Prop :=
  ∀ {X G R x S V A B m},Clean X G R x S V A B →
    (who X A m).card=4→ (who X B m).card=4→ (m∩ M X R).card=3 →
    Disjoint m V →
    (∀ n,n≠ m→ ¬ (3≤ (who X A n).card∧ 3≤ (who X B n).card)) →
    (∀ n,n≠ m→ (3≤ (who X A m∩ who X A n).card∨ 3≤ (who X B m∩ who X B n).card) →
      2≤ ((M X R \ m)∩ n).card) →
    ∃ l,(who X A l).card=2∧ (who X B l).card=2∧ who X A l⊆ who X A m∧ who X B l⊆ who X B m
theorem six_closed: SixCase:= by
  intro X G R x S V A B m d _ a b r _
  exact d.no_three_both a b r
theorem eight_closed (need: NeedPair): EightCase:= by
  intro X G R x S V A B m d a b r _ _
  have ma: 0 < (who X A m).card:= by omega
  have mb: 0 < (who X B m).card:= by omega
  have uniq (n) (na: 0 < (who X A n).card) (nb: 0 < (who X B n).card)
      (t: (n∩ M X R).card=3):= d.mixed_triple_unique ma mb r na nb t
  have small (n) (ne:n≠ m): ¬ (3≤ (who X A n).card∧ 3≤ (who X B n).card):= by
    rintro ⟨na,nb⟩
    obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (who X A n).card by omega)
    obtain ⟨j,k,t,_⟩:= d.profile (d.mixed_line hp).2.2
    have diff: (n∩ M X R).card≠3:= fun e => ne (uniq n (by omega) (by omega) e).symm
    exact d.no_three_both (m:= n) (by omega) (by omega) (by omega)
  have mv:= (mem_filter.mp (d.mixed_triple_spare ma mb r).2).2
  obtain ⟨l,la,lb,sa,sb⟩:= need d a b r mv small (fun _ h u =>
    u.elim (d.residual_pair r h) (d.swap.residual_pair r h))
  obtain ⟨n,na,nb,t,dis⟩:= d.outer_pair r la lb sa sb uniq
  exact d.no_four_overlap a b r na nb t dis
theorem clean_tight (need: NeedPair) (four: FourPack) (thin: ThinCase) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2:= by
  refine clean_finish ?_ six_closed (eight_closed need) thin
  intro X G R x S V A B m d no a b D _ _ _
  exact four d no a b (d.narrow_pack no a b)
end
end DisjointRows
namespace DisjointRows
theorem clean_pair (four: FourPack) (thin: ThinCase): OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2:= by
  refine clean_tight ?_ four thin
  intro X G R x S V A B m d a b r mv small pair
  exact d.need_balanced a b r mv small pair
end DisjointRows
end
section
section
namespace RowProducts
open Finset
open scoped Classical
noncomputable section
private def hits (A B: Finset ℝ) (t: ℝ):= A.filter fun x => t*x∈ B
variable {A B I : Finset ℝ} {p q t u : ℝ}
theorem hits_card (nt: t≠0) :
    ((hits A B t).image (fun x => t*x)).card=(hits A B t).card :=
  card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ nt e)
theorem balance (n: 0∉ A) (s: ∀ x∈ A,-x∈ A): A.card≠3:= by
  intro three
  have sub: A.image (fun x => -x)⊆ A:= image_subset_iff.mpr s
  have ng: Function.Injective (fun t:ℝ => -t):= neg_injective
  have eq:= eq_of_subset_of_card_le sub (card_image_of_injective A ng).ge
  have h: (∏ x∈ A,x)=∏ x∈ A,-x:= by
    conv_lhs => rw [← eq]
    rw [prod_image ng.injOn]
  rw [show (∏ x∈ A,-x)=(∏ x∈ A,(-1:ℝ)*x) by simp,prod_mul_distrib,prod_const,three] at h
  have ne: ∏ x∈ A,x≠0:= prod_ne_zero_iff.mpr (fun x hx e => n (e ▸ hx))
  norm_num at h
  exact ne (by linarith)
theorem extremes (size: A.card=4) (nt: t≠0) (hp: p∈ A) (hq: q∈ A)
    (out: t*p∉ A) (back: ∀ x∈ A,t*x≠ q) (big: 3≤ (hits A A t).card) :
    (hits A A t).card=3∧ (∏ x∈ A.erase q,x)= t^3 * ∏ x∈ A.erase p,x:= by
  let D:= hits A A t
  have sub: D⊆ A.erase p:= by
    intro x hx
    obtain ⟨xa,v⟩:= mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e => out (e ▸ v),xa⟩
  have eq: D= A.erase p:= eq_of_subset_of_card_le sub
    (by rw [card_erase_of_mem hp,size]; exact big)
  have n: D.card=3:= by rw [eq,card_erase_of_mem hp,size]
  have sub': D.image (fun x => t*x)⊆ A.erase q:= by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨xa,v⟩:= mem_filter.mp hx
    exact mem_erase.mpr ⟨back _ xa,v⟩
  have eq':= eq_of_subset_of_card_le sub' (by unfold D; rw [card_erase_of_mem hq,size,hits_card nt]; exact big)
  refine ⟨n,?_⟩
  have inj: Function.Injective (fun x:ℝ => t*x):= fun _ _ e => mul_left_cancel₀ nt e
  rw [← eq',prod_image inj.injOn]
  change (∏ x∈ D,t*x)= _
  rw [prod_mul_distrib,prod_const,n,eq]
theorem heavy (size: A.card=4) (nz: 0∉ A) (nt: t≠0)
    (hp: p∈ A) (hq: q∈ A) (lo: ∀ x∈ A,|q|≤ |x|) (hi: ∀ x∈ A,|x|≤ |p|)
    (big: 3≤ (hits A A t).card) :
    (1 < |t|→ (hits A A t).card=3∧ (∏ x∈ A.erase q,x)= t^3 * ∏ x∈ A.erase p,x) ∧
    (|t| < 1→ (hits A A t).card=3∧ (∏ x∈ A.erase p,x)= t^3 * ∏ x∈ A.erase q,x):= by
  have pos (x) (hx: x∈ A): 0 < |x|:= abs_pos.mpr (fun e => nz (e ▸ hx))
  constructor
  · intro gt
    refine extremes size nt hp hq ?_ ?_ big
    · intro h
      have v:= hi _ h
      rw [abs_mul] at v
      exact (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right gt (pos _ hp))).not_ge v
    intro x hx e
    have v:= lo _ hx
    rw [← e,abs_mul] at v
    exact (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right gt (pos _ hx))).not_ge v
  intro lt
  refine extremes size nt hq hp ?_ ?_ big
  · intro h
    have v:= lo _ h
    rw [abs_mul] at v
    exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_right lt (pos _ hq)) (one_mul _)).not_ge v
  intro x hx e
  have v:= hi _ hx
  rw [← e,abs_mul] at v
  exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_right lt (pos _ hx)) (one_mul _)).not_ge v
theorem oddprod (n: 0∉ A) (p q: ℝ)
    (a: (∏ x∈ A.erase q,x)= t^3 * ∏ x∈ A.erase p,x)
    (b: (∏ x∈ A.erase q,x)= u^3 * ∏ x∈ A.erase p,x): t= u:= by
  have nn: ∏ x∈ A.erase p,x≠0 :=
    prod_ne_zero_iff.mpr (fun x hx e => n (e ▸ mem_of_mem_erase hx))
  have h:= mul_right_cancel₀ nn (a.symm.trans b)
  exact (show Odd (3: ℕ) from ⟨1,rfl⟩).pow_injective h
theorem row_bound (size: A.card=4) (nz: 0∉ A) (ci: I.card=3)
    (ni: ∀ t∈ I,t≠0∧ t≠1) :
    ∑ t∈ I,(hits A A t).card≤ 8:= by
  obtain ⟨p,hp,hi⟩:= exists_max_image A (fun x => |x|) (card_pos.mp (by omega))
  obtain ⟨q,hq,lo⟩:= exists_min_image A (fun x => |x|) (card_pos.mp (by omega))
  let w:= fun t => (hits A A t).card
  have cap (t: ℝ): w t≤ 4:= (card_le_card (filter_subset (fun x => t*x∈ A) A)).trans size.le
  have big (t) (ht: t∈ I) (b: 3≤ w t):= heavy size nz (ni t ht).1 hp hq lo hi b
  have sign (t) (ht: t∈ I) (e: |t|=1): t=-1 :=
    (abs_eq (by norm_num: (0:ℝ)≤ 1)).mp e |>.resolve_left (ni t ht).2
  have triple (t) (ht: t∈ I) (ne: t≠-1) (b: 3≤ w t): w t=3:= by
    rcases lt_or_gt_of_ne (mt (sign t ht) ne) with h|h
    · exact ((big t ht b).2 h).1
    exact ((big t ht b).1 h).1
  have alt (t) (_ht: t∈ I) (e: t=-1) (b: 3≤ w t): w t=4:= by
    subst t
    have s: ∀ x∈ hits A A (-1),-x∈ hits A A (-1):= by
      intro x hx
      simp only [hits,mem_filter,neg_one_mul,neg_neg] at hx ⊢
      exact ⟨hx.2,hx.1⟩
    have no:= balance (fun h => nz (mem_filter.mp h).1) s
    change w (-1)≠3 at no
    have c:= cap (-1)
    omega
  have unique (t) (ht: t∈ I) (a: w t=4) (u) (hu: u∈ I) (ne: t≠ u): w u≤2:= by
    have et: t=-1:= by
      by_contra n
      exact (by decide: (4:ℕ)≠3) (a.symm.trans (triple t ht n (by omega)))
    subst t
    have eq: hits A A (-1)= A:= eq_of_subset_of_card_le (filter_subset _ _) (size.le.trans a.ge)
    have sym (x) (hx: x∈ A): -x∈ A:= by
      have h: x∈ hits A A (-1):= by rw [eq]; exact hx
      simpa using (mem_filter.mp h).2
    by_contra! h
    have s: ∀ x∈ hits A A u,-x∈ hits A A u:= by
      intro x hx
      obtain ⟨xa,xu⟩:= mem_filter.mp hx
      exact mem_filter.mpr ⟨sym _ xa,by rw [mul_neg];exact sym _ xu⟩
    exact balance (fun h => nz (mem_filter.mp h).1) s (triple u hu ne.symm h)
  have atMostTwo (t) (ht: t∈ I) (a: w t=3) (u) (hu: u∈ I) (b: w u=3)
      (v) (hv: v∈ I) (c: w v=3) (tu: t≠ u) (tv: t≠ v) (uv: u≠ v): False:= by
    have parts (k) (hk: k∈ I) (f: w k=3): |k| < 1∨ 1 < |k|:= by
      apply lt_or_gt_of_ne
      intro e
      have z:= alt k hk (sign k hk e) f.ge
      omega
    have aa:= big t ht a.ge
    have bb:= big u hu b.ge
    have cc:= big v hv c.ge
    rcases parts t ht a with x|x <;> rcases parts u hu b with y|y <;> rcases parts v hv c with z|z
    · exact tu (oddprod nz q p (aa.2 x).2 (bb.2 y).2)
    · exact tu (oddprod nz q p (aa.2 x).2 (bb.2 y).2)
    · exact tv (oddprod nz q p (aa.2 x).2 (cc.2 z).2)
    · exact uv (oddprod nz p q (bb.1 y).2 (cc.1 z).2)
    · exact uv (oddprod nz q p (bb.2 y).2 (cc.2 z).2)
    · exact tv (oddprod nz p q (aa.1 x).2 (cc.1 z).2)
    · exact tu (oddprod nz p q (aa.1 x).2 (bb.1 y).2)
    · exact tu (oddprod nz p q (aa.1 x).2 (bb.1 y).2)
  obtain ⟨t,u,v,tu,tv,uv,eq⟩:= card_eq_three.mp ci
  have ht: t∈ I:= by simp [eq]
  have hu: u∈ I:= by simp [eq]
  have hv: v∈ I:= by simp [eq]
  change ∑ i∈ I,w i≤ 8
  rw [eq,sum_insert (by simp [tu,tv]),sum_insert (by simp [uv]),sum_singleton]
  have ct:= cap t
  have cu:= cap u
  have cv:= cap v
  by_cases a: w t=4
  · have l:= unique t ht a u hu tu
    have r:= unique t ht a v hv tv
    omega
  by_cases b: w u=4
  · have l:= unique u hu b t ht tu.symm
    have r:= unique u hu b v hv uv
    omega
  by_cases c: w v=4
  · have l:= unique v hv c t ht tv.symm
    have r:= unique v hv c u hu uv.symm
    omega
  by_contra! no
  exact atMostTwo t ht (by omega) u hu (by omega) v hv (by omega) tu tv uv
theorem twelve (ci: I.card=4) (ca: A.card=4) (cb: B.card=4)
    (ni: 0∉ I) (na: 0∉ A) :
    ∑ t∈ I,(hits A B t).card≤ 12:= by
  have nz (t) (ht: t∈ I): t≠0:= fun e => ni (e ▸ ht)
  by_cases h: ∀ t∈ I,(hits A B t).card≤ 3
  · exact (sum_le_sum h).trans (by simp [ci])
  push Not at h
  obtain ⟨k,hk,big⟩:= h
  have eq: hits A B k= A:= eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have nk:= nz k hk
  have bk: A.image (fun x => k*x)= B:= by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro x hx
      exact (mem_filter.mp (show x∈ hits A B k by rw [eq]; exact hx)).2
    have inj: Function.Injective (fun x:ℝ => k*x):= fun _ _ e => mul_left_cancel₀ nk e
    rw [card_image_of_injective _ inj,ca,cb]
  have same (t: ℝ): hits A B t= hits A A (t/k):= by
    ext x
    rw [hits,hits,mem_filter,mem_filter,← bk,mem_image]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨z,hz,e⟩
      rwa [div_mul_eq_mul_div,← e,mul_div_cancel_left₀ _ nk]
    intro h
    refine ⟨_,h,?_⟩
    field_simp
  let S:= (I.erase k).image (fun x => x/k)
  have inj: Function.Injective (fun x: ℝ => x/k):= fun _ _ e => (div_left_inj' nk).mp e
  have sc: S.card=3:= by unfold S; rw [card_image_of_injective _ inj,card_erase_of_mem hk,ci]
  have sn (u) (hu: u∈ S): u≠0∧ u≠1:= by
    obtain ⟨t,ht,rfl⟩:= mem_image.mp hu
    exact ⟨div_ne_zero (nz _ (mem_of_mem_erase ht)) nk,
      fun e => (mem_erase.mp ht).1 ((div_eq_one_iff_eq nk).mp e)⟩
  have b:= row_bound ca na sc sn
  unfold S at b
  rw [sum_image inj.injOn] at b
  rw [← add_sum_erase _ _ hk,eq,ca]
  simp_rw [same]
  omega
end
end RowProducts
namespace DisjointRows.Clean
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V D E W : N} {T : F}
theorem four_rows (lk: L X K) (lj: L X J) (lv: L X V)
    (kj: Disjoint K J) (kv: Disjoint K V) (jv: Disjoint J V)
    (dk: D⊆ K) (ej: E⊆ J) (wv: W⊆ V)
    (dc: D.card=4) (ec: E.card=4) (wc: W.card=4)
    (active: ∀ m∈ T,L X m∧ ¬ Disjoint m D∧ ¬ Disjoint m E∧ ¬ Disjoint m W) :
    T.card≤ 12:= by
  have ex: ∃ f g h,ChainSix.Maps X D E V f g h (· * ·) ∧
      (∀ p∈ D,f p≠0)∧ (∀ p∈ E,g p≠0):= by
    rcases ChainSix.charts (X:= X) (card_pos.mp (show 0<D.card by omega))
      (card_pos.mp (show 0<E.card by omega)) ((card_pos.mp (show 0<W.card by omega)).mono wv)
      dk ej lk lj lv kj kv jv with ⟨f,g,h,m⟩|⟨f,g,h,m,nf,ng,_⟩
    · refine ⟨Real.exp ∘ f,Real.exp ∘ g,Real.exp ∘ h,⟨?_,?_,?_,?_⟩,
        fun _ _ => Real.exp_ne_zero _,fun _ _ => Real.exp_ne_zero _⟩
      · exact fun _ i _ j e => m.1 i j (Real.exp_injective e)
      · exact fun _ i _ j e => m.2.1 i j (Real.exp_injective e)
      · exact fun _ i _ j e => m.2.2.1 i j (Real.exp_injective e)
      intro p hp q hq r hr l ll pl ql rl
      simp only [Function.comp_apply,← Real.exp_add,m.2.2.2 p hp q hq r hr l ll pl ql rl]
    exact ⟨f,g,h,m,nf,ng⟩
  obtain ⟨f,g,h,mp,nf,ng⟩:= ex
  let I:= D.image f
  let A:= E.image g
  let B:= W.image h
  have bound: ∑ t∈ I,(RowProducts.hits A B t).card≤ 12:= by
    apply RowProducts.twelve
    · unfold I; rw [card_image_of_injOn mp.1,dc]
    · unfold A; rw [card_image_of_injOn mp.2.1,ec]
    · have ih: Set.InjOn h ↑W:= fun _ u _ v e => mp.2.2.1 (wv u) (wv v) e
      unfold B; rw [card_image_of_injOn ih,wc]
    · intro n
      obtain ⟨p,hp,e⟩:= mem_image.mp n
      exact nf p hp e
    intro n
    obtain ⟨p,hp,e⟩:= mem_image.mp n
    exact ng p hp e
  let box:= (I ×ˢ A).filter (fun t => t.1*t.2∈ B)
  have n: box.card≤ 12:= by
    unfold box
    simp only [RowProducts.hits,card_filter,sum_product] at bound ⊢
    exact bound
  choose! p pm pd using fun t (ht: t∈ T) => not_disjoint_iff.mp (active _ ht).2.1
  choose! q qm qe using fun t (ht: t∈ T) => not_disjoint_iff.mp (active _ ht).2.2.1
  refine le_trans (card_le_card_of_injOn (fun t => (f (p t),g (q t))) ?_ ?_) n
  · intro t ht
    obtain ⟨lt,_,_,w⟩:= active t ht
    obtain ⟨r,rt,rw'⟩:= not_disjoint_iff.mp w
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (pd _ ht),mem_image_of_mem _ (qe _ ht)⟩,
      mem_image.mpr ⟨r,rw',?_⟩⟩
    exact (mp.2.2.2 _ (pd _ ht) _ (qe _ ht) _ (wv rw') _ lt (pm _ ht) (qm _ ht) rt).symm
  intro t ht s hs e
  have ep:= mp.1 (pd _ ht) (pd _ hs) (congrArg Prod.fst e)
  have eq:= mp.2.1 (qe _ ht) (qe _ hs) (congrArg Prod.snd e)
  by_contra ne
  have same:= card_le_one.mp ((active t ht).1.meet (active s hs).1 ne) _
    (mem_inter.mpr ⟨pm _ ht,ep.symm ▸ pm _ hs⟩) _ (mem_inter.mpr ⟨qm _ ht,eq.symm ▸ qm _ hs⟩)
  exact disjoint_left.mp kj (dk (pd _ ht)) (same.symm ▸ ej (qe _ ht))
end
end DisjointRows.Clean
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
variable {E Q : F}
theorem family_six (d: Clean X G R x S V A B) (qg: Q∈ G)
    (cap: (X \ (U E∪ U (insert V (S∩ R)))).card≤ 4) :
    ∃ l∈ Q,6≤ (l∩(U E∪ U (insert V (S∩ R)))).card:= by
  let D:= U E∪ U (insert V (S∩ R))
  obtain ⟨ls,n,k⟩:= (d.fam _).mp qg
  have dx: U Q⊆ X:= by
    intro t h
    obtain ⟨l,hl,tl⟩:= mem_biUnion.mp h
    exact (ls l hl).sub tl
  have out: (U Q \ D).card≤ 4:= (card_le_card
    (sdiff_subset_sdiff dx Subset.rfl)).trans cap
  by_contra! small
  have sub: U Q∩ D⊆ Q.biUnion fun l => l∩ D:= by
    intro t h
    obtain ⟨tq,td⟩:= mem_inter.mp h
    obtain ⟨l,hl,tl⟩:= mem_biUnion.mp tq
    exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨tl,td⟩⟩
  have s: ∑ l∈ Q,(l∩ D).card≤ ∑ _l∈ Q,5 :=
    sum_le_sum fun l hl => Nat.le_of_lt_succ (small _ hl)
  rw [sum_const,smul_eq_mul,n] at s
  have c:= (card_le_card sub).trans (card_biUnion_le.trans s)
  have t:= card_sdiff_add_card_inter (U Q) D
  omega
theorem six_residual (d: Clean X G R x S V A B) (ls: ∀ n∈ E,L X n) (ec: E.card=3)
    (lm: L X m) (me: m∉ E) (mr: m∉ R)
    (six: 6≤ (m∩(U E∪ U (insert V (S∩ R)))).card) :
    ∀ l∈ insert V (S∩ R),¬ Disjoint m (l \ U E):= by
  let I:= insert V (S∩ R)
  have ir: I⊆ R:= insert_subset (mem_sdiff.mp d.v).1 inter_subset_right
  have ic: I.card≤ 3:= (card_insert_le ..).trans (by rw [d.two])
  intro l hl miss
  have sub: m∩(U E∪ U I)⊆(m∩ U E)∪(m∩ U (I.erase l)):= by
    intro t h
    obtain ⟨tm,td⟩:= mem_inter.mp h
    by_cases te: t∈ U E
    · exact mem_union_left _ (mem_inter.mpr ⟨tm,te⟩)
    obtain ⟨n,hn,tn⟩:= mem_biUnion.mp ((mem_union.mp td).resolve_left te)
    have ne: n≠ l:= fun e => disjoint_left.mp miss tm (mem_sdiff.mpr ⟨e ▸ tn,te⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨tm,memU (mem_erase.mpr ⟨ne,hn⟩) tn⟩)
  have s:= (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
    (cut_count lm ls me) (cut_count (K:= I.erase l) lm (fun _ h => d.line (ir (mem_of_mem_erase h)))
      (fun h => mr (ir (mem_of_mem_erase h))))))
  rw [card_erase_of_mem hl] at s
  have u:= six.trans s
  dsimp only [I] at ic
  omega
theorem family_avoids (d: Clean X G R x S V A B)
    (apart: Set.PairwiseDisjoint (E: Set N) (fun l: N => l))
    (used: ∀ l∈ E,∃ y∈ Z X G,∃ T,Cov X y T∧ l∈ T) :
    ∃ Q∈ G,R≠ Q∧ Disjoint E Q:= by
  obtain ⟨Q,P,qp,e⟩:= card_eq_two.mp (show (G.erase R).card=2 by rw [card_erase_of_mem d.hr,d.three])
  obtain ⟨qr,qg⟩:= mem_erase.mp (show Q∈ G.erase R by simp [e])
  obtain ⟨pr,pg⟩:= mem_erase.mp (show P∈ G.erase R by simp [e])
  by_cases gap: Disjoint E Q
  · exact ⟨Q,qg,qr.symm,gap⟩
  obtain ⟨m,me,mq⟩:= not_disjoint_iff.mp gap
  obtain ⟨y,yz,T,ct,mt⟩:= used _ me
  have big:= (d.used _ yz _ ct _ qg _ (mem_inter.mpr ⟨mt,mq⟩)).2.2 P pg qp.symm
  have mp: m∉ P:= disjoint_left.mp (d.sep _ qg _ pg qp).1 mq
  refine ⟨P,pg,pr.symm,disjoint_left.mpr ?_⟩
  intro n ne np
  have dis: Disjoint m n:= apart me ne (fun h => mp (h.symm ▸ np))
  have sub: m∩ U P⊆ m∩ U (P.erase n):= by
    intro t ht
    obtain ⟨tm,tp⟩:= mem_inter.mp ht
    obtain ⟨k,pk,tk⟩:= mem_biUnion.mp tp
    exact mem_inter.mpr ⟨tm,memU (mem_erase.mpr ⟨fun h => disjoint_left.mp dis tm (h ▸ tk),pk⟩) tk⟩
  have h:= (card_le_card sub).trans (cut_count (ct.2.1 m mt)
    (fun _ hk => ((d.fam _).mp pg).1 _ (mem_of_mem_erase hk)) (fun h => mp (mem_of_mem_erase h)))
  rw [card_erase_of_mem np,((d.fam _).mp pg).2.1,big] at h
  omega
end Clean
end
end DisjointRows
namespace DisjointRows.Clean
open Finset
open scoped Classical
variable {a b c d T : F} {m : N}
theorem saturate (na: a.card=4) (nb: b.card=4) (nc: c.card=4) (nd: d.card=4)
    (ab: Disjoint a b) (cd: Disjoint c d)
    (ac: (a∩ c).card≤1) (ad: (a∩ d).card≤1) (bc: (b∩ c).card≤1) (bd: (b∩ d).card≤1)
    (sub: (a∪ b)∪(c∪ d)⊆ T) (small: T.card≤12) :
    T=(a∪ b)∪(c∪ d)∧ (a∩ c).Nonempty∧ (a∩ d).Nonempty∧ (b∩ c).Nonempty∧ (b∩ d).Nonempty:= by
  have bound:= card_le_card sub
  have n:= card_union_add_card_inter (a∪ b) (c∪ d)
  rw [card_union_of_disjoint ab,card_union_of_disjoint cd,inter_union_distrib_left,
    union_inter_distrib_right,union_inter_distrib_right] at n
  have h:= card_union_le ((a∩ c)∪(b∩ c)) ((a∩ d)∪(b∩ d))
  have i:= card_union_le (a∩ c) (b∩ c)
  have j:= card_union_le (a∩ d) (b∩ d)
  refine ⟨(eq_of_subset_of_card_le sub (by omega)).symm,card_pos.mp (by omega),
    card_pos.mp (by omega),card_pos.mp (by omega),card_pos.mp (by omega)⟩
end DisjointRows.Clean
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired MvPolynomial
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' K : F} {a b : ℝ} {y z : Pt}
namespace Clean
variable {E Q P : F} {w : Pt}
theorem opposite_marks (d: Clean X G R x S V A B)
    (ha: y∈ A) (cy: Cov X y T) (sub: E⊆ T) (nt: n∈ T) (ne: n∉ E)
    (hit: ¬ Disjoint n B): ∃ t∈ B \ U E,t∈ n:= by
  obtain ⟨p,pn,pb⟩:= not_disjoint_iff.mp hit
  refine ⟨p,mem_sdiff.mpr ⟨pb,fun h => ?_⟩,pn⟩
  obtain ⟨l,hl,pl⟩:= mem_biUnion.mp h
  have e:= card_le_one.mp (d.matchB ha cy p pb).le _ (mem_filter.mpr ⟨nt,pn⟩)
    _ (mem_filter.mpr ⟨sub hl,pl⟩)
  exact ne (e.symm ▸ hl)
theorem spare_family_hit (d: Clean X G R x S V A B)
    (qg: Q∈ G) (rq: R≠ Q) (mq: m∈ Q) (hy: y∈ Z X G) (cy: Cov X y T) (mt: m∈ T) :
    ¬Disjoint m B:= by
  have size:= (d.used _ hy _ cy _ qg _ (mem_inter.mpr ⟨mt,mq⟩)).2.2 R d.hr rq
  have br:= (mem_sdiff.mp d.b).1
  intro dis
  have sub: m∩ U R⊆ m∩ U (R.erase B):= by
    intro t ht
    obtain ⟨tm,tr⟩:= mem_inter.mp ht
    obtain ⟨k,hk,tk⟩:= mem_biUnion.mp tr
    exact mem_inter.mpr ⟨tm,memU (mem_erase.mpr ⟨fun e => disjoint_left.mp dis tm (e ▸ tk),hk⟩) tk⟩
  have n:= (card_le_card sub).trans (cut_count (cy.2.1 m mt)
    (fun _ h => d.line (mem_of_mem_erase h)) (fun h => disjoint_right.mp
      (d.sep _ d.hr _ qg rq).1 mq (mem_of_mem_erase h)))
  rw [size,card_erase_of_mem br,((d.fam R).mp d.hr).2.1] at n
  omega
theorem six_no_use (d: Clean X G R x S V A B)
    (qg: Q∈ G) (rq: R≠ Q) (mq: m∈ Q)
    (six: 6≤ (m∩(U E∪ U (insert V (S∩ R)))).card)
    (size: (B \ U E).card≤ 2)
    (ha: y∈ A) (hy: y∈ Z X G) (cy: Cov X y T) (et: E⊆ T)
    (hb: z∈ B) (cz: Cov X z T') (et': E⊆ T')
    (hw: w∈ B) (cw: Cov X w P) (ep: E⊆ P)
    (nn: ((T\E)∩(T'\E)).Nonempty) (ll: ((T\E)∩(P\E)).Nonempty)
    (gap: Disjoint (T'\E) (P\E)): m∉ T\E:= by
  intro used
  obtain ⟨mt,me⟩:= mem_sdiff.mp used
  obtain ⟨u,ub,um⟩:= d.opposite_marks ha cy et mt me (d.spare_family_hit qg rq mq hy cy mt)
  have forbid {J: F} {t: Pt} (tb: t∈ B) (ct: Cov X t J) (ej: E⊆ J): m∉ J:= by
    intro mj
    obtain ⟨v,va,vm⟩:= d.swap.opposite_marks tb ct ej mj me
      (d.swap.spare_family_hit qg rq mq hy cy mt)
    let C:= m∩(U E∪ U (insert V (S∩ R)))
    have off {a} (mem: a∈ A∪ B) (no: a∉ U E): a∉ C:= by
      intro h
      have hit:= (mem_union.mp (mem_inter.mp h).2).resolve_left no
      rw [U,biUnion_insert,id_eq] at hit
      exact (d.as_off mem).2 ((mem_union.mp hit).elim (fun v => mem_union_left _ (mem_union_left _ v))
        (mem_union_right _))
    have out: Disjoint ({u,v}: N) C:= by
      rw [disjoint_insert_left,disjoint_singleton_left]
      exact ⟨off (mem_union_right _ (mem_sdiff.mp ub).1) (mem_sdiff.mp ub).2,
        off (mem_union_left _ (mem_sdiff.mp va).1) (mem_sdiff.mp va).2⟩
    have uv: u≠ v:= fun e => disjoint_left.mp d.dab (mem_sdiff.mp va).1 (e ▸ (mem_sdiff.mp ub).1)
    have h:= (card_le_card (show ({u,v}:N)∪ C⊆ m from union_subset
      (insert_subset um (singleton_subset_iff.mpr vm)) inter_subset_left)).trans (d.cap _ (cy.2.1 _ mt))
    rw [card_union_of_disjoint out,card_pair uv] at h
    change 6≤ C.card at six
    omega
  have marks {J: F} {t: Pt} (tb: t∈ B) (ct: Cov X t J) {k} (hk: k∈((T\E)∩(J\E))) :
      ∃ p∈ B\U E,p∈ k:= by
    obtain ⟨h,j⟩:= mem_inter.mp hk
    obtain ⟨kt,ke⟩:= mem_sdiff.mp h
    have b:= (d.shared_AB d.v d.xv d.a d.b d.ab d.av d.bv (d.gridA.symm ▸ ha)
      (d.swap.gridA.symm ▸ tb) cy ct (mem_inter.mpr ⟨kt,(mem_sdiff.mp j).1⟩)).2
    rw [d.swap.gridA] at b
    exact d.opposite_marks ha cy et kt ke b
  obtain ⟨n,hn⟩:= nn
  obtain ⟨l,hl⟩:= ll
  obtain ⟨p,pb,pn⟩:= marks hb cz hn
  obtain ⟨q,qb,ql⟩:= marks hw cw hl
  have nt:= (mem_sdiff.mp (mem_inter.mp hn).1).1
  have lt:= (mem_sdiff.mp (mem_inter.mp hl).1).1
  have up: u≠ p:= by
    intro e
    have eq:= card_le_one.mp (d.matchB ha cy p (mem_sdiff.mp pb).1).le _
      (mem_filter.mpr ⟨mt,e ▸ um⟩) _ (mem_filter.mpr ⟨nt,pn⟩)
    exact forbid hb cz et' (eq.symm ▸ (mem_sdiff.mp (mem_inter.mp hn).2).1)
  have uq: u≠ q:= by
    intro e
    have eq:= card_le_one.mp (d.matchB ha cy q (mem_sdiff.mp qb).1).le _
      (mem_filter.mpr ⟨mt,e ▸ um⟩) _ (mem_filter.mpr ⟨lt,ql⟩)
    exact forbid hw cw ep (eq.symm ▸ (mem_sdiff.mp (mem_inter.mp hl).2).1)
  have pq: p≠ q:= by
    intro e
    have eq:= card_le_one.mp (d.matchB ha cy q (mem_sdiff.mp qb).1).le _
      (mem_filter.mpr ⟨nt,e ▸ pn⟩) _ (mem_filter.mpr ⟨lt,ql⟩)
    exact disjoint_left.mp gap (mem_inter.mp hn).2 (eq.symm ▸ (mem_inter.mp hl).2)
  have t:= (card_le_card (show ({u,p,q}:N)⊆ B\U E from insert_subset ub
    (insert_subset pb (singleton_subset_iff.mpr qb)))).trans size
  rw [card_eq_three.mpr ⟨u,p,q,up,uq,pq,rfl⟩] at t
  omega
end Clean
end
end DisjointRows
namespace DisjointRows.Clean
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' E : F} {y z : Pt}
theorem remain_size (ec: E.card=3)
    (apart: Set.PairwiseDisjoint (E: Set N) (fun l: N => l))
    (hit: ∀ n∈ E,¬ Disjoint n D) (size: D.card=5): (D\U E).card≤ 2:= by
  have dis: Set.PairwiseDisjoint (E: Set N) (fun l: N => D∩ l) :=
    fun _ h _ j ne => (apart h j ne).mono inter_subset_right inter_subset_right
  have b: (E.biUnion (fun l => D∩ l))⊆ D∩ U E:= by
    intro t ht
    obtain ⟨l,hl,h⟩:= mem_biUnion.mp ht
    exact mem_inter.mpr ⟨(mem_inter.mp h).1,memU hl (mem_inter.mp h).2⟩
  have k:= card_le_card b
  rw [card_biUnion dis] at k
  have u: ∑ _l∈ E,1≤ (D∩ U E).card:= by
    refine (sum_le_sum ?_).trans k
    intro l hl
    obtain ⟨t,tl,td⟩:= not_disjoint_iff.mp (hit _ hl)
    exact card_pos.mpr ⟨t,mem_inter.mpr ⟨td,tl⟩⟩
  rw [sum_const,smul_eq_mul,mul_one,ec] at u
  have g:= card_sdiff_add_card_inter D (U E)
  omega
theorem residual_count (d: Clean X G R x S V A B)
    (ec: E.card=3) (et: E⊆ T) (cy: Cov X y T) (hy: y∈ A∪ B)
    (sp: ∃ n∈ E,Disjoint n V) (hl: l∈ insert V (S∩ R)) :
    (l\U E).card=4∧ ∀ m∈ T\E,¬ Disjoint m (l\U E):= by
  have ir: insert V (S∩ R)⊆ R:= insert_subset (mem_sdiff.mp d.v).1 inter_subset_right
  have lr:= ir hl
  have no:= disjoint_right.mp (d.split hy cy).2 lr
  have ls:= d.line lr
  have low: 4≤ (l\U E).card:= by
    have h:= card_sdiff_add_card_inter l (U E)
    rcases mem_insert.mp hl with hvl|hk
    · subst l
      obtain ⟨n,hn,nl⟩:= sp
      have sub: V∩ U E⊆ V∩ U (E.erase n):= by
        intro t ht
        obtain ⟨tl,te⟩:= mem_inter.mp ht
        obtain ⟨k,hk,tk⟩:= mem_biUnion.mp te
        exact mem_inter.mpr ⟨tl,memU (mem_erase.mpr ⟨fun e => disjoint_right.mp nl tl (e ▸ tk),hk⟩) tk⟩
      have u:= (card_le_card sub).trans (cut_count ls
        (fun _ h => cy.2.1 _ (et (mem_of_mem_erase h))) (fun h => no (et (mem_of_mem_erase h))))
      rw [card_erase_of_mem hn,ec] at u
      have f:= d.v6
      omega
    have u:= cut_count (K:= E) ls (fun _ h => cy.2.1 _ (et h)) (fun h => no (et h))
    have f:= (d.big hk).1
    omega
  have tc: (T\E).card=4:= by rw [card_sdiff_of_subset et,ec,cy.1]
  have sub: l\U E⊆ l∩ U (T\E):= by
    intro t ht
    obtain ⟨tl,te⟩:= mem_sdiff.mp ht
    have ty: t≠ y:= by
      intro e
      have g: y∈ U (insert V (S∩ R)):= memU hl (e ▸ tl)
      rw [U,biUnion_insert,id_eq] at g
      exact (d.as_off hy).2 ((mem_union.mp g).elim (fun v => mem_union_left _ (mem_union_left _ v))
        (mem_union_right _))
    have tt: t∈ U T:= cy.2.2.symm ▸ mem_erase.mpr ⟨ty,ls.sub tl⟩
    obtain ⟨k,hk,tk⟩:= mem_biUnion.mp tt
    exact mem_inter.mpr ⟨tl,memU (mem_sdiff.mpr ⟨hk,fun h => te (memU h tk)⟩) tk⟩
  have high:= (card_le_card sub).trans (cut_count ls
    (fun _ h => cy.2.1 _ (mem_sdiff.mp h).1) (fun h => no (mem_sdiff.mp h).1))
  have c:= le_antisymm (high.trans tc.le) low
  refine ⟨c,?_⟩
  intro m hm gap
  have skip: l\U E⊆ l∩ U ((T\E).erase m):= by
    intro t ht
    obtain ⟨tl,te⟩:= mem_inter.mp (sub ht)
    obtain ⟨k,hk,tk⟩:= mem_biUnion.mp te
    exact mem_inter.mpr ⟨tl,memU (mem_erase.mpr ⟨fun e => disjoint_right.mp gap ht (e ▸ tk),hk⟩) tk⟩
  have h:= (card_le_card skip).trans (cut_count ls
    (fun _ h => cy.2.1 _ (mem_sdiff.mp (mem_of_mem_erase h)).1)
    (fun h => no (mem_sdiff.mp (mem_of_mem_erase h)).1))
  rw [card_erase_of_mem hm,tc,c] at h
  omega
theorem same_residual (d: Clean X G R x S V A B)
    (ec: E.card=3) (et: E⊆ T) (et': E⊆ T') (cy: Cov X y T) (cz: Cov X z T')
    (hy: y∈ A) (hz: z∈ A) (ne: y≠ z): Disjoint (T\E) (T'\E):= by
  have sub:= subset_inter et et'
  obtain ⟨f,deg,_⟩:= d.grid_det d.v d.xv d.a d.av (d.gridA.symm ▸ hy)
    (d.gridA.symm ▸ hz) ne cy cz (Subset.refl (T∩ T')) ((d.off hy cy).mono_left inter_subset_left)
  have eq:= eq_of_subset_of_card_le sub (by omega)
  exact disjoint_left.mpr fun l h j => (mem_sdiff.mp h).2
    (eq.symm ▸ (mem_inter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp j).1⟩: l∈ T∩ T'))
theorem cross_residual (d: Clean X G R x S V A B)
    (ec: E.card=3) (et: E⊆ T) (et': E⊆ T') (cy: Cov X y T) (cz: Cov X z T')
    (hy: y∈ A) (hz: z∈ B): ((T\E)∩(T'\E)).card≤ 1:= by
  have sub:= subset_inter et et'
  have lo:= card_le_card sub
  have ne: y≠ z:= fun h => disjoint_left.mp d.dab hy (h.symm ▸ hz)
  have cap:= (d.off_six_rank d.v d.xv d.a d.b d.av d.bv (d.gridA.symm ▸ hy)
    (d.swap.gridA.symm ▸ hz) ne cy cz (Subset.refl (T∩ T')) (by omega)).1
  have eq: (T\E)∩(T'\E)=(T∩ T')\E:= by ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [eq,card_sdiff_of_subset sub]
  omega
end
end DisjointRows.Clean
end
section
namespace DisjointRows.Clean
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X m A B V D H : N} {G : Finset F} {R S : F} {x p q : Pt}
variable {l n : N} {T T' E : F} {y z : Pt}
theorem pack_product (d: Clean X G R x S V A B)
    (he: ∀ n∈ E,who X A n= who X A m)
    (h: y∈ who X A m): y∈ A∧ ∃ T,Cov X y T∧ E⊆ T:= by
  obtain ⟨ha,T,ct,_⟩:= mem_who.mp h
  refine ⟨ha,T,ct,?_⟩
  intro k hk
  obtain ⟨_,J,cj,kj⟩:= mem_who.mp (show y∈ who X A k by rw [he _ hk]; exact h)
  rw [supports_eq d.gc ((d.line (mem_sdiff.mp d.a).1).sub ha) ct cj]
  exact kj
theorem pack_contradiction (d: Clean X G R x S V A B)
    (a: (who X A m).card=2) (b: (who X B m).card=2)
    (ec: E.card=3) (mc: M X R⊆ U E)
    (dis: Set.PairwiseDisjoint (E: Set N) (fun l: N => l))
    (he: ∀ n∈ E,who X A n= who X A m∧ who X B n= who X B m)
    (sp: ∃ n∈ E,Disjoint n V)
    (core: who X A m∪ who X B m⊆ Z X G): False:= by
  obtain ⟨p,q,pq,ep⟩:= card_eq_two.mp a
  obtain ⟨y,z,yz,ey⟩:= card_eq_two.mp b
  have hp: p∈ who X A m:= by simp [ep]
  have hq: q∈ who X A m:= by simp [ep]
  have hy: y∈ who X B m:= by simp [ey]
  have hz: z∈ who X B m:= by simp [ey]
  obtain ⟨pa,P,cp,pt⟩:= d.pack_product (E:= E) (fun _ h => (he _ h).1) hp
  obtain ⟨qa,Q,cq,qt⟩:= d.pack_product (E:= E) (fun _ h => (he _ h).1) hq
  obtain ⟨yb,Y,cy,yt⟩:= d.swap.pack_product (E:= E) (fun _ h => (he _ h).2) hy
  obtain ⟨zb,W,cz,zt⟩:= d.swap.pack_product (E:= E) (fun _ h => (he _ h).2) hz
  have hits (k) (hk:k∈ E): ¬ Disjoint k A∧ ¬ Disjoint k B:= by
    have g:= d.shared_AB d.v d.xv d.a d.b d.ab d.av d.bv (d.gridA.symm ▸ pa)
      (d.swap.gridA.symm ▸ yb) cp cy (mem_inter.mpr ⟨pt hk,yt hk⟩)
    rwa [d.gridA,d.swap.gridA] at g
  have sa:= remain_size ec dis (fun _ h => (hits _ h).1) d.a5
  have sb:= remain_size ec dis (fun _ h => (hits _ h).2) d.b5
  have cap: (X \ (U E∪ U (insert V (S∩ R)))).card≤ 4:= by
    have sub: X \ (U E∪ U (insert V (S∩ R)))⊆(A\U E)∪(B\U E):= by
      intro t ht
      obtain ⟨tx,toff⟩:= mem_sdiff.mp ht
      have te: t∉ U E:= fun h => toff (mem_union_left _ h)
      rcases d.cover_three tx (fun h => toff (mem_union_right _ h)) with h|h|h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,te⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,te⟩)
      exact (te (mc h)).elim
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add sa sb))
  obtain ⟨F₀,fg,rf,ef⟩:= d.family_avoids dis
    (fun _ h => ⟨p,core (mem_union_left _ hp),P,cp,pt h⟩)
  obtain ⟨l,lf,six⟩:= d.family_six fg cap
  have ls:= ((d.fam _).mp fg).1 _ lf
  have hit:= d.six_residual (fun _ h => cp.2.1 _ (pt h)) ec ls
    (disjoint_right.mp ef lf) (disjoint_right.mp (d.sep _ d.hr _ fg rf).1 lf) six
  obtain ⟨K,J,kj,eq⟩:= card_eq_two.mp d.two
  have hk: K∈ S∩ R:= by simp [eq]
  have hj: J∈ S∩ R:= by simp [eq]
  have ki: K∈ insert V (S∩ R):= mem_insert_of_mem hk
  have ji: J∈ insert V (S∩ R):= mem_insert_of_mem hj
  have vi:= mem_insert_self V (S∩ R)
  have slab:= d.slab hk hj kj
  let D:= ((P\E)∪(Q\E))∪((Y\E)∪(W\E))
  have active {n} (hn: n∈ D): ∃ t∈ A∪ B,∃ T,Cov X t T∧ E⊆ T∧ n∈ T\E:= by
    rcases mem_union.mp hn with h|h
    · rcases mem_union.mp h with u|u
      · exact ⟨p,mem_union_left _ pa,P,cp,pt,u⟩
      exact ⟨q,mem_union_left _ qa,Q,cq,qt,u⟩
    rcases mem_union.mp h with u|u
    · exact ⟨y,mem_union_right _ yb,Y,cy,yt,u⟩
    exact ⟨z,mem_union_right _ zb,W,cz,zt,u⟩
  have row {i: N} (u: i∈ insert V (S∩ R)):= d.residual_count ec pt cp (mem_union_left B pa) sp u
  have small: (insert l D).card≤ 12:= by
    refine four_rows slab.lk slab.ll slab.lv slab.kl slab.kv slab.lv'
      sdiff_subset sdiff_subset sdiff_subset (row ki).1 (row ji).1 (row vi).1 ?_
    intro n hn
    rcases mem_insert.mp hn with e|u
    · subst n
      exact ⟨ls,hit K ki,hit J ji,hit V vi⟩
    obtain ⟨t,ht,T,ct,et,nt⟩:= active u
    have g {i: N} (r: i∈ insert V (S∩ R)):= d.residual_count ec et ct ht sp r
    exact ⟨ct.2.1 _ (mem_sdiff.mp nt).1,(g ki).2 _ nt,(g ji).2 _ nt,(g vi).2 _ nt⟩
  have pp:= d.same_residual ec pt qt cp cq pa qa pq
  have yy:= d.swap.same_residual ec yt zt cy cz yb zb yz
  have count {t T} (ct:Cov X t T) (et:E⊆ T): (T\E).card=4:= by
    rw [card_sdiff_of_subset et,ec,ct.1]
  obtain ⟨eq',py,pz,qy,qz⟩:= saturate (count cp pt) (count cq qt) (count cy yt) (count cz zt)
    pp yy (d.cross_residual ec pt yt cp cy pa yb) (d.cross_residual ec pt zt cp cz pa zb)
    (d.cross_residual ec qt yt cq cy qa yb) (d.cross_residual ec qt zt cq cz qa zb)
    (subset_insert l D) small
  have ld: l∈ D:= by have h:= mem_insert_self l D; rw [eq'] at h; exact h
  rcases mem_union.mp ld with h|h
  · rcases mem_union.mp h with u|u
    · exact d.six_no_use fg rf lf six sb pa (core (mem_union_left _ hp)) cp pt
        yb cy yt zb cz zt py pz yy u
    exact d.six_no_use fg rf lf six sb qa (core (mem_union_left _ hq)) cq qt
      yb cy yt zb cz zt qy qz yy u
  rw [inter_comm] at py pz qy qz
  rcases mem_union.mp h with u|u
  · exact d.swap.six_no_use fg rf lf six sa yb (core (mem_union_right _ hy)) cy yt
      pa cp pt qa cq qt py qy pp u
  exact d.swap.six_no_use fg rf lf six sa zb (core (mem_union_right _ hz)) cz zt
    pa cp pt qa cq qt pz qz pp u
end
end DisjointRows.Clean
end
section
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z p q : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem other_user (hq: Q∈ G) (ha: k∈ Q) (yM: y∈ M X Q) (ct: Cov X y T): k∈ T:= by
  obtain ⟨ls,five,thirty⟩:= (d.fam Q).mp hq
  have ne: ∀ l∈ Q,l.Nonempty:= fun l hl =>
    let t:= d.priv _ hq _ hl
    let b: (Own Q l).card≤ l.card:= card_le_card sdiff_subset
    card_pos.mp (by omega)
  exact (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual
    d.gc Q five thirty ls ne).2.2.2 y yM T ct.1 ct.2.1 ct.2.2 ha
theorem core_spare (hy: y∈ who X A m) (mb: ¬Disjoint m B) (mv: Disjoint m V) :
    y∈ Z X G:= by
  obtain ⟨ya,T,ct,mt⟩:= mem_who.mp hy
  have lm:= ct.2.1 _ mt
  have mr:= disjoint_left.mp (d.off ya ct) mt
  have ar:= (mem_sdiff.mp d.a).1
  have br:= (mem_sdiff.mp d.b).1
  have vr:= (mem_sdiff.mp d.v).1
  refine mem_sdiff.mpr ⟨(d.line ar).sub ya,?_⟩
  intro u
  obtain ⟨Q,hq,ym⟩:= mem_biUnion.mp u
  have rq: R≠ Q:= by
    intro e
    subst Q
    exact (mem_sdiff.mp ym).2 (memU ar ya)
  let I:= insert V (S∩ R)
  let D:= U I
  have ir: I⊆ R:= insert_subset vr inter_subset_right
  have ds: D⊆ X:= fun _ h => d.node (biUnion_subset_biUnion_of_subset_left id ir h)
  have ic: I.card≤ 3:= (card_insert_le ..).trans (by rw [d.two])
  have yd: y∉ D:= by
    unfold D I
    rw [U,biUnion_insert]
    exact fun w => (mem_union.mp w).elim (disjoint_left.mp d.da ya) (disjoint_left.mp d.ca ya)
  obtain ⟨p,pm,pb⟩:= not_disjoint_iff.mp mb
  have pd: p∉ D:= by
    unfold D I
    rw [U,biUnion_insert]
    exact fun w => (mem_union.mp w).elim (disjoint_left.mp d.dB pb) (disjoint_left.mp d.db pb)
  have pq: p∈ U Q:= by
    by_contra h
    have e:= card_le_one.mp (d.one_out hq rq) _
      (mem_sdiff.mpr ⟨ym,yd⟩) _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨lm.sub pm,h⟩,pd⟩)
    exact disjoint_left.mp d.dab ya (e.symm ▸ pb)
  obtain ⟨k,hk,pk⟩:= mem_biUnion.mp pq
  have km:= card_le_one.mp (d.matchB ya ct p pb).le _
    (mem_filter.mpr ⟨d.other_user hq hk ym ct,pk⟩) _ (mem_filter.mpr ⟨mt,pm⟩)
  have mq: m∈ Q:= km ▸ hk
  have ql:= ((d.fam Q).mp hq).1
  have bound: (D∩ U Q).card≤ 14:= by
    have sub: D∩ U Q⊆ Q.biUnion fun l => l∩ D:= by
      intro t ht
      obtain ⟨td,tq⟩:= mem_inter.mp ht
      obtain ⟨l,hl,tl⟩:= mem_biUnion.mp tq
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨tl,td⟩⟩
    have cm: (m∩ D).card≤ 2:= by
      have h:= cut_count (K:= S∩ R) lm (fun _ t => d.line (mem_inter.mp t).2)
        (fun t => mr (mem_inter.mp t).2)
      rw [d.two] at h
      unfold D I
      rw [U,biUnion_insert,id_eq,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp mv,empty_union]
      exact h
    have low: ∑ l∈ Q,(l∩ D).card < ∑ _l∈ Q,3:= by
      refine sum_lt_sum (fun l hl => ?_) ⟨m,mq,by omega⟩
      exact (cut_count (K:= I) (ql _ hl) (fun _ h => d.line (ir h))
        (fun h => disjoint_left.mp (d.sep _ d.hr _ hq rq).1 (ir h) hl)).trans ic
    rw [sum_const,smul_eq_mul,((d.fam _).mp hq).2.1] at low
    exact (card_le_card sub).trans (card_biUnion_le.trans (Nat.le_of_lt_succ low))
  have eq: D \ U Q= M X Q∩ D:= by
    ext t
    simp only [M,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨⟨ds h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have x1:= card_sdiff_add_card_inter D (U Q)
  have x2:= card_sdiff_add_card_inter (M X Q) D
  have dc: D.card=20:= d.twenty vr d.xv
  have qc: (M X Q).card=6:= (d.small _ hq).1.1
  have lo: 0 < (M X Q \ D).card:= card_pos.mpr ⟨y,mem_sdiff.mpr ⟨ym,yd⟩⟩
  rw [eq] at x1
  omega
theorem core_pack {J: F} (nj: J.card=3) (a: (who X A m).card=2) (b: (who X B m).card=2)
    (dis: Set.PairwiseDisjoint (J: Set N) (fun l: N => l))
    (cond: ∀ n∈ J,L X n∧ (n∩ M X R).card=2 ∧
      who X A n= who X A m∧ who X B n= who X B m) :
    (∃ n∈ J,Disjoint n V)∧ (who X A m∪ who X B m⊆ Z X G):= by
  have ab (n) (hn: n∈ J): 0 < (who X A n).card∧ 0 < (who X B n).card:= by
    obtain ⟨_,_,an,bn⟩:= cond _ hn
    rw [an,bn,a,b]
    exact ⟨by decide,by decide⟩
  have spare: ∃ n∈ J,Disjoint n V:= by
    by_contra! h
    have full (n) (hn: n∈ J): n.card=7 :=
      d.full_seven (ab _ hn).1 (ab _ hn).2 (cond _ hn).2.1 (h _ hn)
    obtain ⟨i,j,k,ij,ik,jk,e⟩:= card_eq_three.mp nj
    have hi: i∈ J:= by simp [e]
    have hj: j∈ J:= by simp [e]
    have hk: k∈ J:= by simp [e]
    exact d.flat i j k (cond _ hi).1 (cond _ hj).1 (cond _ hk).1
      (full _ hi) (full _ hj) (full _ hk) (dis hi hj ij) (dis hi hk ik) (dis hj hk jk)
  refine ⟨spare,?_⟩
  obtain ⟨n,hn,mv⟩:= spare
  obtain ⟨_,_,an,bn⟩:= cond n hn
  obtain ⟨ma,mb⟩:= d.mixed (ab n hn).1 (ab n hn).2
  rw [← an,← bn]
  exact union_subset (fun _ h => d.core_spare h mb mv) (fun _ h => d.swap.core_spare h ma mv)
end Clean
theorem four_closed: FourPack:= by
  rintro X G R x S V A B m d _ a b ⟨J,nj,_,mc,dis,cond⟩
  obtain ⟨sp,core⟩:= d.core_pack nj a b dis cond
  exact d.pack_contradiction a b nj mc dis (fun _ h => (cond _ h).2.2) sp core
theorem clean_thin (thin: ThinCase): OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 :=
  clean_pair four_closed thin
end
end DisjointRows
end
end
section
section
namespace DisjointRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}
private def generates (x y z: Pt→ ℝ) :=
  ∀ u: Equation,∃ h k t: ℝ,∀ a: Pt,atE u a= h*x a + k*y a + t*z a
theorem eq_zero {u v: Equation} {a b c: Pt} (ne: a≠ b)
    (av: atE v a=0) (bv: atE v b=0) (cv: atE v c≠0)
    (au: atE u a=0) (bu: atE u b=0) (cu: atE u c=0) (p: Pt) :
    atE u p=0:= by
  by_cases hu: u.1≠0∨ u.2.1≠0
  · exact (cv (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer
      (u:= u) (v:= v) (z:= c) hu ne au bu av bv cu)).elim
  push Not at hu
  unfold atE at au ⊢
  simpa [hu.1,hu.2] using au
theorem from_frame {u v w: Equation} {a b c: Pt} (ne: a≠ b)
    (au: atE u a=0) (av: atE v a≠0) (aw: atE w a=0)
    (bu: atE u b≠0) (bv: atE v b=0) (bw: atE w b=0)
    (cw: atE w c≠0): generates (atE u) (atE v) (atE w):= by
  intro m
  let h:= atE m b / atE u b
  let k:= atE m a / atE v a
  let t:= (atE m c - h*atE u c - k*atE v c) / atE w c
  let G: Equation :=
    (m.1 - h*u.1 - k*v.1 - t*w.1,
      m.2.1 - h*u.2.1 - k*v.2.1 - t*w.2.1,
      m.2.2 - h*u.2.2 - k*v.2.2 - t*w.2.2)
  have ev (p: Pt) :
      atE G p= atE m p - h*atE u p - k*atE v p - t*atE w p:= by
    simp only [atE,G]
    ring
  have ag: atE G a=0:= by
    rw [ev,au,aw,show k*atE v a= atE m a from div_mul_cancel₀ _ av]
    ring
  have bg: atE G b=0:= by
    rw [ev,bv,bw,show h*atE u b= atE m b from div_mul_cancel₀ _ bu]
    ring
  have cg: atE G c=0:= by
    rw [ev,show t*atE w c= _ from div_mul_cancel₀ (atE m c - h*atE u c - k*atE v c) cw]
    ring
  refine ⟨h,k,t,fun p => ?_⟩
  have e:= eq_zero ne aw bw cw ag bg cg p
  rw [ev] at e
  linarith
variable {x y z : Pt → ℝ} {a b : Pt}
theorem generates.rescale (r: generates x y z) {h k: ℝ} (hn: h≠0) (kn: k≠0) :
    generates (fun a => h*x a) (fun a => k*y a) z:= by
  intro u
  obtain ⟨α,β,γ,e⟩:= r u
  refine ⟨α/h,β/k,γ,fun p => ?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ hn,← mul_assoc (β/k),div_mul_cancel₀ _ kn]
  exact e p
theorem generates.proportional (r: generates x y z) {t: ℝ}
    (hx: x a= t*x b) (hy: y a= t*y b) (hz: z a= t*z b): a= b:= by
  have aux (u: Equation): atE u a= t * atE u b:= by
    obtain ⟨α,β,γ,e⟩:= r u
    rw [e a,e b,hx,hy,hz]
    ring
  have ht: (1: ℝ)= t:= by simpa [atE] using aux (0,0,1)
  apply Prod.ext
  · simpa [atE,← ht] using aux (1,0,0)
  · simpa [atE,← ht] using aux (0,1,0)
theorem generates.flip (r: generates x y z): generates y x z:= by
  intro u
  obtain ⟨α,β,γ,e⟩:= r u
  exact ⟨β,α,γ,fun p => (e p).trans (by rw [add_comm (α*x p)])⟩
theorem generates.ratio (r: generates x y z) {g: ℝ}
    (ha: x a + g*z a=0) (hb: x b + g*z b=0)
    (ya: y a≠0) (yb: y b≠0) (eq: z a / y a= z b / y b) :
    a= b:= by
  have h: z a= y a / y b * z b:= by
    rw [div_mul_eq_mul_div,eq_div_iff yb,mul_comm (y a)]
    exact (div_eq_div_iff ya yb).mp eq
  refine r.proportional ?_ (div_mul_cancel₀ _ yb).symm h
  rw [show x a=-(g*z a) from eq_neg_of_add_eq_zero_left ha,
    show x b=-(g*z b) from eq_neg_of_add_eq_zero_left hb,h]
  ring
theorem generates.ratioV (r: generates x y z) {g: ℝ}
    (ha: x a + y a + g*z a=0) (hb: x b + y b + g*z b=0)
    (ya: y a≠0) (yb: y b≠0) (eq: z a / y a= z b / y b) :
    a= b:= by
  have h: z a= y a / y b * z b:= by
    rw [div_mul_eq_mul_div,eq_div_iff yb,mul_comm (y a)]
    exact (div_eq_div_iff ya yb).mp eq
  refine r.proportional ?_ (div_mul_cancel₀ _ yb).symm h
  have y':= div_mul_cancel₀ (y a) yb
  linear_combination ha - y a / y b * hb - g*h + y'
end
end DisjointRows.Coord
end
section
namespace DisjointRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}
private structure Frame (X K J V A: N) where
  x: Pt→ ℝ
  y: Pt→ ℝ
  z: Pt→ ℝ
  g: ℝ
  gen: generates x y z
  z_eq: ∀ t,z t= value X t A
  az: ∀ a∈ X,z a=0↔ a∈ A
  kk: ∀ a∈ K,x a=0∧ y a≠0∧ y a + g*z a≠0
  jj: ∀ b∈ J,y b=0∧ x b≠0∧ x b + g*z b≠0
  vv: ∀ c∈ V,x c + y c + g*z c=0∧ x c≠0∧ y c≠0∧ z c≠0
  ksub: K⊆ X
  jsub: J⊆ X
theorem val_iff {D: N} (ld: L X D) {t: Pt} (tx: t∈ X) :
    atE (eqn X D) t=0↔ t∈ D:= by
  rw [← value_eq]
  exact linValue ld tx
theorem frame (lk: L X K) (lj: L X J) (lv: L X V) (la: L X A)
    (kj: Disjoint K J) (vk: Disjoint V K) (vj: Disjoint V J) (av: Disjoint A V)
    {a b c: Pt} (ka: a∈ K) (aa: a∈ A) (jb: b∈ J) (ab: b∈ A) (vc: c∈ V) :
    Nonempty (Frame X K J V A):= by
  let u:= eqn X K
  let v:= eqn X J
  let w:= eqn X A
  have ax:= lk.sub ka
  have bx:= lj.sub jb
  have cx:= lv.sub vc
  have ne: a≠ b:= fun e => disjoint_left.mp kj ka (e.symm ▸ jb)
  have ua: atE u a=0:= (val_iff lk ax).mpr ka
  have ub: atE u b≠0:= (val_iff lk bx).not.mpr (disjoint_right.mp kj jb)
  have va: atE v a≠0:= (val_iff lj ax).not.mpr (disjoint_left.mp kj ka)
  have vb: atE v b=0:= (val_iff lj bx).mpr jb
  have wa: atE w a=0:= (val_iff la ax).mpr aa
  have wb: atE w b=0:= (val_iff la bx).mpr ab
  have wc: atE w c≠0:= (val_iff la cx).not.mpr (disjoint_right.mp av vc)
  have gen:= from_frame ne ua va wa ub vb wb wc
  obtain ⟨h,k,g,e⟩:= gen (eqn X V)
  have hn: h≠0:= by
    intro h0
    apply disjoint_left.mp av ab
    exact (val_iff lv bx).mp (by rw [e b,h0,vb,wb]; ring)
  have kn: k≠0:= by
    intro k0
    apply disjoint_left.mp av aa
    exact (val_iff lv ax).mp (by rw [e a,k0,ua,wa]; ring)
  refine ⟨⟨fun a => h*atE u a,fun a => k*atE v a,atE w,g,gen.rescale hn kn,
    fun t => (value_eq X A t).symm,fun _ hx => val_iff la hx,?_,?_,?_,lk.sub,lj.sub⟩⟩
  · intro t tk
    have tx:= lk.sub tk
    have tu: atE u t=0:= (val_iff lk tx).mpr tk
    have tv: atE v t≠0:= (val_iff lj tx).not.mpr (disjoint_left.mp kj tk)
    refine ⟨by rw [tu,mul_zero],mul_ne_zero kn tv,?_⟩
    have nf:= (val_iff lv tx).not.mpr (disjoint_right.mp vk tk)
    rw [e t,tu,mul_zero,zero_add] at nf
    exact nf
  · intro t tj
    have tx:= lj.sub tj
    have tu: atE u t≠0:= (val_iff lk tx).not.mpr (disjoint_right.mp kj tj)
    have tv: atE v t=0:= (val_iff lj tx).mpr tj
    refine ⟨by rw [tv,mul_zero],mul_ne_zero hn tu,?_⟩
    have nf:= (val_iff lv tx).not.mpr (disjoint_right.mp vj tj)
    rw [e t,tv,mul_zero,add_zero] at nf
    exact nf
  · intro t tv
    have tx:= lv.sub tv
    exact ⟨(e t).symm.trans ((val_iff lv tx).mpr tv),
      mul_ne_zero hn ((val_iff lk tx).not.mpr (disjoint_left.mp vk tv)),
      mul_ne_zero kn ((val_iff lj tx).not.mpr (disjoint_left.mp vj tv)),
      (val_iff la tx).not.mpr (disjoint_right.mp av tv)⟩
end
end DisjointRows.Coord
end
section
namespace DisjointRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}
namespace Frame
variable (f : Frame X K J V A)
variable {a b c : Pt} {m : N}
private def U (a: Pt):= f.z a / f.y a
private def D (b: Pt):= f.z b / f.x b
theorem U_mul (ny: f.y a≠0): f.U a * f.y a= f.z a:= div_mul_cancel₀ _ ny
theorem D_mul (nx: f.x b≠0): f.D b * f.x b= f.z b:= div_mul_cancel₀ _ nx
theorem coeff {r s t: ℝ} (x z: ℝ) (nx: x≠0)
    (eq: r*x + t*z=0) (es: s*x= z): r=-(t*s):= by
  apply mul_right_cancel₀ nx
  rw [neg_mul,mul_assoc,es]
  exact eq_neg_of_add_eq_zero_left eq
theorem line (lm: L X m) (ak: a∈ K) (am: a∈ m) (bj: b∈ J) (bm: b∈ m) :
    ∃ t: ℝ,t≠0∧ ∀ c,value X c m= t * (f.z c - f.U a*f.y c - f.D b*f.x c):= by
  obtain ⟨h,k,t,e⟩:= f.gen (eqn X m)
  have ea:= (val_iff lm (lm.sub am)).mpr am
  have eb:= (val_iff lm (lm.sub bm)).mpr bm
  rw [e a,(f.kk a ak).1,mul_zero,zero_add] at ea
  rw [e b,(f.jj b bj).1,mul_zero,add_zero] at eb
  have na:= (f.kk a ak).2.1
  have nb:= (f.jj b bj).2.1
  have ek:= coeff _ _ na ea (f.U_mul na)
  have eh:= coeff _ _ nb eb (f.D_mul nb)
  have norm (c): atE (eqn X m) c= t * (f.z c - f.U a*f.y c - f.D b*f.x c):= by
    rw [e c,ek,eh]
    ring
  refine ⟨t,?_,fun c => (value_eq X m c).trans (norm c)⟩
  intro n
  have z (c): atE (eqn X m) c=0:= by rw [norm c,n,zero_mul]
  have z0:= z (0,0)
  have z1:= z (1,0)
  have z2:= z (0,1)
  simp only [atE,mul_zero,mul_one,zero_add,add_zero] at z0 z1 z2
  exact (linInfo lm).1.elim (fun h => h (by linarith)) (fun h => h (by linarith))
theorem transversal (lm: L X m) (ak: a∈ K) (am: a∈ m) (bj: b∈ J) (bm: b∈ m)
    (cv: c∈ V) (cm: c∈ m) :
    f.U a= f.D b + f.U c + f.g * f.D b * f.U c:= by
  obtain ⟨t,nt,e⟩:= f.line lm ak am bj bm
  have ec:= (show value X c m=0 from (linValue lm (lm.sub cm)).mpr cm)
  rw [e c] at ec
  have h:= (mul_eq_zero.mp ec).resolve_left nt
  obtain ⟨v,_,ny,_⟩:= f.vv _ cv
  apply mul_right_cancel₀ ny
  linear_combination -h - f.D b * v - (1 + f.g * f.D b) * f.U_mul ny
theorem spare (hp: p∈ V) (hq: q∈ V) (ne: p≠ q)
    (lm: L X m) (al: aligned X A p q m) (ak: a∈ K) (am: a∈ m)
    (bj: b∈ J) (bm: b∈ m): f.U a= f.D b:= by
  obtain ⟨t,nt,e⟩:= f.line lm ak am bj bm
  obtain ⟨vp,_,yp,_⟩:= f.vv _ hp
  obtain ⟨vq,_,yq,_⟩:= f.vv _ hq
  have det: f.z p * f.y q - f.z q * f.y p≠0:= by
    intro bad
    exact ne (f.gen.ratioV vp vq yp yq ((div_eq_div_iff yp yq).mpr (sub_eq_zero.mp bad)))
  unfold aligned trace at al
  rw [← f.z_eq,← f.z_eq,e p,e q] at al
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ det
  apply mul_left_cancel₀ nt
  rw [zero_mul,mul_zero]
  linear_combination al + t * f.D b * (f.z q * vp - f.z p * vq)
end Frame
end
end DisjointRows.Coord
end
section
namespace DisjointRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}
namespace Frame
variable (f : Frame X K J V A)
variable {a b c : Pt}
theorem unit_ratio {x z g: ℝ} (nx: x≠0) (ng: x + g*z≠0) :
    1 + g*(z/x)≠0:= by
  intro h
  apply ng
  rw [← mul_div_assoc] at h
  have i:= (div_eq_iff nx).mp (eq_neg_of_add_eq_zero_right h)
  linarith
theorem unit_k (ak: a∈ K): 1 + f.g * f.U a≠0 :=
  unit_ratio (f.kk a ak).2.1 (f.kk a ak).2.2
theorem unit_j (bj: b∈ J): 1 + f.g * f.D b≠0 :=
  unit_ratio (f.jj b bj).2.1 (f.jj b bj).2.2
theorem unit_v (cv: c∈ V): 1 + f.g * f.U c≠0:= by
  obtain ⟨h,nx,ny,_⟩:= f.vv c cv
  exact unit_ratio ny (by intro e; exact nx (by linarith: f.x c=0))
include f in
theorem chart (hp: p∈ V) (hq: q∈ V) (ne: p≠ q) :
    Nonempty (Chart X K J V A p q):= by
  refine ⟨⟨fun a => encode f.g (f.U a),fun b => encode f.g (f.D b),fun c => encode f.g (f.U c),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u hu v hv eq
    have h:= encode_inj (f.unit_k hu) (f.unit_k hv) eq
    exact f.gen.ratio (g:=0) (by simp [(f.kk _ hu).1]) (by simp [(f.kk _ hv).1])
      (f.kk _ hu).2.1 (f.kk _ hv).2.1 h
  · intro u hu v hv eq
    have h:= encode_inj (f.unit_j hu) (f.unit_j hv) eq
    exact f.gen.flip.ratio (g:=0) (by simp [(f.jj _ hu).1]) (by simp [(f.jj _ hv).1])
      (f.jj _ hu).2.1 (f.jj _ hv).2.1 h
  · intro u hu v hv eq
    have h:= encode_inj (f.unit_v hu) (f.unit_v hv) eq
    exact f.gen.ratioV (f.vv _ hu).1 (f.vv _ hv).1 (f.vv _ hu).2.2.1 (f.vv _ hv).2.2.1 h
  · intro a ak
    rw [encode_eq_zero (f.unit_k ak),U,div_eq_zero_iff]
    rw [or_iff_left (f.kk _ ak).2.1]; exact f.az a (f.ksub ak)
  · intro b bj
    rw [encode_eq_zero (f.unit_j bj),D,div_eq_zero_iff]
    rw [or_iff_left (f.jj _ bj).2.1]; exact f.az b (f.jsub bj)
  · intro c cv
    exact (encode_eq_zero (f.unit_v cv)).not.mpr
      (div_ne_zero (f.vv _ cv).2.2.2 (f.vv _ cv).2.2.1)
  · intro m lm a ak am b bj bm c cv cm
    exact encode_add (f.unit_j bj) (f.unit_v cv) (f.transversal lm ak am bj bm cv cm)
  · intro m lm al a ak am b bj bm
    exact congrArg (encode f.g) (f.spare hp hq ne lm al ak am bj bm)
end Frame
end
end DisjointRows.Coord
end
section
namespace DisjointRows.Patches
open Finset
open scoped Classical
noncomputable section
variable {M A B C D P Q T : N} {p q : Pt}
private structure Layout (M A B C: N): Prop where
  am: A⊆ M
  bm: B⊆ M
  cm: C⊆ M
  six: M.card=6
  a: A.card=3
  b: B.card=3
  c: C.card=3
  ab: (A∩ B).card≤ 1
  bc: (B∩ C).card≤ 1
  ac: (A∩ C).card≤ 1
private def tips (A B C: N):= (A∩ B)∪(A∩ C)∪(B∩ C)
private def Sec (M A B C P: N): Prop :=
  P⊆ M∧ P.card=2∧ (P∩ A).card≤ 1∧ (P∩ B).card≤ 1∧ (P∩ C).card≤ 1
theorem tiny (sup: P⊆ M) (size: P.card=2) (pm: p∈ P) (av: A⊆ M)
    (hit: p∈ A) (one: (P∩ A).card≤ 1) (n: M.card≤ A.card + 1) :
    P= insert p (M \ A):= by
  have rem: P.erase p⊆ M \ A:= by
    intro q hq
    obtain ⟨ne,mem⟩:= mem_erase.mp hq
    exact mem_sdiff.mpr ⟨sup mem,fun h => ne (card_le_one.mp one _
      (mem_inter.mpr ⟨mem,h⟩) _ (mem_inter.mpr ⟨pm,hit⟩))⟩
  have eq:= eq_of_subset_of_card_le rem (by
    rw [card_sdiff_of_subset av,card_erase_of_mem pm]
    omega)
  rw [← eq,insert_erase pm]
namespace Layout
variable (u : Layout M A B C)
include u
theorem turn: Layout M B C A:= by
  refine ⟨u.bm,u.cm,u.am,u.six,u.b,u.c,u.a,u.bc,?_,?_⟩
  · rw [inter_comm]; exact u.ac
  rw [inter_comm]; exact u.ab
theorem basis: M= A∪ B∪ C∧ (A∩ B).card=1 ∧
    ((A∩ C)∪(B∩ C)).card=2∧ (A∪ B).card=5:= by
  have sub:= union_subset (union_subset u.am u.bm) u.cm
  have h:= card_le_card sub
  have v:= card_union_add_card_inter A B
  have w:= card_union_add_card_inter (A∪ B) C
  rw [union_inter_distrib_right] at w
  have s:= card_union_le (A∩ C) (B∩ C)
  have a:= u.a
  have b:= u.b
  have c:= u.c
  have d:= u.six
  have e:= u.ab
  have f:= u.bc
  have g:= u.ac
  exact ⟨(eq_of_subset_of_card_le sub (by omega)).symm,by omega,by omega,by omega⟩
theorem sub: tips A B C⊆ M :=
  union_subset (union_subset (inter_subset_left.trans u.am)
    (inter_subset_left.trans u.am)) (inter_subset_left.trans u.bm)
theorem count: (tips A B C).card=3:= by
  have h:= u.basis.2.2.1
  have a:= u.ac
  have b:= u.bc
  have m:= card_union_add_card_inter (A∩ C) (B∩ C)
  have t: Disjoint (A∩ B) (A∩ C∪ B∩ C):= by
    have z:= card_eq_zero.mp (show ((A∩ C)∩(B∩ C)).card=0 by omega)
    refine disjoint_left.mpr (fun p hp hq => ?_)
    obtain ⟨pa,pb⟩:= mem_inter.mp hp
    have pc:= (mem_union.mp hq).elim (fun x => (mem_inter.mp x).2) (fun x => (mem_inter.mp x).2)
    exact notMem_empty p (z ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨pa,pc⟩,mem_inter.mpr ⟨pb,pc⟩⟩)
  rw [tips,union_assoc,card_union_of_disjoint t,u.basis.2.1,h]
theorem ca: 2≤ (tips A B C∩ C).card:= by
  rw [← u.basis.2.2.1]
  refine card_le_card fun p hp => ?_
  refine mem_inter.mpr ⟨?_,(mem_union.mp hp).elim (fun x => (mem_inter.mp x).2)
    (fun x => (mem_inter.mp x).2)⟩
  rw [tips,union_assoc]
  exact mem_union_right _ hp
theorem identified (s: Sec M A B C P) (h: p∈ A∩ B) (hp: p∈ P) :
    P= insert p (M \ (A∪ B)):= by
  obtain ⟨pa,pb⟩:= mem_inter.mp h
  apply tiny s.1 s.2.1 hp (union_subset u.am u.bm) (mem_union_left _ pa)
  · rw [inter_union_distrib_left]
    have m: P∩ B⊆ P∩ A:= by
      intro t ht
      have e:= card_le_one.mp s.2.2.2.1 t ht p (mem_inter.mpr ⟨hp,pb⟩)
      exact e.symm ▸ mem_inter.mpr ⟨hp,pa⟩
    rw [union_eq_left.mpr m]
    exact s.2.2.1
  rw [u.six,u.basis.2.2.2]
end Layout
theorem Sec.turn (s: Sec M A B C P): Sec M B C A P :=
  ⟨s.1,s.2.1,s.2.2.2.1,s.2.2.2.2,s.2.2.1⟩
theorem rotate: tips B C A= tips A B C:= by
  unfold tips
  rw [inter_comm B A,inter_comm C A]
  rw [union_assoc,union_comm]
theorem Sec.cap (s: Sec M A B C P): (P∩ tips A B C).card≤ 1:= by
  refine card_le_one.mpr ?_
  intro p hp q hq
  obtain ⟨pp,pt⟩:= mem_inter.mp hp
  obtain ⟨qq,qt⟩:= mem_inter.mp hq
  have r (T: N) (ht: (P∩ T).card≤ 1) (u: p∈ T) (v: q∈ T): p= q :=
    card_le_one.mp ht _ (mem_inter.mpr ⟨pp,u⟩) _ (mem_inter.mpr ⟨qq,v⟩)
  have a:= r A s.2.2.1
  have b:= r B s.2.2.2.1
  have c:= r C s.2.2.2.2
  simp only [tips,mem_union,mem_inter] at pt qt
  tauto
namespace Layout
variable (u : Layout M A B C)
include u
theorem unique (s: Sec M A B C P) (t: Sec M A B C Q)
    (pT: p∈ tips A B C) (pP: p∈ P) (pQ: p∈ Q): P= Q:= by
  rcases mem_union.mp pT with h|h
  · rcases mem_union.mp h with j|j
    · exact (u.identified s j pP).trans (u.identified t j pQ).symm
    rw [inter_comm] at j
    exact (u.turn.turn.identified s.turn.turn j pP).trans (u.turn.turn.identified t.turn.turn j pQ).symm
  exact (u.turn.identified s.turn h pP).trans (u.turn.identified t.turn h pQ).symm
omit u in
theorem free (s: Sec M A B C P): ∃ p∈ P,p∈ M \ tips A B C:= by
  have n:= card_sdiff_add_card_inter P (tips A B C)
  have c:= s.cap
  have a:= s.2.1
  obtain ⟨p,hp⟩:= card_pos.mp (show 0 < (P \ tips A B C).card by omega)
  obtain ⟨pp,pt⟩:= mem_sdiff.mp hp
  exact ⟨p,pp,mem_sdiff.mpr ⟨s.1 pp,pt⟩⟩
theorem free_card: (M \ tips A B C).card=3:= by
  rw [card_sdiff_of_subset u.sub,u.six,u.count]
theorem forced (s: Sec M A B C Q) (h: Q⊆ insert p (tips A B C))
    (qp: p∈ Q) (pc: p∈ C): Q= insert p (tips A B C \ C):= by
  have sub: Q.erase p⊆ tips A B C \ C:= by
    intro q hq
    obtain ⟨ne,qq⟩:= mem_erase.mp hq
    exact mem_sdiff.mpr ⟨(mem_insert.mp (h qq)).resolve_left ne,fun qc =>
      ne (card_le_one.mp s.2.2.2.2 _ (mem_inter.mpr ⟨qq,qc⟩) _ (mem_inter.mpr ⟨qp,pc⟩))⟩
  have e:= eq_of_subset_of_card_le sub (by
    have k:= card_sdiff_add_card_inter (tips A B C) C
    have b:= u.ca
    rw [u.count] at k
    rw [card_erase_of_mem qp,s.2.1]
    omega)
  rw [← e,insert_erase qp]
theorem middle (s: Sec M A B C P) (t: Sec M A B C Q) (v: Sec M A B C T)
    (a: Disjoint P Q) (b: Disjoint P T) (ne: Q≠ T): ¬ Disjoint P (tips A B C):= by
  intro out
  let F:= M \ tips A B C
  have sub: P⊆ F:= fun _ hp => mem_sdiff.mpr ⟨s.1 hp,disjoint_left.mp out hp⟩
  have cap: (F \ P).card≤ 1:= by unfold F; rw [card_sdiff_of_subset sub,u.free_card,s.2.1]
  obtain ⟨p,qp,pf⟩:= free t
  obtain ⟨q,tq,qf⟩:= free v
  have pp: p∈ F \ P:= mem_sdiff.mpr ⟨pf,disjoint_right.mp a qp⟩
  have eq:= card_le_one.mp cap q (mem_sdiff.mpr ⟨qf,disjoint_right.mp b tq⟩) p pp
  subst q
  have one {Y: N} (w: Sec M A B C Y) (z: Disjoint P Y): Y⊆ insert p (tips A B C):= by
    intro y hy
    by_cases m: y∈ tips A B C
    · exact mem_insert_of_mem m
    exact mem_insert.mpr (.inl (card_le_one.mp cap y
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨w.1 hy,m⟩,disjoint_right.mp z hy⟩) p pp))
  have qsub:= one t a
  have tsub:= one v b
  have pm:= (mem_sdiff.mp pf).1
  rw [u.basis.1] at pm
  apply ne
  rcases mem_union.mp pm with h|h
  · rcases mem_union.mp h with j|j
    · rw [← rotate] at qsub tsub
      exact (u.turn.forced t.turn qsub qp j).trans (u.turn.forced v.turn tsub tq j).symm
    rw [← rotate,← rotate] at qsub tsub
    exact (u.turn.turn.forced t.turn.turn qsub qp j).trans
      (u.turn.turn.forced v.turn.turn tsub tq j).symm
  exact (u.forced t qsub qp h).trans (u.forced v tsub tq h).symm
theorem path (s: Sec M A B C P) (t: Sec M A B C Q) (v: Sec M A B C T)
    (a: Disjoint P Q) (b: Disjoint P T) (ne: Q≠ T) :
    2≤ (tips A B C∩(P∪ Q∪ T)).card:= by
  obtain ⟨p,pp,pt⟩:= not_disjoint_iff.mp (u.middle s t v a b ne)
  have either: ¬ Disjoint Q (tips A B C)∨ ¬ Disjoint T (tips A B C):= by
    by_contra! bad
    let D:= (M \ tips A B C) \ P
    have count: D.card≤ 2:= by
      obtain ⟨z,zp,zf⟩:= free s
      have h:= card_sdiff_add_card_inter (M \ tips A B C) P
      have r:= card_pos.mpr (show ((M \ tips A B C)∩ P).Nonempty from ⟨z,mem_inter.mpr ⟨zf,zp⟩⟩)
      rw [u.free_card] at h
      unfold D
      omega
    have one {Y: N} (w: Sec M A B C Y) (z: Disjoint P Y) (h: Disjoint Y (tips A B C)) :
        Y= D:= eq_of_subset_of_card_le (fun _ hy => mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨w.1 hy,disjoint_left.mp h hy⟩,disjoint_right.mp z hy⟩) (count.trans w.2.1.ge)
    exact ne ((one t a bad.1).trans (one v b bad.2).symm)
  have hit: ¬ Disjoint (Q∪ T) (tips A B C):= by
    rw [disjoint_union_left]
    exact fun h => either.elim (fun f => f h.1) (fun f => f h.2)
  obtain ⟨q,qq,qt⟩:= not_disjoint_iff.mp hit
  rw [union_assoc]
  have d: Disjoint P (Q∪ T):= disjoint_union_right.mpr ⟨a,b⟩
  exact one_lt_card.mpr ⟨p,mem_inter.mpr ⟨pt,mem_union_left _ pp⟩,
    q,mem_inter.mpr ⟨qt,mem_union_right _ qq⟩,fun e => disjoint_left.mp d pp (e.symm ▸ qq)⟩
theorem no_two {J K L: N}
    (s: Sec M A B C P) (t: Sec M A B C Q) (v: Sec M A B C T)
    (x: Sec M A B C J) (y: Sec M A B C K) (z: Sec M A B C L)
    (a: Disjoint P Q) (b: Disjoint P T) (ne: Q≠ T)
    (c: Disjoint J K) (d: Disjoint J L) (jk: K≠ L)
    (sep: Disjoint ({P,Q,T}: F) ({J,K,L}: F)): False:= by
  have h:= u.path s t v a b ne
  have i:= u.path x y z c d jk
  have cases1 {U V W: N} {p: Pt} (sa: Sec M A B C U) (sb: Sec M A B C V)
      (sc: Sec M A B C W) (hp: p∈ U∪ V∪ W) :
      ∃ H∈({U,V,W}: F),Sec M A B C H∧ p∈ H:= by
    rcases mem_union.mp hp with r|r
    · rcases mem_union.mp r with m|m
      · exact ⟨U,by simp,sa,m⟩
      exact ⟨V,by simp,sb,m⟩
    exact ⟨W,by simp,sc,r⟩
  have dis: Disjoint (tips A B C∩(P∪ Q∪ T)) (tips A B C∩(J∪ K∪ L)):= by
    refine disjoint_left.mpr (fun p hp hq => ?_)
    obtain ⟨pt,pu⟩:= mem_inter.mp hp
    obtain ⟨U,hu,su,up⟩:= cases1 s t v pu
    obtain ⟨V,hv,sv,vp⟩:= cases1 x y z (mem_inter.mp hq).2
    have eq:= u.unique su sv pt up vp
    exact disjoint_left.mp sep hu (eq.symm ▸ hv)
  have sub: (tips A B C∩(P∪ Q∪ T))∪(tips A B C∩(J∪ K∪ L))⊆ tips A B C :=
    union_subset inter_subset_left inter_subset_left
  have bound:= card_le_card sub
  rw [card_union_of_disjoint dis,u.count] at bound
  omega
end Layout
variable {X : N}
theorem clipped {A B: N} (la: L X A) (lb: L X B) (ne: A≠ B) (M: N) :
    ((A∩ M)∩(B∩ M)).card≤ 1 :=
  (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (la.meet lb ne)
end
end DisjointRows.Patches
namespace DisjointRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V E m : N} {a b c : Pt}
namespace Coord.Frame
variable (f : Frame X K J V E)
theorem through_iff (lv: L X V) (lm: L X m) (ak: a∈ K) (am: a∈ m)
    (bj: b∈ J) (bm: b∈ m) (cv: c∈ V) :
    encode f.g (f.U a)= encode f.g (f.D b) + encode f.g (f.U c)↔ c∈ m:= by
  constructor
  · intro e
    let r:= f.D b + f.U c + f.g*f.D b*f.U c
    have nr: 1 + f.g*r≠0:= by
      rw [show 1 + f.g*r=(1+f.g*f.D b)*(1+f.g*f.U c) by unfold r; ring]
      exact mul_ne_zero (f.unit_j bj) (f.unit_v cv)
    have w:= encode_inj (f.unit_k ak) nr (e.trans (encode_add (f.unit_j bj) (f.unit_v cv) rfl).symm)
    obtain ⟨t,_,eq⟩:= f.line lm ak am bj bm
    obtain ⟨v,_,ny,_⟩:= f.vv _ cv
    refine (linValue lm (lv.sub cv)).mp ?_
    change value X c m=0
    rw [eq c,w]
    refine mul_eq_zero.mpr (.inr ?_)
    unfold r
    linear_combination -(1 + f.g * f.D b) * f.U_mul ny - f.D b * v
  exact fun cm => encode_add (f.unit_j bj) (f.unit_v cv) (f.transversal lm ak am bj bm cv cm)
end Coord.Frame
namespace Four
open Coord
private def ExactLaw (X K J V: N) (f g h: Pt→ H): Prop :=
  ∀ a∈ K,∀ b∈ J,∀ c∈ V,∀ m,L X m→ a∈ m→ b∈ m →
    (f a + g b + h c=0↔ c∈ m)
theorem faithful (lk: L X K) (lj: L X J) (lv: L X V) (le: L X E)
    (kj: Disjoint K J) (kv: Disjoint K V) (jv: Disjoint J V) (ev: Disjoint E V)
    (ka: a∈ K) (ae: a∈ E) (jb: b∈ J) (be: b∈ E) (vc: c∈ V) :
    ∃ f g h: Pt→ H,Set.InjOn f ↑K∧ Set.InjOn g ↑J∧ Set.InjOn h ↑V ∧
      ExactLaw X K J V f g h:= by
  obtain ⟨f⟩:= frame lk lj lv le kj kv.symm jv.symm ev ka ae jb be vc
  refine ⟨fun a => encode f.g (f.U a),fun b => -encode f.g (f.D b),
    fun c => -encode f.g (f.U c),?_,?_,?_,?_⟩
  · intro u hu v hv eq
    have h:= encode_inj (f.unit_k hu) (f.unit_k hv) eq
    exact f.gen.ratio (g:=0) (by simp [(f.kk _ hu).1]) (by simp [(f.kk _ hv).1])
      (f.kk _ hu).2.1 (f.kk _ hv).2.1 h
  · intro u hu v hv eq
    have h:= encode_inj (f.unit_j hu) (f.unit_j hv) (neg_injective eq)
    exact f.gen.flip.ratio (g:=0) (by simp [(f.jj _ hu).1]) (by simp [(f.jj _ hv).1])
      (f.jj _ hu).2.1 (f.jj _ hv).2.1 h
  · intro u hu v hv eq
    have h:= encode_inj (f.unit_v hu) (f.unit_v hv) (neg_injective eq)
    exact f.gen.ratioV (f.vv _ hu).1 (f.vv _ hv).1 (f.vv _ hu).2.2.1 (f.vv _ hv).2.2.1 h
  intro u uk v vj w wv m lm um vm
  rw [← f.through_iff lv lm uk um vj vm wv]
  rw [add_assoc,← neg_add,← sub_eq_add_neg,sub_eq_zero]
theorem ExactLaw.law {f g h: Pt→ H} (l: ExactLaw X K J V f g h): Law X K J V f g h :=
  fun _ ka _ jb _ vc _ lm am bm cm => (l _ ka _ jb _ vc _ lm am bm).mpr cm
variable {T : F}
private def project (K J: N) (f g: Pt→ H) (m: N):= -(readAt K f m + readAt J g m)
private def spareValue (K J V: N) (f g h: Pt→ H) :=
  -(∑ a∈ K,f a) - (∑ b∈ J,g b) - (∑ c∈ V,h c)
theorem missing_image {f g h: Pt→ H} (l: ExactLaw X K J V f g h)
    (fit: TripleFit X K J V T) :
    T.image (project K J f g)= insert (spareValue K J V f g h) (V.image h):= by
  have e: T.val.map (project K J f g)= spareValue K J V f g h ::ₘ V.val.map h :=
    missing fit l.law
  ext q
  rw [mem_insert]
  have u (S: F) (k: N→ H): q∈ S.image k↔ q∈ S.val.map k:= by
    exact mem_image.trans Multiset.mem_map.symm
  have z: q∈ V.image h↔ q∈ V.val.map h:= by
    exact mem_image.trans Multiset.mem_map.symm
  rw [u,e,Multiset.mem_cons,z]
theorem spare_ne {f g h: Pt→ H} (l: ExactLaw X K J V f g h)
    (fit: TripleFit X K J V T) (et: E∈ T) (ev: Disjoint E V) :
    spareValue K J V f g h∉ V.image h:= by
  have mem:= mem_image_of_mem (project K J f g) et
  rw [missing_image l fit] at mem
  have no: project K J f g E∉ V.image h:= by
    intro x
    obtain ⟨a,ha,am⟩:= mem_image.mp x
    obtain ⟨uk,ue⟩:= mem_inter.mp (mark_mem (fit.2.1.2.2 _ et))
    obtain ⟨vj,ve⟩:= mem_inter.mp (mark_mem (fit.2.2.1.2.2 _ et))
    refine disjoint_left.mp ev ((l _ uk _ vj _ ha E (fit.1 _ et) ue ve).mp ?_) ha
    rw [am]
    exact add_neg_cancel _
  exact (mem_insert.mp mem).resolve_right no ▸ no
theorem deck {f g h: Pt→ H} (l: ExactLaw X K J V f g h)
    (fi: Set.InjOn f ↑K) (gi: Set.InjOn g ↑J) (hi: Set.InjOn h ↑V)
    (nk: K.card=7) (nj: J.card=7) (nv: V.card=6)
    (fit: TripleFit X K J V T) (et: E∈ T) (ev: Disjoint E V) :
    (K.image f).card=7∧ (J.image g).card=7 ∧
      (insert (spareValue K J V f g h) (V.image h)).card=7 ∧
      T.image (readAt K f)= K.image f∧ T.image (readAt J g)= J.image g ∧
      T.image (project K J f g)= insert (spareValue K J V f g h) (V.image h):= by
  refine ⟨(card_image_of_injOn fi).trans nk,(card_image_of_injOn gi).trans nj,?_,?_,?_,
    missing_image l fit⟩
  · rw [card_insert_of_notMem (spare_ne l fit et ev),card_image_of_injOn hi,nv]
  · change T.image (f ∘ mark K)= K.image f
    rw [← image_image,(mark_all fit.2.1).1]
  change T.image (g ∘ mark J)= J.image g
  rw [← image_image,(mark_all fit.2.2.1).1]
end Four
end
end DisjointRows
end
section
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
variable {X A B V m n : N} {x y p : Pt} {T S R D : F} {G : Finset F}
theorem four_cohort_inter (am: m⊆ A∨ m⊆ B) (an: n⊆ A∨ n⊆ B)
    (da: Disjoint A B) (ha: A.card=5) (hb: B.card=5)
    (hm: m.card=4) (hn: n.card=4) :
    Disjoint m n∨ 3≤ (m∩ n).card:= by
  have h:= card_union_add_card_inter m n
  rcases am with ma|mb <;> rcases an with na|nb
  · have k:= card_le_card (union_subset ma na)
    right
    omega
  · exact .inl (da.mono ma nb)
  · exact .inl (da.symm.mono mb na)
  have k:= card_le_card (union_subset mb nb)
  right
  omega
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem residual_profile (am: m∈ active X (A∪ B))
    (u: ¬ (2≤ (who X A m).card∧ 2≤ (who X B m).card)) :
    (who X (A∪ B) m).card≤ 4 ∧
    ((who X (A∪ B) m).card=3→ (m∩ M X R).card=2) ∧
    ((who X (A∪ B) m).card=4→ (m∩ M X R).card=3 ∧
      (who X (A∪ B) m⊆ A∨ who X (A∪ B) m⊆ B)):= by
  obtain ⟨a,b,r,i,j,h⟩:= d.profile am
  rw [who_union,card_union_of_disjoint (who_disjoint X m d.dab)]
  refine ⟨by omega,by omega,fun z => ⟨by omega,?_⟩⟩
  rcases show (who X B m).card=0∨ (who X A m).card=0 by omega with e|e
  · rw [card_eq_zero.mp e,union_empty]
    exact .inl (filter_subset ..)
  rw [card_eq_zero.mp e,empty_union]
  exact .inr (filter_subset ..)
theorem four_intersection
    (u: ∀ t∈ active X (A∪ B),¬ (2≤ (who X A t).card∧ 2≤ (who X B t).card))
    (am: m∈ active X (A∪ B)) (an: n∈ active X (A∪ B))
    (hm: (who X (A∪ B) m).card=4) (hn: (who X (A∪ B) n).card=4) :
    Disjoint (who X (A∪ B) m) (who X (A∪ B) n) ∨
      3≤ (who X (A∪ B) m∩ who X (A∪ B) n).card :=
  four_cohort_inter ((d.residual_profile am (u _ am)).2.2 hm).2
    ((d.residual_profile an (u _ an)).2.2 hn).2 d.dab d.a5 d.swap.a5 hm hn
end Clean
end
end DisjointRows
end
section
namespace DisjointRows.Patches.Layout
open Finset
open scoped Classical
noncomputable section
variable {M A B C P : N} {a b c d e f : Pt}
theorem last_single (s: Layout M A B C): (M \ (A∪ B)).card=1:= by
  rw [card_sdiff_of_subset (union_subset s.am s.bm),s.six,s.basis.2.2.2]
theorem row_three (s: Layout M A B C) :
    A=(C∩ A)∪(A∩ B)∪(M \ (B∪ C)):= by
  ext p
  have r: p∈ M↔ p∈ A∨ p∈ B∨ p∈ C:= by
    rw [s.basis.1,mem_union,mem_union,or_assoc]
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto
theorem choose_two (size: P.card=2) (le: P⊆({d,e,f}: N)) :
    P={d,e}∨ P={d,f}∨ P={e,f}:= by
  obtain ⟨p,q,h,rfl⟩:= card_eq_two.mp size
  have hp:= le (show p∈({p,q}: N) by simp)
  have hq:= le (show q∈({p,q}: N) by simp)
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> subst p <;> subst q
  · exact (h rfl).elim
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inl (insert_comm _ _ ∅)
  · exact (h rfl).elim
  · exact .inr (.inr rfl)
  · exact .inr (.inl (insert_comm _ _ ∅))
  · exact .inr (.inr (insert_comm _ _ ∅))
  · exact (h rfl).elim
theorem six_chart (s: Layout M A B C) :
    ∃ a b c d e f: Pt,A={b,c,d}∧ B={c,a,e}∧ C={a,b,f} ∧
      M=({b,c,d}∪{c,a,e}∪{a,b,f}: N) ∧
      ∀ P,Sec M A B C P →
        P={a,d}∨ P={b,e}∨ P={c,f}∨ P={d,e}∨ P={d,f}∨ P={e,f}:= by
  obtain ⟨a,ha⟩:= card_eq_one.mp s.turn.basis.2.1
  obtain ⟨b,hb⟩:= card_eq_one.mp s.turn.turn.basis.2.1
  obtain ⟨c,hc⟩:= card_eq_one.mp s.basis.2.1
  obtain ⟨d,hd⟩:= card_eq_one.mp s.turn.last_single
  obtain ⟨e,he⟩:= card_eq_one.mp s.turn.turn.last_single
  obtain ⟨f,hf⟩:= card_eq_one.mp s.last_single
  have ra: A={b,c,d}:= by
    simpa only [hb,hc,hd,singleton_union,insert_union] using s.row_three
  have rb: B={c,a,e}:= by
    simpa only [hc,ha,he,singleton_union,insert_union] using s.turn.row_three
  have rc: C={a,b,f}:= by
    simpa only [ha,hb,hf,singleton_union,insert_union] using s.turn.turn.row_three
  refine ⟨a,b,c,d,e,f,ra,rb,rc,by rw [← ra,← rb,← rc,s.basis.1],?_⟩
  intro P sec
  by_cases pa: a∈ P
  · left
    rw [s.turn.identified sec.turn (show a∈ B∩ C by rw [ha]; simp) pa,hd]
  right
  by_cases pb: b∈ P
  · left
    rw [s.turn.turn.identified sec.turn.turn (show b∈ C∩ A by rw [hb]; simp) pb,he]
  right
  by_cases pc: c∈ P
  · left
    rw [s.identified sec (show c∈ A∩ B by rw [hc]; simp) pc,hf]
  right
  apply choose_two sec.2.1
  intro p hp
  have x:= sec.1 hp
  rw [s.basis.1,ra,rb,rc] at x
  have na: p≠ a:= fun z => pa (z ▸ hp)
  have nb: p≠ b:= fun z => pb (z ▸ hp)
  have nc: p≠ c:= fun z => pc (z ▸ hp)
  simp only [mem_union,mem_insert,mem_singleton] at x ⊢
  tauto
end
end DisjointRows.Patches.Layout
end
end
section
namespace DisjointRows
open Finset Four
open scoped Classical
noncomputable section
variable {X A B V K J m n : N} {G : Finset F} {R S T : F} {x y p : Pt}
namespace Clean
private structure Labels (X: N) (R: F) (Y: N) where
  a: N→ H
  b: N→ H
  c: N→ H
  P: Row
  Q: Row
  W: Row
  np: P.card=7
  nq: Q.card=7
  nw: W.card=7
  law: ∀ m∈ active X Y,a m + b m + c m=0
  sep: ∀ m∈ active X Y,∀ n∈ active X Y,a m= a n→ b m= b n→ m= n
  deck: ∀ y∈ Y,∀ T,Cov X y T→ T.image a= P∧ T.image b= Q∧ T.image c= W
  apart: ∀ m∈ active X Y,∀ n∈ active X Y,m≠ n →
    a m= a n∨ b m= b n∨ c m= c n→ Disjoint (m∩ M X R) (n∩ M X R)
variable (d : Clean X G R x S V A B)
include d
omit d in theorem physical_apart (hm: m∈ active X (A∪ B)) (hn: n∈ active X (A∪ B))
    (ne: m≠ n) (pr: p∈ U R) (pm: p∈ m) (pn: p∈ n) :
    Disjoint (m∩ M X R) (n∩ M X R):= by
  obtain ⟨_,_,_,ct,mt⟩:= mem_active.mp hm
  obtain ⟨_,_,_,cs,ns⟩:= mem_active.mp hn
  have one:= (ct.2.1 _ mt).meet (cs.2.1 _ ns) ne
  refine disjoint_left.mpr fun q qm qn => ?_
  have e:= card_le_one.mp one q (mem_inter.mpr ⟨(mem_inter.mp qm).1,(mem_inter.mp qn).1⟩)
    p (mem_inter.mpr ⟨pm,pn⟩)
  exact (mem_sdiff.mp (mem_inter.mp qm).2).2 (e.symm ▸ pr)
theorem labels: Nonempty (Labels X R (A∪ B)):= by
  obtain ⟨K,J,ne,eq⟩:= card_eq_two.mp d.two
  have hk: K∈ S∩ R:= by simp [eq]
  have hj: J∈ S∩ R:= by simp [eq]
  have sl:= d.slab hk hj ne
  obtain ⟨y,hy⟩:= card_pos.mp (show 0 < A.card by rw [d.a5];decide)
  obtain ⟨T,ct⟩:= d.cov hy
  have yy: y∈ A∪ B:= mem_union_left _ hy
  have spare {z: Pt} {L: F} (hz: z∈ A∪ B) (cl: Cov X z L) :
      ∃ E∈ L,Disjoint E V:= by
    obtain ⟨E,h⟩:= card_pos.mp (show 0 < (spares L V).card by rw [(d.split hz cl).1];decide)
    exact ⟨E,mem_filter.mp h⟩
  obtain ⟨E,et,ev⟩:= spare yy ct
  have ed:= mem_active.mpr ⟨_,yy,_,ct,et⟩
  obtain ⟨ka,ae⟩:= mem_inter.mp (mark_mem (sl.k1 _ ed))
  obtain ⟨jb,be⟩:= mem_inter.mp (mark_mem (sl.l1 _ ed))
  obtain ⟨f,g,h,fi,gi,hi,l⟩:= faithful sl.lk sl.ll sl.lv (sl.line ed)
    sl.kl sl.kv sl.lv' ev ka ae jb be d.xv
  have fit:= d.fit hk hj yy ct
  obtain ⟨np,nq,nw,_⟩:= Four.deck l fi gi hi sl.nk sl.nl sl.nv fit et ev
  refine ⟨⟨readAt K f,readAt J g,project K J f g,K.image f,J.image g,
    insert (spareValue K J V f g h) (V.image h),np,nq,nw,
    fun _ _ => add_neg_cancel _,?_,?_,?_⟩⟩
  · intro m hm n hn
    obtain ⟨_,ft,mt⟩:= sl.active _ hm
    obtain ⟨_,fs,ns⟩:= sl.active _ hn
    exact separate sl.kl fi gi ft fs mt ns
  · intro z hz L cl
    obtain ⟨u,ul,uv⟩:= spare hz cl
    exact (Four.deck l fi gi hi sl.nk sl.nl sl.nv (d.fit hk hj hz cl) ul uv).2.2.2
  intro m hm n hn mn clash
  obtain ⟨km,am⟩:= mem_inter.mp (mark_mem (sl.k1 _ hm))
  obtain ⟨kn,an⟩:= mem_inter.mp (mark_mem (sl.k1 _ hn))
  obtain ⟨jm,bm⟩:= mem_inter.mp (mark_mem (sl.l1 _ hm))
  obtain ⟨jn,bn⟩:= mem_inter.mp (mark_mem (sl.l1 _ hn))
  rcases clash with e|e|e
  · exact physical_apart hm hn mn (memU (mem_inter.mp hk).2 km) am ((fi km kn e).symm ▸ an)
  · exact physical_apart hm hn mn (memU (mem_inter.mp hj).2 jm) bm ((gi jm jn e).symm ▸ bn)
  have same (p) (hp: p∈ V): p∈ m↔ p∈ n:= by
    rw [← l _ km _ jm _ hp m (sl.line hm) am bm,← l _ kn _ jn _ hp n (sl.line hn) an bn]
    exact iff_of_eq (congrArg (fun z: H => z + h p=0) (neg_injective e))
  by_cases mv: Disjoint m V
  · have nv:= disjoint_left.mpr (show ∀ ⦃q⦄,q∈ n→ q∈ V→ False from
      fun q qn qv => disjoint_left.mp mv ((same q qv).mpr qn) qv)
    exact (d.spare_cluster m (mem_filter.mpr ⟨hm,mv⟩) n
      (mem_filter.mpr ⟨hn,nv⟩) mn).mono inter_subset_left inter_subset_left
  obtain ⟨p,pm,pv⟩:= not_disjoint_iff.mp mv
  exact physical_apart hm hn mn (memU (mem_sdiff.mp d.v).1 pv) pm ((same _ pv).mp pm)
end Clean
end
end DisjointRows
namespace DisjointRows.Clean
open Finset DisjointRows.Four
open scoped Classical
noncomputable section
variable {X A B V m n : N} {G : Finset F} {R S T : F} {x y : Pt}
variable (d : Clean X G R x S V A B)
include d
theorem rich_row (u: thin X A B) (a b c: N→ H) (P Q W: Row)
    (deck: ∀ y∈ A∪ B,∀ T,Cov X y T→ T.image a= P∧ T.image b= Q∧ T.image c= W)
    (law: ∀ m∈ active X (A∪ B),a m + b m + c m=0)
    (sep: ∀ m∈ active X (A∪ B),∀ n∈ active X (A∪ B),a m= a n→ c m= c n→ m= n)
    (apart: ∀ m∈ active X (A∪ B),∀ n∈ active X (A∪ B),m≠ n →
      a m= a n→ Disjoint (m∩ M X R) (n∩ M X R)) :
    Rich P Q W:= by
  intro p hp
  let D:= (active X (A∪ B)).filter fun m => a m= p
  have deg: 4≤ D.card:= by
    apply d.four_fan u (filter_subset ..)
    · intro m hm n hn ne
      obtain ⟨am,em⟩:= mem_filter.mp hm
      obtain ⟨an,en⟩:= mem_filter.mp hn
      exact apart _ am _ an ne (em.trans en.symm)
    intro z hz
    obtain ⟨T,ct⟩:= (mem_union.mp hz).elim d.cov d.swap.cov
    obtain ⟨m,mt,e⟩:= mem_image.mp (show p∈ T.image a by rw [(deck _ hz _ ct).1];exact hp)
    exact ⟨m,mem_filter.mpr ⟨mem_active.mpr ⟨_,hz,_,ct,mt⟩,e⟩,mem_who.mpr ⟨hz,_,ct,mt⟩⟩
  refine deg.trans (card_le_card_of_injOn c ?_ ?_)
  · intro m hm
    obtain ⟨am,em⟩:= mem_filter.mp hm
    obtain ⟨z,hz,T,ct,mt⟩:= mem_active.mp am
    obtain ⟨_,iq,iw⟩:= deck _ hz _ ct
    have e: -(p + c m)= b m:= by
      symm
      apply eq_neg_of_add_eq_zero_right
      rw [← em,add_assoc,add_comm (c m),← add_assoc]
      exact law m am
    change c m∈ Four.fan p Q W
    rw [Four.fan,mem_filter,e,← iq,← iw]
    exact ⟨mem_image_of_mem _ mt,mem_image_of_mem _ mt⟩
  intro m hm n hn h
  obtain ⟨am,em⟩:= mem_filter.mp hm
  obtain ⟨an,en⟩:= mem_filter.mp hn
  exact sep _ am _ an (em.trans en.symm) h
theorem rich_rows (u: thin X A B) (t: Labels X R (A∪ B)) :
    Rich t.P t.Q t.W∧ Rich t.Q t.W t.P∧ Rich t.W t.P t.Q:= by
  have sep {m n} (hm: m∈ active X (A∪ B)) (hn: n∈ active X (A∪ B))
      (e: t.c m= t.c n): t.a m= t.a n∨ t.b m= t.b n→ m= n:= by
    have s: t.a m + t.b m= t.a n + t.b n:= by
      have z:= t.law _ hm
      rw [e] at z
      exact add_right_cancel (z.trans (t.law _ hn).symm)
    rintro (j|j)
    · rw [j] at s
      exact t.sep _ hm _ hn j (add_left_cancel s)
    rw [j] at s
    exact t.sep _ hm _ hn (add_right_cancel s) j
  refine ⟨d.rich_row u t.a t.b t.c _ _ _ t.deck t.law
    (fun _ hm _ hn e f => sep hm hn f (.inl e))
    (fun _ hm _ hn ne e => t.apart _ hm _ hn ne (.inl e)),?_,?_⟩
  · refine d.rich_row u t.b t.c t.a _ _ _ ?_ ?_
      (fun _ hm _ hn e f => t.sep _ hm _ hn f e)
      (fun _ hm _ hn ne e => t.apart _ hm _ hn ne (.inr (.inl e)))
    · intro z hz T ct
      obtain ⟨a,b,c⟩:= t.deck _ hz _ ct
      exact ⟨b,c,a⟩
    intro m hm
    rw [add_comm,← add_assoc,t.law _ hm]
  refine d.rich_row u t.c t.a t.b _ _ _ ?_ ?_
    (fun _ hm _ hn e f => sep hm hn e (.inr f))
    (fun _ hm _ hn ne e => t.apart _ hm _ hn ne (.inr (.inr e)))
  · intro z hz T ct
    obtain ⟨a,b,c⟩:= t.deck _ hz _ ct
    exact ⟨c,a,b⟩
  intro m hm
  rw [add_assoc,add_comm,t.law _ hm]
theorem sum_zero (t: Labels X R (A∪ B)) :
    (∑ p∈ t.P,p) + (∑ q∈ t.Q,q) + (∑ w∈ t.W,w)=0:= by
  obtain ⟨z,hz⟩:= card_pos.mp (show 0 < A.card by rw [d.a5];decide)
  obtain ⟨T,ct⟩:= d.cov hz
  have hy: z∈ A∪ B:= mem_union_left _ hz
  have row (a: N→ H) (P: Row) (h: T.image a= P) (n: P.card=7) :
      (∑ p∈ P,p)=∑ m∈ T,a m:= by
    have i: Set.InjOn a ↑T:= card_image_iff.mp (by rw [h,n,ct.1])
    rw [← h,sum_image i]
  obtain ⟨a,b,c⟩:= t.deck _ hy _ ct
  rw [row _ _ a t.np,row _ _ b t.nq,row _ _ c t.nw,← sum_add_distrib,← sum_add_distrib]
  exact sum_eq_zero fun _ mt => t.law _ (mem_active.mpr ⟨_,hy,_,ct,mt⟩)
end
end DisjointRows.Clean
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
variable {X A B V m n : N} {G : Finset F} {R S T D J : F} {x y p : Pt}
namespace Clean
variable (d : Clean X G R x S V A B)
include d
theorem maximal_cap (leg: ∀ m∈ J,L X m∧ (m∩ M X R).card=3): J.card≤ 4:= by
  have six: (M X R).card=6:= (d.small _ d.hr).1.1
  have fan_cap (p) (hp: p∈ M X R): (J.filter fun m => p∈ m).card≤ 2:= by
    let W:= J.filter fun m => p∈ m
    let f:= fun m: N => (m∩ M X R).erase p
    have dis: Set.PairwiseDisjoint ↑W f:= by
      intro m hm n hn ne
      obtain ⟨jm,pm⟩:= mem_filter.mp hm
      obtain ⟨jn,pn⟩:= mem_filter.mp hn
      have one:= (leg _ jm).1.meet (leg _ jn).1 ne
      refine disjoint_left.mpr fun q qm qn => ?_
      exact (mem_erase.mp qm).1 (card_le_one.mp one q (mem_inter.mpr
        ⟨(mem_inter.mp (mem_erase.mp qm).2).1,(mem_inter.mp (mem_erase.mp qn).2).1⟩)
        p (mem_inter.mpr ⟨pm,pn⟩))
    have sz (m) (hm: m∈ W): (f m).card=2:= by
      obtain ⟨jm,pm⟩:= mem_filter.mp hm
      rw [show f m=(m∩ M X R).erase p from rfl,
        card_erase_of_mem (mem_inter.mpr ⟨pm,hp⟩),(leg _ jm).2]
    have sub: W.biUnion f⊆(M X R).erase p :=
      biUnion_subset.mpr fun _ _ => erase_subset_erase p inter_subset_right
    have le:= card_le_card sub
    rw [card_biUnion dis,sum_congr rfl sz,sum_const,smul_eq_mul,card_erase_of_mem hp,six] at le
    change W.card≤ 2
    omega
  have count: ∑ m∈ J,(M X R∩ m).card=∑ p∈ M X R,(J.filter fun m => p∈ m).card:= by
    simp only [← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
  have le:= sum_le_sum fan_cap
  rw [← count,sum_congr rfl (show ∀ m∈ J,(M X R∩ m).card=3 from fun m hm =>
    by rw [inter_comm,(leg _ hm).2]),sum_const,sum_const,smul_eq_mul,smul_eq_mul,six] at le
  omega
theorem active_cost (ls: ∀ m∈ D,L X m∧ (m∩ M X R).card=2)
    (lt: ∀ m∈ J,L X m∧ (m∩ M X R).card=3) :
    3*J.card + D.card≤ 15:= by
  have dis: Disjoint J D:= by
    refine disjoint_left.mpr fun m jm dm => ?_
    exact (by decide: (3:ℕ)≠2) ((lt _ jm).2.symm.trans (ls _ dm).2)
  have line: ∀ m∈ J∪ D,L X m:= fun m hm =>
    (mem_union.mp hm).elim (fun h => (lt _ h).1) (fun h => (ls _ h).1)
  have t:= d.pair_cost line
  have three (m) (hm: m∈ J): (m∩ M X R).card.choose 2=3:= by rw [(lt _ hm).2]; decide
  have one (m) (hm: m∈ D): (m∩ M X R).card.choose 2=1:= by rw [(ls _ hm).2]; decide
  rw [sum_union dis,sum_congr rfl three,sum_congr rfl one,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at t
  omega
private def uses (X Y: N) (r: ℕ):= (active X Y).filter fun m => (who X Y m).card= r
theorem use_bounds (u: thin X A B) :
    let a:= (uses X (A∪ B) 4).card
    let b:= (uses X (A∪ B) 3).card
    a≤ 4∧ b≤ 6∧ a+b≤ 9∧ 3*a+b≤ 15 ∧
      (4≤ b→ ∃ J,J.card=3∧ uses X (A∪ B) 4⊆ J ∧
        ∀ m∈ J,L X m∧ (m∩ M X R).card=3):= by
  obtain ⟨J,nj,leg⟩:= d.three_trips
  let D:= uses X (A∪ B) 3
  let E:= uses X (A∪ B) 4
  have line {m} (am: m∈ active X (A∪ B)): L X m:= by
    obtain ⟨_,_,_,ct,mt⟩:= mem_active.mp am
    exact ct.2.1 _ mt
  have ls (m) (hm: m∈ D): L X m∧ (m∩ M X R).card=2:= by
    obtain ⟨am,h⟩:= mem_filter.mp hm
    exact ⟨line am,(d.residual_profile am (u _ am)).2.1 h⟩
  have lt (m) (hm: m∈ J∪ E): L X m∧ (m∩ M X R).card=3:= by
    rcases mem_union.mp hm with j|e
    · exact leg _ j
    obtain ⟨am,h⟩:= mem_filter.mp e
    exact ⟨line am,((d.residual_profile am (u _ am)).2.2 h).1⟩
  have t:= d.active_cost ls lt
  have cap:= d.maximal_cap lt
  have lo:= card_le_card (show J⊆ J∪ E from subset_union_left)
  have ge:= card_le_card (show E⊆ J∪ E from subset_union_right)
  change E.card≤ 4∧ D.card≤ 6∧ E.card+D.card≤ 9∧ 3*E.card+D.card≤ 15 ∧
    (4≤ D.card→ _)
  exact ⟨by omega,by omega,by omega,by omega,
    fun _ => ⟨J∪ E,by omega,subset_union_right,lt⟩⟩
end Clean
end
end DisjointRows
namespace DisjointRows.Thin
open Finset
open scoped Classical
noncomputable section
private abbrev Cell:= Fin 7 × Fin 7 × Fin 7
private abbrev Match:= Finset Cell
private abbrev Group:= Finset Match
private def clash (m n: Cell): Prop:= m.1= n.1∨ m.2.1= n.2.1∨ m.2.2= n.2.2
private def used (g: Group): Match:= g.biUnion id
private def users (g: Group) (z: Cell):= g.filter fun l => z∈ l
private def tier (g: Group) (r: ℕ):= (used g).filter fun z => (users g z).card= r
private structure Fits (table l: Match): Prop where
  sub: l⊆ table
  seven: l.card=7
  first: l.image Prod.fst= univ
  second: l.image (fun z => z.2.1)= univ
  third: l.image (fun z => z.2.2)= univ
private structure Packet (table: Match) (g: Group): Prop where
  ten: g.card=10
  fit: ∀ l∈ g,Fits table l
  cap: ∀ z∈ used g,(users g z).card≤ 4
  slots: 58 + (tier g 1).card≤ 2*(used g).card
  four: (tier g 4).card≤ 4
  three: (tier g 3).card≤ 6
  heavy: (tier g 4).card + (tier g 3).card≤ 9
  pairs: 3*(tier g 4).card + (tier g 3).card≤ 15
  pure: ∀ z∈ tier g 4,∀ w∈ tier g 4,
    Disjoint (users g z) (users g w)∨ 3≤ (users g z∩ users g w).card
  free: ∀ z∈ tier g 4,∀ w∈ tier g 4,z≠ w→ ¬ clash z w
private structure Residual (g: Group): Prop where
  chart: 4≤ (tier g 3).card→ ∃ (f: Cell→ N) (a b c d e h: Pt),
    ({a,b,c,d,e,h}: N).card=6 ∧
    (∀ z∈ tier g 4,f z={b,c,d}∨ f z={c,a,e}∨ f z={a,b,h}) ∧
    (∀ z∈ tier g 3,f z={a,d}∨ f z={b,e}∨ f z={c,h} ∨
      f z={d,e}∨ f z={d,h}∨ f z={e,h}) ∧
    (∀ z∈ used g,∀ w∈ used g,z≠ w→ (f z∩ f w).card≤ 1) ∧
    (∀ z∈ used g,∀ w∈ used g,z≠ w→ clash z w→ Disjoint (f z) (f w)) ∧
    (∀ l∈ g,∀ p∈({a,b,c,d,e,h}: N),∃ z∈ l,p∈ f z)
variable {X A B V m n Y : N} {G : Finset F} {R S T : F} {x y : Pt}
private structure Encoding (X Y: N) (code: N→ Cell) (r: Pt→ Match): Prop where
  inj: Set.InjOn code ↑(active X Y)
  rep: ∀ y∈ Y,∃ T,Cov X y T∧ r y= T.image code
  points: Y⊆ X
  uniq: ∀ y∈ Y,∀ T,Cov X y T→ r y= T.image code
namespace Encoding
variable {code : N → Cell} {r : Pt → Match} (e : Encoding X Y code r)
include e
theorem mem (am: m∈ active X Y) (hy: y∈ Y) :
    code m∈ r y↔ y∈ who X Y m:= by
  constructor
  · obtain ⟨T,ct,h⟩:= e.rep _ hy
    rw [h]
    intro i
    obtain ⟨n,nt,eq⟩:= mem_image.mp i
    have nm:= e.inj (mem_active.mpr ⟨_,hy,_,ct,nt⟩) am eq
    exact mem_who.mpr ⟨hy,T,ct,nm ▸ nt⟩
  intro i
  obtain ⟨_,T,ct,mt⟩:= mem_who.mp i
  rw [e.uniq _ hy _ ct]
  exact mem_image_of_mem _ mt
theorem rows: Set.InjOn r ↑Y:= by
  intro y hy z hz eq
  by_contra ne
  obtain ⟨T,ct,idt⟩:= e.rep _ hy
  obtain ⟨S,cs,ids⟩:= e.rep _ hz
  have yt: y∈ U S:= cs.2.2.symm ▸ mem_erase.mpr ⟨ne,e.points hy⟩
  obtain ⟨m,ms,ym⟩:= mem_biUnion.mp yt
  have am:= mem_active.mpr ⟨_,hz,_,cs,ms⟩
  have i: code m∈ T.image code:= by rw [← idt,eq,ids]; exact mem_image_of_mem _ ms
  obtain ⟨n,nt,h⟩:= mem_image.mp i
  have nm:= e.inj (mem_active.mpr ⟨_,hy,_,ct,nt⟩) am h
  exact ct.avoid (nm ▸ nt: m∈ T) ym
theorem active_eq: used (Y.image r)=(active X Y).image code:= by
  ext z
  constructor
  · intro h
    obtain ⟨l,lg,zl⟩:= mem_biUnion.mp h
    obtain ⟨y,hy,rfl⟩:= mem_image.mp lg
    obtain ⟨T,ct,h⟩:= e.rep _ hy
    change z∈ r y at zl
    rw [h] at zl
    obtain ⟨m,mt,rfl⟩:= mem_image.mp zl
    exact mem_image.mpr ⟨_,mem_active.mpr ⟨_,hy,_,ct,mt⟩,rfl⟩
  intro h
  obtain ⟨m,am,rfl⟩:= mem_image.mp h
  obtain ⟨y,hy,T,ct,mt⟩:= mem_active.mp am
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hy,
    (e.mem am hy).mpr (mem_who.mpr ⟨hy,_,ct,mt⟩)⟩
theorem who_eq (am: m∈ active X Y) :
    users (Y.image r) (code m)=(who X Y m).image r:= by
  ext l
  constructor
  · intro h
    obtain ⟨i,p⟩:= mem_filter.mp h
    obtain ⟨y,hy,rfl⟩:= mem_image.mp i
    exact mem_image.mpr ⟨_,(e.mem am hy).mp p,rfl⟩
  intro h
  obtain ⟨y,i,rfl⟩:= mem_image.mp h
  have hy:= (mem_who.mp i).1
  exact mem_filter.mpr ⟨mem_image_of_mem _ hy,(e.mem am hy).mpr i⟩
theorem users_card (am: m∈ active X Y) :
    (users (Y.image r) (code m)).card=(who X Y m).card:= by
  rw [e.who_eq am,card_image_of_injOn (e.rows.mono (show ↑(who X Y m)⊆(↑Y: Set Pt) from
    fun _ i => (mem_who.mp i).1))]
theorem tier_rep {z: Cell} {k: ℕ} (hz: z∈ tier (Y.image r) k) :
    ∃ m∈ active X Y,(who X Y m).card= k∧ code m= z:= by
  obtain ⟨i,p⟩:= mem_filter.mp hz
  rw [e.active_eq] at i
  obtain ⟨m,am,rfl⟩:= mem_image.mp i
  exact ⟨m,am,(e.users_card am).symm.trans p,rfl⟩
theorem tier_card (k: ℕ) :
    (tier (Y.image r) k).card=((active X Y).filter fun m => (who X Y m).card= k).card:= by
  let D:= (active X Y).filter fun m => (who X Y m).card= k
  have eq: tier (Y.image r) k= D.image code:= by
    ext z
    constructor
    · intro h
      obtain ⟨m,am,p,rfl⟩:= e.tier_rep h
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨am,p⟩,rfl⟩
    intro h
    obtain ⟨m,md,rfl⟩:= mem_image.mp h
    obtain ⟨am,p⟩:= mem_filter.mp md
    exact mem_filter.mpr ⟨by rw [e.active_eq];exact mem_image_of_mem _ am,(e.users_card am).trans p⟩
  rw [eq,card_image_of_injOn (e.inj.mono (show ↑D⊆(↑(active X Y): Set N) from
    fun _ i => (mem_filter.mp i).1))]
end Encoding
end
end DisjointRows.Thin
namespace DisjointRows.Thin
open Finset Clean
open scoped Classical
noncomputable section
variable {X A B V m n Y : N} {G : Finset F} {R S T : F} {x y : Pt}
variable {code : N → Cell} {r : Pt → Match} {table : Match}
private def Apart (X Y: N) (R: F) (code: N→ Cell): Prop :=
  ∀ m∈ active X Y,∀ n∈ active X Y,m≠ n→ clash (code m) (code n) →
    Disjoint (m∩ M X R) (n∩ M X R)
theorem of_active (hm: m∈ active X Y): L X m:= by
  obtain ⟨_,_,_,ct,mt⟩:= mem_active.mp hm
  exact ct.2.1 _ mt
theorem Encoding.purity (e: Encoding X Y code r)
    (am: m∈ active X Y) (an: n∈ active X Y)
    (h: Disjoint (who X Y m) (who X Y n)∨ 3≤ (who X Y m∩ who X Y n).card) :
    Disjoint (users (Y.image r) (code m)) (users (Y.image r) (code n)) ∨
      3≤ (users (Y.image r) (code m)∩ users (Y.image r) (code n)).card:= by
  rw [e.who_eq am,e.who_eq an]
  rcases h with dis|ge
  · left
    refine disjoint_left.mpr fun _ i j => ?_
    obtain ⟨y,hy,rfl⟩:= mem_image.mp i
    obtain ⟨z,hz,h⟩:= mem_image.mp j
    have zy:= e.rows (mem_who.mp hz).1 (mem_who.mp hy).1 h
    exact disjoint_left.mp dis hy (zy ▸ hz)
  right
  refine ge.trans (card_le_card_of_injOn r ?_ ?_)
  · intro y hy
    obtain ⟨i,j⟩:= mem_inter.mp hy
    exact mem_inter.mpr ⟨mem_image_of_mem _ i,mem_image_of_mem _ j⟩
  exact e.rows.mono (fun _ i => (mem_who.mp (mem_inter.mp i).1).1)
variable (d : Clean X G R x S V A B)
include d
theorem encode (i: Set.InjOn code ↑(active X (A∪ B))) :
    ∃ r,Encoding X (A∪ B) code r:= by
  have ex (y) (hy: y∈ A∪ B): ∃ T,Cov X y T:= (mem_union.mp hy).elim d.cov d.swap.cov
  choose! t h using ex
  have sub: A∪ B⊆ X:= fun _ hy => d.node (d.as_off hy).1
  refine ⟨fun y => (t y).image code,i,fun y hy => ⟨_,h _ hy,rfl⟩,sub,?_⟩
  intro y hy T ct
  rw [supports_eq d.gc (sub hy) (h y hy) ct]
theorem packet (u: thin X A B) (e: Encoding X (A∪ B) code r)
    (ap: Apart X (A∪ B) R code)
    (fit: ∀ y∈ A∪ B,∀ T,Cov X y T→ Fits table (T.image code)) :
    Packet table ((A∪ B).image r):= by
  obtain ⟨a,b,c,k,_⟩:= d.use_bounds u
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn e.rows,card_union_of_disjoint d.dab,d.a5,d.b5]
  · intro l hl
    obtain ⟨y,hy,rfl⟩:= mem_image.mp hl
    obtain ⟨T,ct,h⟩:= e.rep _ hy
    rw [h]
    exact fit _ hy _ ct
  · intro z hz
    rw [e.active_eq] at hz
    obtain ⟨m,am,rfl⟩:= mem_image.mp hz
    rw [e.users_card am]
    exact (d.residual_profile am (u _ am)).1
  · rw [e.tier_card,e.active_eq,card_image_of_injOn e.inj]
    exact d.slot_count u
  · rw [e.tier_card];exact a
  · rw [e.tier_card];exact b
  · rw [e.tier_card,e.tier_card];exact c
  · rw [e.tier_card,e.tier_card];exact k
  · intro z hz w hw
    obtain ⟨m,am,hm,rfl⟩:= e.tier_rep hz
    obtain ⟨n,an,hn,rfl⟩:= e.tier_rep hw
    exact e.purity am an (d.four_intersection u am an hm hn)
  intro z hz w hw ne cl
  obtain ⟨m,am,hm,rfl⟩:= e.tier_rep hz
  obtain ⟨n,an,hn,rfl⟩:= e.tier_rep hw
  exact d.overlap (of_active am) ((d.residual_profile am (u _ am)).2.2 hm).1
    (of_active an) ((d.residual_profile an (u _ an)).2.2 hn).1
    (ap _ am _ an (fun h => ne (congrArg code h)) cl)
theorem residual (u: thin X A B) (e: Encoding X (A∪ B) code r)
    (ap: Apart X (A∪ B) R code): Residual ((A∪ B).image r):= by
  constructor
  intro ge
  rw [e.tier_card] at ge
  obtain ⟨J,nj,sub,leg⟩:= (d.use_bounds u).2.2.2.2 ge
  obtain ⟨k,l,o,kl,ko,lo,hj⟩:= card_eq_three.mp nj
  have jk: k∈ J:= by simp [hj]
  have jl: l∈ J:= by simp [hj]
  have jo: o∈ J:= by simp [hj]
  obtain ⟨lk,nk⟩:= leg _ jk
  obtain ⟨ll,nl⟩:= leg _ jl
  obtain ⟨lu,nu⟩:= leg _ jo
  have six: (M X R).card=6:= (d.small _ d.hr).1.1
  have layout: Patches.Layout (M X R) (k∩ M X R) (l∩ M X R) (o∩ M X R) :=
    ⟨inter_subset_right,inter_subset_right,inter_subset_right,six,nk,nl,nu,
      Patches.clipped lk ll kl _,Patches.clipped ll lu lo _,Patches.clipped lk lu ko _⟩
  obtain ⟨a,b,c,t,v,h,ha,hb,hc,eq,sec⟩:= layout.six_chart
  have all: ({a,b,c,t,v,h}: N)= M X R:= by
    rw [eq]
    ext p
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  let f:= fun z: Cell => if i: ∃ m∈ active X (A∪ B),code m= z then
    Classical.choose i∩ M X R else ∅
  have fe {m} (am: m∈ active X (A∪ B)): f (code m)= m∩ M X R:= by
    have i: ∃ n∈ active X (A∪ B),code n= code m:= ⟨m,am,rfl⟩
    dsimp only [f]
    rw [dif_pos i,e.inj (Classical.choose_spec i).1 am (Classical.choose_spec i).2]
  refine ⟨f,a,b,c,t,v,h,by rw [all,six],?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨m,am,hm,rfl⟩:= e.tier_rep hz
    have j:= sub (mem_filter.mpr ⟨am,hm⟩)
    rw [fe am]
    simp only [hj,mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl
    · exact .inl ha
    · exact .inr (.inl hb)
    exact .inr (.inr hc)
  · intro z hz
    obtain ⟨m,am,hm,rfl⟩:= e.tier_rep hz
    have two:= (d.residual_profile am (u _ am)).2.1 hm
    rw [fe am]
    apply sec
    refine ⟨inter_subset_right,two,Patches.clipped (of_active am) lk ?_ _,
      Patches.clipped (of_active am) ll ?_ _,Patches.clipped (of_active am) lu ?_ _⟩
    · intro w;rw [w,nk] at two;contradiction
    · intro w;rw [w,nl] at two;contradiction
    intro w;rw [w,nu] at two;contradiction
  · intro z hz w hw ne
    rw [e.active_eq] at hz hw
    obtain ⟨m,am,rfl⟩:= mem_image.mp hz
    obtain ⟨n,an,rfl⟩:= mem_image.mp hw
    rw [fe am,fe an]
    exact Patches.clipped (of_active am) (of_active an) (fun h => ne (congrArg code h)) _
  · intro z hz w hw ne cl
    rw [e.active_eq] at hz hw
    obtain ⟨m,am,rfl⟩:= mem_image.mp hz
    obtain ⟨n,an,rfl⟩:= mem_image.mp hw
    rw [fe am,fe an]
    exact ap _ am _ an (fun h => ne (congrArg code h)) cl
  intro L hL p hp
  obtain ⟨y,hy,rfl⟩:= mem_image.mp hL
  obtain ⟨T,ct,rt⟩:= e.rep _ hy
  rw [all] at hp
  have py: p≠ y:= fun h => (mem_sdiff.mp hp).2 (h.symm ▸ (d.as_off hy).1)
  obtain ⟨m,mt,pm⟩:= mem_biUnion.mp
    (show p∈ U T by rw [ct.2.2]; exact mem_erase.mpr ⟨py,(mem_sdiff.mp hp).1⟩)
  rw [rt]
  exact ⟨code m,mem_image_of_mem _ mt,by rw [fe (mem_active.mpr ⟨_,hy,_,ct,mt⟩)]; exact mem_inter.mpr ⟨pm,hp⟩⟩
end
end DisjointRows.Thin
namespace DisjointRows.Thin
open Finset Clean Four
open scoped Classical
noncomputable section
variable {X A B V m n Y : N} {G : Finset F} {R S T : F} {x y : Pt}
variable {table : Match}
private def Indexing (P Q W: Row) (table: Match): Prop :=
  ∃ i j k: H→ Fin 7,Set.InjOn i ↑P∧ Set.InjOn j ↑Q∧ Set.InjOn k ↑W ∧
    ∀ p∈ P,∀ q∈ Q,∀ w∈ W,p+q+w=0→ (i p,j q,k w)∈ table
theorem full_index {P: Row} {f: N→ H} {i: H→ Fin 7}
    (hi: Set.InjOn i ↑P) (np: P.card=7) (im: T.image f= P) :
    T.image (fun m => i (f m))= univ:= by
  change T.image (i ∘ f)= univ
  rw [← image_image,im]
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_image_of_injOn hi,np,card_univ,Fintype.card_fin]
theorem in_rows (t: Labels X R Y) (am: m∈ active X Y) :
    t.a m∈ t.P∧ t.b m∈ t.Q∧ t.c m∈ t.W:= by
  obtain ⟨y,hy,T,ct,mt⟩:= mem_active.mp am
  obtain ⟨i,j,k⟩:= t.deck _ hy _ ct
  rw [← i,← j,← k]
  exact ⟨mem_image_of_mem _ mt,mem_image_of_mem _ mt,mem_image_of_mem _ mt⟩
theorem transport (d: Clean X G R x S V A B) (u: thin X A B)
    (t: Labels X R (A∪ B)) (hi: Indexing t.P t.Q t.W table) :
    ∃ g,Packet table g∧ Residual g:= by
  obtain ⟨i,j,k,ip,jq,kw,h⟩:= hi
  let code: N→ Cell:= fun m => (i (t.a m),j (t.b m),k (t.c m))
  have inj: Set.InjOn code ↑(active X (A∪ B)):= by
    intro m am n an eq
    obtain ⟨p,q,_⟩:= in_rows t am
    obtain ⟨s,r,_⟩:= in_rows t an
    exact t.sep _ am _ an (ip p s (congrArg Prod.fst eq))
      (jq q r (congrArg (fun z: Cell => z.2.1) eq))
  obtain ⟨r,e⟩:= encode d inj
  have ap: Apart X (A∪ B) R code:= by
    intro m am n an ne cl
    obtain ⟨p,q,w⟩:= in_rows t am
    obtain ⟨a,b,c⟩:= in_rows t an
    apply t.apart _ am _ an ne
    rcases cl with h|h|h
    · exact .inl (ip p a h)
    · exact .inr (.inl (jq q b h))
    exact .inr (.inr (kw w c h))
  refine ⟨_,packet d u e ap ?_,residual d u e ap⟩
  intro y hy T ct
  have sub: T⊆ active X (A∪ B):= fun _ mt => mem_active.mpr ⟨_,hy,_,ct,mt⟩
  obtain ⟨p,q,w⟩:= t.deck _ hy _ ct
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨m,mt,rfl⟩:= mem_image.mp hz
    obtain ⟨a,b,c⟩:= in_rows t (sub mt)
    exact h _ a _ b _ c (t.law _ (sub mt))
  · exact (card_image_of_injOn (inj.mono (show ↑T⊆(↑(active X (A∪ B)): Set N) from
      fun _ mt => sub mt))).trans ct.1
  · rw [image_image]
    exact full_index ip t.np p
  · rw [image_image]
    exact full_index jq t.nq q
  rw [image_image]
  exact full_index kw t.nw w
private def Classifies (tables: Match→ Prop): Prop :=
  ∀ P Q W: Row,P.card=7→ Q.card=7→ W.card=7 →
    Rich P Q W→ Rich Q W P→ Rich W P Q →
    (∑ p∈ P,p) + (∑ q∈ Q,q) + (∑ w∈ W,w)=0 →
    ∃ table,tables table∧ Indexing P Q W table
end
end DisjointRows.Thin
namespace DisjointRows.Thin
open Finset Four
open scoped Classical
noncomputable section
private def ap: Match:= univ.filter fun z => z.1.val + z.2.1.val + z.2.2.val=9
private def small (i: Fin 7): ℤ:= ![-2,-1,-1,0,1,1,2] i
private def large (i: Fin 7): ℤ:= ![-1,-1,0,0,0,1,1] i
private def height (t s: ℝ) (i: Fin 7): ℝ:= small i * t + large i * s
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem index_signs: ∀ i j k: Fin 7,i.val + j.val + k.val≠9 →
    let a:= small i + small j + small k
    let b:= large i + large j + large k
    (0≤ a∧ 0≤ b∧ 0 < a+b)∨ (a≤ 0∧ b≤ 0∧ a+b < 0):= by
  decide +kernel
theorem sign_positive {a b: ℤ} {t s: ℝ} (ht: 0 < t) (hs: 0 < s)
    (ha: 0≤ a) (hb: 0≤ b) (h: 0 < a+b): 0 < (a:ℝ)*t + (b:ℝ)*s:= by
  have av: (0:ℝ)≤ a:= by exact_mod_cast ha
  have bv: (0:ℝ)≤ b:= by exact_mod_cast hb
  rcases show 0 < a∨ 0 < b by omega with i|j
  · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast i) ht) (mul_nonneg bv hs.le)
  exact add_pos_of_nonneg_of_pos (mul_nonneg av ht.le) (mul_pos (by exact_mod_cast j) hs)
variable {t s x y z : ℝ} {i j k : Fin 7} {P Q W : Row}
theorem height_index (ht: 0 < t) (hs: 0 < s)
    (h: height t s i + height t s j + height t s k=0) :
    i.val + j.val + k.val=9:= by
  unfold height at h
  by_contra ne
  rcases index_signs i j k ne with ⟨a,b,c⟩|⟨a,b,c⟩
  · have w:= sign_positive ht hs a b c
    push_cast at w
    linarith
  have w:= sign_positive ht hs (neg_nonneg.mpr a) (neg_nonneg.mpr b) (by omega)
  push_cast at w
  linarith
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem height_inj (ht: 0 < t) (hs: 0 < s): Function.Injective (height t s):= by
  have coeff: ∀ i j: Fin 7,i < j→ small i≤ small j∧ large i≤ large j ∧
      0 < small j - small i + (large j - large i):= by decide +kernel
  have mono: StrictMono (height t s):= by
    intro i j ij
    obtain ⟨a,b,c⟩:= coeff i j ij
    have w:= sign_positive ht hs (sub_nonneg.mpr a) (sub_nonneg.mpr b) c
    push_cast at w
    unfold height
    linarith
  exact mono.injective
private def Levels (P: Row) (x t s: ℝ): Prop :=
  ∀ i: Fin 7,∃ p∈ P,p.1 - x= height t s i
theorem number (ht: 0 < t) (hs: 0 < s) (np: P.card=7) (h: Levels P x t s) :
    ∃ a: H→ Fin 7,Set.InjOn a ↑P∧ ∀ p∈ P,p.1 - x= height t s (a p):= by
  unfold Levels at h
  choose f m e using h
  have fi: Function.Injective f:= by
    intro i j u
    apply height_inj ht hs
    rw [← e,← e,u]
  have eq: univ.image f= P:= by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => m i)
    rw [card_image_of_injective _ fi,np,card_univ,Fintype.card_fin]
  have ex (p) (hp: p∈ P): ∃ i,f i= p:= by
    rw [← eq] at hp
    obtain ⟨i,_,hi⟩:= mem_image.mp hp
    exact ⟨i,hi⟩
  choose! a ha using ex
  refine ⟨a,?_,fun p hp => (congrArg (fun z: H => z.1-x) (ha p hp).symm).trans (e _)⟩
  intro p hp q hq v
  exact (ha p hp).symm.trans ((congrArg f v).trans (ha q hq))
theorem index_ap (ht: 0 < t) (hs: 0 < s) (offset: x+y+z=0)
    (np: P.card=7) (nq: Q.card=7) (nw: W.card=7)
    (a: Levels P x t s) (b: Levels Q y t s) (c: Levels W z t s) :
    Indexing P Q W ap:= by
  obtain ⟨i,ip,hi⟩:= number ht hs np a
  obtain ⟨j,jq,hj⟩:= number ht hs nq b
  obtain ⟨k,kw,hk⟩:= number ht hs nw c
  refine ⟨i,j,k,ip,jq,kw,?_⟩
  intro p hp q hq w hw law
  refine mem_filter.mpr ⟨mem_univ _,height_index (i:= i p) (j:= j q) (k:= k w) ht hs ?_⟩
  rw [← hi _ hp,← hj _ hq,← hk _ hw]
  have h:= congrArg Prod.fst law
  simp only [Prod.fst_add,Prod.fst_zero] at h
  linarith
end
end DisjointRows.Thin
namespace DisjointRows.Four
open Finset
open scoped Classical
noncomputable section
variable {A B C : Row}
private def rowParity (A: Row): ZMod 2:= ∑ p∈ A,p.2
private def normalise (A: Row) (p: H): H:= (p.1,p.2+rowParity A)
theorem normalise_inj (A: Row): Function.Injective (normalise A):= by
  intro p q e
  have h: p.2 + rowParity A= q.2 + rowParity A:= congrArg Prod.snd e
  have h₁:= congrArg Prod.fst e
  exact Prod.ext h₁ (add_right_cancel h)
theorem even (n: A.card=7): rowParity (A.image (normalise A))=0:= by
  change (∑ p∈ A.image (normalise A),p.2)=0
  rw [sum_image (normalise_inj A).injOn]
  change (∑ p∈ A,(p.2 + rowParity A))=0
  rw [sum_add_distrib,sum_const,n]
  exact (by decide: ∀ z: ZMod 2,z + 7 • z=0) (rowParity A)
theorem normalise_slot {u v w: H} (uv: u+v+w=0)
    (sum: (∑ p∈ A,p)+(∑ p∈ B,p)+(∑ p∈ C,p)=0) :
    normalise A u + normalise B v + normalise C w=0:= by
  have e:= congrArg Prod.snd sum
  simp only [Prod.snd_add,Prod.snd_zero,Prod.snd_sum] at e
  have k: rowParity A + rowParity B + rowParity C=0:= e
  have f:= congrArg Prod.snd uv
  simp only [Prod.snd_add,Prod.snd_zero] at f
  apply Prod.ext
  · have h₁:= congrArg Prod.fst uv
    exact h₁
  change u.2 + rowParity A + (v.2 + rowParity B) + (w.2 + rowParity C)=0
  calc
    _=(u.2 + v.2 + w.2) + (rowParity A + rowParity B + rowParity C):= by abel
    _=0:= by rw [f,k,add_zero]
end
end DisjointRows.Four
namespace DisjointRows.Thin
open Finset Four
open scoped Classical
noncomputable section
private def SignedLevels (P: Row) (x t: ℝ) (h: Fin 7→ ℤ) (b: Fin 7→ ZMod 2): Prop :=
  Function.Injective (fun i => (h i,b i)) ∧
    ∀ i,∃ p∈ P,p.1-x=(h i:ℝ)*t∧ (normalise P p).2= b i
private def signedTable (h j k: Fin 7→ ℤ) (b c d: Fin 7→ ZMod 2) (C: ℤ): Match :=
  univ.filter fun z => h z.1 + j z.2.1 + k z.2.2= C∧ b z.1 + c z.2.1 + d z.2.2=0
variable {P Q W : Row} {x y z t : ℝ} {h j k : Fin 7 → ℤ} {b c d : Fin 7 → ZMod 2}
theorem signed_number (ht: t≠0) (np: P.card=7) (s: SignedLevels P x t h b) :
    ∃ i: H→ Fin 7,Set.InjOn i ↑P ∧
      ∀ p∈ P,p.1-x=(h (i p):ℝ)*t∧ (normalise P p).2= b (i p):= by
  obtain ⟨inj,ex⟩:= s
  choose f m e l using ex
  have fi: Function.Injective f:= by
    intro i j u
    apply inj
    refine Prod.ext ?_ ?_
    · change h i= h j
      have v: (h i:ℝ)= h j:= mul_right_cancel₀ ht (by rw [← e,← e,u])
      exact_mod_cast v
    change b i= b j
    rw [← l,← l,u]
  have eq: univ.image f= P:= by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => m i)
    rw [card_image_of_injective _ fi,np,card_univ,Fintype.card_fin]
  have get (p) (hp: p∈ P): ∃ i,f i= p:= by
    rw [← eq] at hp
    obtain ⟨i,_,hi⟩:= mem_image.mp hp
    exact ⟨i,hi⟩
  choose! a ha using get
  refine ⟨a,?_,?_⟩
  · intro p hp q hq v
    exact (ha p hp).symm.trans ((congrArg f v).trans (ha q hq))
  intro p hp
  exact ⟨(congrArg (fun z: H => z.1-x) (ha p hp).symm).trans (e _),
    (congrArg (fun z: H => (normalise P z).2) (ha p hp).symm).trans (l _)⟩
theorem index_signed (ht: t≠0) {C: ℤ} (offset: x+y+z+(C:ℝ)*t=0)
    (np: P.card=7) (nq: Q.card=7) (nw: W.card=7)
    (sum: (∑ p∈ P,p) + (∑ q∈ Q,q) + (∑ w∈ W,w)=0)
    (sp: SignedLevels P x t h b) (sq: SignedLevels Q y t j c) (sw: SignedLevels W z t k d) :
    Indexing P Q W (signedTable h j k b c d C):= by
  obtain ⟨u,up,hu⟩:= signed_number ht np sp
  obtain ⟨v,vq,hv⟩:= signed_number ht nq sq
  obtain ⟨r,rw',hr⟩:= signed_number ht nw sw
  refine ⟨u,v,r,up,vq,rw',?_⟩
  intro p hp q hq w hw law
  obtain ⟨a1,a2⟩:= hu _ hp
  obtain ⟨b1,b2⟩:= hv _ hq
  obtain ⟨c1,c2⟩:= hr _ hw
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · change h (u p) + j (v q) + k (r w)= C
    have e:= congrArg Prod.fst law
    simp only [Prod.fst_add,Prod.fst_zero] at e
    have rel: (h (u p):ℝ) + j (v q) + k (r w)= C:= by
      apply mul_right_cancel₀ ht
      rw [add_mul,add_mul]
      linarith
    exact_mod_cast rel
  change b (u p) + c (v q) + d (r w)=0
  rw [← a2,← b2,← c2]
  exact congrArg Prod.snd (normalise_slot law sum)
end
end DisjointRows.Thin
namespace DisjointRows.Thin
open Finset
open scoped Classical
noncomputable section
theorem Packet.table_lb {table: Match} {g: Group} (h: Packet table g) :
    29≤ table.card:= by
  have sub: used g⊆ table :=
    biUnion_subset.mpr (fun l hl => (h.fit l hl).sub)
  have n:= card_le_card sub
  have k:= h.slots
  omega
private def biased: Fin 7→ ℤ:= ![-2,-1,-1,0,0,2,2]
private def biasedSign: Fin 7→ ZMod 2:= ![1,0,1,0,1,0,1]
private def shortTable:= signedTable biased biased biased biasedSign biasedSign biasedSign 0
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem short_card: shortTable.card=28:= by decide +kernel
theorem short_impossible (g: Group) (h: Packet shortTable g): False:= by
  have n:= h.table_lb
  rw [short_card] at n
  omega
end
end DisjointRows.Thin
end
section
namespace DisjointRows.Thin
private def ms0: List (List Cell):= [
  [(0,5,4),(1,3,5),(2,1,6),(3,6,0),(4,4,1),(5,2,2),(6,0,3)],
  [(0,3,6),(1,4,4),(2,6,1),(3,1,5),(4,5,0),(5,2,2),(6,0,3)],
  [(0,4,5),(1,2,6),(2,5,2),(3,6,0),(4,1,4),(5,3,1),(6,0,3)],
  [(0,4,5),(1,6,2),(2,1,6),(3,2,4),(4,5,0),(5,3,1),(6,0,3)],
  [(0,3,6),(1,6,2),(2,2,5),(3,5,1),(4,1,4),(5,4,0),(6,0,3)],
  [(0,5,4),(1,2,6),(2,6,1),(3,1,5),(4,3,2),(5,4,0),(6,0,3)],
  [(0,3,6),(1,5,3),(2,2,5),(3,6,0),(4,4,1),(5,0,4),(6,1,2)],
  [(0,4,5),(1,2,6),(2,6,1),(3,3,3),(4,5,0),(5,0,4),(6,1,2)],
  [(0,5,4),(1,2,6),(2,4,3),(3,6,0),(4,0,5),(5,3,1),(6,1,2)],
  [(0,6,3),(1,4,4),(2,2,5),(3,0,6),(4,5,0),(5,3,1),(6,1,2)],
  [(0,3,6),(1,5,3),(2,6,1),(3,2,4),(4,0,5),(5,4,0),(6,1,2)],
  [(0,5,4),(1,2,6),(2,6,1),(3,3,3),(4,0,5),(5,4,0),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,4),(3,5,1),(4,0,5),(5,4,0),(6,1,2)],
  [(0,5,4),(1,3,5),(2,6,1),(3,0,6),(4,2,3),(5,4,0),(6,1,2)],
  [(0,4,5),(1,5,3),(2,1,6),(3,6,0),(4,3,2),(5,0,4),(6,2,1)],
  [(0,3,6),(1,6,2),(2,4,3),(3,1,5),(4,5,0),(5,0,4),(6,2,1)],
  [(0,4,5),(1,6,2),(2,1,6),(3,3,3),(4,5,0),(5,0,4),(6,2,1)],
  [(0,6,3),(1,3,5),(2,1,6),(3,4,2),(4,5,0),(5,0,4),(6,2,1)],
  [(0,3,6),(1,4,4),(2,5,2),(3,6,0),(4,0,5),(5,1,3),(6,2,1)],
  [(0,4,5),(1,6,2),(2,3,4),(3,0,6),(4,5,0),(5,1,3),(6,2,1)],
  [(0,5,4),(1,6,2),(2,1,6),(3,3,3),(4,0,5),(5,4,0),(6,2,1)],
  [(0,6,3),(1,3,5),(2,5,2),(3,0,6),(4,1,4),(5,4,0),(6,2,1)],
  [(0,4,5),(1,6,2),(2,1,6),(3,5,1),(4,2,3),(5,0,4),(6,3,0)],
  [(0,6,3),(1,2,6),(2,5,2),(3,1,5),(4,4,1),(5,0,4),(6,3,0)],
  [(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)],
  [(0,5,4),(1,6,2),(2,2,5),(3,0,6),(4,4,1),(5,1,3),(6,3,0)],
  [(0,6,3),(1,4,4),(2,1,6),(3,5,1),(4,0,5),(5,2,2),(6,3,0)],
  [(0,4,5),(1,5,3),(2,6,1),(3,0,6),(4,1,4),(5,2,2),(6,3,0)]]
private def ms2: List (List Cell):= [
  [(0,5,5),(1,6,1),(2,2,6),(3,1,4),(4,4,0),(5,3,2),(6,0,3)],
  [(0,4,4),(1,1,6),(2,6,2),(3,2,5),(4,3,1),(5,5,0),(6,0,3)],
  [(0,6,3),(1,3,4),(2,2,6),(3,5,2),(4,4,0),(5,0,5),(6,1,1)],
  [(0,5,5),(1,3,4),(2,6,2),(3,0,6),(4,4,0),(5,2,3),(6,1,1)],
  [(0,5,5),(1,4,3),(2,2,6),(3,6,0),(4,0,4),(5,3,2),(6,1,1)],
  [(0,3,6),(1,4,3),(2,6,2),(3,2,5),(4,0,4),(5,5,0),(6,1,1)],
  [(0,4,4),(1,1,6),(2,5,3),(3,6,0),(4,3,1),(5,0,5),(6,2,2)],
  [(0,3,6),(1,6,1),(2,5,3),(3,1,4),(4,4,0),(5,0,5),(6,2,2)],
  [(0,6,3),(1,1,6),(2,3,5),(3,4,1),(4,0,4),(5,5,0),(6,2,2)],
  [(0,4,4),(1,6,1),(2,3,5),(3,0,6),(4,1,3),(5,5,0),(6,2,2)],
  [(0,4,4),(1,6,1),(2,2,6),(3,5,2),(4,1,3),(5,0,5),(6,3,0)],
  [(0,5,5),(1,1,6),(2,6,2),(3,4,1),(4,0,4),(5,2,3),(6,3,0)]]
private def ms3: List (List Cell):= [
  [(0,5,5),(1,6,2),(2,1,6),(3,2,4),(4,4,0),(5,3,1),(6,0,3)],
  [(0,4,4),(1,2,6),(2,6,1),(3,1,5),(4,3,2),(5,5,0),(6,0,3)],
  [(0,3,6),(1,5,3),(2,6,1),(3,2,4),(4,4,0),(5,0,5),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,4),(3,5,1),(4,4,0),(5,0,5),(6,1,2)],
  [(0,5,5),(1,2,6),(2,4,3),(3,6,0),(4,0,4),(5,3,1),(6,1,2)],
  [(0,4,4),(1,3,5),(2,6,1),(3,0,6),(4,2,3),(5,5,0),(6,1,2)],
  [(0,4,4),(1,5,3),(2,1,6),(3,6,0),(4,3,2),(5,0,5),(6,2,1)],
  [(0,5,5),(1,6,2),(2,3,4),(3,0,6),(4,4,0),(5,1,3),(6,2,1)],
  [(0,3,6),(1,6,2),(2,4,3),(3,1,5),(4,0,4),(5,5,0),(6,2,1)],
  [(0,6,3),(1,3,5),(2,1,6),(3,4,2),(4,0,4),(5,5,0),(6,2,1)],
  [(0,4,4),(1,6,2),(2,1,6),(3,5,1),(4,2,3),(5,0,5),(6,3,0)],
  [(0,5,5),(1,2,6),(2,6,1),(3,4,2),(4,0,4),(5,1,3),(6,3,0)]]
private def ms4: List (List Cell):= [
  [(0,4,5),(1,2,6),(2,6,1),(3,1,4),(4,5,0),(5,3,2),(6,0,3)],
  [(0,5,4),(1,6,2),(2,1,6),(3,2,5),(4,3,1),(5,4,0),(6,0,3)],
  [(0,4,5),(1,2,6),(2,5,3),(3,6,0),(4,3,1),(5,0,4),(6,1,2)],
  [(0,3,6),(1,4,3),(2,6,1),(3,2,5),(4,5,0),(5,0,4),(6,1,2)],
  [(0,4,5),(1,2,6),(2,6,1),(3,3,3),(4,5,0),(5,0,4),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,5),(3,4,1),(4,5,0),(5,0,4),(6,1,2)],
  [(0,4,5),(1,3,4),(2,6,1),(3,0,6),(4,5,0),(5,2,3),(6,1,2)],
  [(0,5,4),(1,2,6),(2,6,1),(3,3,3),(4,0,5),(5,4,0),(6,1,2)],
  [(0,4,5),(1,6,2),(2,1,6),(3,3,3),(4,5,0),(5,0,4),(6,2,1)],
  [(0,5,4),(1,4,3),(2,1,6),(3,6,0),(4,0,5),(5,3,2),(6,2,1)],
  [(0,3,6),(1,6,2),(2,5,3),(3,1,4),(4,0,5),(5,4,0),(6,2,1)],
  [(0,5,4),(1,6,2),(2,1,6),(3,3,3),(4,0,5),(5,4,0),(6,2,1)],
  [(0,6,3),(1,3,4),(2,1,6),(3,5,2),(4,0,5),(5,4,0),(6,2,1)],
  [(0,5,4),(1,6,2),(2,3,5),(3,0,6),(4,1,3),(5,4,0),(6,2,1)],
  [(0,4,5),(1,2,6),(2,6,1),(3,5,2),(4,1,3),(5,0,4),(6,3,0)],
  [(0,5,4),(1,6,2),(2,1,6),(3,4,1),(4,0,5),(5,2,3),(6,3,0)]]
private def ms5: List (List Cell):= [
  [(0,4,5),(1,1,6),(2,6,2),(3,2,4),(4,5,0),(5,3,1),(6,0,3)],
  [(0,5,4),(1,6,1),(2,2,6),(3,1,5),(4,3,2),(5,4,0),(6,0,3)],
  [(0,4,5),(1,5,3),(2,2,6),(3,6,0),(4,3,2),(5,0,4),(6,1,1)],
  [(0,6,3),(1,3,5),(2,2,6),(3,4,2),(4,5,0),(5,0,4),(6,1,1)],
  [(0,3,6),(1,5,3),(2,6,2),(3,2,4),(4,0,5),(5,4,0),(6,1,1)],
  [(0,5,4),(1,3,5),(2,6,2),(3,0,6),(4,2,3),(5,4,0),(6,1,1)],
  [(0,3,6),(1,6,1),(2,4,3),(3,1,5),(4,5,0),(5,0,4),(6,2,2)],
  [(0,4,5),(1,6,1),(2,3,4),(3,0,6),(4,5,0),(5,1,3),(6,2,2)],
  [(0,5,4),(1,1,6),(2,4,3),(3,6,0),(4,0,5),(5,3,1),(6,2,2)],
  [(0,6,3),(1,1,6),(2,3,4),(3,5,1),(4,0,5),(5,4,0),(6,2,2)],
  [(0,4,5),(1,1,6),(2,6,2),(3,5,1),(4,2,3),(5,0,4),(6,3,0)],
  [(0,5,4),(1,6,1),(2,2,6),(3,4,2),(4,0,5),(5,1,3),(6,3,0)]]
private def ms6: List (List Cell):= [
  [(0,4,5),(1,2,6),(2,5,2),(3,6,1),(4,1,4),(5,3,0),(6,0,3)],
  [(0,4,5),(1,6,2),(2,1,6),(3,2,4),(4,5,1),(5,3,0),(6,0,3)],
  [(0,3,6),(1,6,2),(2,2,5),(3,5,0),(4,1,4),(5,4,1),(6,0,3)],
  [(0,3,6),(1,1,5),(2,5,2),(3,2,4),(4,6,0),(5,4,1),(6,0,3)],
  [(0,5,4),(1,2,6),(2,4,3),(3,6,1),(4,0,5),(5,3,0),(6,1,2)],
  [(0,6,3),(1,4,4),(2,2,5),(3,0,6),(4,5,1),(5,3,0),(6,1,2)],
  [(0,6,3),(1,2,6),(2,3,4),(3,5,0),(4,0,5),(5,4,1),(6,1,2)],
  [(0,5,4),(1,3,3),(2,2,5),(3,0,6),(4,6,0),(5,4,1),(6,1,2)],
  [(0,4,5),(1,6,2),(2,1,6),(3,5,0),(4,2,3),(5,0,4),(6,3,1)],
  [(0,4,5),(1,2,6),(2,5,2),(3,1,3),(4,6,0),(5,0,4),(6,3,1)],
  [(0,6,3),(1,4,4),(2,1,6),(3,5,0),(4,0,5),(5,2,2),(6,3,1)],
  [(0,5,4),(1,1,5),(2,4,3),(3,0,6),(4,6,0),(5,2,2),(6,3,1)],
  [(0,3,6),(1,1,5),(2,5,2),(3,6,1),(4,2,3),(5,0,4),(6,4,0)],
  [(0,3,6),(1,6,2),(2,2,5),(3,1,3),(4,5,1),(5,0,4),(6,4,0)],
  [(0,5,4),(1,3,3),(2,1,6),(3,6,1),(4,0,5),(5,2,2),(6,4,0)],
  [(0,6,3),(1,1,5),(2,3,4),(3,0,6),(4,5,1),(5,2,2),(6,4,0)]]
end DisjointRows.Thin
end
section
section
namespace DisjointRows.Four
open Finset
open scoped Classical
noncomputable section
private def Median (A: Row) (m: ℝ): Prop :=
  4≤ (A.filter (fun p => p.1≤ m)).card∧ 4≤ (A.filter (fun p => m≤ p.1)).card
private structure Ends (A: Row) (l h: H): Prop where
  left: l∈ A
  right: h∈ A
  low: ∀ p∈ A,l.1≤ p.1
  high: ∀ p∈ A,p.1≤ h.1
private structure Band (A: Row) (m b a: ℝ): Prop where
  med: Median A m
  low: ∃ l∈ A,l.1= m-b
  high: ∃ h∈ A,h.1= m+a
  bound: ∀ p∈ A,m-b≤ p.1∧ p.1≤ m+a
variable {A B C : Row} {l h i j : H} {x y : ℝ}
theorem find_ends (n: A.card=7): ∃ l h,Ends A l h:= by
  have ne:= card_pos.mp (show 0 < A.card by omega)
  obtain ⟨l,hl,u⟩:= exists_min_image A Prod.fst ne
  obtain ⟨h,hh,v⟩:= exists_max_image A Prod.fst ne
  exact ⟨l,h,hl,hh,u,v⟩
theorem Median.le (a: Median A x) (b: Median A y) (n: A.card=7): x≤ y:= by
  by_contra! lt
  let S:= A.filter (fun p => x≤ p.1)
  let T:= A.filter (fun p => p.1≤ y)
  have d: Disjoint S T:= disjoint_left.mpr fun _ u v =>
    lt.not_ge ((mem_filter.mp u).2.trans (mem_filter.mp v).2)
  have s: 4≤ S.card:= a.2
  have t: 4≤ T.card:= b.1
  have k:= card_le_card (show S∪ T⊆ A from union_subset (filter_subset ..) (filter_subset ..))
  rw [card_union_of_disjoint d] at k
  omega
theorem Median.eq (a: Median A x) (b: Median A y) (n: A.card=7): x= y :=
  (a.le b n).antisymm (b.le a n)
theorem Median.inside (a: Median A x) (e: Ends A l h): l.1 < x∧ x < h.1:= by
  constructor
  · by_contra! out
    have sub: A.filter (fun p => p.1≤ x)⊆ A.filter (fun p => p.1= x):= by
      intro p hp
      obtain ⟨u,v⟩:= mem_filter.mp hp
      exact mem_filter.mpr ⟨u,v.antisymm (out.trans (e.low p u))⟩
    exact (by decide: ¬ 4≤ 2) (a.1.trans ((card_le_card sub).trans (fibre_cap A x)))
  by_contra! out
  have sub: A.filter (fun p => x≤ p.1)⊆ A.filter (fun p => p.1= x):= by
    intro p hp
    obtain ⟨u,v⟩:= mem_filter.mp hp
    exact mem_filter.mpr ⟨u,((e.high p u).trans out).antisymm v⟩
  exact (by decide: ¬ 4≤ 2) (a.2.trans ((card_le_card sub).trans (fibre_cap A x)))
theorem median_from_pair (ea: Ends A l h) (eb: Ends B i j)
    (ra: Rich A B C) (rb: Rich B A C): Median C (-(h.1+i.1)):= by
  constructor
  · refine (ra h ea.right).trans (card_le_card ?_)
    intro p hp
    obtain ⟨u,v⟩:= mem_filter.mp hp
    have w:= eb.low _ v
    simp only [Prod.fst_neg,Prod.fst_add] at w
    exact mem_filter.mpr ⟨u,by linarith⟩
  refine (rb i eb.left).trans (card_le_card ?_)
  intro p hp
  obtain ⟨u,v⟩:= mem_filter.mp hp
  have w:= ea.high _ v
  simp only [Prod.fst_neg,Prod.fst_add] at w
  exact mem_filter.mpr ⟨u,by linarith⟩
theorem Ends.band {a b: ℝ} (e: Ends A l h) (m: Median A x)
    (lb: l.1= x-b) (ha: h.1= x+a): Band A x b a:= by
  refine ⟨m,⟨l,e.left,lb⟩,⟨h,e.right,ha⟩,fun p hp => ?_⟩
  rw [← lb,← ha]
  exact ⟨e.low p hp,e.high p hp⟩
theorem common_band (na: A.card=7) (nb: B.card=7) (nc: C.card=7)
    (ra: Rich A B C) (rb: Rich B C A) (rc: Rich C A B) :
    ∃ x y z b a: ℝ,0 < b∧ 0 < a∧ x+y+z= b-a ∧
      Band A x b a∧ Band B y b a∧ Band C z b a:= by
  obtain ⟨l,h,ea⟩:= find_ends na
  obtain ⟨i,j,eb⟩:= find_ends nb
  obtain ⟨u,v,ec⟩:= find_ends nc
  have x:= median_from_pair eb ec rb rc.flip
  have y:= median_from_pair ec ea rc ra.flip
  have z:= median_from_pair ea eb ra rb.flip
  have tx:= x.eq (median_from_pair ec eb rc.flip rb) na
  have ty:= y.eq (median_from_pair ea ec ra.flip rc) nb
  have tz:= z.eq (median_from_pair eb ea rb.flip ra) nc
  obtain ⟨xl,xh⟩:= x.inside ea
  refine ⟨-(j.1+u.1),-(v.1+l.1),-(h.1+i.1),-(j.1+u.1)-l.1,h.1-(-(j.1+u.1)),
    sub_pos.mpr xl,sub_pos.mpr xh,by linarith,
    ea.band x (by ring) (by ring),eb.band y (by linarith) (by linarith),
    ec.band z (by linarith) (by linarith)⟩
theorem translated_sum {x y z b a: ℝ}
    (na: A.card=7) (nb: B.card=7) (nc: C.card=7)
    (line: x+y+z= b-a)
    (sum: (∑ p∈ A,p) + (∑ p∈ B,p) + (∑ p∈ C,p)=0) :
    (∑ p∈ A,(p.1-x)) + (∑ p∈ B,(p.1-y)) + (∑ p∈ C,(p.1-z))=7*(a-b):= by
  have e:= congrArg Prod.fst sum
  simp only [Prod.fst_add,Prod.fst_zero,Prod.fst_sum] at e
  simp only [sum_sub_distrib,sum_const,na,nb,nc,nsmul_eq_mul,Nat.cast_ofNat]
  linarith
end
end DisjointRows.Four
namespace DisjointRows.Four
open Finset
open scoped Classical
noncomputable section
variable {A B C : Row} {x y z b a : ℝ} {t : H}
private def upper (A: Row) (x: ℝ):= A.filter (fun p => x≤ p.1)
private def reflect (t p: H):= -(t+p)
theorem reflect_inj (t: H): Function.Injective (reflect t) :=
  fun _ _ e => add_left_cancel (neg_injective e)
end
end DisjointRows.Four
namespace DisjointRows.Four
open Finset
open scoped Classical
noncomputable section
variable {A B C : Row} {x y z r b a : ℝ}
private def complements (A B: Row) (r: ℝ) :=
  (A ×ˢ B).filter (fun p => p.1.1 + p.2.1=-r)
theorem eight_pairs (rc: Rich C A B) (d: Pair C r) :
    8≤ (complements A B r).card:= by
  let f:= fun t p: H => (-(t+p),p)
  let graph:= fun t => (fan t A B).image (f t)
  have bound (t: H) (ht: t∈ C): 4≤ (graph t).card:= by
    have inj: Function.Injective (f t):= fun _ _ e => congrArg Prod.snd e
    unfold graph
    rw [card_image_of_injective _ inj]
    exact rc t ht
  have sub (t: H) (eq: t.1= r): graph t⊆ complements A B r:= by
    intro p hp
    obtain ⟨q,hq,rfl⟩:= mem_image.mp hp
    obtain ⟨qb,aq⟩:= mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_product.mpr ⟨aq,qb⟩,?_⟩
    change (-(t+q)).1 + q.1=-r
    rw [Prod.fst_neg,Prod.fst_add,eq]
    ring
  obtain ⟨t,ht,u,hu,ne,h,k⟩:= d
  have dis: Disjoint (graph t) (graph u):= by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨s,_,es⟩:= mem_image.mp hp
    obtain ⟨q,_,eq⟩:= mem_image.mp hq
    have e:= es.trans eq.symm
    have g: s= q:= congrArg Prod.snd e
    subst q
    have m: -(t+s)=-(u+s):= congrArg Prod.fst e
    exact ne (add_right_cancel (neg_injective m))
  have n:= card_le_card (union_subset (sub t h) (sub u k))
  rw [card_union_of_disjoint dis] at n
  exact (Nat.add_le_add (bound t ht) (bound u hu)).trans n
end
end DisjointRows.Four
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
private structure D where
  X: Row
  f: H→ ℝ
  cap: ∀ r,(X.filter fun p => f p= r).card≤ 2
  size: X.card=7
namespace D
private def rev (A: D): D where
  X:= A.X
  f p:= -A.f p
  cap r:= by simpa only [neg_eq_iff_eq_neg] using A.cap (-r)
  size:= A.size
@[simp] lemma rr (A: D): A.rev.rev= A:= by
  cases A
  simp [rev]
private def part (A: D):= A.X.filter fun p => 0≤ A.f p
private def level (A: D) (r: ℝ):= A.X.filter fun p => A.f p= r
private def mid (A: D) (a: ℝ):= A.X.filter fun p => 0 < A.f p∧ A.f p < a
private def total (A: D):= ∑ p∈ A.X,A.f p
private def weight (A: D):= ∑ p∈ A.part,A.f p
private def cnt (A: D) (r: ℝ):= (A.level r).card
private def has (A: D) (r: ℝ):= ∃ p∈ A.X,A.f p= r
variable (A : D)
lemma lim (r: ℝ): A.cnt r≤ 2:= A.cap r
lemma pos (r: ℝ): 0 < A.cnt r↔ A.has r:= by
  simp [cnt,level,card_pos,Finset.Nonempty,has]
@[simp] lemma rev_cnt (r: ℝ): A.rev.cnt r= A.cnt (-r):= by
  simp [cnt,level,rev,neg_eq_iff_eq_neg]
@[simp] lemma rev_total: A.rev.total=-A.total:= by simp [total,rev]
lemma partition: A.part∪ A.rev.part= A.X∧ A.part∩ A.rev.part= A.level 0:= by
  constructor
  · ext p
    simp only [part,rev,mem_union,mem_filter,neg_nonneg]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total 0 (A.f p)).imp (fun t => ⟨h,t⟩) (fun t => ⟨h,t⟩)⟩
  ext p
  simp only [part,rev,level,mem_inter,mem_filter,neg_nonneg]
  exact ⟨fun h => ⟨h.1.1,h.2.2.antisymm h.1.2⟩,fun h =>
    ⟨⟨h.1,h.2.ge⟩,⟨h.1,h.2.le⟩⟩⟩
lemma split_size: A.part.card + A.rev.part.card=7 + A.cnt 0:= by
  rw [← card_union_add_card_inter,A.partition.1,A.partition.2,A.size]; rfl
lemma split_sum: A.total= A.weight - A.rev.weight:= by
  have h: (∑ p∈ A.part∪ A.rev.part,A.f p) + (∑ p∈ A.part∩ A.rev.part,A.f p)=(∑ p∈ A.part,A.f p) + (∑ p∈ A.rev.part,A.f p):= sum_union_inter
  rw [A.partition.1,A.partition.2,sum_eq_zero (s:= A.level 0) (f:= A.f)
    (fun _ p => (mem_filter.mp p).2),add_zero] at h
  unfold total weight
  rw [h]
  change _= _ - ∑ p∈ A.rev.part,-A.f p
  rw [sum_neg_distrib,sub_neg_eq_add]
end D
variable {A B C : D} {a b r : ℝ}
private structure Half (A: D) (a: ℝ): Prop where
  pos: 0 < a
  bound: ∀ p∈ A.X,A.f p≤ a
  att: A.has a
  four: 4≤ A.part.card
lemma Half.tip (u: Half A a): 0 < A.cnt a:= (A.pos a).mpr u.att
lemma Half.parts (u: Half A a) :
    A.part=(A.level 0∪ A.level a)∪ A.mid a ∧
    Disjoint (A.level 0) (A.level a)∧ Disjoint (A.level 0∪ A.level a) (A.mid a):= by
  have h:= u.pos
  simp only [D.part,D.level,D.mid,disjoint_left,Finset.ext_iff,mem_union,mem_filter]
  constructor
  · intro p
    have e:= u.bound p
    constructor
    · rintro ⟨m,l⟩
      rcases l.eq_or_lt with t|t
      · exact .inl (.inl ⟨m,t.symm⟩)
      rcases (e m).eq_or_lt with s|s
      · exact .inl (.inr ⟨m,s⟩)
      exact .inr ⟨m,t,s⟩
    rintro ((⟨m,g⟩|⟨m,g⟩)|⟨m,g,_⟩)
    · exact ⟨m,g.ge⟩
    · exact ⟨m,by linarith⟩
    exact ⟨m,g.le⟩
  constructor
  · rintro p ⟨_,e⟩ ⟨_,f⟩
    linarith
  rintro p (⟨_,e⟩|⟨_,e⟩) ⟨_,f,g⟩ <;> linarith
lemma Half.size (u: Half A a): A.part.card= A.cnt 0 + A.cnt a + (A.mid a).card:= by
  rw [u.parts.1,card_union_of_disjoint u.parts.2.2,card_union_of_disjoint u.parts.2.1]
  rfl
lemma Half.weight (u: Half A a) :
    A.weight= A.cnt a * a + ∑ p∈ A.mid a,A.f p:= by
  unfold D.weight
  rw [u.parts.1,sum_union u.parts.2.2,sum_union u.parts.2.1]
  have h (r: ℝ): ∑ p∈ A.level r,A.f p= A.cnt r * r:= by
    rw [sum_congr (s₁:= A.level r) (f:= A.f) rfl (g:= fun _ => r) (fun _ m => (mem_filter.mp m).2),
      sum_const,nsmul_eq_mul]
    rfl
  rw [h,h,mul_zero,zero_add]
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
private def pairs (A B: D) (r: ℝ) :=
  (A.X ×ˢ B.X).filter fun p => A.f p.1 + B.f p.2= r
private def Fan (A B: D) (r: ℝ): Prop :=
  ∃ S: Row,S⊆ A.X∧ 4≤ S.card∧ ∃ g: H→ H,Function.Injective g ∧
    ∀ p∈ S,g p∈ B.X∧ A.f p + B.f (g p)= r
private structure Good (A B C: D) (r: ℝ): Prop where
  single: ∀ t,C.has t→ Fan A B (r-t)
  double: ∀ t,C.cnt t=2→ 8≤ (pairs A B (r-t)).card
private structure Sys (A B C: D) (a b: ℝ): Prop where
  up: Half A a
  dn: Half A.rev b
  upB: Half B a
  dnB: Half B.rev b
  upC: Half C a
  dnC: Half C.rev b
  AB: Good A B C (a-b)
  BC: Good B C A (a-b)
  CA: Good C A B (a-b)
  BA: Good B A C (a-b)
  CB: Good C B A (a-b)
  AC: Good A C B (a-b)
  sum: A.total + B.total + C.total=7*(a-b)
lemma Sys.rot (s: Sys A B C a b): Sys B C A a b :=
  ⟨s.upB,s.dnB,s.upC,s.dnC,s.up,s.dn,s.BC,s.CA,s.AB,s.CB,s.AC,s.BA,by linarith [s.sum]⟩
lemma Sys.swap (s: Sys A B C a b): Sys B A C a b :=
  ⟨s.upB,s.dnB,s.up,s.dn,s.upC,s.dnC,s.BA,s.AC,s.CB,s.AB,s.CA,s.BC,by linarith [s.sum]⟩
lemma Good.rev (h: Good A B C (a-b)): Good A.rev B.rev C.rev (b-a):= by
  constructor
  · rintro t ⟨p,hp,e⟩
    change -C.f p= t at e
    obtain ⟨S,m,n,g,i,k⟩:= h.single (-t) ⟨p,hp,by linarith⟩
    refine ⟨S,m,n,g,i,fun q hq => ⟨(k q hq).1,?_⟩⟩
    change -A.f q + -B.f (g q)= _
    linarith [(k q hq).2]
  intro t e
  rw [D.rev_cnt] at e
  refine (h.double _ e).trans (card_le_card ?_)
  intro p hp
  obtain ⟨m,n⟩:= mem_filter.mp hp
  refine mem_filter.mpr ⟨m,?_⟩
  change -A.f p.1 + -B.f p.2= _
  linarith
lemma Sys.rev (s: Sys A B C a b): Sys A.rev B.rev C.rev b a:= by
  refine ⟨s.dn,by simpa using s.up,s.dnB,by simpa using s.upB,s.dnC,by simpa using s.upC,
    s.AB.rev,s.BC.rev,s.CA.rev,s.BA.rev,s.CB.rev,s.AC.rev,?_⟩
  simp only [D.rev_total]
  linarith [s.sum]
lemma Sys.fan (s: Sys A B C a b): Fan A B a:= by
  obtain ⟨p,m,e⟩:= s.dnC.att
  change -C.f p= b at e
  simpa only [show a-b-C.f p= a by linarith] using s.AB.single _ ⟨p,m,rfl⟩
lemma Sys.eight (s: Sys A B C a b) (h: C.rev.cnt b=2) :
    8≤ (pairs A B a).card:= by
  rw [D.rev_cnt] at h
  simpa only [show a-b- -b= a by ring] using s.AB.double _ h
lemma Sys.full (s: Sys A B C a b) (n: A.part.card=4) :
    ∃ g: H→ H,Function.Injective g∧ ∀ p∈ A.part,g p∈ B.part∧ A.f p + B.f (g p)= a:= by
  obtain ⟨S,m,k,g,i,t⟩:= s.fan
  have e: S= A.part:= by
    apply eq_of_subset_of_card_le _ (n.le.trans k)
    intro p hp
    obtain ⟨u,v⟩:= t p hp
    exact mem_filter.mpr ⟨m hp,by linarith [s.upB.bound _ u]⟩
  subst S
  refine ⟨g,i,fun p hp => ?_⟩
  obtain ⟨u,v⟩:= t p hp
  exact ⟨mem_filter.mpr ⟨u,by linarith [s.up.bound _ (mem_filter.mp hp).1]⟩,v⟩
lemma Sys.count (s: Sys A B C a b) (n: A.part.card=4) (hr: 0≤ r) :
    A.cnt r≤ B.cnt (a-r):= by
  obtain ⟨g,i,t⟩:= s.full n
  refine card_le_card_of_injOn g ?_ i.injOn
  intro p hp
  obtain ⟨u,v⟩:= mem_filter.mp hp
  obtain ⟨m,e⟩:= t p (mem_filter.mpr ⟨u,by linarith⟩)
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,by linarith⟩
lemma Sys.zero (s: Sys A B C a b) (n: A.part.card=4): A.cnt 0≤ B.cnt a:= by
  simpa using s.count n le_rfl
lemma Sys.edge (s: Sys A B C a b) (n: A.part.card=4): A.cnt a≤ B.cnt 0:= by
  simpa using s.count n s.up.pos.le
lemma Sys.both (s: Sys A B C a b) (n: A.part.card=4) (k: B.part.card=4) :
    A.weight + B.weight=4*a:= by
  obtain ⟨g,i,t⟩:= s.full n
  have e: A.part.image g= B.part:= by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp => (t p hp).1)
    rw [card_image_of_injective _ i,n,k]
  unfold D.weight
  rw [← e,sum_image i.injOn,← sum_add_distrib,
    sum_congr (s₁:= A.part) (f:= fun p => A.f p + B.f (g p)) rfl (g:= fun _ => a) (fun p hp => (t p hp).2),sum_const,n]
  norm_num
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
private def row (X: Row) (x: ℝ) (n: X.card=7): D where
  X:= X
  f p:= p.1-x
  size:= n
  cap r:= by
    refine (card_le_card ?_).trans (fibre_cap X (r+x))
    intro p hp
    obtain ⟨m,e⟩:= mem_filter.mp hp
    exact mem_filter.mpr ⟨m,by linarith⟩
variable {X Y Z : Row} {x y z a b : ℝ} {nx : X.card=7} {ny : Y.card=7} {nz : Z.card=7}
lemma band_row (h: Band X x b a) (ha: 0<a) (hb: 0<b) :
    Half (row X x nx) a∧ Half (row X x nx).rev b:= by
  obtain ⟨p,mp,hp⟩:= h.high
  obtain ⟨q,mq,hq⟩:= h.low
  refine ⟨⟨ha,fun t mt => ?_,⟨p,mp,?_⟩,?_⟩,⟨hb,fun t mt => ?_,⟨q,mq,?_⟩,?_⟩⟩
  · change t.1-x≤ a
    linarith [(h.bound t mt).2]
  · change p.1-x= a
    linarith
  · refine h.med.2.trans (card_le_card ?_)
    intro t ht
    obtain ⟨m,e⟩:= mem_filter.mp ht
    exact mem_filter.mpr ⟨m,sub_nonneg.mpr e⟩
  · change -(t.1-x)≤ b
    linarith [(h.bound t mt).1]
  · change -(q.1-x)= b
    linarith
  refine h.med.1.trans (card_le_card ?_)
  intro t ht
  obtain ⟨m,e⟩:= mem_filter.mp ht
  exact mem_filter.mpr ⟨m,neg_nonneg.mpr (sub_nonpos.mpr e)⟩
lemma good_row (h: Rich Z X Y) (e: x+y+z= b-a) :
    Good (row X x nx) (row Y y ny) (row Z z nz) (a-b):= by
  constructor
  · rintro t ⟨p,m,f⟩
    change p.1-z= t at f
    refine ⟨fan p Y X,filter_subset ..,h.flip p m,reflect p,reflect_inj p,?_⟩
    intro q hq
    refine ⟨(mem_filter.mp hq).2,?_⟩
    change q.1-x + ((-(p+q)).1-y)= _
    rw [Prod.fst_neg,Prod.fst_add]
    linarith
  intro t n
  obtain ⟨p,mp,q,mq,ne⟩:= one_lt_card.mp
    (show 1 < ((row Z z nz).level t).card by change 1 < (row Z z nz).cnt t; omega)
  obtain ⟨u,i⟩:= mem_filter.mp mp
  obtain ⟨v,j⟩:= mem_filter.mp mq
  change p.1-z= t at i
  change q.1-z= t at j
  have d: Pair Z (t+z):= ⟨p,u,q,v,ne,by linarith,by linarith⟩
  refine (eight_pairs h d).trans (card_le_card ?_)
  intro w hw
  obtain ⟨m,f⟩:= mem_filter.mp hw
  refine mem_filter.mpr ⟨m,?_⟩
  change w.1.1-x + (w.2.1-y)= _
  linarith
theorem system (nx: X.card=7) (ny: Y.card=7) (nz: Z.card=7)
    (ra: Rich X Y Z) (rb: Rich Y Z X) (rc: Rich Z X Y)
    (sum: (∑ p∈ X,p) + (∑ p∈ Y,p) + (∑ p∈ Z,p)=0) :
    ∃ x y z a b: ℝ,x+y+z= b-a∧ Sys (row X x nx) (row Y y ny) (row Z z nz) a b:= by
  obtain ⟨x,y,z,b,a,hb,ha,e,u,v,w⟩:= common_band nx ny nz ra rb rc
  obtain ⟨ua,ub⟩:= band_row (nx:= nx) u ha hb
  obtain ⟨va,vb⟩:= band_row (nx:= ny) v ha hb
  obtain ⟨wa,wb⟩:= band_row (nx:= nz) w ha hb
  exact ⟨x,y,z,a,b,e,ua,ub,va,vb,wa,wb,good_row rc e,good_row ra (by linarith),
    good_row rb (by linarith),good_row rc.flip (by linarith),good_row ra.flip (by linarith),
    good_row rb.flip (by linarith),translated_sum nx ny nz e sum⟩
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
lemma Fan.budget (h: Fan A B r) (P Q: Row)
    (sub: ∀ p∈ A.X,∀ q∈ B.X,A.f p + B.f q= r→ p∈ P∨ q∈ Q) :
    4≤ P.card + Q.card:= by
  obtain ⟨S,m,n,g,i,t⟩:= h
  have k: (S \ P).image g⊆ Q:= by
    intro y hy
    obtain ⟨p,hp,rfl⟩:= mem_image.mp hy
    obtain ⟨u,v⟩:= mem_sdiff.mp hp
    exact (sub p (m u) _ (t _ u).1 (t _ u).2).resolve_left v
  have z:= card_le_card k
  rw [card_image_of_injective _ i] at z
  have w:= card_le_card (show S⊆ P∪(S \ P) from by
    intro p hp
    by_cases e: p∈ P
    · exact mem_union.mpr (.inl e)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hp,e⟩)))
  exact n.trans (w.trans ((card_union_le ..).trans (Nat.add_le_add_left z _)))
lemma Sys.same (s: Sys A B C a b) (na: A.part.card=4) (nb: B.part.card=4)
    (nc: C.part.card=4) (hr: 0≤ r) (ur: r≤ a): A.cnt r= B.cnt r:= by
  have e:= s.rot.rot.count nc (sub_nonneg.mpr ur)
  have f:= s.rot.swap.count nc (sub_nonneg.mpr ur)
  rw [sub_sub_cancel] at e f
  exact le_antisymm ((s.rot.rot.swap.count na hr).trans f) ((s.rot.count nb hr).trans e)
lemma Sys.half_weight (s: Sys A B C a b) (na: A.part.card=4) (nb: B.part.card=4)
    (nc: C.part.card=4): A.weight=2*a:= by
  linarith [s.both na nb,s.rot.both nb nc,s.rot.rot.both nc na]
lemma Sys.flat (s: Sys A B C a b) (n: A.cnt 0=1) :
    A.part.card=4∧ A.rev.part.card=4:= by
  have:= A.split_size
  have:= s.up.four
  have:= s.dn.four
  omega
private structure Twin (A: D) (a t: ℝ): Prop where
  base: Half A a
  single: A.cnt 0=1
  last: A.cnt a=1
  pos: 0<t
  small: t≤ a-t
  hit: A.has t
  hit': A.has (a-t)
  cover: ∀ p∈ A.X,0≤ A.f p →
    A.f p=0∨ A.f p= t∨ A.f p= a-t∨ A.f p= a
  once: t < a-t→ A.cnt t=1
lemma twin (u: Half A a) (n: A.part.card=4) (z: A.cnt 0=1)
    (l: A.cnt a=1) (w: A.weight=2*a) :
    ∃ t,Twin A a t:= by
  have sz:= u.size
  obtain ⟨p,q,d,e⟩:= card_eq_two.mp (show (A.mid a).card=2 by omega)
  have hp: p∈ A.mid a:= by rw [e]; simp
  have hq: q∈ A.mid a:= by rw [e]; simp
  obtain ⟨m,x,y⟩:= mem_filter.mp hp
  obtain ⟨k,v,j⟩:= mem_filter.mp hq
  rw [u.weight,l,e,sum_pair d,Nat.cast_one,one_mul] at w
  have both (r: H) (hr: r∈ A.X) (g: 0≤ A.f r) :
      A.f r=0∨ A.f r= A.f p∨ A.f r= A.f q∨ A.f r= a:= by
    have h: r∈ A.part:= mem_filter.mpr ⟨hr,g⟩
    rw [u.parts.1,e] at h
    simp only [D.level,mem_union,mem_filter,mem_insert,mem_singleton] at h
    rcases h with ((⟨_,t⟩|⟨_,t⟩)|rfl|rfl)
    · exact .inl t
    · exact .inr (.inr (.inr t))
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inl rfl))
  have one (r s: H) (hr: r∈ A.X) (pr: 0 < A.f r) (sr: A.f r < a)
      (eq: A.mid a={r,s}) (diff: A.f r≠ A.f s): A.cnt (A.f r)=1:= by
    apply card_eq_one.mpr
    refine ⟨r,?_⟩
    ext t
    simp only [D.level,mem_filter,mem_singleton]
    constructor
    · rintro ⟨m₁,e₁⟩
      have ht: t∈ A.mid a:= mem_filter.mpr ⟨m₁,by rw [e₁];exact ⟨pr,sr⟩⟩
      rw [eq,mem_insert,mem_singleton] at ht
      exact ht.resolve_right (fun t₁ => diff (e₁.symm.trans (congrArg A.f t₁)))
    rintro rfl
    exact ⟨hr,rfl⟩
  rcases le_total (A.f p) (A.f q) with f|f
  · have g: a-A.f p= A.f q:= by linarith
    refine ⟨A.f p,u,z,l,x,by linarith,⟨p,m,rfl⟩,⟨q,k,g.symm⟩,?_,?_⟩
    · rw [g];exact both
    rw [g];exact fun h => one p q m x y e h.ne
  have g: a-A.f q= A.f p:= by linarith
  refine ⟨A.f q,u,z,l,v,by linarith,⟨q,k,rfl⟩,⟨p,m,g.symm⟩,?_,?_⟩
  · rw [g]
    intro r hr hg
    have:= both r hr hg
    tauto
  rw [g];exact fun h => one q p k v j (by rw [e,pair_comm]) h.ne
lemma Twin.unique {t u: ℝ} (h: Twin A a t) (j: Twin B a u)
    (eq: ∀ r: ℝ,0≤ r→ r≤ a→ A.cnt r= B.cnt r): t= u:= by
  have i:= (A.pos t).mpr h.hit
  have k:= (B.pos u).mpr j.hit
  have p:= h.pos
  have q:= j.pos
  have m:= h.small
  have n:= j.small
  rw [eq t p.le (by linarith)] at i
  rw [← eq u q.le (by linarith)] at k
  obtain ⟨r,hr,g⟩:= (B.pos t).mp i
  obtain ⟨s,hs,f⟩:= (A.pos u).mp k
  rcases j.cover r hr (by linarith) with e|e|e|e <;>
    rcases h.cover s hs (by linarith) with d|d|d|d <;> linarith
lemma Sys.together (s: Sys A B C a b) (x: A.cnt 0=1) (y: B.cnt 0=1) (z: C.cnt 0=1) :
    ∃ t,Twin A a t∧ Twin B a t∧ Twin C a t:= by
  have i:= (s.flat x).1
  have j:= (s.rot.flat y).1
  have k:= (s.rot.rot.flat z).1
  have u: A.cnt a=1:= by have:= s.edge i; have:= s.up.tip; omega
  have v: B.cnt a=1:= by have:= s.rot.edge j; have:= s.upB.tip; omega
  have w: C.cnt a=1:= by have:= s.rot.rot.edge k; have:= s.upC.tip; omega
  obtain ⟨t,p⟩:= twin s.up i x u (s.half_weight i j k)
  obtain ⟨r,q⟩:= twin s.upB j y v (s.rot.half_weight j k i)
  obtain ⟨l,h⟩:= twin s.upC k z w (s.rot.rot.half_weight k i j)
  have e:= p.unique q (fun _ => s.same i j k)
  have f:= q.unique h (fun _ => s.rot.same j k i)
  subst r l
  exact ⟨t,p,q,h⟩
lemma Twin.values {t u: ℝ} (h: Twin A a t) (j: Twin A.rev a u)
    (p: H) (hp: p∈ A.X) (e: A.f p≠ a) :
    A.f p≤ -u∨ A.f p=0∨ A.f p= t∨ A.f p= a-t:= by
  rcases le_total 0 (A.f p) with m|m
  · rcases h.cover p hp m with f|f|f|f <;> tauto
  have n: 0≤ A.rev.f p:= neg_nonneg.mpr m
  have k:= j.cover p hp n
  change -A.f p=0∨ -A.f p= u∨ -A.f p= a-u∨ -A.f p= a at k
  rcases k with f|f|f|f
  · exact .inr (.inl (by linarith))
  all_goals exact .inl (by linarith [j.pos,j.small])
lemma Twin.align {t u: ℝ} (h: Twin A a t) (j: Twin A.rev a u)
    (k: Twin B a t) (l: Twin B.rev a u) (g: Fan A B (a-u)) :
    t= u:= by
  by_contra ne
  have p:= h.pos
  have q:= j.pos
  have m:= h.small
  have n:= j.small
  by_cases e: 2*t= a-u
  · have d: t < a-t:= by linarith
    have bound:= g.budget (A.level a∪ A.level t) (B.level a) (by
      intro x hx y hy f
      by_cases ex: A.f x= a
      · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hx,ex⟩)))
      by_cases ey: B.f y= a
      · exact .inr (mem_filter.mpr ⟨hy,ey⟩)
      refine .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hx,?_⟩)))
      have w:= lt_of_le_of_ne (h.base.bound x hx) ex
      have v:= lt_of_le_of_ne (k.base.bound y hy) ey
      rcases h.values j x hx ex with i|i|i|i <;>
        rcases k.values l y hy ey with r|r|r|r <;> first | linarith | exact (ne (by linarith)).elim)
    have b:= bound.trans (Nat.add_le_add_right (card_union_le ..) _)
    change 4≤ A.cnt a + A.cnt t + B.cnt a at b
    rw [h.last,h.once d,k.last] at b
    omega
  have bound:= g.budget (A.level a) (B.level a) (by
    intro x hx y hy f
    by_cases ex: A.f x= a
    · exact .inl (mem_filter.mpr ⟨hx,ex⟩)
    by_cases ey: B.f y= a
    · exact .inr (mem_filter.mpr ⟨hy,ey⟩)
    have w:= lt_of_le_of_ne (h.base.bound x hx) ex
    have v:= lt_of_le_of_ne (k.base.bound y hy) ey
    exfalso
    rcases h.values j x hx ex with i|i|i|i <;>
      rcases k.values l y hy ey with r|r|r|r <;> first | linarith | exact (ne (by linarith)).elim | exact (e (by linarith)).elim)
  change 4≤ A.cnt a + B.cnt a at bound
  rw [h.last,k.last] at bound
  omega
private def Sym (A: D) (a t: ℝ): Prop:= Twin A a t∧ Twin A.rev a t
theorem Sys.symmetric (s: Sys A B C a b) (x: A.cnt 0=1) (y: B.cnt 0=1) (z: C.cnt 0=1) :
    a= b∧ ∃ t,Sym A a t∧ Sym B a t∧ Sym C a t:= by
  obtain ⟨i,i'⟩:= s.flat x
  obtain ⟨j,j'⟩:= s.rot.flat y
  obtain ⟨k,k'⟩:= s.rot.rot.flat z
  have e: a= b:= by
    have t:= s.sum
    rw [A.split_sum,B.split_sum,C.split_sum,
      s.half_weight i j k,s.rot.half_weight j k i,s.rot.rot.half_weight k i j,
      s.rev.half_weight i' j' k',s.rev.rot.half_weight j' k' i',s.rev.rot.rot.half_weight k' i' j'] at t
    linarith
  subst b
  obtain ⟨t,p,q,w⟩:= s.together x y z
  obtain ⟨u,p',q',w'⟩:= s.rev.together (by simpa using x) (by simpa using y) (by simpa using z)
  obtain ⟨r,hr,er⟩:= w'.hit'
  change -C.f r= a-u at er
  have g:= s.AB.single (C.f r) ⟨r,hr,rfl⟩
  rw [show a-a-C.f r= a-u by linarith] at g
  have d:= p.align p' q q' g
  subst u
  exact ⟨rfl,t,⟨p,p'⟩,⟨q,q'⟩,⟨w,w'⟩⟩
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
private def block (A B: D) (a: ℝ) :=
  (A.level 0 ×ˢ B.level a)∪(A.level a ×ˢ B.level 0)∪(A.mid a ×ˢ B.mid a)
lemma block_sub (u: Half A a) (v: Half B a): pairs A B a⊆ block A B a:= by
  intro p hp
  obtain ⟨m,e⟩:= mem_filter.mp hp
  obtain ⟨x,y⟩:= mem_product.mp m
  have l:= u.bound _ x
  have h:= v.bound _ y
  by_cases i: A.f p.1=0
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_product.mpr
      ⟨mem_filter.mpr ⟨x,i⟩,mem_filter.mpr ⟨y,by linarith⟩⟩))))
  by_cases j: B.f p.2=0
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_product.mpr
      ⟨mem_filter.mpr ⟨x,by linarith⟩,mem_filter.mpr ⟨y,j⟩⟩))))
  have m₁: 0 < A.f p.1:= lt_of_le_of_ne (by linarith) (Ne.symm i)
  have m₂: 0 < B.f p.2:= lt_of_le_of_ne (by linarith) (Ne.symm j)
  exact mem_union.mpr (.inr (mem_product.mpr
    ⟨mem_filter.mpr ⟨x,by constructor <;> linarith⟩,
     mem_filter.mpr ⟨y,by constructor <;> linarith⟩⟩))
private def budget (A B: D) (a: ℝ):= A.cnt 0 * B.cnt a + A.cnt a * B.cnt 0 +
  (A.mid a).card * (B.mid a).card
lemma block_card (A B: D) (a: ℝ): (block A B a).card≤ budget A B a:= by
  unfold block
  refine (card_union_le ..).trans ?_
  refine (Nat.add_le_add_right (card_union_le ..) _).trans ?_
  rw [card_product,card_product,card_product]
  exact le_rfl
lemma Sys.cap (s: Sys A B C a b) (d: C.rev.cnt b=2): 8≤ budget A B a :=
  (s.eight d).trans ((card_le_card (block_sub s.up s.upB)).trans (block_card ..))
lemma Sys.tight (s: Sys A B C a b) (d: C.rev.cnt b=2) (e: budget A B a≤ 8) :
    ∀ p∈ A.mid a,∀ q∈ B.mid a,A.f p + B.f q= a:= by
  have h:= eq_of_subset_of_card_le (block_sub s.up s.upB)
    ((block_card ..).trans (e.trans (s.eight d)))
  intro p hp q hq
  have m: (p,q)∈ block A B a:= mem_union.mpr (.inr (mem_product.mpr ⟨hp,hq⟩))
  rw [← h] at m
  exact (mem_filter.mp m).2
private structure Light (A: D): Prop where
  four: A.part.card=4
  two: A.cnt 0=2
lemma Light.five (h: Light A): A.rev.part.card=5:= by
  have:= h.four
  have:= h.two
  have:= A.split_size
  omega
lemma Light.rev (h: Light A.rev): A.part.card=5∧ A.cnt 0=2:= by
  exact ⟨by simpa using h.five,by simpa using h.two⟩
lemma Sys.force (s: Sys A B C a b) (i: Light A): B.cnt a=2:= by
  have:= s.zero i.four
  have:= i.two
  have:= B.lim a
  omega
lemma Sys.mixed (s: Sys A B C a b) (i: Light A.rev) (j: Light B)
    (k: C.cnt 0=1): False:= by
  have x:= s.swap.force j
  have y:= s.rev.force i
  have z:= s.rot.force j
  have n:= (s.rot.rot.flat k).1
  obtain ⟨l,m⟩:= i.rev
  have h: (A.mid a).card=1:= by have:= s.up.size; omega
  have g: (C.mid a).card=1:= by have:= s.upC.size; omega
  have c:= s.rot.rot.swap.cap y
  unfold budget at c
  rw [x,z,k,m,h,g] at c
  omega
lemma Sys.mix_tip (s: Sys A B C a b) (i: Light A.rev) (j: Light B)
    (_k: Light C): A.rev.cnt b=2:= by
  have x:= s.rev.force i
  have y:= s.rot.force j
  have h:= i.four
  have g:= i.two
  have e: B.rev.cnt 0=2:= by simpa using j.two
  have l:= j.five
  have u:= s.dn.tip
  have v:= A.rev.lim b
  by_contra ne
  have z: A.rev.cnt b=1:= by omega
  have r: (A.rev.mid b).card=1:= by have:= s.dn.size; omega
  have t: (B.rev.mid b).card=1:= by have:= s.dnB.size; omega
  have c:= s.rev.cap (by simpa using y)
  unfold budget at c
  rw [x,z,g,e,r,t] at c
  omega
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
private structure Shape (A: D) (a b t: ℝ): Prop where
  light: Light A.rev
  hi: Half A a
  lo: Half A.rev b
  bot: A.rev.cnt b=2
  pos: 0<t
  small: t<a
  mem: A.has t
  flat: ∀ p∈ A.mid a,A.f p= t
variable {t u v : ℝ}
lemma Shape.size (h: Shape A a b t): A.cnt a + (A.mid a).card=3:= by
  obtain ⟨i,j⟩:= h.light.rev
  have:= h.hi.size
  omega
lemma Shape.sum (h: Shape A a b t) :
    A.total= A.cnt a * a + (A.mid a).card * t - 2*b:= by
  have i:= h.light.four
  have j:= h.light.two
  have k:= h.bot
  have e: A.rev.mid b=∅:= card_eq_zero.mp (by have:= h.lo.size; omega)
  have m: ∑ p∈ A.mid a,A.f p=(A.mid a).card * t:= by
    calc
      _=∑ _p∈ A.mid a,t:= sum_congr rfl h.flat
      _= _:= by rw [sum_const,nsmul_eq_mul]
  rw [A.split_sum,h.hi.weight,h.lo.weight,k,e,sum_empty,m]
  norm_num
lemma Shape.sum_two (h: Shape A a b t) (d: A.cnt a=2): A.total=2*a+t-2*b:= by
  have e: (A.mid a).card=1:= by have:= h.size;omega
  rw [h.sum,e,d]
  norm_num
lemma Shape.sum_one (h: Shape A a b t) (d: A.cnt a=1): A.total= a+2*t-2*b:= by
  have e: (A.mid a).card=2:= by have:= h.size;omega
  rw [h.sum,e,d]
  norm_num
lemma Shape.cover (h: Shape A a b t) (p: H) (hp: p∈ A.X) :
    A.f p=0∨ A.f p= t∨ A.f p= a∨ A.f p= -b:= by
  rcases lt_trichotomy (A.f p) 0 with n|n|n
  · have i:= h.light.four
    have j:= h.light.two
    have k:= h.bot
    have e: A.rev.mid b=∅:= card_eq_zero.mp (by have:= h.lo.size; omega)
    have g:= h.lo.bound p hp
    change -A.f p≤ b at g
    rcases g.eq_or_lt with l|l
    · exact .inr (.inr (.inr (by linarith)))
    have m: p∈ A.rev.mid b:= mem_filter.mpr ⟨hp,neg_pos.mpr n,l⟩
    rw [e] at m
    exact (notMem_empty p m).elim
  · exact .inl n
  rcases (h.hi.bound p hp).eq_or_lt with i|i
  · exact .inr (.inr (.inl i))
  exact .inr (.inl (h.flat p (mem_filter.mpr ⟨hp,n,i⟩)))
lemma Shape.back (h: Shape A.rev b a t) (p: H) (hp: p∈ A.X) :
    A.f p=0∨ A.f p= -t∨ A.f p= -b∨ A.f p= a:= by
  have e:= h.cover p hp
  change -A.f p=0∨ -A.f p= t∨ -A.f p= b∨ -A.f p= -a at e
  rcases e with x|x|x|x
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inl (by linarith)))
  exact .inr (.inr (.inr (by linarith)))
lemma Shape.count (h: Shape A a b t): A.cnt t=(A.mid a).card:= by
  have e: A.level t= A.mid a:= by
    ext p
    constructor
    · intro hp
      obtain ⟨m,f⟩:= mem_filter.mp hp
      exact mem_filter.mpr ⟨m,by rw [f];exact ⟨h.pos,h.small⟩⟩
    intro hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h.flat p hp⟩
  unfold D.cnt
  rw [e]
lemma shape_two (i: Light A.rev) (h: Half A a) (k: Half A.rev b)
    (l: A.rev.cnt b=2) (m: A.cnt a=2): ∃ t,Shape A a b t:= by
  obtain ⟨x,y⟩:= i.rev
  obtain ⟨p,e⟩:= card_eq_one.mp (show (A.mid a).card=1 by have:= h.size;omega)
  have hp: p∈ A.mid a:= by rw [e];simp
  obtain ⟨g,u,v⟩:= mem_filter.mp hp
  refine ⟨A.f p,i,h,k,l,u,v,⟨p,g,rfl⟩,?_⟩
  intro q hq
  rw [e,mem_singleton] at hq
  rw [hq]
lemma Shape.exclude (h: Shape A a b t) (d: A.cnt a=2) (f: Fan A B r)
    (k: ∀ p∈ A.X,∀ q∈ B.X,A.f p + B.f q= r→ A.f p=0∨ A.f p= t): False:= by
  have c:= f.budget (A.level 0∪ A.level t) ∅ (by
    intro p hp q hq e
    exact .inl (mem_union.mpr ((k p hp q hq e).imp
      (fun l => mem_filter.mpr ⟨hp,l⟩) (fun l => mem_filter.mpr ⟨hp,l⟩))))
  rw [card_empty,add_zero] at c
  have l:= c.trans (card_union_le ..)
  change 4≤ A.cnt 0 + A.cnt t at l
  rw [h.light.rev.2,h.count] at l
  have:= h.size
  omega
lemma Sys.no_mix (s: Sys A B C a b) (i: Light A.rev) (j: Light B)
    (k: Light C): False:= by
  have da:= s.swap.force j
  have db:= s.rev.force i
  have dc:= s.rot.rot.swap.rev.force i
  obtain ⟨t,h⟩:= shape_two i s.up s.dn (s.mix_tip i j k) da
  obtain ⟨u,g⟩:= shape_two (A:= B.rev) (by simpa using j) s.dnB
    (by simpa using s.upB) (by simpa using s.rot.swap.force k) db
  obtain ⟨v,f⟩:= shape_two (A:= C.rev) (by simpa using k) s.dnC
    (by simpa using s.upC) (by simpa using s.rot.force j) dc
  have l:= g.sum_two db
  have m:= f.sum_two dc
  rw [D.rev_total] at l m
  have e: t-u-v= a-b:= by linarith [s.sum,h.sum_two da]
  obtain ⟨w,hw,ew⟩:= g.mem
  change -B.f w= u at ew
  have z:= s.AC.single (B.f w) ⟨w,hw,rfl⟩
  rw [show a-b-B.f w= t-v by linarith] at z
  apply h.exclude da z
  intro p hp q hq eq
  rcases h.cover p hp with x|x|x|x
  · exact .inl x
  · exact .inr x
  all_goals
    exfalso
    rcases f.back q hq with y|y|y|y <;> linarith [h.pos,h.small,g.pos,f.pos,f.small]
lemma Sys.no_three (s: Sys A B C a b) (i: Light A.rev) (j: Light B.rev)
    (k: Light C.rev) (da: A.cnt a=2) (db: B.cnt a=2) (dc: C.cnt a=2): False:= by
  obtain ⟨t,h⟩:= shape_two i s.up s.dn (s.rev.swap.force j) da
  obtain ⟨u,g⟩:= shape_two j s.upB s.dnB (s.rev.force i) db
  obtain ⟨v,f⟩:= shape_two k s.upC s.dnC (s.rev.rot.force j) dc
  have e: t+u+v= a-b:= by linarith [s.sum,h.sum_two da,g.sum_two db,f.sum_two dc]
  have z:= s.AB.single _ f.mem
  rw [show a-b-v= t+u by linarith] at z
  apply h.exclude da z
  intro p hp q hq eq
  rcases h.cover p hp with x|x|x|x
  · exact .inl x
  · exact .inr x
  all_goals
    exfalso
    rcases g.cover q hq with y|y|y|y <;> linarith [h.pos,h.small,g.pos,g.small,f.pos,s.dn.pos]
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
lemma Sys.inside (s: Sys A B C a b) (i: Light A.rev): (A.mid a).Nonempty:= by
  obtain ⟨x,y⟩:= i.rev
  have:= s.up.size
  have:= A.lim a
  exact card_pos.mp (by omega)
lemma Sys.complete (s: Sys A B C a b) (i: Light A.rev) (j: Light B.rev)
    (d: C.rev.cnt b=2) (x: A.cnt a=1) :
    ∀ p∈ A.mid a,∀ q∈ B.mid a,A.f p + B.f q= a:= by
  obtain ⟨l,m⟩:= i.rev
  obtain ⟨h,n⟩:= j.rev
  have g:= s.up.size
  have t:= s.upB.size
  apply s.tight d
  unfold budget
  have e: (A.mid a).card=2:= by omega
  rw [x,m,n,e]
  omega
lemma Sys.biased (s: Sys A B C a b) (i: Light A.rev) (j: Light B.rev)
    (k: Light C.rev) (x: A.cnt a=1) :
    ∃ t,Shape A a b t∧ Shape B a b (a-t)∧ Shape C a b (a-t):= by
  have p:= s.rev.force i
  have q:= s.rev.swap.force j
  have r:= s.rot.rev.force j
  have h:= s.complete i j r x
  have g:= s.rot.rot.swap.complete i k p x
  obtain ⟨u,hu⟩:= s.inside i
  obtain ⟨v,hv⟩:= s.rot.inside j
  obtain ⟨w,hw⟩:= s.rot.rot.inside k
  obtain ⟨mu,pu,lu⟩:= mem_filter.mp hu
  obtain ⟨mv,pv,lv⟩:= mem_filter.mp hv
  obtain ⟨mw,pw,lw⟩:= mem_filter.mp hw
  have f:= h u hu v hv
  have e:= g u hu w hw
  refine ⟨A.f u,⟨i,s.up,s.dn,q,pu,lu,⟨u,mu,rfl⟩,?_⟩,
    ⟨j,s.upB,s.dnB,p,by linarith,by linarith,⟨v,mv,by linarith⟩,?_⟩,
    ⟨k,s.upC,s.dnC,r,by linarith,by linarith,⟨w,mw,by linarith⟩,?_⟩⟩
  · intro y hy
    linarith [h y hy v hv]
  · intro y hy
    linarith [h u hu y hy]
  intro y hy
  linarith [g u hu y hy]
lemma Shape.point {t: ℝ} (h: Shape A a b t) :
    ∃ p∈ A.mid a,A.f p= t:= by
  obtain ⟨p,m,e⟩:= h.mem
  exact ⟨p,mem_filter.mpr ⟨m,by rw [e];exact ⟨h.pos,h.small⟩⟩,e⟩
private def Tilt (A B C: D) (a b: ℝ): Prop :=
  ∃ t,a=2*t∧ Shape A a b t∧ Shape B a b t∧ Shape C a b t ∧
    ((b= a∧ A.cnt a=1∧ B.cnt a=1∧ C.cnt a=1) ∨
     (b= t∧ A.cnt a + B.cnt a + C.cnt a=4))
lemma Tilt.rot (h: Tilt A B C a b): Tilt B C A a b:= by
  obtain ⟨t,eq,x,y,z,d⟩:= h
  refine ⟨t,eq,y,z,x,?_⟩
  rcases d with ⟨f,m,n,k⟩|⟨f,c⟩
  · exact .inl ⟨f,n,k,m⟩
  exact .inr ⟨f,by omega⟩
lemma Sys.tilt_one (s: Sys A B C a b) (i: Light A.rev) (j: Light B.rev)
    (k: Light C.rev) (x: A.cnt a=1): Tilt A B C a b:= by
  obtain ⟨t,h,g,f⟩:= s.biased i j k x
  obtain ⟨v,hv,ev⟩:= g.point
  obtain ⟨w,hw,ew⟩:= f.point
  have n:= h.sum_one x
  have m:= s.sum
  have y: B.cnt a=1∨ B.cnt a=2:= by have:= s.upB.tip;have:= B.lim a;omega
  have z: C.cnt a=1∨ C.cnt a=2:= by have:= s.upC.tip;have:= C.lim a;omega
  have e: a=2*t:= by
    rcases y with y|y
    · linarith [s.rot.complete j k h.bot y v hv w hw]
    rcases z with z|z
    · linarith [s.rot.swap.complete k j h.bot z w hw v hv]
    linarith [g.sum_two y,f.sum_two z,s.dn.pos]
  rw [show a-t= t by linarith] at g f
  refine ⟨t,e,h,g,f,?_⟩
  rcases y with y|y <;> rcases z with z|z
  · exact .inl ⟨by linarith [g.sum_one y,f.sum_one z],x,y,z⟩
  · exact .inr ⟨by linarith [g.sum_one y,f.sum_two z],by omega⟩
  · exact .inr ⟨by linarith [g.sum_two y,f.sum_one z],by omega⟩
  exfalso
  linarith [g.sum_two y,f.sum_two z,s.dn.pos]
theorem Sys.tilt (s: Sys A B C a b) (i: Light A.rev) (j: Light B.rev)
    (k: Light C.rev): Tilt A B C a b:= by
  by_cases x: A.cnt a=1
  · exact s.tilt_one i j k x
  by_cases y: B.cnt a=1
  · exact (s.rot.tilt_one j k i y).rot.rot
  by_cases z: C.cnt a=1
  · exact (s.rot.rot.tilt_one k i j z).rot
  have dx: A.cnt a=2:= by have:= s.up.tip;have:= A.lim a;omega
  have dy: B.cnt a=2:= by have:= s.upB.tip;have:= B.lim a;omega
  have dz: C.cnt a=2:= by have:= s.upC.tip;have:= C.lim a;omega
  exact (s.no_three i j k dx dy dz).elim
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
lemma Sys.types (s: Sys A B C a b): A.cnt 0=1∨ Light A∨ Light A.rev:= by
  have h:= A.lim 0
  have e:= A.split_size
  have x:= s.up.four
  have y:= s.dn.four
  by_cases m: A.cnt 0=1
  · exact .inl m
  have k: A.cnt 0=2:= by omega
  by_cases n: A.part.card=4
  · exact .inr (.inl ⟨n,k⟩)
  exact .inr (.inr ⟨by omega,by simpa using k⟩)
lemma Sys.no_light (s: Sys A B C a b) (n: A.cnt 0=1) (i: Light B): False:= by
  by_cases e: C.part.card=4
  · have f:= s.rot.force i
    have g:= s.rot.rot.edge e
    omega
  have h: Light C.rev:= by
    rcases s.rot.rot.types with k|k|k
    · exact (e (s.rot.rot.flat k).1).elim
    · exact (e k.four).elim
    exact k
  exact s.rot.swap.mixed h i n
lemma Sys.propagate (s: Sys A B C a b) (x: A.cnt 0=1): B.cnt 0=1:= by
  rcases s.rot.types with i|i|i
  · exact i
  · exact (s.no_light x i).elim
  exact (s.rev.no_light (by simpa using x) i).elim
lemma Sys.double (s: Sys A B C a b) (i: Light A) (j: Light B∨ Light B.rev)
    (k: Light C∨ Light C.rev): Light B∧ Light C:= by
  rcases j with m|m <;> rcases k with n|n
  · exact ⟨m,n⟩
  · exact (s.rot.rot.no_mix n i m).elim
  · exact (s.swap.no_mix m i n).elim
  exact (s.rev.no_mix (by simpa using i) m n).elim
private def Classified (A B C: D) (a b: ℝ): Prop :=
  (a= b∧ ∃ t,Sym A a t∧ Sym B a t∧ Sym C a t)∨ Tilt A B C a b∨ Tilt A.rev B.rev C.rev b a
theorem Sys.classify (s: Sys A B C a b): Classified A B C a b:= by
  by_cases x: A.cnt 0=1
  · have y:= s.propagate x
    exact .inl (s.symmetric x y (s.rot.propagate y))
  have y:= s.rot.types.resolve_left (fun h => x (s.swap.propagate h))
  have z:= s.rot.rot.types.resolve_left (fun h => x (s.rot.rot.propagate h))
  rcases s.types.resolve_left x with i|i
  · obtain ⟨j,k⟩:= s.double i y z
    exact .inr (.inr (s.rev.tilt (by simpa using i) (by simpa using j) (by simpa using k)))
  obtain ⟨j,k⟩:= s.rev.double i (by rw [D.rr]; exact y.elim Or.inr Or.inl) (by rw [D.rr]; exact z.elim Or.inr Or.inl)
  exact .inr (.inl (s.tilt i j k))
theorem classify (X Y Z: Row) (nx: X.card=7) (ny: Y.card=7) (nz: Z.card=7)
    (ra: Rich X Y Z) (rb: Rich Y Z X) (rc: Rich Z X Y)
    (sum: (∑ p∈ X,p) + (∑ p∈ Y,p) + (∑ p∈ Z,p)=0) :
    ∃ x y z a b: ℝ,x+y+z= b-a∧ Classified (row X x nx) (row Y y ny) (row Z z nz) a b:= by
  obtain ⟨x,y,z,a,b,e,s⟩:= system nx ny nz ra rb rc sum
  exact ⟨x,y,z,a,b,e,s.classify⟩
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
namespace D
private def norm (A: D) (p: H): ZMod 2:= p.2 + ∑ q∈ A.X,q.2
private def bits (A: D) (r: ℝ): ZMod 2:= ∑ p∈ A.level r,A.norm p
private def seen (A: D) (r: ℝ) (b: ZMod 2): Prop :=
  ∃ p∈ A.X,A.f p= r∧ A.norm p= b
private def free (A: D): Prop:= ∀ p q: H,A.f p= A.f q→ p.2= q.2→ p= q
lemma row_free (X: Row) (x: ℝ) (n: X.card=7): (row X x n).free:= by
  intro p q e f
  change p.1-x= q.1-x at e
  exact Prod.ext (by linarith) f
lemma free.rev (h: A.free): A.rev.free:= by
  intro p q e
  exact h p q (neg_injective e)
lemma even (A: D): ∑ p∈ A.X,A.norm p=0:= by
  unfold norm
  rw [sum_add_distrib,sum_const,A.size]
  exact (by decide: ∀ z: ZMod 2,z + 7 • z=0) _
lemma once (e: A.cnt r=1): A.seen r (A.bits r):= by
  obtain ⟨p,i⟩:= card_eq_one.mp e
  have m: p∈ A.level r:= by rw [i]; simp
  obtain ⟨u,v⟩:= mem_filter.mp m
  exact ⟨p,u,v,by rw [bits,i,sum_singleton]⟩
lemma twice (f: A.free) (e: A.cnt r=2) :
    A.bits r=1∧ ∀ b: ZMod 2,A.seen r b:= by
  obtain ⟨p,q,d,i⟩:= card_eq_two.mp e
  have m: p∈ A.level r:= by rw [i]; simp
  have n: q∈ A.level r:= by rw [i]; simp
  obtain ⟨u,v⟩:= mem_filter.mp m
  obtain ⟨l,k⟩:= mem_filter.mp n
  have ne: A.norm p≠ A.norm q:= fun z =>
    d (f p q (v.trans k.symm) (add_right_cancel z))
  constructor
  · rw [bits,i,sum_pair d]
    exact (by decide: ∀ x y: ZMod 2,x≠ y→ x+y=1) _ _ ne
  intro b
  rcases (by decide: ∀ x y z: ZMod 2,x≠ y→ x= z∨ y= z) _ _ b ne with g|g
  · exact ⟨p,u,v,g⟩
  exact ⟨q,l,k,g⟩
lemma bit_sum (h: Half A a) (k: Half A.rev b) :
    A.bits 0 + A.bits a + (∑ p∈ A.mid a,A.norm p) +
      (A.rev.bits b + ∑ p∈ A.rev.mid b,A.norm p)=0:= by
  have e: (∑ p∈ A.part∪ A.rev.part,A.norm p) + (∑ p∈ A.part∩ A.rev.part,A.norm p) =
      (∑ p∈ A.part,A.norm p) + (∑ p∈ A.rev.part,A.norm p):= sum_union_inter
  have z: A.rev.level 0= A.level 0:= by simp [level,rev]
  rw [A.partition.1,A.partition.2,A.even,zero_add,h.parts.1,k.parts.1,
      sum_union h.parts.2.2,sum_union h.parts.2.1,
      sum_union k.parts.2.2,sum_union k.parts.2.1,z] at e
  have t: A.bits 0= A.bits 0 + A.bits a + (∑ p∈ A.mid a,A.norm p) +
      (A.bits 0 + A.rev.bits b + ∑ p∈ A.rev.mid b,A.norm p):= e
  exact (by decide: ∀ x y z u v: ZMod 2,
    x= x+y+z+(x+u+v)→ x+y+z+(u+v)=0) _ _ _ _ _ t
lemma back {z: ZMod 2} (h: A.rev.seen r z): A.seen (-r) z:= by
  obtain ⟨p,m,e,t⟩:= h
  exact ⟨p,m,neg_eq_iff_eq_neg.mp e,t⟩
end D
variable {t : ℝ}
lemma Twin.middle (h: Twin A a t) (e: a=2*t): A.mid a= A.level t:= by
  ext p
  simp only [D.mid,D.level,mem_filter]
  constructor
  · rintro ⟨m,i,j⟩
    exact ⟨m,by rcases h.cover p m i.le with l|l|l|l <;> linarith⟩
  rintro ⟨m,i⟩
  exact ⟨m,by linarith [h.pos],by linarith [h.pos]⟩
lemma Sym.doubled (h: Sym A a t) (e: a=2*t): A.cnt t=2∧ A.rev.cnt t=2:= by
  have c:= h.1.base.size
  have d:= h.2.base.size
  rw [h.1.middle e,h.1.single,h.1.last] at c
  rw [h.2.middle e,h.2.single,h.2.last] at d
  have i:= A.split_size
  rw [h.1.single] at i
  have x:= h.1.base.four
  have y:= h.2.base.four
  unfold D.cnt
  omega
lemma Sym.signed (h: Sym A a t) (e: a=2*t) (f: A.free) :
    ∃ u v: ZMod 2,A.seen (-a) u∧ A.seen 0 v∧ A.seen a (u+v) ∧
      (∀ z,A.seen (-t) z)∧ ∀ z,A.seen t z:= by
  obtain ⟨i,j⟩:= h.doubled e
  obtain ⟨m,n⟩:= D.twice f i
  obtain ⟨p,q⟩:= D.twice f.rev j
  have s:= D.bit_sum h.1.base h.2.base
  rw [h.1.middle e,h.2.middle e] at s
  change A.bits 0 + A.bits a + A.bits t + (A.rev.bits a + A.rev.bits t)=0 at s
  rw [m,p] at s
  have k:= (by decide: ∀ x y z: ZMod 2,x+y+1+(z+1)=0→ y= z+x) _ _ _ s
  refine ⟨A.rev.bits a,A.bits 0,D.back (D.once h.2.last),D.once h.1.single,?_,
    fun b => D.back (q b),n⟩
  rw [← k]
  exact D.once h.1.last
lemma Shape.signed (h: Shape A a b t) (f: A.free) :
    (∀ z,A.seen (-b) z)∧ (∀ z,A.seen 0 z) ∧
    ((A.cnt a=1∧ A.seen a 1∧ ∀ z,A.seen t z) ∨
     (A.cnt a=2∧ A.seen t 1∧ ∀ z,A.seen a z)):= by
  obtain ⟨m,n⟩:= D.twice f h.light.rev.2
  obtain ⟨p,q⟩:= D.twice f.rev h.bot
  refine ⟨fun z => D.back (q z),n,?_⟩
  have e: A.mid a= A.level t:= by
    apply eq_of_subset_of_card_le _ h.count.le
    intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,h.flat r hr⟩
  have i:= h.light.four
  have j:= h.light.two
  have k:= h.bot
  have l: A.rev.mid b=∅:= card_eq_zero.mp (by have:= h.lo.size; omega)
  have s:= D.bit_sum h.hi h.lo
  rw [e,l,sum_empty,add_zero,m,p] at s
  change 1 + A.bits a + A.bits t + 1=0 at s
  have d:= h.size
  have c:= h.count
  have b₁:= h.hi.tip
  have b₂:= A.lim a
  by_cases y: A.cnt a=1
  · obtain ⟨g,w⟩:= D.twice f (show A.cnt t=2 by omega)
    rw [g] at s
    have r:= (by decide: ∀ u: ZMod 2,1+u+1+1=0→ u=1) _ s
    exact .inl ⟨y,r ▸ D.once y,w⟩
  have z: A.cnt a=2:= by omega
  obtain ⟨g,w⟩:= D.twice f z
  rw [g] at s
  have r:= (by decide: ∀ u: ZMod 2,1+1+u+1=0→ u=1) _ s
  exact .inr ⟨z,r ▸ D.once (show A.cnt t=1 by omega),w⟩
end
end DisjointRows.Four.Classify
namespace DisjointRows.Four.Classify
open Finset
open scoped Classical
noncomputable section
variable {A B C : D} {a b r : ℝ}
variable {X Y Z : Row} {x y z t : ℝ} {nx : X.card=7} {ny : Y.card=7} {nz : Z.card=7}
lemma Sym.four (h: Sym A a t): A.part.card=4:= by
  have e:= A.split_size
  have k:= h.1.single
  have u:= h.1.base.four
  have v:= h.2.base.four
  omega
lemma end_sign {i j k: ZMod 2} (rb: Sym (row Y y ny) a t) (rc: Sym (row Z z nz) a t)
    (e: x+y+z=0) (h: Rich X Y Z)
    (sum: (∑ p∈ X,p)+(∑ p∈ Y,p)+(∑ p∈ Z,p)=0)
    (u: (row X x nx).seen (-a) i) (v: (row Y y ny).seen 0 j)
    (w: (row Z z nz).seen a k): i+j+k=0:= by
  obtain ⟨p,mp,hp,ip⟩:= u
  obtain ⟨q,mq,hq,jq⟩:= v
  obtain ⟨r,mr,hr,kr⟩:= w
  change p.1-x= -a at hp
  change q.1-y=0 at hq
  change r.1-z= a at hr
  have eq: fan p Z Y=(row Y y ny).part:= by
    apply eq_of_subset_of_card_le _ (rb.four.le.trans (h.flip _ mp))
    intro s hs
    obtain ⟨m,n⟩:= mem_filter.mp hs
    refine mem_filter.mpr ⟨m,?_⟩
    have l:= rc.1.base.bound _ n
    change (-(p+s)).1-z≤ a at l
    rw [Prod.fst_neg,Prod.fst_add] at l
    change 0≤ s.1-y
    linarith
  have m: q∈ fan p Z Y:= by
    rw [eq]
    exact mem_filter.mpr ⟨mq,show 0≤ q.1-y from hq.ge⟩
  have g: -(p+q)∈(row Z z nz).level a:= by
    refine mem_filter.mpr ⟨(mem_filter.mp m).2,?_⟩
    change (-(p+q)).1-z= a
    rw [Prod.fst_neg,Prod.fst_add]
    linarith
  have l: r∈(row Z z nz).level a:= mem_filter.mpr ⟨mr,hr⟩
  obtain ⟨s,es⟩:= card_eq_one.mp rc.1.last
  rw [es,mem_singleton] at g l
  have d: p+q+r=0:= by rw [l,← g,add_neg_cancel]
  have o:= congrArg Prod.snd (normalise_slot d sum)
  rw [← ip,← jq,← kr]
  exact o
private def Five (A: D) (a t: ℝ) (i j: ZMod 2): Prop :=
  A.seen (-a) i∧ A.seen 0 j∧ A.seen a (i+j) ∧
    (∀ z,A.seen (-t) z)∧ ∀ z,A.seen t z
theorem uniform (u: Sym (row X x nx) a t) (v: Sym (row Y y ny) a t)
    (w: Sym (row Z z nz) a t) (e: x+y+z=0) (d: a=2*t)
    (ra: Rich X Y Z) (rb: Rich Y Z X) (rc: Rich Z X Y)
    (sum: (∑ p∈ X,p)+(∑ p∈ Y,p)+(∑ p∈ Z,p)=0) :
    ∃ i j,Five (row X x nx) a t i j∧ Five (row Y y ny) a t i j∧ Five (row Z z nz) a t i j:= by
  obtain ⟨i,j,x₀,x₁,x₂,x₃,x₄⟩:= u.signed d (D.row_free X x nx)
  obtain ⟨k,l,y₀,y₁,y₂,y₃,y₄⟩:= v.signed d (D.row_free Y y ny)
  obtain ⟨m,n,z₀,z₁,z₂,z₃,z₄⟩:= w.signed d (D.row_free Z z nz)
  have p:= end_sign v w e ra sum x₀ y₁ z₂
  have q:= end_sign w v (by linarith) ra.flip (by refine Eq.trans ?_ sum; abel) x₀ z₁ y₂
  have r:= end_sign w u (by linarith) rb (by refine Eq.trans ?_ sum; abel) y₀ z₁ x₂
  have s:= end_sign u w (by linarith) rb.flip (by refine Eq.trans ?_ sum; abel) y₀ x₁ z₂
  have h:= end_sign u v (by linarith) rc (by refine Eq.trans ?_ sum; abel) z₀ x₁ y₂
  have g:= end_sign v u (by linarith) rc.flip (by refine Eq.trans ?_ sum; abel) z₀ y₁ x₂
  obtain ⟨eq₁,eq₂,eq₃,eq₄⟩:= (by decide: ∀ i j k l m n: ZMod 2,
    i+l+(m+n)=0→ i+n+(k+l)=0→ k+n+(i+j)=0→ k+j+(m+n)=0 →
    m+j+(k+l)=0→ m+l+(i+j)=0→ i= k∧ j= l∧ i= m∧ j= n) i j k l m n p q r s h g
  subst k l m n
  exact ⟨i,j,⟨x₀,x₁,x₂,x₃,x₄⟩,⟨y₀,y₁,y₂,y₃,y₄⟩,⟨z₀,z₁,z₂,z₃,z₄⟩⟩
end
end DisjointRows.Four.Classify
namespace DisjointRows.Thin
open Finset Four Four.Classify
open scoped Classical
noncomputable section
variable {X Y Z : Row} {a b x y z t d : ℝ} {nx : X.card=7} {ny : Y.card=7} {nz : Z.card=7}
variable {A B C : D} {i j : ZMod 2}
lemma levels_sym (u: Sym (row X x nx) a t): Levels X x t (a-2*t):= by
  have e: (row X x nx).has 0:= ((row X x nx).pos 0).mp (by rw [u.1.single]; decide)
  intro l
  change (row X x nx).has (height t (a-2*t) l)
  have neg (r: ℝ) (h: (row X x nx).rev.has r): (row X x nx).has (-r):= by
    obtain ⟨p,m,g⟩:= h
    exact ⟨p,m,neg_eq_iff_eq_neg.mp g⟩
  fin_cases l
  · change (row X x nx).has (((-2: ℤ): ℝ)*t + ((-1: ℤ): ℝ)*(a-2*t))
    convert neg a u.2.base.att using 1; norm_num; ring
  · change (row X x nx).has (((-1: ℤ): ℝ)*t + ((-1: ℤ): ℝ)*(a-2*t))
    convert neg (a-t) u.2.hit' using 1; norm_num; ring
  · change (row X x nx).has (((-1: ℤ): ℝ)*t + ((0: ℤ): ℝ)*(a-2*t))
    convert neg t u.2.hit using 1; norm_num
  · change (row X x nx).has (((0: ℤ): ℝ)*t + ((0: ℤ): ℝ)*(a-2*t))
    convert e using 1; norm_num
  · change (row X x nx).has (((1: ℤ): ℝ)*t + ((0: ℤ): ℝ)*(a-2*t))
    convert u.1.hit using 1; norm_num
  · change (row X x nx).has (((1: ℤ): ℝ)*t + ((1: ℤ): ℝ)*(a-2*t))
    convert u.1.hit' using 1; norm_num; ring
  · change (row X x nx).has (((2: ℤ): ℝ)*t + ((1: ℤ): ℝ)*(a-2*t))
    convert u.1.base.att using 1; norm_num
private def fiveH: Fin 7→ ℤ:= ![-2,-1,-1,0,1,1,2]
private def fiveB (i j: ZMod 2): Fin 7→ ZMod 2:= ![i,0,1,j,0,1,i+j]
private def fiveTable (i j: ZMod 2): Match :=
  signedTable fiveH fiveH fiveH (fiveB i j) (fiveB i j) (fiveB i j) 0
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma levels_five (u: Five (row X x nx) a t i j) (e: a=2*t) :
    SignedLevels X x t fiveH (fiveB i j):= by
  obtain ⟨p,q,r,m,n⟩:= u
  constructor
  · intro l k h
    exact (by decide +kernel: ∀ b c: ZMod 2,∀ l k: Fin 7,
      (fiveH l,fiveB b c l)=(fiveH k,fiveB b c k)→ l= k) i j l k h
  intro l
  change (row X x nx).seen ((fiveH l: ℝ)*t) (fiveB i j l)
  fin_cases l
  · change (row X x nx).seen (((-2: ℤ): ℝ)*t) (i)
    rw [show ((-2: ℤ): ℝ)*t=-a by norm_num; linarith]
    exact p
  · change (row X x nx).seen (((-1: ℤ): ℝ)*t) (0)
    rw [show ((-1: ℤ): ℝ)*t=-t by norm_num]
    exact m 0
  · change (row X x nx).seen (((-1: ℤ): ℝ)*t) (1)
    rw [show ((-1: ℤ): ℝ)*t=-t by norm_num]
    exact m 1
  · change (row X x nx).seen (((0: ℤ): ℝ)*t) (j)
    rw [show ((0: ℤ): ℝ)*t=0 by norm_num]
    exact q
  · change (row X x nx).seen (((1: ℤ): ℝ)*t) (0)
    rw [show ((1: ℤ): ℝ)*t= t by norm_num]
    exact n 0
  · change (row X x nx).seen (((1: ℤ): ℝ)*t) (1)
    rw [show ((1: ℤ): ℝ)*t= t by norm_num]
    exact n 1
  · change (row X x nx).seen (((2: ℤ): ℝ)*t) (i+j)
    rw [show ((2: ℤ): ℝ)*t= a by norm_num; linarith]
    exact r
private def read (A: D) (X: Row) (x d: ℝ): Prop :=
  ∀ r s,A.seen r s→ ∃ p∈ X,p.1-x= d*r∧ (normalise X p).2= s
lemma read_up (X: Row) (x: ℝ) (n: X.card=7): read (row X x n) X x 1:= by
  rintro r s ⟨p,m,e,h⟩
  rw [one_mul]
  exact ⟨p,m,e,h⟩
lemma read_dn (X: Row) (x: ℝ) (n: X.card=7): read (row X x n).rev X x (-1):= by
  rintro r s ⟨p,m,e,h⟩
  change -(p.1-x)= r at e
  exact ⟨p,m,by linarith,h⟩
private def tiltH (k: ℕ): Fin 7→ ℤ :=
  if k=1 then ![-2,-1,-1,0,0,1,1] else ![-2,-2,-1,0,0,1,1]
private def tiltB (k: ℕ): Fin 7→ ZMod 2 :=
  if k=1 then ![1,0,1,0,1,0,1] else ![0,1,1,0,1,0,1]
private def tiltTable (l m n: ℕ): Match :=
  signedTable (tiltH l) (tiltH m) (tiltH n) (tiltB l) (tiltB m) (tiltB n) (-1)
lemma read.signed {h: Fin 7→ ℤ} {s: Fin 7→ ZMod 2} (f: read A X x d)
    (i: ∀ l k,(h l,s l)=(h k,s k)→ l= k)
    (n: ∀ l,A.seen (-((h l:ℝ)*t)) (s l)): SignedLevels X x (-(d*t)) h s:= by
  refine ⟨fun ⦃l k⦄ => i l k,fun l => ?_⟩
  obtain ⟨p,m,u,v⟩:= f _ _ (n l)
  exact ⟨p,m,by rw [u];ring,v⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma levels_tilt0 (h: Shape A a b t) (u: A.free) (f: read A X x d)
    (e: a=2*t) (g: b= a) (k: A.cnt a=1) :
    SignedLevels X x (-(d*t)) biased biasedSign:= by
  obtain ⟨m,n,p⟩:= h.signed u
  rcases p with ⟨c,r,s⟩|⟨c,r,s⟩
  swap
  · omega
  refine f.signed ?_ ?_
  · decide +kernel
  intro l
  fin_cases l
  · change A.seen (-(((-2: ℤ): ℝ)*t)) (1)
    rw [show -(((-2: ℤ): ℝ)*t)= a by norm_num; linarith]
    exact r
  · change A.seen (-(((-1: ℤ): ℝ)*t)) (0)
    rw [show -(((-1: ℤ): ℝ)*t)= t by norm_num]
    exact s 0
  · change A.seen (-(((-1: ℤ): ℝ)*t)) (1)
    rw [show -(((-1: ℤ): ℝ)*t)= t by norm_num]
    exact s 1
  · change A.seen (-(((0: ℤ): ℝ)*t)) (0)
    rw [show -(((0: ℤ): ℝ)*t)=0 by norm_num]
    exact n 0
  · change A.seen (-(((0: ℤ): ℝ)*t)) (1)
    rw [show -(((0: ℤ): ℝ)*t)=0 by norm_num]
    exact n 1
  · change A.seen (-(((2: ℤ): ℝ)*t)) (0)
    rw [show -(((2: ℤ): ℝ)*t)=-b by norm_num; linarith]
    exact m 0
  · change A.seen (-(((2: ℤ): ℝ)*t)) (1)
    rw [show -(((2: ℤ): ℝ)*t)=-b by norm_num; linarith]
    exact m 1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma levels_tilt1 (h: Shape A a b t) (u: A.free) (f: read A X x d)
    (e: a=2*t) (g: b= t) (k: A.cnt a=1) :
    SignedLevels X x (-(d*t)) (tiltH 1) (tiltB 1):= by
  obtain ⟨m,n,p⟩:= h.signed u
  rcases p with ⟨c,r,s⟩|⟨c,r,s⟩
  swap
  · omega
  refine f.signed ?_ ?_
  · decide +kernel
  intro l
  fin_cases l
  · change A.seen (-(((-2: ℤ): ℝ)*t)) (1)
    rw [show -(((-2: ℤ): ℝ)*t)= a by norm_num; linarith]
    exact r
  · change A.seen (-(((-1: ℤ): ℝ)*t)) (0)
    rw [show -(((-1: ℤ): ℝ)*t)= t by norm_num]
    exact s 0
  · change A.seen (-(((-1: ℤ): ℝ)*t)) (1)
    rw [show -(((-1: ℤ): ℝ)*t)= t by norm_num]
    exact s 1
  · change A.seen (-(((0: ℤ): ℝ)*t)) (0)
    rw [show -(((0: ℤ): ℝ)*t)=0 by norm_num]
    exact n 0
  · change A.seen (-(((0: ℤ): ℝ)*t)) (1)
    rw [show -(((0: ℤ): ℝ)*t)=0 by norm_num]
    exact n 1
  · change A.seen (-(((1: ℤ): ℝ)*t)) (0)
    rw [show -(((1: ℤ): ℝ)*t)=-b by norm_num; linarith]
    exact m 0
  · change A.seen (-(((1: ℤ): ℝ)*t)) (1)
    rw [show -(((1: ℤ): ℝ)*t)=-b by norm_num; linarith]
    exact m 1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma levels_tilt2 (h: Shape A a b t) (u: A.free) (f: read A X x d)
    (e: a=2*t) (g: b= t) (k: A.cnt a=2) :
    SignedLevels X x (-(d*t)) (tiltH 2) (tiltB 2):= by
  obtain ⟨m,n,p⟩:= h.signed u
  rcases p with ⟨c,r,s⟩|⟨c,r,s⟩
  · omega
  refine f.signed ?_ ?_
  · decide +kernel
  intro l
  fin_cases l
  · change A.seen (-(((-2: ℤ): ℝ)*t)) (0)
    rw [show -(((-2: ℤ): ℝ)*t)= a by norm_num; linarith]
    exact s 0
  · change A.seen (-(((-2: ℤ): ℝ)*t)) (1)
    rw [show -(((-2: ℤ): ℝ)*t)= a by norm_num; linarith]
    exact s 1
  · change A.seen (-(((-1: ℤ): ℝ)*t)) (1)
    rw [show -(((-1: ℤ): ℝ)*t)= t by norm_num]
    exact r
  · change A.seen (-(((0: ℤ): ℝ)*t)) (0)
    rw [show -(((0: ℤ): ℝ)*t)=0 by norm_num]
    exact n 0
  · change A.seen (-(((0: ℤ): ℝ)*t)) (1)
    rw [show -(((0: ℤ): ℝ)*t)=0 by norm_num]
    exact n 1
  · change A.seen (-(((1: ℤ): ℝ)*t)) (0)
    rw [show -(((1: ℤ): ℝ)*t)=-b by norm_num; linarith]
    exact m 0
  · change A.seen (-(((1: ℤ): ℝ)*t)) (1)
    rw [show -(((1: ℤ): ℝ)*t)=-b by norm_num; linarith]
    exact m 1
private def medianTables (table: Match): Prop :=
  table= ap∨ table= shortTable∨ (∃ i j,table= fiveTable i j) ∨
    table= tiltTable 1 1 2∨ table= tiltTable 1 2 1∨ table= tiltTable 2 1 1
lemma tilted_index (h: Tilt A B C a b) (dx: A.free) (dy: B.free) (dz: C.free)
    (rx: read A X x d) (ry: read B Y y d) (rz: read C Z z d)
    (hd: d≠0) (e: x+y+z= d*(b-a))
    (np: X.card=7) (nq: Y.card=7) (nw: Z.card=7)
    (sum: (∑ p∈ X,p)+(∑ p∈ Y,p)+(∑ p∈ Z,p)=0) :
    ∃ table,medianTables table∧ Indexing X Y Z table:= by
  obtain ⟨t,l,p,q,r,s⟩:= h
  have ht: -(d*t)≠0:= neg_ne_zero.mpr (mul_ne_zero hd p.pos.ne')
  rcases s with ⟨g,i,j,k⟩|⟨g,c⟩
  · refine ⟨shortTable,.inr (.inl rfl),?_⟩
    have f: x+y+z+((0:ℤ):ℝ)*(-(d*t))=0:= by rw [g] at e;simpa using e
    exact index_signed ht f np nq nw sum (levels_tilt0 p dx rx l g i)
      (levels_tilt0 q dy ry l g j) (levels_tilt0 r dz rz l g k)
  have f: x+y+z+((-1:ℤ):ℝ)*(-(d*t))=0:= by rw [e,l,g]; push_cast; ring
  have i:= p.hi.tip
  have j:= q.hi.tip
  have k:= r.hi.tip
  rcases show (A.cnt a=1∧ B.cnt a=1∧ C.cnt a=2) ∨
      (A.cnt a=1∧ B.cnt a=2∧ C.cnt a=1)∨ (A.cnt a=2∧ B.cnt a=1∧ C.cnt a=1)
      by omega with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · refine ⟨tiltTable 1 1 2,.inr (.inr (.inr (.inl rfl))),?_⟩
    exact index_signed ht f np nq nw sum (levels_tilt1 p dx rx l g u)
      (levels_tilt1 q dy ry l g v) (levels_tilt2 r dz rz l g w)
  · refine ⟨tiltTable 1 2 1,.inr (.inr (.inr (.inr (.inl rfl)))),?_⟩
    exact index_signed ht f np nq nw sum (levels_tilt1 p dx rx l g u)
      (levels_tilt2 q dy ry l g v) (levels_tilt1 r dz rz l g w)
  · refine ⟨tiltTable 2 1 1,.inr (.inr (.inr (.inr (.inr rfl)))),?_⟩
    exact index_signed ht f np nq nw sum (levels_tilt2 p dx rx l g u)
      (levels_tilt1 q dy ry l g v) (levels_tilt1 r dz rz l g w)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem median_classifies: Classifies medianTables:= by
  intro X Y Z nx ny nz ra rb rc sum
  obtain ⟨x,y,z,a,b,e,h⟩:= Four.Classify.classify X Y Z nx ny nz ra rb rc sum
  have fx:= D.row_free X x nx
  have fy:= D.row_free Y y ny
  have fz:= D.row_free Z z nz
  rcases h with ⟨d,t,u,v,w⟩|g|g
  · have m: x+y+z=0:= by linarith
    by_cases k: a=2*t
    · obtain ⟨i,j,p,q,r⟩:= Four.Classify.uniform u v w m k ra rb rc sum
      refine ⟨fiveTable i j,.inr (.inr (.inl ⟨i,j,rfl⟩)),?_⟩
      exact index_signed u.1.pos.ne' (C:=0) (by simpa using m) nx ny nz sum
        (levels_five p k) (levels_five q k) (levels_five r k)
    have s: 0 < a-2*t:= by
      have l:= u.1.small
      exact lt_of_le_of_ne (by linarith) (fun f => k (by linarith))
    exact ⟨ap,.inl rfl,index_ap u.1.pos s m nx ny nz (levels_sym u) (levels_sym v) (levels_sym w)⟩
  · exact tilted_index g fx fy fz (read_up X x nx) (read_up Y y ny) (read_up Z z nz)
      one_ne_zero (by simpa using e) nx ny nz sum
  exact tilted_index g fx.rev fy.rev fz.rev (read_dn X x nx) (read_dn Y y ny) (read_dn Z z nz)
    (by norm_num) (by linarith) nx ny nz sum
end
end DisjointRows.Thin
end
section
namespace DisjointRows.Thin
open Finset
private abbrev Fibres:= Fin 7→ List Cell
private def scan (rows: Fibres) (ms: List (List Cell)): List (Fin 7)→ List Cell→ Bool
  | [],a => ms.any (fun m => m == a)
  | i::todoRows,a => (rows i).all fun z =>
    if a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2)
    then scan rows ms todoRows (z::a)
    else true
variable {table l : Match} {rows : Fibres} {ms : List (List Cell)}
theorem Fits.unique_coord (h: Fits table l) {p: Cell→ Fin 7}
    (hp: l.image p= univ): Set.InjOn p ↑l:= by
  apply card_image_iff.mp
  rw [hp,card_univ,Fintype.card_fin,h.seven]
theorem scan_sound (h: Fits table l)
    (cover: ∀ z∈ table,z∈ rows z.1) (todoRows: List (Fin 7)) (a: List Cell)
    (nd: todoRows.Nodup)
    (keep: ∀ z∈ a,z∈ l∧ z.1∉ todoRows)
    (missing: ∀ z∈ l,z∈ a∨ z.1∈ todoRows)
    (ok: scan rows ms todoRows a= true): l∈ ms.map List.toFinset:= by
  induction todoRows generalizing a with
  | nil =>
    rw [scan,List.any_eq_true] at ok
    obtain ⟨m,mm,eq⟩:= ok
    have ma: m= a:= eq_of_beq eq
    subst m
    apply List.mem_map.mpr
    refine ⟨a,mm,?_⟩
    ext z
    rw [List.mem_toFinset]
    exact ⟨fun hz => (keep _ hz).1,fun hz => (missing _ hz).resolve_right (by simp)⟩
  | cons i todoRows ih =>
    have hi: i∈ l.image Prod.fst:= by rw [h.first];exact mem_univ _
    obtain ⟨z,hz,zi⟩:= mem_image.mp hi
    have adm: a.all (fun w => z.2.1 != w.2.1 && z.2.2 != w.2.2)= true:= by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨wl,out⟩:= keep w hw
      have ne: z≠ w:= fun e => out (List.mem_cons.mpr (.inl (e ▸ zi)))
      have second: z.2.1≠ w.2.1:= fun e => ne (h.unique_coord h.second hz wl e)
      have third: z.2.2≠ w.2.2:= fun e => ne (h.unique_coord h.third hz wl e)
      simp [second,third]
    rw [scan,List.all_eq_true] at ok
    have goNext:= ok z (by rw [← zi]; exact cover _ (h.sub hz))
    rw [if_pos adm] at goNext
    obtain ⟨hd,nd'⟩:= List.nodup_cons.mp nd
    refine ih (z::a) nd' ?_ ?_ goNext
    · intro w hw
      rcases List.mem_cons.mp hw with heq|wa
      · subst w; exact ⟨hz,by rw [zi];exact hd⟩
      exact ⟨(keep _ wa).1,fun h' => (keep _ wa).2 (List.mem_cons.mpr (.inr h'))⟩
    intro w wl
    rcases missing _ wl with wa|wi
    · exact .inl (List.mem_cons.mpr (.inr wa))
    rcases List.mem_cons.mp wi with eq|wi
    · exact .inl (List.mem_cons.mpr (.inl (h.unique_coord h.first wl hz (eq.trans zi.symm))))
    exact .inr wi
private def order7: List (Fin 7):= [6,5,4,3,2,1,0]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem complete (h: Fits table l)
    (cover: ∀ z∈ table,z∈ rows z.1) (ok: scan rows ms order7 []= true) :
    l∈ ms.map List.toFinset:= by
  refine scan_sound h cover order7 [] (by decide +kernel) ?_ ?_ ok
  · simp
  exact fun z _ => .inr ((by decide +kernel: ∀ i: Fin 7,i∈ order7) _)
end DisjointRows.Thin
end
section
namespace DisjointRows.Thin
open Finset
theorem signed_cover {rows: Fibres} {a b c: Fin 7→ ℤ}
    {d e f: Fin 7→ ZMod 2} {K: ℤ}
    (cover: ∀ i j k: Fin 7,a i + b j + c k= K∧ d i + e j + f k=0 →
      (i,j,k)∈ rows i): ∀ z∈ signedTable a b c d e f K,z∈ rows z.1:= by
  rintro ⟨i,j,k⟩ hz
  exact cover i j k (mem_filter.mp hz).2
private def rows0: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,2,6),(1,3,5),(1,4,4),(1,5,3),(1,6,2)],
  [(2,1,6),(2,2,5),(2,3,4),(2,4,3),(2,5,2),(2,6,1)],
  [(3,0,6),(3,1,5),(3,2,4),(3,3,3),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,5),(4,1,4),(4,2,3),(4,3,2),(4,4,1),(4,5,0)],
  [(5,0,4),(5,1,3),(5,2,2),(5,3,1),(5,4,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover0: ∀ z∈(ap),z∈ rows0 z.1:= by
  rintro ⟨i,j,k⟩ hz
  exact (by decide +kernel: ∀ a b c: Fin 7,a.val + b.val + c.val=9 →
    (a,b,c)∈ rows0 a) i j k (mem_filter.mp hz).2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan0: scan rows0 ms0 order7 []= true:= by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed0 {l: Match} (h: Fits (ap) l) :
    l∈ ms0.map List.toFinset :=
  complete h cover0 scan0
private def rows2: Fibres:= ![
  [(0,3,6),(0,4,4),(0,5,5),(0,6,3)],
  [(1,1,6),(1,3,4),(1,4,3),(1,6,1)],
  [(2,2,6),(2,3,5),(2,5,3),(2,6,2)],
  [(3,0,6),(3,1,4),(3,2,5),(3,3,3),(3,4,1),(3,5,2),(3,6,0)],
  [(4,0,4),(4,1,3),(4,3,1),(4,4,0)],
  [(5,0,5),(5,2,3),(5,3,2),(5,5,0)],
  [(6,0,3),(6,1,1),(6,2,2),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover2: ∀ z∈(fiveTable 0 0),z∈ rows2 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan2: scan rows2 ms2 order7 []= true:= by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed2 {l: Match} (h: Fits (fiveTable 0 0) l) :
    l∈ ms2.map List.toFinset :=
  complete h cover2 scan2
private def rows3: Fibres:= ![
  [(0,3,6),(0,4,4),(0,5,5),(0,6,3)],
  [(1,2,6),(1,3,5),(1,5,3),(1,6,2)],
  [(2,1,6),(2,3,4),(2,4,3),(2,6,1)],
  [(3,0,6),(3,1,5),(3,2,4),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,4),(4,2,3),(4,3,2),(4,4,0)],
  [(5,0,5),(5,1,3),(5,3,1),(5,5,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover3: ∀ z∈(fiveTable 0 1),z∈ rows3 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan3: scan rows3 ms3 order7 []= true:= by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed3 {l: Match} (h: Fits (fiveTable 0 1) l) :
    l∈ ms3.map List.toFinset :=
  complete h cover3 scan3
private def rows4: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,2,6),(1,3,4),(1,4,3),(1,6,2)],
  [(2,1,6),(2,3,5),(2,5,3),(2,6,1)],
  [(3,0,6),(3,1,4),(3,2,5),(3,3,3),(3,4,1),(3,5,2),(3,6,0)],
  [(4,0,5),(4,1,3),(4,3,1),(4,5,0)],
  [(5,0,4),(5,2,3),(5,3,2),(5,4,0)],
  [(6,0,3),(6,1,2),(6,2,1),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover4: ∀ z∈(fiveTable 1 0),z∈ rows4 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan4: scan rows4 ms4 order7 []= true:= by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed4 {l: Match} (h: Fits (fiveTable 1 0) l) :
    l∈ ms4.map List.toFinset :=
  complete h cover4 scan4
private def rows5: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,1,6),(1,3,5),(1,5,3),(1,6,1)],
  [(2,2,6),(2,3,4),(2,4,3),(2,6,2)],
  [(3,0,6),(3,1,5),(3,2,4),(3,4,2),(3,5,1),(3,6,0)],
  [(4,0,5),(4,2,3),(4,3,2),(4,5,0)],
  [(5,0,4),(5,1,3),(5,3,1),(5,4,0)],
  [(6,0,3),(6,1,1),(6,2,2),(6,3,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover5: ∀ z∈(fiveTable 1 1),z∈ rows5 z.1:= by
  unfold fiveTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan5: scan rows5 ms5 order7 []= true:= by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed5 {l: Match} (h: Fits (fiveTable 1 1) l) :
    l∈ ms5.map List.toFinset :=
  complete h cover5 scan5
private def rows6: Fibres:= ![
  [(0,3,6),(0,4,5),(0,5,4),(0,6,3)],
  [(1,1,5),(1,2,6),(1,3,3),(1,4,4),(1,6,2)],
  [(2,1,6),(2,2,5),(2,3,4),(2,4,3),(2,5,2)],
  [(3,0,6),(3,1,3),(3,2,4),(3,4,2),(3,5,0),(3,6,1)],
  [(4,0,5),(4,1,4),(4,2,3),(4,3,2),(4,5,1),(4,6,0)],
  [(5,0,4),(5,2,2),(5,3,0),(5,4,1)],
  [(6,0,3),(6,1,2),(6,3,1),(6,4,0)]]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem cover6: ∀ z∈(tiltTable 1 1 2),z∈ rows6 z.1:= by
  unfold tiltTable
  apply signed_cover
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem scan6: scan rows6 ms6 order7 []= true:= by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem listed6 {l: Match} (h: Fits (tiltTable 1 1 2) l) :
    l∈ ms6.map List.toFinset :=
  complete h cover6 scan6
end DisjointRows.Thin
end
section
namespace DisjointRows
open Finset
open scoped Classical
noncomputable section
private def Clean.Labels.cycle {X Y: N} {R: F} (t: Clean.Labels X R Y) :
    Clean.Labels X R Y where
  a:= t.b
  b:= t.c
  c:= t.a
  P:= t.Q
  Q:= t.W
  W:= t.P
  np:= t.nq
  nq:= t.nw
  nw:= t.np
  law m hm:= by
    rw [add_comm _ (t.a m),← add_assoc]
    exact t.law m hm
  sep m hm n hn hb hc:= by
    refine t.sep m hm n hn ?_ hb
    have e:= t.law m hm
    rw [hb,hc] at e
    exact add_right_cancel (add_right_cancel (e.trans (t.law n hn).symm))
  deck y hy L h:= by
    obtain ⟨a,b,c⟩:= t.deck _ hy _ h
    exact ⟨b,c,a⟩
  apart m hm n hn ne h:= by
    apply t.apart m hm n hn ne
    rcases h with b|c|a
    · exact .inr (.inl b)
    · exact .inr (.inr c)
    exact .inl a
namespace Thin
open Four
theorem cycle_tilt {P Q W: Row} {a b c: ℕ}
    (idx: Indexing P Q W (tiltTable a b c)) :
    Indexing Q W P (tiltTable b c a):= by
  obtain ⟨i,j,k,ip,jq,kw,h⟩:= idx
  refine ⟨j,k,i,jq,kw,ip,?_⟩
  intro q hq w hw p hp eq
  have e: p+q+w=0:= by rw [add_assoc,add_comm];exact eq
  obtain ⟨u,v⟩:= (mem_filter.mp (h _ hp _ hq _ hw e)).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · change tiltH b (j q) + tiltH c (k w) + tiltH a (i p)=-1
    rw [add_comm _ (tiltH a (i p)),← add_assoc]
    exact u
  change tiltB b (j q) + tiltB c (k w) + tiltB a (i p)=0
  rw [add_comm _ (tiltB a (i p)),← add_assoc]
  exact v
private def TailClosed (table: Match) (ms: List (List Cell)): Prop :=
  ∀ {g: Group},Packet table g→ Residual g →
    (∀ l∈ g,l∈ ms.map List.toFinset)→ False
variable {X A B V : N} {G : Finset F} {R S : F} {x : Pt}
theorem use_tail (d: Clean X G R x S V A B) (u: Clean.thin X A B)
    (t: Clean.Labels X R (A∪ B)) {table: Match} {ms: List (List Cell)}
    (idx: Indexing t.P t.Q t.W table)
    (listed: ∀ {l},Fits table l→ l∈ ms.map List.toFinset)
    (stop: TailClosed table ms): False:= by
  obtain ⟨g,p,r⟩:= transport d u t idx
  exact stop p r (fun l hl => listed (p.fit l hl))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem reduce_thin (s0: TailClosed ap ms0) (s2: TailClosed (fiveTable 0 0) ms2)
    (s3: TailClosed (fiveTable 0 1) ms3) (s4: TailClosed (fiveTable 1 0) ms4)
    (s5: TailClosed (fiveTable 1 1) ms5) (s6: TailClosed (tiltTable 1 1 2) ms6): ThinCase:= by
  intro X G R x S V A B d u
  obtain ⟨t⟩:= d.labels
  obtain ⟨a,b,c⟩:= d.rich_rows u t
  obtain ⟨table,ht,idx⟩:= median_classifies _ _ _ t.np t.nq t.nw a b c (d.sum_zero t)
  exfalso
  rcases ht with rfl|rfl|⟨i,j,rfl⟩|rfl|rfl|rfl
  · exact use_tail d u t idx listed0 s0
  · obtain ⟨g,p,_⟩:= transport d u t idx
    exact short_impossible g p
  · have bit: ∀ i: ZMod 2,i=0∨ i=1:= by decide
    rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl
    · exact use_tail d u t idx listed2 s2
    · exact use_tail d u t idx listed3 s3
    · exact use_tail d u t idx listed4 s4
    exact use_tail d u t idx listed5 s5
  · exact use_tail d u t idx listed6 s6
  · exact use_tail d u t.cycle.cycle (cycle_tilt (cycle_tilt idx)) listed6 s6
  exact use_tail d u t.cycle (cycle_tilt idx) listed6 s6
end Thin
end
end DisjointRows
end
end

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ g : Finset (Finset (Fin 7 × Fin 7 × Fin 7)),
  let clash (m n : Fin 7 × Fin 7 × Fin 7) := m.1 = n.1 ∨ m.2.1 = n.2.1 ∨ m.2.2 = n.2.2
  let used := g.biUnion id
  let users z := g.filter fun l => z ∈ l
  let tier r := used.filter fun z => (users z).card = r
  g.card = 10 →
  (∀ l ∈ g, (∀ z ∈ l, z.1.val + z.2.1.val + z.2.2.val = 9) ∧ l.card = 7 ∧
  l.image Prod.fst = Finset.univ ∧ l.image (fun z => z.2.1) = Finset.univ ∧
  l.image (fun z => z.2.2) = Finset.univ) →
  (∀ z ∈ used, (users z).card ≤ 4) →
  58 + (tier 1).card ≤ 2 * used.card →
  (tier 4).card ≤ 4 → (tier 3).card ≤ 6 →
  (tier 4).card + (tier 3).card ≤ 9 → 3 * (tier 4).card + (tier 3).card ≤ 15 →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, Disjoint (users z) (users w) ∨ 3 ≤ (users z ∩ users w).card) →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, z ≠ w → ¬ clash z w) →
  (4 ≤ (tier 3).card → ∃ (f : (Fin 7 × Fin 7 × Fin 7) → Finset (ℝ × ℝ)) (a b c d e h : ℝ × ℝ),
  ({a,b,c,d,e,h} : Finset (ℝ × ℝ)).card = 6 ∧
  (∀ z ∈ tier 4, f z = {b,c,d} ∨ f z = {c,a,e} ∨ f z = {a,b,h}) ∧
  (∀ z ∈ tier 3, f z = {a,d} ∨ f z = {b,e} ∨ f z = {c,h} ∨ f z = {d,e} ∨ f z = {d,h} ∨ f z = {e,h}) ∧
  (∀ z ∈ used, ∀ w ∈ used, z ≠ w → (f z ∩ f w).card ≤ 1) ∧
  (∀ z ∈ used, ∀ w ∈ used, z ≠ w → clash z w → Disjoint (f z) (f w)) ∧
  (∀ l ∈ g, ∀ p ∈ ({a,b,c,d,e,h} : Finset (ℝ × ℝ)), ∃ z ∈ l, p ∈ f z)) →
  ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∉ g →
  ([(0,5,4),(1,6,2),(2,2,5),(3,0,6),(4,4,1),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∉ g →
  False

def H2 : Prop :=
  ∀ g : Finset (Finset (Fin 7 × Fin 7 × Fin 7)),
  let clash (m n : Fin 7 × Fin 7 × Fin 7) := m.1 = n.1 ∨ m.2.1 = n.2.1 ∨ m.2.2 = n.2.2
  let used := g.biUnion id
  let users z := g.filter fun l => z ∈ l
  let tier r := used.filter fun z => (users z).card = r
  g.card = 10 →
  (∀ l ∈ g, (∀ z ∈ l, z.1.val + z.2.1.val + z.2.2.val = 9) ∧ l.card = 7 ∧
  l.image Prod.fst = Finset.univ ∧ l.image (fun z => z.2.1) = Finset.univ ∧
  l.image (fun z => z.2.2) = Finset.univ) →
  (∀ z ∈ used, (users z).card ≤ 4) →
  58 + (tier 1).card ≤ 2 * used.card →
  (tier 4).card ≤ 4 → (tier 3).card ≤ 6 →
  (tier 4).card + (tier 3).card ≤ 9 → 3 * (tier 4).card + (tier 3).card ≤ 15 →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, Disjoint (users z) (users w) ∨ 3 ≤ (users z ∩ users w).card) →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, z ≠ w → ¬ clash z w) →
  (4 ≤ (tier 3).card → ∃ (f : (Fin 7 × Fin 7 × Fin 7) → Finset (ℝ × ℝ)) (a b c d e h : ℝ × ℝ),
  ({a,b,c,d,e,h} : Finset (ℝ × ℝ)).card = 6 ∧
  (∀ z ∈ tier 4, f z = {b,c,d} ∨ f z = {c,a,e} ∨ f z = {a,b,h}) ∧
  (∀ z ∈ tier 3, f z = {a,d} ∨ f z = {b,e} ∨ f z = {c,h} ∨ f z = {d,e} ∨ f z = {d,h} ∨ f z = {e,h}) ∧
  (∀ z ∈ used, ∀ w ∈ used, z ≠ w → (f z ∩ f w).card ≤ 1) ∧
  (∀ z ∈ used, ∀ w ∈ used, z ≠ w → clash z w → Disjoint (f z) (f w)) ∧
  (∀ l ∈ g, ∀ p ∈ ({a,b,c,d,e,h} : Finset (ℝ × ℝ)), ∃ z ∈ l, p ∈ f z)) →
  ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∉ g →
  ([(0,5,4),(1,6,2),(2,2,5),(3,0,6),(4,4,1),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∈ g →
  False

def H3 : Prop :=
  ∀ g : Finset (Finset (Fin 7 × Fin 7 × Fin 7)),
  let clash (m n : Fin 7 × Fin 7 × Fin 7) := m.1 = n.1 ∨ m.2.1 = n.2.1 ∨ m.2.2 = n.2.2
  let used := g.biUnion id
  let users z := g.filter fun l => z ∈ l
  let tier r := used.filter fun z => (users z).card = r
  g.card = 10 →
  (∀ l ∈ g, (∀ z ∈ l, z.1.val + z.2.1.val + z.2.2.val = 9) ∧ l.card = 7 ∧
  l.image Prod.fst = Finset.univ ∧ l.image (fun z => z.2.1) = Finset.univ ∧
  l.image (fun z => z.2.2) = Finset.univ) →
  (∀ z ∈ used, (users z).card ≤ 4) →
  58 + (tier 1).card ≤ 2 * used.card →
  (tier 4).card ≤ 4 → (tier 3).card ≤ 6 →
  (tier 4).card + (tier 3).card ≤ 9 → 3 * (tier 4).card + (tier 3).card ≤ 15 →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, Disjoint (users z) (users w) ∨ 3 ≤ (users z ∩ users w).card) →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, z ≠ w → ¬ clash z w) →
  (4 ≤ (tier 3).card → ∃ (f : (Fin 7 × Fin 7 × Fin 7) → Finset (ℝ × ℝ)) (a b c d e h : ℝ × ℝ),
  ({a,b,c,d,e,h} : Finset (ℝ × ℝ)).card = 6 ∧
  (∀ z ∈ tier 4, f z = {b,c,d} ∨ f z = {c,a,e} ∨ f z = {a,b,h}) ∧
  (∀ z ∈ tier 3, f z = {a,d} ∨ f z = {b,e} ∨ f z = {c,h} ∨ f z = {d,e} ∨ f z = {d,h} ∨ f z = {e,h}) ∧
  (∀ z ∈ used, ∀ w ∈ used, z ≠ w → (f z ∩ f w).card ≤ 1) ∧
  (∀ z ∈ used, ∀ w ∈ used, z ≠ w → clash z w → Disjoint (f z) (f w)) ∧
  (∀ l ∈ g, ∀ p ∈ ({a,b,c,d,e,h} : Finset (ℝ × ℝ)), ∃ z ∈ l, p ∈ f z)) →
  ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∈ g →
  False

def H4 : Prop :=
  let fH : Fin 7 → ℤ := ![-2,-1,-1,0,1,1,2]
  let fB (i j : ZMod 2) : Fin 7 → ZMod 2 := ![i,0,1,j,0,1,i+j]
  let tH (k : ℕ) : Fin 7 → ℤ := if k = 1 then ![-2,-1,-1,0,0,1,1] else ![-2,-2,-1,0,0,1,1]
  let tB (k : ℕ) : Fin 7 → ZMod 2 := if k = 1 then ![1,0,1,0,1,0,1] else ![0,1,1,0,1,0,1]
  let tbl (h j k : Fin 7 → ℤ) (b c d : Fin 7 → ZMod 2) (C : ℤ) : Finset (Fin 7 × Fin 7 × Fin 7) :=
  Finset.univ.filter fun z => h z.1 + j z.2.1 + k z.2.2 = C ∧ b z.1 + c z.2.1 + d z.2.2 = 0
  ∀ table : Finset (Fin 7 × Fin 7 × Fin 7),
  ((∃ i j : ZMod 2, table = tbl fH fH fH (fB i j) (fB i j) (fB i j) 0) ∨
  table = tbl (tH 1) (tH 1) (tH 2) (tB 1) (tB 1) (tB 2) (-1)) →
  ∀ g : Finset (Finset (Fin 7 × Fin 7 × Fin 7)),
  let clash (m n : Fin 7 × Fin 7 × Fin 7) := m.1 = n.1 ∨ m.2.1 = n.2.1 ∨ m.2.2 = n.2.2
  let used := g.biUnion id
  let users z := g.filter fun l => z ∈ l
  let tier r := used.filter fun z => (users z).card = r
  g.card = 10 →
  (∀ l ∈ g, l ⊆ table ∧ l.card = 7 ∧
  l.image Prod.fst = Finset.univ ∧ l.image (fun z => z.2.1) = Finset.univ ∧
  l.image (fun z => z.2.2) = Finset.univ) →
  (∀ z ∈ used, (users z).card ≤ 4) →
  58 + (tier 1).card ≤ 2 * used.card →
  (tier 4).card ≤ 4 → (tier 3).card ≤ 6 →
  (tier 4).card + (tier 3).card ≤ 9 → 3 * (tier 4).card + (tier 3).card ≤ 15 →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, Disjoint (users z) (users w) ∨ 3 ≤ (users z ∩ users w).card) →
  (∀ z ∈ tier 4, ∀ w ∈ tier 4, z ≠ w → ¬ clash z w) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  have t0 : DisjointRows.Thin.TailClosed DisjointRows.Thin.ap DisjointRows.Thin.ms0 := by
    intro g p r sub
    have hfit (l : DisjointRows.Thin.Match) (hl : l ∈ g) :
        (∀ z ∈ l, z.1.val + z.2.1.val + z.2.2.val = 9) ∧ l.card = 7 ∧
        l.image Prod.fst = Finset.univ ∧ l.image (fun z => z.2.1) = Finset.univ ∧
        l.image (fun z => z.2.2) = Finset.univ := by
      have hf := p.fit l hl
      exact ⟨fun z hz => (Finset.mem_filter.mp (hf.sub hz)).2, hf.seven, hf.first, hf.second, hf.third⟩
    by_cases hm24 : ([(0,5,4),(1,2,6),(2,6,1),(3,4,2),(4,0,5),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∈ g
    · exact h3 g p.ten hfit p.cap p.slots p.four p.three p.heavy p.pairs p.pure p.free r.chart hm24
    · by_cases hm25 : ([(0,5,4),(1,6,2),(2,2,5),(3,0,6),(4,4,1),(5,1,3),(6,3,0)] : List (Fin 7 × Fin 7 × Fin 7)).toFinset ∈ g
      · exact h2 g p.ten hfit p.cap p.slots p.four p.three p.heavy p.pairs p.pure p.free r.chart hm24 hm25
      · exact h1 g p.ten hfit p.cap p.slots p.four p.three p.heavy p.pairs p.pure p.free r.chart hm24 hm25
  have mk_small (table : DisjointRows.Thin.Match)
      (ht : (∃ i j : ZMod 2, table = DisjointRows.Thin.fiveTable i j) ∨
        table = DisjointRows.Thin.tiltTable 1 1 2)
      (ms : List (List DisjointRows.Thin.Cell)) : DisjointRows.Thin.TailClosed table ms := by
    intro g p _ _
    have hfit (l : DisjointRows.Thin.Match) (hl : l ∈ g) :
        l ⊆ table ∧ l.card = 7 ∧
        l.image Prod.fst = Finset.univ ∧ l.image (fun z => z.2.1) = Finset.univ ∧
        l.image (fun z => z.2.2) = Finset.univ := by
      have hf := p.fit l hl
      exact ⟨hf.sub, hf.seven, hf.first, hf.second, hf.third⟩
    exact h4 table ht g p.ten hfit p.cap p.slots p.four p.three p.heavy p.pairs p.pure p.free
  have t2 : DisjointRows.Thin.TailClosed (DisjointRows.Thin.fiveTable 0 0) DisjointRows.Thin.ms2 :=
    mk_small (DisjointRows.Thin.fiveTable 0 0) (Or.inl ⟨0, 0, rfl⟩) DisjointRows.Thin.ms2
  have t3 : DisjointRows.Thin.TailClosed (DisjointRows.Thin.fiveTable 0 1) DisjointRows.Thin.ms3 :=
    mk_small (DisjointRows.Thin.fiveTable 0 1) (Or.inl ⟨0, 1, rfl⟩) DisjointRows.Thin.ms3
  have t4 : DisjointRows.Thin.TailClosed (DisjointRows.Thin.fiveTable 1 0) DisjointRows.Thin.ms4 :=
    mk_small (DisjointRows.Thin.fiveTable 1 0) (Or.inl ⟨1, 0, rfl⟩) DisjointRows.Thin.ms4
  have t5 : DisjointRows.Thin.TailClosed (DisjointRows.Thin.fiveTable 1 1) DisjointRows.Thin.ms5 :=
    mk_small (DisjointRows.Thin.fiveTable 1 1) (Or.inl ⟨1, 1, rfl⟩) DisjointRows.Thin.ms5
  have t6 : DisjointRows.Thin.TailClosed (DisjointRows.Thin.tiltTable 1 1 2) DisjointRows.Thin.ms6 :=
    mk_small (DisjointRows.Thin.tiltTable 1 1 2) (Or.inr rfl) DisjointRows.Thin.ms6
  exact DisjointRows.clean_thin (DisjointRows.Thin.reduce_thin t0 t2 t3 t4 t5 t6)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
