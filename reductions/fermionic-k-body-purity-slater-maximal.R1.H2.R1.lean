import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
section
namespace AquilaFiniteCore
private def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n*(n+1)
private def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => fall n r*(n-r)
private def choose (n r : Nat) : Nat := fall n r/fac r
private def sumInt : Nat → (Nat→Int) → Int
  | 0, _ => 0
  | n+1,f => sumInt n f+f n
private def V (k a c i b : Nat) : Int :=
  sumInt (b+1) fun r=> (-1:Int)^r*(choose i r:Int)*(choose (a-c+i) r:Int)*(choose (k-i) (b-r):Int)
private def L (k : Nat) (mat : Array Int) (c b : Nat) : Int :=
  if c < b then mat.getD (c*(k+1)+b) 0
  else if b < c then -mat.getD (b*(k+1)+c) 0 else 0
private def R (k a : Nat) (D : Int) (mat : Array Int) (c i : Nat) : Int :=
  D*((if c=0 then 1 else 0)-(if c=k ∧ i=k then 1 else 0))+
    sumInt (k+1) fun b=>L k mat c b*V k a c i b
private def check (k a : Nat) (D : Int) (mat : Array Int) : Bool :=
  decide (0 < D) && (List.range (k+1)).all (fun c=>
    (List.range (k+1)).all fun i=>decide (0≤R k a D mat c i))
end AquilaFiniteCore
end
section
namespace AquilaFiniteCore
/-- Swap the two finite sums before reduction, so the a-dependent
binomial and the factor C(i,r) are computed only once per r. -/
private def Rnew (k a : Nat) (D : Int) (mat : Array Int) (c i : Nat) : Int :=
  D*((if c=0 then 1 else 0)-(if c=k ∧ i=k then 1 else 0))+
    sumInt (i+1) fun r=> ((-1:Int)^r*(choose i r:Int)*(choose (a-c+i) r:Int))*
      sumInt (k+1) fun b=>if r≤b then L k mat c b*(choose (k-i) (b-r):Int) else 0
private def checkFast (k a : Nat) (D : Int) (mat : Array Int) : Bool :=
  decide (0 < D) && (List.range (k+1)).all (fun c=>
    (List.range (k+1)).all fun i=>decide (0≤Rnew k a D mat c i))
end AquilaFiniteCore
end
section
namespace AquilaBalancedDirectCore37
open AquilaFiniteCore
/-- Original certificate row plus a multiplier of the balanced last-row mirror
identity. No reflection assumption enters this computational check. -/
private def RB (k : Nat) (D : Int) (mat refl : Array Int) (c i : Nat) : Int :=
  Rnew k k D mat c i +
    if c=k then sumInt (k+1) fun b=>refl.getD b 0 *
      (V k k k i b-(-1:Int)^k*V k k k i (k-b)) else 0
private def checkRow (k : Nat) (D : Int) (mat refl : Array Int) (c : Nat) : Bool :=
  (List.range (k+1)).all fun i=>decide (0≤RB k D mat refl c i)
end AquilaBalancedDirectCore37
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionTensorNetwork
private def paired {N d : ℕ} {α : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (e : α ≃ Fin N) (f g : α  →  Fin d) : ℂ :=
  Ψ (f ∘ e.symm) * star (Ψ (g ∘ e.symm))
private abbrev Shape := Fin 3  →  Fin 3  →  ℕ
private abbrev Row (s : Shape) (i : Fin 3) := Σ j : Fin 3, Fin (s i j)
private abbrev Cell (s : Shape) := Σ i : Fin 3, Row s i
private def SymmetricShape (s : Shape) : Prop := ∀ i j, s i j=s j i
private def RowSize (s : Shape) (N : ℕ) : Prop := ∀ i, ∑ j, s i j=N
private noncomputable def rowOrder {s : Shape} {N : ℕ} (h : RowSize s N) (i : Fin 3) :
    Row s i ≃ Fin N :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using h i)
private def rowWord {s : Shape} {d : ℕ} (w : Cell s  →  Fin d) (i : Fin 3) : Row s i  →  Fin d :=
  fun j => w ⟨i,j⟩
private def colWord {s : Shape} {d : ℕ} (hs : SymmetricShape s) (w : Cell s  →  Fin d)
    (i : Fin 3) : Row s i  →  Fin d :=
  fun j => w ⟨j.1,⟨i,Fin.cast (hs i j.1) j.2⟩⟩
private noncomputable def networkTerm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (w : Cell s  →  Fin d) : ℂ :=
  ∏ i, paired Ψ (rowOrder h i) (rowWord w i) (colWord hs w i)
private noncomputable def network {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) : ℂ :=
  ∑ w : Cell s  →  Fin d, networkTerm Ψ s hs h w
private def permShape (s : Shape) (π : Equiv.Perm (Fin 3)) : Shape := fun i j=>s (π i) (π j)
private def rowPerm (s : Shape) (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Row (permShape s π) i ≃ Row s (π i) :=
  Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (s (π i) j)) π
private def cellPerm (s : Shape) (π : Equiv.Perm (Fin 3)) :
    Cell (permShape s π) ≃ Cell s :=
  (Equiv.sigmaCongrRight (rowPerm s π)).trans (Equiv.sigmaCongrLeft π)
private def lengths (n k c b : ℕ) : Shape :=
  ![![k-b,b,n-k],![b,n-b-c,c],![n-k,c,k-c]]
end FermionTensorNetwork
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork
namespace FermionNetworkConcat
private def rowSplit (t : Fin 3→ℕ) : (Σ j : Fin 3,Fin (t j)) ≃ (Fin (t 0)⊕Fin (t 1))⊕Fin (t 2) where
  toFun x := by
    rcases x with ⟨j,i⟩
    revert i
    refine Fin.cases (fun i=>.inl (.inl i)) (fun j=>?_) j
    refine Fin.cases (fun i=>.inl (.inr i)) (fun j=>?_) j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact fun i=>.inr i
  invFun x := match x with
    | .inl (.inl i) => ⟨0,i⟩
    | .inl (.inr i) => ⟨1,i⟩
    | .inr i => ⟨2,i⟩
  left_inv x := by rcases x with ⟨j,i⟩; fin_cases j <;> rfl
  right_inv x := by rcases x with (x|x)|x <;> rfl
private def order3 {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) : (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (rowSplit t).trans (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (t 2)))).trans finSumFinEquiv).trans (finCongr ((sum3 t).symm.trans h)))
end FermionNetworkConcat
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkConcat
namespace FermionNetworkBiPerm
private def biShape (s : Shape) (p q : Equiv.Perm (Fin 3)) : Shape := fun i j => s (p i) (q j)
set_option maxHeartbeats 0 in
lemma biSize {s : Shape} {N : ℕ} (h : RowSize s N) (p q : Equiv.Perm (Fin 3)) :
    RowSize (biShape s p q) N := by
  intro i
  exact (Equiv.sum_comp q (s (p i))).trans (h (p i))
private def biRow (s : Shape) (p q : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Row (biShape s p q) i ≃ Row s (p i) :=
  Equiv.sigmaCongrLeft (β := fun j : Fin 3 => Fin (s (p i) j)) q
private def biCell (s : Shape) (p q : Equiv.Perm (Fin 3)) : Cell (biShape s p q) ≃ Cell s :=
  (Equiv.sigmaCongrRight (biRow s p q)).trans (Equiv.sigmaCongrLeft p)
private def biCol (s : Shape) (hs : SymmetricShape s) (p q : Equiv.Perm (Fin 3))
    (ht : SymmetricShape (biShape s p q)) (j : Fin 3) :
    Row (biShape s p q) j ≃ Row s (q j) :=
  (Equiv.sigmaCongrRight (fun i => finCongr ((ht j i).trans (hs (p i) (q j))))).trans
    (Equiv.sigmaCongrLeft (β := fun i : Fin 3 => Fin (s (q j) i)) p)
set_option maxHeartbeats 0 in
lemma row_word_bi {d : ℕ} (s : Shape) (p q : Equiv.Perm (Fin 3)) (w : Cell s → Fin d) (i : Fin 3) :
    rowWord (w ∘ biCell s p q) i = rowWord w (p i) ∘ biRow s p q i := rfl
set_option maxHeartbeats 0 in
lemma col_word_bi {d : ℕ} (s : Shape) (hs : SymmetricShape s) (p q : Equiv.Perm (Fin 3))
    (ht : SymmetricShape (biShape s p q)) (w : Cell s → Fin d) (j : Fin 3) :
    colWord ht (w ∘ biCell s p q) j = colWord hs w (q j) ∘ biCol s hs p q ht j := by
  funext x
  rcases x with ⟨i,x⟩
  rfl
private noncomputable def signC {N : ℕ} (r : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign r : ℤˣ) : ℤ)
set_option maxHeartbeats 0 in
lemma star_signC {N : ℕ} (r : Equiv.Perm (Fin N)) : star (signC r) = signC r := by
  unfold signC
  simp
private def orderPerm {N : ℕ} {α β : Type*} (e : α ≃ Fin N) (e' : β ≃ Fin N) (r : α ≃ β) :
    Equiv.Perm (Fin N) := (e.symm.trans r).trans e'
set_option maxHeartbeats 0 in
lemma perm_amplitude {N d : ℕ} {α β : Type*} (Ψ : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (e : α ≃ Fin N) (e' : β ≃ Fin N) (r : α ≃ β)
    (f : β → Fin d) :
    Ψ ((f ∘ r) ∘ e.symm) = signC (orderPerm e e' r) * Ψ (f ∘ e'.symm) := by
  have hf : (f ∘ r) ∘ e.symm = (f ∘ e'.symm) ∘ orderPerm e e' r := by
    funext i
    simp [orderPerm, Function.comp_apply]
  rw [hf, ha (orderPerm e e' r)]
  rfl
private noncomputable def rowSign {N : ℕ} (s : Shape) (h : RowSize s N) (p q : Equiv.Perm (Fin 3)) (i : Fin 3) : ℂ :=
  signC (orderPerm (order3 (biShape s p q i) (biSize h p q i)) (order3 (s (p i)) (h (p i))) (biRow s p q i))
private noncomputable def colSign {N : ℕ} (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (p q : Equiv.Perm (Fin 3)) (ht : SymmetricShape (biShape s p q)) (j : Fin 3) : ℂ :=
  signC (orderPerm (order3 (biShape s p q j) (biSize h p q j)) (order3 (s (q j)) (h (q j))) (biCol s hs p q ht j))
private noncomputable def totalSign {N : ℕ} (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (p q : Equiv.Perm (Fin 3)) (ht : SymmetricShape (biShape s p q)) : ℂ :=
  (∏ i, rowSign s h p q i) * (∏ j, colSign s hs h p q ht j)
/- Typed adapter to the parent's exact private-definition theorem. This also
works when the separately compiled parent has private constants distinct in
name but definitionally equal to the local transparent copies. -/
set_option maxHeartbeats 0 in
theorem networkTerm_explicit_local {N d : ℕ} (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (w : Cell s→Fin d) :
    networkTerm Ψ s hs h w =
      ∏ i, paired Ψ (order3 (s i) (h i)) (rowWord w i) (colWord hs w i) :=
  networkTerm_explicit Ψ ha s hs h w
set_option maxHeartbeats 0 in
lemma network_shape_congr_local {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (s t : Shape) (hs : SymmetricShape s) (ht : SymmetricShape t)
    (h : RowSize s N) (h' : RowSize t N) (he : s=t) :
    network Ψ s hs h=network Ψ t ht h' := by
  subst t
  rfl
set_option maxHeartbeats 0 in
theorem term_biperm {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (p q : Equiv.Perm (Fin 3))
    (ht : SymmetricShape (biShape s p q)) (w : Cell s → Fin d) :
    networkTerm Ψ (biShape s p q) ht (biSize h p q) (w ∘ biCell s p q) =
      totalSign s hs h p q ht * networkTerm Ψ s hs h w := by
  rw [networkTerm_explicit_local Ψ ha, networkTerm_explicit_local Ψ ha]
  let R (i : Fin 3) := Ψ (rowWord w i ∘ (order3 (s i) (h i)).symm)
  let C (i : Fin 3) := star (Ψ (colWord hs w i ∘ (order3 (s i) (h i)).symm))
  have hterm (i : Fin 3) :
      paired Ψ (order3 (biShape s p q i) (biSize h p q i))
        (rowWord (w ∘ biCell s p q) i) (colWord ht (w ∘ biCell s p q) i) =
        (rowSign s h p q i * colSign s hs h p q ht i) * (R (p i) * C (q i)) := by
    unfold paired
    rw [row_word_bi s p q w i, col_word_bi s hs p q ht w i]
    rw [perm_amplitude Ψ ha _ (order3 (s (p i)) (h (p i))) (biRow s p q i)]
    rw [perm_amplitude Ψ ha _ (order3 (s (q i)) (h (q i))) (biCol s hs p q ht i)]
    rw [star_mul, star_signC]
    change rowSign s h p q i * R (p i) * (C (q i) * colSign s hs h p q ht i) = _
    ring
  calc
    _ = ∏ i, (rowSign s h p q i * colSign s hs h p q ht i) * (R (p i) * C (q i)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact hterm i
    _ = ((∏ i, rowSign s h p q i) * (∏ i, colSign s hs h p q ht i)) *
        ((∏ i, R (p i)) * (∏ i, C (q i))) := by
      simp only [Finset.prod_mul_distrib]
    _ = totalSign s hs h p q ht * (∏ i, R i * C i) := by
      rw [Equiv.prod_comp p R, Equiv.prod_comp q C, Finset.prod_mul_distrib]
      rfl
    _ = _ := rfl
set_option maxHeartbeats 0 in
theorem network_biperm {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (p q : Equiv.Perm (Fin 3))
    (ht : SymmetricShape (biShape s p q)) :
    network Ψ (biShape s p q) ht (biSize h p q) =
      totalSign s hs h p q ht * network Ψ s hs h := by
  unfold network
  let e := Equiv.arrowCongr (biCell s p q).symm (Equiv.refl (Fin d))
  rw [← Equiv.sum_comp e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change networkTerm Ψ _ _ _ (w ∘ biCell s p q) = _
  exact term_biperm Ψ ha s hs h p q ht w
end FermionNetworkBiPerm
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork
namespace FermionNetworkScale
private def scale (n k c b : ℕ) : ℕ :=
  (n.choose k)^2 * k.choose c * n.choose c * k.choose b * (n-c).choose b
private noncomputable def M {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (k c b : ℕ)
    (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) : ℝ :=
  (scale N k c b:ℝ)*(network Ψ (lengths N k c b) (lengths_symmetric N k c b)
    (lengths_size N k c b hk hc hb)).re
end FermionNetworkScale
end
section
open BigOperators Equiv
namespace FermionOrder3Pure38
private def rowSplit (t : Fin 3→ℕ) : (Σ j : Fin 3,Fin (t j)) ≃ (Fin (t 0)⊕Fin (t 1))⊕Fin (t 2) where
  toFun x := by
    rcases x with ⟨j,i⟩
    revert i
    refine Fin.cases (fun i=>.inl (.inl i)) (fun j=>?_) j
    refine Fin.cases (fun i=>.inl (.inr i)) (fun j=>?_) j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact fun i=>.inr i
  invFun x := match x with
    | .inl (.inl i) => ⟨0,i⟩
    | .inl (.inr i) => ⟨1,i⟩
    | .inr i => ⟨2,i⟩
  left_inv x := by rcases x with ⟨j,i⟩; fin_cases j <;> rfl
  right_inv x := by rcases x with (x|x)|x <;> rfl
set_option maxHeartbeats 0 in
lemma sum3 (t : Fin 3→ℕ) : (∑ j,t j)=t 0+t 1+t 2 := by simp [Fin.sum_univ_succ]; omega
private def order3 {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) : (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (rowSplit t).trans (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (t 2)))).trans finSumFinEquiv).trans (finCongr ((sum3 t).symm.trans h)))
set_option maxHeartbeats 0 in
lemma order3_val {N : Nat} (t : Fin 3→Nat) (h : ∑ j,t j=N)
    (j : Fin 3) (i : Fin (t j)) :
    (order3 t h ⟨j,i⟩).val =
      if j=0 then i.val else if j=1 then t 0+i.val else t 0+t 1+i.val := by
  fin_cases j <;> simp [order3,rowSplit,Equiv.trans_apply] <;> rfl
set_option maxHeartbeats 0 in
lemma order3_lt_iff {N : Nat} (t : Fin 3→Nat) (h : ∑ j,t j=N)
    (x y : Σ j : Fin 3,Fin (t j)) :
    order3 t h x < order3 t h y ↔ x.1<y.1 ∨ x.1=y.1 ∧ x.2.val<y.2.val := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  rw [Fin.lt_def,order3_val,order3_val]
  have hu := u.isLt
  have hv := v.isLt
  fin_cases i <;> fin_cases j <;> simp at * <;> omega
end FermionOrder3Pure38
end
section
open BigOperators Equiv
namespace FermionBlockSignPure38
private def signFactor (t : Fin 3→Nat) (q : Equiv.Perm (Fin 3)) : ℤˣ :=
  ∏ l : Fin 3, ∏ j : Fin 3,
    (if j<l ∧ q l<q j then (-1:ℤˣ) else 1)^(t (q j)*t (q l))
/- General inversion count for an equivalence that permutes whole blocks
but preserves the numerical coordinate inside each block. Size transports
are allowed: this applies directly to both rows and columns of the network. -/
set_option maxHeartbeats 0 in
theorem ordered_sign {N : Nat} (t t' : Fin 3→Nat)
    (e : (Σ j : Fin 3,Fin (t' j)) ≃ Fin N)
    (e' : (Σ j : Fin 3,Fin (t j)) ≃ Fin N)
    (he' : ∀ x y, e x < e y ↔ x.1<y.1 ∨ x.1=y.1 ∧ x.2.val<y.2.val)
    (hr' : ∀ x y, e' x < e' y ↔ x.1<y.1 ∨ x.1=y.1 ∧ x.2.val<y.2.val)
    (q : Equiv.Perm (Fin 3))
    (r : (Σ j : Fin 3,Fin (t' j)) ≃ (Σ j : Fin 3,Fin (t j)))
    (hr1 : ∀ x,(r x).1=q x.1) (hr2 : ∀ x,(r x).2.val=x.2.val)
    (hsize : ∀ j,t' j=t (q j)) :
    Equiv.Perm.sign ((e.symm.trans r).trans e')=signFactor t q := by
  classical
  let A := Σ j : Fin 3,Fin (t' j)
  let σ : Equiv.Perm (Fin N) := (e.symm.trans r).trans e'
  let f (x y : Fin N) : ℤˣ := if x<y then (if σ x<σ y then 1 else -1) else 1
  let g (l j : Fin 3) : ℤˣ := if j<l ∧ q l<q j then -1 else 1
  have hs (x : A) : σ (e x)=e' (r x) := by simp [σ]
  have point (x y : A) : f (e x) (e y)=g y.1 x.1 := by
    unfold f g
    rw [hs,hs]
    have he := he' x y
    have hr := hr' (r x) (r y)
    change (e x<e y ↔ _) at he
    rw [hr2,hr2,hr1,hr1] at hr
    simp only [he,hr]
    by_cases hxy : x.1=y.1
    · have hq : q x.1=q y.1 := congrArg q hxy
      simp only [hxy,hq,lt_irrefl,true_and,false_or,false_and,if_false]
      split_ifs <;> rfl
    · have hq : q x.1≠q y.1 := fun hh=>hxy (q.injective hh)
      simp only [hxy,hq,false_and,or_false]
      rcases lt_or_gt_of_ne hxy with hlt|hgt
      · rcases lt_or_gt_of_ne hq with hl|hg
        · simp [hlt,hl,not_lt_of_ge hl.le]
        · simp [hlt,hg,not_lt_of_ge hg.le]
      · simp [not_lt_of_ge hgt.le]
  have hprod : σ.sign = ∏ y : Fin N,∏ x : Fin N,f x y := by
    rw [σ.sign_eq_prod_prod_Iio]
    apply Finset.prod_congr rfl
    intro y _
    have he : Finset.Iio y = Finset.univ.filter (fun x : Fin N=>x<y) := by ext x; simp
    rw [he,Finset.prod_filter]
  have hcomp : (∏ y : Fin N,∏ x : Fin N,f x y) =
      ∏ y : A,∏ x : A,f (e x) (e y) := by
    rw [←Equiv.prod_comp e (fun y : Fin N=>∏ x : Fin N,f x y)]
    apply Finset.prod_congr rfl
    intro y _
    exact (Equiv.prod_comp e (fun x : Fin N=>f x (e y))).symm
  change σ.sign = _
  rw [hprod,hcomp]
  simp_rw [point]
  change (∏ y : (Σ j : Fin 3,Fin (t' j)), ∏ x : (Σ j : Fin 3,Fin (t' j)),g y.1 x.1) = _
  rw [Fintype.prod_sigma]
  unfold signFactor
  apply Finset.prod_congr rfl
  intro l _
  simp_rw [Fintype.prod_sigma,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hsize]
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [←pow_mul]
end FermionBlockSignPure38
end
section
open BigOperators Equiv FermionBlockSignPure38
namespace FermionShapePure38
private abbrev Shape := Fin 3→Fin 3→Nat
private def biShape (s : Shape) (p q : Equiv.Perm (Fin 3)) : Shape := fun i j=>s (p i) (q j)
private def permShape (s : Shape) (p : Equiv.Perm (Fin 3)) : Shape := fun i j=>s (p i) (p j)
private def lengths (n k c b : Nat) : Shape := ![![k-b,b,n-k],![b,n-b-c,c],![n-k,c,k-c]]
private def invExp (t : Fin 3→Nat) (q : Equiv.Perm (Fin 3)) : Nat :=
  ∑ l : Fin 3,∑ j : Fin 3,if j<l ∧ q l<q j then t (q j)*t (q l) else 0
set_option maxHeartbeats 0 in
theorem signFactor_pow (t : Fin 3→Nat) (q : Equiv.Perm (Fin 3)) :
    signFactor t q=(-1:ℤˣ)^invExp t q := by
  unfold signFactor invExp
  have he (l j : Fin 3) : (if j<l ∧ q l<q j then (-1:ℤˣ) else 1)^(t (q j)*t (q l)) =
      (-1:ℤˣ)^(if j<l ∧ q l<q j then t (q j)*t (q l) else 0) := by
    split_ifs <;> simp
  simp_rw [he,Finset.prod_pow_eq_pow_sum]
private def totalExp (s : Shape) (p q : Equiv.Perm (Fin 3)) : Nat :=
  (∑ i,invExp (s (p i)) q)+(∑ j,invExp (s (q j)) p)
private def p02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def p201 : Equiv.Perm (Fin 3) := p02.trans p01
private def ident : Equiv.Perm (Fin 3) := Equiv.refl _
set_option maxHeartbeats 0 in
lemma neg_pow_two_mul (m : Nat) : (-1:ℤˣ)^(2*m)=1 := by
  rw [pow_mul]
  have h : (-1:ℤˣ)^2=1 := by decide
  simp [h]
set_option maxHeartbeats 0 in
lemma neg_pow_sq (k : Nat) : (-1:ℤˣ)^(k*k)=(-1:ℤˣ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have he : (k+1)*(k+1)=k+1+k*(k+1) := by ring
    rw [he,pow_add]
    obtain ⟨r,hr⟩:=Nat.even_mul_succ_self k
    rw [hr,show r+r=2*r by omega,neg_pow_two_mul,mul_one]
set_option maxHeartbeats 0 in
lemma balanced_shape (k b : Nat) (hb : b≤k) :
    biShape (lengths (k+k) k k b) ident p01=lengths (k+k) k k (k-b) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [biShape,lengths,ident,p01,Equiv.swap_apply_def] <;> omega
set_option maxHeartbeats 0 in
lemma balanced_exp (k b : Nat) (hb : b≤k) :
    totalExp (lengths (k+k) k k b) ident p01=k*k+2*b*(k-b) := by
  simp [totalExp,invExp,Fin.sum_univ_succ,lengths,ident,p01,Equiv.swap_apply_def]
  have h1 : k+k-k=k := by omega
  have h2 : k+k-b-k=k-b := by omega
  simp [h1,h2]
  ring
set_option maxHeartbeats 0 in
lemma cross_shape (k c : Nat) (hc : c≤k) :
    permShape (lengths (k+k+1) k c k) p12=lengths (k+k+1) (k+1) c (k+1) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [permShape,lengths,p12,Equiv.swap_apply_def] <;> omega
set_option maxHeartbeats 0 in
lemma zero_shape (k : Nat) :
    biShape (lengths (k+k+1) k 0 0) ident p02=lengths (k+k+1) (k+1) 0 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [biShape,lengths,ident,p02,Equiv.swap_apply_def] <;> omega
set_option maxHeartbeats 0 in
lemma zero_exp (k : Nat) :
    totalExp (lengths (k+k+1) k 0 0) ident p02=2*(k*(k+1)) := by
  simp [totalExp,invExp,Fin.sum_univ_succ,lengths,ident,p02,Equiv.swap_apply_def]
  have h : k+k+1-k=k+1 := by omega
  simp [h]
  ring
set_option maxHeartbeats 0 in
lemma last_shape (k : Nat) :
    biShape (lengths (k+k+1) k k k) p12 p201=lengths (k+k+1) (k+1) k 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [biShape,lengths,p12,p201,p01,p02,Equiv.swap_apply_def] <;> omega
set_option maxHeartbeats 0 in
lemma last_exp (k : Nat) :
    totalExp (lengths (k+k+1) k k k) p12 p201=k*k+2*(k*(k+2)) := by
  simp [totalExp,invExp,Fin.sum_univ_succ,lengths,p12,p201,p01,p02,Equiv.swap_apply_def]
  have h1 : k+k+1-k=k+1 := by omega
  have h2 : k+k+1-k-k=1 := by omega
  simp [h1,h2]
  ring
set_option maxHeartbeats 0 in
lemma mirror_shape (k b : Nat) (hb : 1≤b) (hb' : b≤k) :
    biShape (lengths (k+k+1) (k+1) b k) ident p12 =
      lengths (k+k+1) (k+1) (k+1-b) k := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [biShape,lengths,ident,p12,Equiv.swap_apply_def] <;> omega
set_option maxHeartbeats 0 in
lemma mirror_exp (k b : Nat) (hb : 1≤b) (hb' : b≤k) :
    totalExp (lengths (k+k+1) (k+1) b k) ident p12=k*k+2*(b*(k+1-b)) := by
  simp [totalExp,invExp,Fin.sum_univ_succ,lengths,ident,p12,Equiv.swap_apply_def]
  have h1 : k+k+1-(k+1)=k := by omega
  have h2 : k+k+1-k-b=k+1-b := by omega
  simp [h1,h2]
  ring
set_option maxHeartbeats 0 in
lemma null_shape (k : Nat) (hk : 1≤k) :
    biShape (lengths (k+k+1) (k+1) 1 1) ident p02=lengths (k+k+1) (k+1) 1 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [biShape,lengths,ident,p02,Equiv.swap_apply_def] <;> omega
set_option maxHeartbeats 0 in
lemma null_exp (k : Nat) (hk : 1≤k) :
    totalExp (lengths (k+k+1) (k+1) 1 1) ident p02=2*(k*k+4*k-1)+1 := by
  simp [totalExp,invExp,Fin.sum_univ_succ,lengths,ident,p02,Equiv.swap_apply_def]
  have h1 : k+k+1-(k+1)=k := by omega
  have h2 : k+k+1-1-1=2*k-1 := by omega
  try simp [h1,h2]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp
  ring_nf
  omega
end FermionShapePure38
end
section
open BigOperators Equiv FermionTensorNetwork FermionNetworkConcat FermionNetworkBiPerm FermionNetworkScale
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionBalancedNetworkSign42
private def totalSignU {N : ℕ} (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (p q : Equiv.Perm (Fin 3)) (ht : SymmetricShape (biShape s p q)) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (orderPerm (order3 (biShape s p q i) (biSize h p q i))
    (order3 (s (p i)) (h (p i))) (biRow s p q i))) *
  (∏ j, Equiv.Perm.sign (orderPerm (order3 (biShape s p q j) (biSize h p q j))
    (order3 (s (q j)) (h (q j))) (biCol s hs p q ht j)))
set_option maxHeartbeats 0 in
lemma totalSign_cast {N : ℕ} (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (p q : Equiv.Perm (Fin 3)) (ht : SymmetricShape (biShape s p q)) :
    totalSign s hs h p q ht = (((totalSignU s hs h p q ht : ℤˣ) : ℤ) : ℂ) := by
  simp [totalSign, totalSignU, rowSign, colSign, signC, Units.coe_prod]
set_option maxHeartbeats 0 in
lemma order3_val {N : Nat} (t : Fin 3→Nat) (h : ∑ j,t j=N)
    (j : Fin 3) (i : Fin (t j)) :
    (order3 t h ⟨j,i⟩).val =
      if j=0 then i.val else if j=1 then t 0+i.val else t 0+t 1+i.val :=
  FermionOrder3Pure38.order3_val t h j i
set_option maxHeartbeats 0 in
lemma order3_lt_iff {N : Nat} (t : Fin 3→Nat) (h : ∑ j,t j=N)
    (x y : Σ j : Fin 3,Fin (t j)) :
    order3 t h x < order3 t h y ↔
       x.1<y.1 ∨ x.1=y.1 ∧ x.2.val<y.2.val :=
  FermionOrder3Pure38.order3_lt_iff t h x y
private abbrev signFactor := FermionBlockSignPure38.signFactor
set_option maxHeartbeats 0 in
theorem ordered_sign {N : Nat} (t t' : Fin 3→Nat) (h : ∑ j,t j=N)
    (h' : ∑ j,t' j=N) (q : Equiv.Perm (Fin 3))
    (r : (Σ j : Fin 3,Fin (t' j)) ≃ (Σ j : Fin 3,Fin (t j)))
    (hr1 : ∀ x,(r x).1=q x.1) (hr2 : ∀ x,(r x).2.val=x.2.val)
    (hsize : ∀ j,t' j=t (q j)) :
    Equiv.Perm.sign (orderPerm (order3 t' h') (order3 t h) r)=signFactor t q :=
  FermionBlockSignPure38.ordered_sign t t' (order3 t' h') (order3 t h)
    (order3_lt_iff t' h') (order3_lt_iff t h) q r hr1 hr2 hsize
set_option maxHeartbeats 0 in
theorem totalSign_formula {N : Nat} (s : Shape) (hs : SymmetricShape s)
    (h : RowSize s N) (p q : Equiv.Perm (Fin 3))
    (ht : SymmetricShape (biShape s p q)) :
    totalSignU s hs h p q ht =
      (∏ i,signFactor (s (p i)) q)*(∏ j,signFactor (s (q j)) p) := by
  unfold totalSignU
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply ordered_sign
    · intro x; rfl
    · intro x; rfl
    · intro j; rfl
  · apply Finset.prod_congr rfl
    intro j _
    apply ordered_sign
    · intro x
      rcases x with ⟨i,x⟩
      rfl
    · intro x
      rcases x with ⟨i,x⟩
      rfl
    · intro i
      exact (ht j i).trans (hs (p i) (q j))
set_option maxHeartbeats 0 in
theorem totalSign_pow {N : Nat} (s : Shape) (hs : SymmetricShape s)
    (h : RowSize s N) (p q : Equiv.Perm (Fin 3))
    (ht : SymmetricShape (biShape s p q)) :
    totalSignU s hs h p q ht=(-1:ℤˣ)^FermionShapePure38.totalExp s p q := by
  rw [totalSign_formula]
  simp_rw [FermionShapePure38.signFactor_pow,Finset.prod_pow_eq_pow_sum,←pow_add,FermionShapePure38.totalExp]
set_option maxHeartbeats 0 in
lemma scale_reflect (k b : Nat) (hb : b≤k) :
    scale (k+k) k k (k-b)=scale (k+k) k k b := by
  unfold scale
  have h : (k+k-k)=k := by omega
  rw [h,Nat.choose_symm hb]
/- In a balanced contraction, switching the first two column blocks
reflects the last row with sign (-1)^k. -/
set_option maxHeartbeats 4000000 in
theorem balanced_flip {k d : Nat} (Ψ : (Fin (k+k)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (b : Nat) (hb : b≤k) :
    M Ψ k k (k-b) (by omega) (by omega) (by omega) =
      (-1:ℝ)^k*M Ψ k k b (by omega) (by omega) hb := by
  let s := lengths (k+k) k k b
  let hs : SymmetricShape s := lengths_symmetric (k+k) k k b
  let h : RowSize s (k+k) := lengths_size (k+k) k k b (by omega) (by omega) hb
  let p := FermionShapePure38.ident
  let q := FermionShapePure38.p01
  have he : biShape s p q=lengths (k+k) k k (k-b) :=
    FermionShapePure38.balanced_shape k b hb
  let ht : SymmetricShape (biShape s p q) := he.symm ▸ lengths_symmetric (k+k) k k (k-b)
  have hnet : network Ψ (biShape s p q) ht (biSize h p q) =
      totalSign s hs h p q ht * network Ψ s hs h := network_biperm Ψ ha s hs h p q ht
  let sb : Shape := lengths (k+k) k k (k-b)
  let hsb : SymmetricShape sb := lengths_symmetric (k+k) k k (k-b)
  let hb' : RowSize sb (k+k) := lengths_size (k+k) k k (k-b) (by omega) (by omega) (by omega)
  have hshape : network Ψ (biShape s p q) ht (biSize h p q) = network Ψ sb hsb hb' :=
    network_shape_congr_local Ψ (biShape s p q) sb ht hsb (biSize h p q) hb' he
  have hsign := totalSign_pow s hs h p q ht
  have hexp : FermionShapePure38.totalExp s p q=k*k+2*b*(k-b) :=
    FermionShapePure38.balanced_exp k b hb
  rw [hexp,pow_add,FermionShapePure38.neg_pow_sq,
      show 2*b*(k-b)=2*(b*(k-b)) by ring,FermionShapePure38.neg_pow_two_mul,mul_one] at hsign
  have hsignC : totalSign s hs h p q ht = (((((-1:ℤˣ)^k : ℤˣ):ℤ):ℂ)) :=
    (totalSign_cast s hs h p q ht).trans (congrArg (fun z : ℤˣ => ((z:ℤ):ℂ)) hsign)
  have hnet' : network Ψ sb hsb hb' =
      (((((-1:ℤˣ)^k : ℤˣ):ℤ):ℂ))*network Ψ s hs h :=
    hshape.symm.trans (hnet.trans (congrArg (fun z : ℂ => z*network Ψ s hs h) hsignC))
  have hreal : (network Ψ sb hsb hb').re = (-1:ℝ)^k*(network Ψ s hs h).re := by
    have hh := congrArg Complex.re hnet'
    rcases Int.units_eq_one_or ((-1:ℤˣ)^k) with he'|he'
    · have hre : (-1:ℝ)^k=1 := by
        have him := congrArg (fun z : ℤˣ => ((z:ℤ):ℝ)) he'
        simpa using him
      simpa [he',hre] using hh
    · have hre : (-1:ℝ)^k= -1 := by
        have him := congrArg (fun z : ℤˣ => ((z:ℤ):ℝ)) he'
        simpa using him
      simpa [he',hre] using hh
  change (scale (k+k) k k (k-b):ℝ)*(network Ψ sb hsb hb').re =
    (-1:ℝ)^k*((scale (k+k) k k b:ℝ)*(network Ψ s hs h).re)
  rw [scale_reflect k b hb,hreal]
  ring
end FermionBalancedNetworkSign42
end
section
open BigOperators
namespace AquilaGeneral
private def V (k a : ℕ) (c i b : Fin (k+1)) : ℤ :=
  ∑ r : Fin (k+1), if r.val ≤ b.val then
    (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
      ((a-c.val+i.val).choose r.val : ℤ) *
      ((k-i.val).choose (b.val-r.val) : ℤ)
    else 0
private def R (k a : ℕ) (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ) (c i : Fin (k+1)) : ℤ :=
  d*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
    ∑ b, L c b * V k a c i b
end AquilaGeneral
end
section
open BigOperators
namespace AquilaFiniteCore
set_option maxHeartbeats 0 in
lemma fac_eq (n : ℕ) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih=>rw [fac,ih,Nat.factorial_succ,Nat.mul_comm]
set_option maxHeartbeats 0 in
lemma fall_eq (n r : ℕ) : fall n r=n.descFactorial r := by
  induction r with
  | zero => rfl
  | succ r ih=>rw [fall,ih,Nat.descFactorial_succ,Nat.mul_comm]
set_option maxHeartbeats 0 in
lemma choose_eq (n r : ℕ) : choose n r=n.choose r := by
  rw [choose,fac_eq,fall_eq,Nat.choose_eq_descFactorial_div_factorial]
set_option maxHeartbeats 0 in
lemma sumInt_eq (n : ℕ) (f : ℕ→ℤ) : sumInt n f=∑ r ∈ Finset.range n,f r := by
  induction n with
  | zero=>simp [sumInt]
  | succ n ih=>rw [sumInt,ih,Finset.sum_range_succ]
set_option maxHeartbeats 0 in
lemma V_eq (k a : ℕ) (c i b : Fin (k+1)) : V k a c.val i.val b.val=AquilaGeneral.V k a c i b := by
  unfold V AquilaGeneral.V
  rw [sumInt_eq]
  simp_rw [choose_eq]
  let f (r : ℕ) : ℤ := if r ≤ b.val then (-1:ℤ)^r*(i.val.choose r:ℤ)*((a-c.val+i.val).choose r:ℤ)*((k-i.val).choose (b.val-r):ℤ) else 0
  change _ = ∑ r : Fin (k+1),f r
  rw [Fin.sum_univ_eq_sum_range f]
  have he : (∑ r ∈ Finset.range (b.val+1),(-1:ℤ)^r*(i.val.choose r:ℤ)*((a-c.val+i.val).choose r:ℤ)*((k-i.val).choose (b.val-r):ℤ))=
      ∑ r ∈ Finset.range (b.val+1),f r := by
    apply Finset.sum_congr rfl
    intro r hr
    simp [f,Nat.le_of_lt_succ (Finset.mem_range.mp hr)]
  rw [he]
  apply Finset.sum_subset
  · intro r hr
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; have := b.isLt; omega)
  · intro r hr hn
    simp [f,show ¬r ≤ b.val by intro hh; exact hn (Finset.mem_range.mpr (by omega))]
end AquilaFiniteCore
end
section
open BigOperators
namespace AquilaFiniteCore
set_option maxHeartbeats 0 in
lemma L_skew (k : ℕ) (mat : Array ℤ) (c b : ℕ) : L k mat c b= -L k mat b c := by
  unfold L
  by_cases h : c<b
  · simp [h,not_lt_of_ge h.le]
  · by_cases h' : b<c
    · simp [h,h']
    · simp [h,h']
set_option maxHeartbeats 0 in
lemma R_eq (k a : ℕ) (D : ℤ) (mat : Array ℤ) (c i : Fin (k+1)) :
    R k a D mat c.val i.val =
      AquilaGeneral.R k a D (fun c b=>L k mat c.val b.val) c i := by
  unfold R AquilaGeneral.R
  rw [sumInt_eq]
  have hz : (c.val=0)↔c=0 := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hk : (c.val=k)↔c=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hik : (i.val=k)↔i=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  simp only [hz,hk,hik]
  congr 1
  rw [←Fin.sum_univ_eq_sum_range (fun b=>L k mat c.val b*V k a c.val i.val b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [V_eq]
set_option maxHeartbeats 0 in
theorem cert_of_check (k a : ℕ) (D : ℤ) (mat : Array ℤ) (h : check k a D mat=true) :
    ∃ d : ℤ,∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0<d ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0≤AquilaGeneral.R k a d L c i) := by
  unfold check at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨D,(fun c b=>L k mat c.val b.val),h.1,fun c b=>L_skew k mat c.val b.val,?_⟩
  intro c i
  rw [←R_eq]
  exact h.2 c.val (List.mem_range.mpr c.isLt) i.val (List.mem_range.mpr i.isLt)
end AquilaFiniteCore
end
section
open BigOperators
namespace AquilaFiniteCore
set_option maxHeartbeats 0 in
lemma Rnew_eq (k a c i : ℕ) (D : ℤ) (mat : Array ℤ) (hi : i≤k) :
    Rnew k a D mat c i= R k a D mat c i := by
  unfold Rnew R
  congr 1
  simp_rw [sumInt_eq]
  let g (r b : ℕ) : ℤ := if r≤b then
      L k mat c b*((-1:ℤ)^r*(choose i r:ℤ)*(choose (a-c+i) r:ℤ)*(choose (k-i) (b-r):ℤ)) else 0
  have he : (∑ r ∈ Finset.range (i+1),((-1:ℤ)^r*(choose i r:ℤ)*(choose (a-c+i) r:ℤ))*
      (∑ b ∈ Finset.range (k+1),if r≤b then L k mat c b*(choose (k-i) (b-r):ℤ) else 0))=
      ∑ r ∈ Finset.range (i+1),∑ b ∈ Finset.range (k+1),g r b := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold g
    split_ifs <;> ring
  rw [he]
  have hfull : (∑ r ∈ Finset.range (i+1),∑ b ∈ Finset.range (k+1),g r b)=
      ∑ r ∈ Finset.range (k+1),∑ b ∈ Finset.range (k+1),g r b := by
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    · intro r hr hn
      have hlt : i < r := by have : ¬ (r < i+1) := fun h=>hn (Finset.mem_range.mpr h); omega
      apply Finset.sum_eq_zero
      intro b _
      simp [g,choose_eq,Nat.choose_eq_zero_of_lt hlt]
  rw [hfull,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hbk : b≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  unfold V
  rw [sumInt_eq,Finset.mul_sum]
  have he' : (∑ r ∈ Finset.range (b+1),L k mat c b*((-1:ℤ)^r*(choose i r:ℤ)*(choose (a-c+i) r:ℤ)*(choose (k-i) (b-r):ℤ)))=
      ∑ r ∈ Finset.range (b+1),g r b := by
    apply Finset.sum_congr rfl
    intro r hr
    simp [g,Nat.le_of_lt_succ (Finset.mem_range.mp hr)]
  rw [he']
  symm
  apply Finset.sum_subset
  · intro r hr
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
  · intro r hr hn
    simp [g,show ¬ (r≤b) by intro h; exact hn (Finset.mem_range.mpr (by omega))]
set_option maxHeartbeats 0 in
theorem cert_of_checkFast (k a : ℕ) (D : ℤ) (mat : Array ℤ) (h : checkFast k a D mat=true) :
    ∃ d : ℤ,∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0<d ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0≤AquilaGeneral.R k a d L c i) := by
  apply cert_of_check k a D mat
  unfold checkFast at h
  unfold check
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  intro c hc i hi
  rw [←Rnew_eq k a c i D mat (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  exact h.2 c hc i hi
end AquilaFiniteCore
end
section
open BigOperators
namespace AquilaBalancedDirectBridge37
open AquilaGeneral
private def flip {k : Nat} (b : Fin (k+1)) : Fin (k+1) :=
  ⟨k-b.val,by omega⟩
set_option maxHeartbeats 0 in
@[simp] theorem flip_flip {k : Nat} (b : Fin (k+1)) : flip (flip b)=b := by
  apply Fin.ext
  simp [flip]
  omega
private def extra {k : Nat} (T : Fin (k+1)→ℤ) (c i : Fin (k+1)) : ℤ :=
  if c=Fin.last k then
    ∑ b, T b*(V k k c i b-(-1:ℤ)^k*V k k c i (flip b))
  else 0
private def RB (k : Nat) (D : ℤ) (L : Fin (k+1)→Fin (k+1)→ℤ)
    (T : Fin (k+1)→ℤ) (c i : Fin (k+1)) : ℤ :=
  R k k D L c i + extra T c i
set_option maxHeartbeats 0 in
theorem check_sound (k : Nat) (D : ℤ) (mat refl : Array ℤ)
    (h : ∀ c : Fin (k+1), AquilaBalancedDirectCore37.checkRow k D mat refl c.val=true) :
    ∀ c i : Fin (k+1), 0≤RB k D
      (fun c b=>AquilaFiniteCore.L k mat c.val b.val) (fun b=>refl.getD b.val 0) c i := by
  intro c i
  have hh := List.all_eq_true.mp (h c) i.val (List.mem_range.mpr i.isLt)
  have hh' : 0≤AquilaBalancedDirectCore37.RB k D mat refl c.val i.val := of_decide_eq_true hh
  unfold AquilaBalancedDirectCore37.RB at hh'
  rw [AquilaFiniteCore.Rnew_eq k k c.val i.val D mat (by omega),AquilaFiniteCore.R_eq k k D mat c i] at hh'
  unfold RB extra
  have hc : (c.val=k)↔c=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  simp only [hc] at hh'
  by_cases hce : c=Fin.last k
  · subst c
    simp only [if_true] at hh' ⊢
    rw [AquilaFiniteCore.sumInt_eq] at hh'
    have he : (∑ b ∈ Finset.range (k+1), refl.getD b 0 *
      (AquilaFiniteCore.V k k k i.val b-(-1:ℤ)^k*AquilaFiniteCore.V k k k i.val (k-b))) =
       ∑ b : Fin (k+1), refl.getD b.val 0 *
        (V k k (Fin.last k) i b-(-1:ℤ)^k*V k k (Fin.last k) i (flip b)) := by
      rw [←Fin.sum_univ_eq_sum_range (fun b=>refl.getD b 0 *
        (AquilaFiniteCore.V k k k i.val b-(-1:ℤ)^k*AquilaFiniteCore.V k k k i.val (k-b)))]
      apply Finset.sum_congr rfl
      intro b _
      rw [show AquilaFiniteCore.V k k k i.val b.val=V k k (Fin.last k) i b from
        AquilaFiniteCore.V_eq k k (Fin.last k) i b]
      rw [show AquilaFiniteCore.V k k k i.val (k-b.val)=V k k (Fin.last k) i (flip b) from
        AquilaFiniteCore.V_eq k k (Fin.last k) i (flip b)]
    rwa [he] at hh'
  · simpa [hce] using hh'
/- A reflection multiplier gives no contribution on a mirror-symmetric last row. -/
set_option maxHeartbeats 0 in
theorem certificate_bound {k : Nat} (d : ℤ) (L : Fin (k+1)→Fin (k+1)→ℤ)
    (T : Fin (k+1)→ℤ) (d_pos : 0<d) (skew : ∀ c b,L c b= -L b c)
    (nonneg_RB : ∀ c i,0≤RB k d L T c i)
    (u : Fin (k+1)→Fin (k+1)→ℝ)
    (hu : ∀ c i,0≤u c i)
    (hs : ∀ c b,(∑ i,u c i*(V k k c i b:ℝ))=∑ i,u b i*(V k k b i c:ℝ))
    (href : ∀ b : Fin (k+1),
       (∑ i,u (Fin.last k) i*(V k k (Fin.last k) i b:ℝ)) =
       (-1:ℝ)^k*(∑ i,u (Fin.last k) i*(V k k (Fin.last k) i (flip b):ℝ))) :
    u (Fin.last k) (Fin.last k) ≤ ∑ i,u 0 i := by
  let M := fun c b : Fin (k+1) => ∑ i, u c i * (V k k c i b:ℝ)
  have hz : ∑ c, ∑ b, (L c b:ℝ)*M c b=0 := by
    let S : ℝ := ∑ c, ∑ b, (L c b:ℝ)*M c b
    have he : S = -S := by
      calc
        S = ∑ b, ∑ c, (L c b:ℝ)*M c b := Finset.sum_comm
        _ = -S := by
          unfold S
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro c _
          rw [show L c b = -L b c from skew c b,Int.cast_neg]
          change -(L b c:ℝ)*M c b= -((L b c:ℝ)*M b c)
          rw [show M c b=M b c from hs c b]
          ring
    change S=0
    linarith
  have hzero : (∑ c : Fin (k+1),∑ i : Fin (k+1), (extra T c i:ℝ)*u c i)=0 := by
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp only [extra,if_true,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_neg,Int.cast_one]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro b _
      calc
        _ = ∑ i, (T b:ℝ)*(u (Fin.last k) i*(V k k (Fin.last k) i b:ℝ)
           -(-1:ℝ)^k*(u (Fin.last k) i*(V k k (Fin.last k) i (flip b):ℝ))) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (T b:ℝ)*((∑ i,u (Fin.last k) i*(V k k (Fin.last k) i b:ℝ))
           -(-1:ℝ)^k*(∑ i,u (Fin.last k) i*(V k k (Fin.last k) i (flip b):ℝ))) := by
          rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum]
        _ = 0 := by rw [href b,sub_self,mul_zero]
    · intro c _ hc; simp [extra,hc]
    · simp
  have hnon0 : 0 ≤ ∑ c,∑ i,(RB k d L T c i:ℝ)*u c i := by
    apply Finset.sum_nonneg;intro c _
    apply Finset.sum_nonneg;intro i _
    exact mul_nonneg (by exact_mod_cast nonneg_RB c i) (hu c i)
  have he : (∑ c,∑ i,(RB k d L T c i:ℝ)*u c i) =
      (∑ c,∑ i,(R k k d L c i:ℝ)*u c i) + ∑ c,∑ i,(extra T c i:ℝ)*u c i := by
    simp_rw [RB,Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [he,hzero,add_zero] at hnon0
  have hform : (∑ c, ∑ i, (R k k d L c i:ℝ)*u c i) =
      (d:ℝ)*((∑ i,u 0 i)-u (Fin.last k) (Fin.last k)) + ∑ c, ∑ b, (L c b:ℝ)*M c b := by
    have hpoint (c i : Fin (k+1)) : (R k k d L c i:ℝ)*u c i =
        (d:ℝ)*(↑(if c=0 then (1:ℤ) else 0))*u c i -
        (d:ℝ)*(↑(if c=Fin.last k ∧ i=Fin.last k then (1:ℤ) else 0))*u c i +
        (∑ b, (L c b:ℝ)*(V k k c i b:ℝ))*u c i := by
      unfold R
      push_cast
      ring
    have ha : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (d:ℝ)*(↑(if c=0 then (1:ℤ) else 0))*u c i) =
        (d:ℝ)*(∑ i,u 0 i) := by
      rw [Finset.sum_eq_single 0]
      · simp [← Finset.mul_sum]
      · intro c _ hc; simp [hc]
      · simp
    have hb : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (d:ℝ)*(↑(if c=Fin.last k ∧ i=Fin.last k then (1:ℤ) else 0))*u c i) =
        (d:ℝ)*u (Fin.last k) (Fin.last k) := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp only [true_and,if_true]
        rw [Finset.sum_eq_single (Fin.last k)]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · intro c _ hc; simp [hc]
      · simp
    have hc : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (∑ b, (L c b:ℝ)*(V k k c i b:ℝ))*u c i) =
        ∑ c, ∑ b, (L c b:ℝ)*M c b := by
      apply Finset.sum_congr rfl; intro c _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      unfold M
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring
    simp_rw [hpoint,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [ha,hb,hc,mul_sub]
  rw [hform,hz,add_zero] at hnon0
  have hd : 0<(d:ℝ) := by exact_mod_cast d_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnon0 hd)
end AquilaBalancedDirectBridge37
end
section
open BigOperators
namespace JohnsonGenerating
private abbrev Config (j r : ℕ) := (Fin j → Bool × Bool) × (Fin r → Bool)
private def bit (b : Bool) : ℕ := if b then 1 else 0
private def lost (s t : Bool) : ℕ := if s && !t then 1 else 0
private def restCount {j r : ℕ} (s : Config j r) : ℕ := ∑ i, bit (s.2 i)
private def size {j r : ℕ} (s : Config j r) : ℕ :=
  (∑ i, (bit (s.1 i).1 + bit (s.1 i).2)) + restCount s
private def distance {j r : ℕ} (s t : Config j r) : ℕ :=
  (∑ i, (lost (s.1 i).1 (t.1 i).1 + lost (s.1 i).2 (t.1 i).2)) +
    ∑ i, lost (s.2 i) (t.2 i)
private def delta {R : Type*} [Ring R] (p : Bool×Bool) : R :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)
private def character {R : Type*} [CommRing R] {j r : ℕ} (s : Config j r) : R :=
  ∏ i, delta (s.1 i)
section Ring
variable {R : Type*} [CommRing R]
private def atom (x z : R) (s t : Bool) : R := if t then x else if s then z else 1
end Ring
end JohnsonGenerating
end
section
open BigOperators Polynomial
namespace JohnsonGenerating
private noncomputable def ev (j a m b : ℕ) : ℝ :=
    (((1-X)^j * (∑ t ∈ Finset.range (a+1), C ((a.choose t:ℝ)*(m.choose t:ℝ))*X^t)) : ℝ[X]).coeff b
end JohnsonGenerating
end
section
open BigOperators Matrix
namespace JohnsonGenerating
private abbrev Word (n : ℕ) := Fin n → Bool
private def wordSize {n : ℕ} (s : Word n) : ℕ := ∑ i,bit (s i)
private def wordDist {n : ℕ} (s t : Word n) : ℕ := ∑ i,lost (s i) (t i)
private abbrev Vertex (n k : ℕ) := {s : Word n // wordSize s=k}
private def A {n k : ℕ} (b : ℕ) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  fun s t=>if wordDist s.1 t.1=b then 1 else 0
private abbrev Shape (j r : ℕ) := (Fin j × Bool) ⊕ Fin r
private def flatten {j r : ℕ} : Config j r  ≃  (Shape j r → Bool) where
  toFun s := Sum.elim (fun p=>if p.2 then (s.1 p.1).2 else (s.1 p.1).1) s.2
  invFun f := (fun i=>(f (.inl (i,false)),f (.inl (i,true))),fun i=>f (.inr i))
  left_inv s := by rcases s with ⟨p,q⟩; simp
  right_inv f := by funext i; cases i with | inl p => rcases p with ⟨i,b⟩; cases b  <;> rfl | inr i => rfl
private noncomputable def coordEquiv (j r n : ℕ) (hn : 2*j+r=n) : Shape j r  ≃  Fin n :=
  Fintype.equivFinOfCardEq (by simp [Shape]  <;> omega)
private noncomputable def wordEquiv (j r n : ℕ) (hn : 2*j+r=n) : Config j r  ≃  Word n :=
  flatten.trans (Equiv.arrowCongr (coordEquiv j r n hn) (Equiv.refl Bool))
private noncomputable def v {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) : Vertex (k+m) k → ℝ :=
  fun s=>character ((wordEquiv j (k+m-2*j) (k+m) (by omega)).symm s.val)
end JohnsonGenerating
end
section
open BigOperators Matrix
namespace JohnsonGenerating
private def joint {n : ℕ} (s t : Word n) (a b : Bool) : ℕ :=
  ∑ i, if s i=a ∧ t i=b then 1 else 0
private def permVertex {n k : ℕ} (π : Equiv.Perm (Fin n)) : Vertex n k ≃ Vertex n k where
  toFun s := ⟨s.val ∘ π,(wordSize_perm π s.val).trans s.property⟩
  invFun s := ⟨s.val ∘ π.symm,(wordSize_perm π.symm s.val).trans s.property⟩
  left_inv s := by apply Subtype.ext; funext i; simp [Function.comp_apply]
  right_inv s := by apply Subtype.ext; funext i; simp [Function.comp_apply]
private def Radial {n k : ℕ} (G : Matrix (Vertex n k) (Vertex n k) ℝ) : Prop :=
  ∀ s t s' t', wordDist s.val t.val=wordDist s'.val t'.val → G s t=G s' t'
end JohnsonGenerating
end
section
open BigOperators Matrix
namespace FermionSpectralWeights
variable {X J B : Type*} [Fintype X] [DecidableEq X] [Fintype J]
private def realEncoding {Y : Type*} (v : X → Y → ℂ) : Matrix X (Y×Bool) ℝ :=
  fun x p=>if p.2 then (v x p.1).re else (v x p.1).im
end FermionSpectralWeights
end
section
open BigOperators Matrix
namespace JohnsonGenerating
variable {n d : ℕ} {Y : Type*}
private abbrev Tensor (n d : ℕ) (Y : Type*) := ((Fin n → Fin d) × Y) → ℂ
private def signedAct (π : Equiv.Perm (Fin n)) (F : Tensor n d Y) : Tensor n d Y :=
  fun w=>(Equiv.Perm.sign π:ℤ)*F (w.1 ∘ π.symm,w.2)
private noncomputable def choosePerm {k : ℕ} (base s : Vertex n k) : Equiv.Perm (Fin n) :=
  Classical.choose (pair_align s.val s.val base.val base.val (s.property.trans base.property.symm)
    (s.property.trans base.property.symm) (by rw [wordDist_self,wordDist_self]))
private noncomputable def orbit {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) (s : Vertex n k) : Tensor n d Y :=
  signedAct (choosePerm base s) F
variable [Fintype Y]
private noncomputable def realInner (F G : Tensor n d Y) : ℝ := ∑ w, (star (F w)*G w).re
private noncomputable def gram {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  fun s t=>realInner (orbit base F s) (orbit base F t)
end JohnsonGenerating
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionPauli
private abbrev Twin (N d : ℕ) := (Fin N  →  Fin d) × (Fin N  →  Fin d)
private def cross {N d : ℕ} (i j : Fin N) (p : Twin N d) : Twin N d :=
  (fun a => if a=i then p.2 j else p.1 a,
   fun a => if a=j then p.1 i else p.2 a)
private def crossEquiv {N d : ℕ} (i j : Fin N) : Twin N d ≃ Twin N d where
  toFun := cross i j
  invFun := cross i j
  left_inv := cross_twice i j
  right_inv := cross_twice i j
private def leftSwap {N d : ℕ} (i l : Fin N) (p : Twin N d) : Twin N d :=
  (p.1 ∘ Equiv.swap i l,p.2)
private def leftSwapEquiv {N d : ℕ} (i l : Fin N) : Twin N d ≃ Twin N d where
  toFun := leftSwap i l
  invFun := leftSwap i l
  left_inv := leftSwap_twice i l
  right_inv := leftSwap_twice i l
private def twoCopy {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (p : Twin N d) : ℂ :=
  Ψ p.1 * Ψ p.2
private noncomputable def rInner {A : Type*} [Fintype A] (f g : A → ℂ) : ℝ :=
  ∑ a, (star (f a)*g a).re
end FermionPauli
end
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionComplement
private noncomputable def rowPur {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖∑ l, M i l * star (M j l)‖ ^ 2
private noncomputable def colPur {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) : ℝ :=
  ∑ l, ∑ m, ‖∑ i, M i l * star (M i m)‖ ^ 2
private def cutFlip (k R : ℕ) : Fin (k+R) ≃ Fin (R+k) :=
  (finSumFinEquiv (m:=k) (n:=R)).symm.trans
    ((Equiv.sumComm (Fin k) (Fin R)).trans (finSumFinEquiv (m:=R) (n:=k)))
private def cutSwap {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    (Fin (R+k) → Fin d) → ℂ := fun f=>Ψ (f ∘ cutFlip k R)
private def functionPullback {k R d : ℕ} : (Fin (R+k) → Fin d) ≃ (Fin (k+R) → Fin d) where
  toFun f := f ∘ cutFlip k R
  invFun f := f ∘ (cutFlip k R).symm
  left_inv f := by funext i; simp [Function.comp_apply]
  right_inv f := by funext i; simp [Function.comp_apply]
end FermionComplement
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement
namespace FermionPauli
private def zeroIndex (R : ℕ) : Fin (1+R) := Fin.castAdd R (0:Fin 1)
end FermionPauli
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating
private def baseVertex (k m : ℕ) : Vertex (k+m) k :=
  ⟨fun i=>decide (i.val < k),by
    unfold wordSize
    simp only [bit,decide_eq_true_eq,Finset.sum_boole]
    rw [Fin.card_filter_val_lt,Nat.min_eq_right (by omega)]
    rfl⟩
private def blockPerm {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k+m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)
end JohnsonGenerating
end
section
open BigOperators Matrix
namespace JohnsonGenerating
private abbrev ExchangeShape (k m b : ℕ) := (Fin (k-b) ⊕ Fin b) ⊕ (Fin b ⊕ Fin (m-b))
private def exchangeShapeFun {k m b : ℕ} : ExchangeShape k m b → ExchangeShape k m b
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr y) => .inr (.inl y)
  | .inr (.inl z) => .inl (.inr z)
  | .inr (.inr w) => .inr (.inr w)
private def exchangeShapePerm (k m b : ℕ) : Equiv.Perm (ExchangeShape k m b) :=
  ⟨exchangeShapeFun,exchangeShapeFun,exchangeShape_inv,exchangeShape_inv⟩
private def exchangeEquiv (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) : ExchangeShape k m b ≃ Fin (k+m) :=
  (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (by omega : k-b+b=k)))
    (finSumFinEquiv.trans (finCongr (by omega : b+(m-b)=m)))).trans finSumFinEquiv
private def exchange (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) : Equiv.Perm (Fin (k+m)) :=
  (exchangeEquiv k m b hk hm).permCongr (exchangeShapePerm k m b)
variable {n d : ℕ} {Y : Type*} [Fintype Y]
end JohnsonGenerating
end
section
open BigOperators
open FermionTensorNetwork JohnsonGenerating
namespace FermionNineData
private abbrev W (n d : ℕ) := Fin n → Fin d
private def sh (k a c b : ℕ) : Shape := ![![k-b,b,a],![b,k+a-c-b,c],![a,c,k-c]]
private def sigmaFun {ι : Type*} (A : ι→Type*) (D : Type*) : ((Σ i,A i)→D) ≃ (∀ i,A i→D) where
  toFun f i x := f ⟨i,x⟩
  invFun f x := f x.1 x.2
  left_inv f := by funext x; cases x; rfl
  right_inv f := rfl
private def piThree (A : Fin 3→Type*) : (∀ j,A j) ≃ (A 0×A 1)×A 2 where
  toFun f := ((f 0,f 1),f 2)
  invFun w := by
    intro j
    refine Fin.cases w.1.1 (fun i=>?_) j
    refine Fin.cases w.1.2 (fun j=>?_) i
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact w.2
  left_inv f := by funext j; fin_cases j <;> rfl
  right_inv w := by rcases w with ⟨⟨a,b⟩,c⟩; rfl
private abbrev RowWords (s : Shape) (i : Fin 3) (d : ℕ) := (W (s i 0) d × W (s i 1) d) × W (s i 2) d
private abbrev CellWords (s : Shape) (d : ℕ) := (RowWords s 0 d × RowWords s 1 d) × RowWords s 2 d
private def rowWordsEquiv (s : Shape) (i : Fin 3) (d : ℕ) : (Row s i→Fin d) ≃ RowWords s i d :=
  (sigmaFun (fun j=>Fin (s i j)) (Fin d)).trans (piThree (fun j=>W (s i j) d))
private def cellWordsEquiv (s : Shape) (d : ℕ) : (Cell s→Fin d) ≃ CellWords s d :=
  ((sigmaFun (Row s) (Fin d)).trans (Equiv.piCongrRight (fun i=>rowWordsEquiv s i d))).trans (piThree (fun i=>RowWords s i d))
private abbrev Nine (k a c b d : ℕ) := CellWords (sh k a c b) d
private abbrev Expanded (k a c b d : ℕ) :=
  (((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))×W (k-c) d)×(W a d×W c d)×(W a d×W c d)
private def expandEquiv (k a c b d : ℕ) : Nine k a c b d ≃ Expanded k a c b d where
  toFun w := (((w.1.1.1,w.1.2.1),w.2.2),(w.1.1.2,w.1.2.2),(w.2.1.1,w.2.1.2))
  invFun w := (((w.1.1.1,w.2.1.1),(w.1.1.2,w.2.1.2)),(w.2.2,w.1.2))
  left_inv w := by rcases w with ⟨⟨⟨⟨x,y⟩,A⟩,⟨⟨z,v⟩,B⟩⟩,⟨⟨A',B'⟩,l⟩⟩; rfl
  right_inv w := by rcases w with ⟨⟨⟨⟨x,y⟩,⟨z,v⟩⟩,l⟩,⟨A,B⟩,⟨A',B'⟩⟩; rfl
private def freeEquiv (k a c b d : ℕ) (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k) :
    ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d)) ≃ W (k+(k+a-c)) d :=
  let m := k+a-c
  let e := exchangeEquiv k m b hb (by dsimp [m]; omega)
  let f := (Equiv.sumArrowEquivProdArrow (Fin (k-b)⊕Fin b) (Fin b⊕Fin (m-b)) (Fin d)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin (k-b)) (Fin b) (Fin d)).prodCongr
        (Equiv.sumArrowEquivProdArrow (Fin b) (Fin (m-b)) (Fin d)))
  f.symm.trans (Equiv.arrowCongr e (Equiv.refl (Fin d)))
end FermionNineData
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkConcat
namespace FermionNetworkWords
private def concat3 {x y z N d : ℕ} (h : x+y+z=N) (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) : Fin N→Fin d :=
  Fin.append (Fin.append X Y) Z ∘ finCongr h.symm
private def orderPerm {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3)) :
    (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (t j)) π).symm.trans
    (order3 (t ∘ π) ((Equiv.sum_comp π t).trans h))
private def π1 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
private def π2 : Equiv.Perm (Fin 3) := π1.symm
end FermionNetworkWords
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkWords FermionNineData
namespace FermionNetworkExpansion
private def termNine {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : Nine k a c b d) : ℂ :=
  let X : W (k-b) d := w.1.1.1.1
  let Y : W b d := w.1.1.1.2
  let A : W a d := w.1.1.2
  let Z : W b d := w.1.2.1.1
  let V : W (k+a-c-b) d := w.1.2.1.2
  let B : W c d := w.1.2.2
  let A' : W a d := w.2.1.1
  let B' : W c d := w.2.1.2
  let L : W (k-c) d := w.2.2
  (Ψ (concat3 (by omega) X Y A)*star (Ψ (concat3 (by omega) X Z A')))*
  (Ψ (concat3 (by omega) B Z V)*star (Ψ (concat3 (by omega) B' Y V)))*
  (Ψ (concat3 (by omega) B' L A')*star (Ψ (concat3 (by omega) B L A)))
end FermionNetworkExpansion
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating
private def triple {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (c : ℕ) (hc : c ≤ k) :
    Tensor (k+(k+a-c)) d (Fin (k-c)→Fin d) := fun w=>
  ∑ A : Fin a → Fin d, ∑ B : Fin c → Fin d,
    Ψ (Fin.append (w.1 ∘ Fin.castAdd (k+a-c)) A) *
    Ψ (Fin.append B (w.1 ∘ Fin.natAdd k) ∘ finCongr (by omega : k+a=c+(k+a-c))) *
    star (Ψ (Fin.append (Fin.append B w.2 ∘ finCongr (by omega : k=c+(k-c))) A))
end JohnsonGenerating
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionNineData FermionNetworkWords FermionTensorNetwork FermionNetworkExpansion JohnsonGenerating
namespace FermionTripleExpansion
private abbrev FreeData (k a c b d : ℕ) := ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))
private noncomputable def expandedTriple {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FreeData k a c b d) (L : W (k-c) d) : ℂ :=
  ∑ A : W a d, ∑ B : W c d,
    Ψ (concat3 (by omega) w.1.1 w.1.2 A)*Ψ (concat3 (by omega) B w.2.1 w.2.2)*
      star (Ψ (concat3 (by omega) B L A))
end FermionTripleExpansion
end
section
open BigOperators Matrix Polynomial
namespace JohnsonAbstractAlgebra
variable {X J B : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
private noncomputable def sample (S : Subalgebra ℝ (Matrix X X ℝ)) (v : J → X → ℝ) (x : J → X) :
    S →ₗ[ℝ] (J → ℝ) where
  toFun M i := ((M.val) *ᵥ v i) (x i)
  map_add' M N := by funext i; simp [Matrix.add_mulVec]
  map_smul' c M := by funext i; simp [Matrix.smul_mulVec]
end JohnsonAbstractAlgebra
end
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating
private noncomputable def physicalM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hk : k ≤ a) (c b : Fin (k+1)) : ℝ :=
  let F := triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
  let π:=exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
  (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2))
end JohnsonGenerating
end
section
open BigOperators Matrix
namespace JohnsonGenerating
private abbrev JMatrix (n k : ℕ) := Matrix (Vertex n k) (Vertex n k) ℝ
private def allOnes (n k : ℕ) : JMatrix n k := fun _ _=>1
end JohnsonGenerating
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement FermionPauli
namespace FermionFirstContraction
private def beforeAmp {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) (A : Fin R → Fin d)
    (I : Fin k → Fin d) : ℂ :=
  Ψ (Fin.append A I ∘ finCongr (Nat.add_comm k R))
private def firstContraction {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (I L : Fin k → Fin d) (J : Fin (k+R) → Fin d) : ℂ :=
  ∑ A : Fin R → Fin d, beforeAmp Ψ A I * Ψ J * star (beforeAmp Ψ A L)
end FermionFirstContraction
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace FermionLastContraction
private def lastContraction {k R d : ℕ} (Ψ : (Fin (k+R)  →  Fin d)  →  ℂ) :
    (Fin (k+R)  →  Fin d)  →  ℂ :=
  fun f => ∑ A : Fin R → Fin d, ∑ B : Fin k → Fin d,
    Ψ (Fin.append (f ∘ Fin.castAdd R) A) *
      Ψ (Fin.append B (f ∘ Fin.natAdd k)) * star (Ψ (Fin.append B A))
private def permRelabel {N d : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Fin N → Fin d) ≃ (Fin N → Fin d) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by funext i; simp [Function.comp_apply]
  right_inv f := by funext i; simp [Function.comp_apply]
private def signedPerm {N d : ℕ} (σ : Equiv.Perm (Fin N))
    (f : (Fin N → Fin d) → ℂ) : (Fin N → Fin d) → ℂ :=
  fun x => (Equiv.Perm.sign σ:ℤ)*f (x ∘ σ)
private noncomputable def alt {N d : ℕ} (f : (Fin N → Fin d) → ℂ) :
    (Fin N → Fin d) → ℂ :=
  ((Fintype.card (Equiv.Perm (Fin N)):ℝ)⁻¹:ℂ) • ∑ σ, signedPerm σ f
end FermionLastContraction
end
section
open BigOperators Matrix
open FermionPauli FermionLastContraction
namespace JohnsonGenerating
variable {n k d : ℕ} {Y : Type*} [Fintype Y]
private noncomputable def orbitSum (base : Vertex n k) (F : Tensor n d Y) : Tensor n d Y := ∑ s : Vertex n k, orbit base F s
end JohnsonGenerating
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionLastContraction FermionComplement
namespace JohnsonGenerating
private def lastEmbed {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    Tensor (k+(k+a-k)) d (Fin (k-k)→Fin d) :=
  fun w=>Ψ (w.1 ∘ finCongr (by omega : k+a=k+(k+a-k)))
end JohnsonGenerating
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open FermionComplement FermionPauli
namespace FermionReduction
private def CutGoal : Prop :=
  ∀ (d k R : ℕ), 2 ≤ k  →  k ≤ R  →  k+R ≤ d  →
    ∀ Ψ : (Fin (k+R) → Fin d) → ℂ, Antisymmetric Ψ  →
      ∑ f, ‖Ψ f‖^2=1  →
      purity Ψ  ≤  1 / ((k+R).choose k : ℝ)
end FermionReduction
end
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionAquilaReduction
private def PhysicalHypothesis : Prop :=
  ∀ d k R : ℕ, 2 ≤ k  →  k ≤ R  →  k+R ≤ d  →
    ∀ Ψ : (Fin (k+R) → Fin d) → ℂ, Antisymmetric Ψ  →  ∑ f, ‖Ψ f‖^2=1  →
      let C : ℝ := ((k+R).choose k : ℝ)
      let P : ℝ := C^2 * purity Ψ
      ∃ u : Fin (k+1) → Fin (k+1) → ℝ,
        (∀ c i, 0 ≤ u c i)  ∧
        (∀ c b, (∑ i, u c i * (AquilaGeneral.V k R c i b:ℝ)) =
          ∑ i, u b i * (AquilaGeneral.V k R b i c:ℝ))  ∧
        P = ∑ i,u 0 i  ∧  P^2/C  ≤  u (Fin.last k) (Fin.last k)
private def CertificatesHypothesis : Prop :=
  ∀ k R : ℕ, 2 ≤ k  →  k ≤ R  →
    ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ,
      0<D  ∧  (∀ c b, L c b= -L b c)  ∧
      (∀ c i, 0 ≤ AquilaGeneral.R k R D L c i)
end FermionAquilaReduction
end
section
open BigOperators Matrix OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating FermionNetworkScale AquilaBalancedDirectBridge37
namespace FermionBalancedDirectBoundSimple39
/- The balanced certificate uses the original physical row weights of the
merged reduction. Only the extra last-row reflection is new. -/
set_option maxHeartbeats 0 in
theorem cut {k d : Nat} (Ψ : (Fin (k+k)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ w,‖Ψ w‖^2=1)
    (D : ℤ) (L : Fin (k+1)→Fin (k+1)→ℤ) (T : Fin (k+1)→ℤ)
    (hp : 0<D) (hsk : ∀ c b,L c b= -L b c)
    (hcert : ∀ c i,0≤RB k D L T c i) :
    purity Ψ≤1/(Nat.choose (k+k) k:ℝ) := by
  let C : ℝ := ((k+k).choose k:ℝ)
  let P : ℝ := C^2*purity Ψ
  have hC : 0<C := by dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : k≤k+k)
  choose u hu htrace hphysical using (fun c : Fin (k+1)=>physical_weights_trace Ψ ha (le_refl k) c)
  have hnet (c b : Fin (k+1)) : M Ψ k c.val b.val (by omega) (by omega) (by omega) =
      ∑ i,u c i*(AquilaGeneral.V k k c i b:ℝ) := by
    exact (FermionH1.physicalM_eq_networkM Ψ ha (le_refl k) c b).symm.trans (hphysical c b)
  have hs (c b : Fin (k+1)) : (∑ i,u c i*(AquilaGeneral.V k k c i b:ℝ)) =
      ∑ i,u b i*(AquilaGeneral.V k k b i c:ℝ) := by
    rw [←hnet c b,←hnet b c]
    exact contraction_matrix_symmetry Ψ ha k c.val b.val (by omega) (by omega) (by omega)
  have hmirror (b : Fin (k+1)) :
      (∑ i,u (Fin.last k) i*(AquilaGeneral.V k k (Fin.last k) i b:ℝ)) =
        (-1:ℝ)^k*(∑ i,u (Fin.last k) i*(AquilaGeneral.V k k (Fin.last k) i (flip b):ℝ)) := by
    rw [←hnet (Fin.last k) b,←hnet (Fin.last k) (flip b)]
    have h := FermionBalancedNetworkSign42.balanced_flip Ψ ha (k-b.val) (by omega)
    simpa [AquilaBalancedDirectBridge37.flip,show k-(k-b.val)=b.val by omega] using h
  have hbound := certificate_bound D L T hp hsk hcert u hu hs hmirror
  have hP : P=∑ i,u 0 i := by
    apply first_row_total Ψ hn (u 0)
    intro b
    have h:=htrace 0 b
    have he : ((k+k).choose k:ℝ)^2*(k.choose (0:Fin (k+1)).val:ℝ)*((k+k).choose (0:Fin (k+1)).val:ℝ)=((k+k).choose k:ℝ)^2 := by simp
    rw [he] at h
    exact h
  have hQ : P^2/C ≤ u (Fin.last k) (Fin.last k) := by
    let c := Fin.last k
    let base:=baseVertex k (k+k-c.val)
    let F:=triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let ψ := lastEmbed Ψ
    have huLast := last_weight_from_overlap (k:=k) (a:=k) c (le_refl k) base F ψ (lastEmbed_antisymmetric Ψ ha)
      (lastEmbed_norm Ψ hn) (C^3) (by positivity) (u c) (by
        intro b
        have h:=htrace c b
        have he : ((k+k).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+k).choose c.val:ℝ)=C^3 := by simp [c,C,pow_succ,mul_assoc]
        rw [he] at h
        exact h)
    change C^3*(realInner (lastEmbed Ψ) (triple Ψ k (le_refl k)))^2 ≤ u (Fin.last k) (Fin.last k) at huLast
    have hov : realInner (lastEmbed Ψ) (triple Ψ k (le_refl k))=purity Ψ := lastEmbed_overlap Ψ
    rw [hov] at huLast
    have he : P^2/C=C^3*(purity Ψ)^2 := by dsimp [P]; field_simp <;> ring
    rwa [he]
  rw [←hP] at hbound
  have hle : P^2/C≤P := hQ.trans hbound
  have hPpos : 0≤P := by rw [hP];exact Finset.sum_nonneg fun i _=>hu 0 i
  have hh := (div_le_iff₀ hC).mp hle
  have hPC : P≤C := by
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]
  change purity Ψ≤1/C
  apply (le_div_iff₀ hC).2
  have he : 0≤C*(1-purity Ψ*C) := by dsimp [P] at hPC; nlinarith only [hPC]
  linarith [nonneg_of_mul_nonneg_right he hC]
end FermionBalancedDirectBoundSimple39
end

open BigOperators OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionBalancedModular45
/- Generic actual physical bridge: reducing a balanced cut to exact finite
integer rows avoids re-elaborating large certificates in the same file. -/
set_option maxHeartbeats 0 in
lemma cut_from_rows {k d : ℕ} (Ψ : (Fin (k+k)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ w,‖Ψ w‖^2=1)
    (h : ∃ D : ℤ, ∃ mat refl : Array ℤ,0<D ∧
      ∀ c : Fin (k+1),AquilaBalancedDirectCore37.checkRow k D mat refl c.val=true) :
    purity Ψ≤1/(Nat.choose (k+k) k:ℝ) := by
  obtain ⟨D,mat,refl,hp,hrows⟩:=h
  exact FermionBalancedDirectBoundSimple39.cut Ψ ha hn D
    (fun c b=>AquilaFiniteCore.L k mat c.val b.val) (fun b=>refl.getD b.val 0) hp
    (fun c b=>AquilaFiniteCore.L_skew k mat c.val b.val)
    (AquilaBalancedDirectBridge37.check_sound k D mat refl hrows)
end FermionBalancedModular45
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R1
/-- The two exceptional balanced physical cuts. No claim that the relaxation obstruction is physical. -/
def H1 : Prop := ∀ d k : ℕ, (k=16 ∨ k=17) → k+k ≤ d →
  ∀ Ψ : (Fin (k+k)→Fin d)→ℂ, Antisymmetric Ψ →
    ∑ f,‖Ψ f‖^2=1 → purity Ψ ≤ 1/((k+k).choose k:ℝ)
/-- Remaining balanced physical cuts above the finite certificate range. -/
def H2 : Prop := ∀ d k : ℕ, 34≤k → k < 4096*k^5 → k+k ≤ d →
  ∀ Ψ : (Fin (k+k)→Fin d)→ℂ, Antisymmetric Ψ →
    ∑ f,‖Ψ f‖^2=1 → purity Ψ ≤ 1/((k+k).choose k:ℝ)
/-- Finite arithmetic certificate checks for the first eight balanced cuts. -/
def H3 : Prop := ∀ k : ℕ, (k=15 ∨ 18≤k ∧ k≤24) →
  ∃ D : ℤ,∃ mat refl : Array ℤ,0<D ∧
    ∀ c : Fin (k+1),AquilaBalancedDirectCore37.checkRow k D mat refl c.val=true
/-- Finite arithmetic certificate checks for the nine larger balanced cuts. -/
def H4 : Prop := ∀ k : ℕ,25≤k → k≤33 →
  ∃ D : ℤ,∃ mat refl : Array ℤ,0<D ∧
    ∀ c : Fin (k+1),AquilaBalancedDirectCore37.checkRow k D mat refl c.val=true
theorem main : H1→H2→H3→H4→OMA.R_fermionic_k_body_purity_slater_maximal_R1.H2 := by
  intro h1 h2 h3 h4 d k hk hn hklarge hd Ψ ha hnorm
  by_cases hex : k=16 ∨ k=17
  · exact h1 d k hex hd Ψ ha hnorm
  by_cases hlarge : 34≤k
  · exact h2 d k hlarge hklarge hd Ψ ha hnorm
  by_cases hsmall : k≤24
  · exact FermionBalancedModular45.cut_from_rows Ψ ha hnorm (h3 k (by omega))
  · exact FermionBalancedModular45.cut_from_rows Ψ ha hnorm (h4 k (by omega) (by omega))
end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R1
