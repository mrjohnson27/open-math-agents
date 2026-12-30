import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-!
# Homogeneous equations for a family of projective graphs

Use a nonzero entry of the marked slice to clear denominators.
An extra factor kills the condition wherever that entry vanishes.
The base ring can be smaller than the field of coordinates. Testing
all positive integer rescalings is sufficient by polynomial identity
on an infinite grid. Cubic minors enforce rank one on every slice,
including the hyperplane at infinity.
-/
section
open Set MvPolynomial
namespace Orbit
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)
end Orbit
end
open Set MvPolynomial
namespace Orbit
abbrev Cube (s n : ℕ) := Fin 3 × Fin (s+1) × Fin (n+1)
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
noncomputable def segre (u b : ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (i : Cube s n) : ℂ := ![1,u,b] i.1 * z i.2.1 * w i.2.2

namespace Dehom
variable {D : Type} {a : D}
def Frac (L : Type) [CommRing L] [Algebra L ℂ] (a : D) (f : (D → ℂ) → ℂ) : Prop :=
  ∃ d : ℕ, ∃ Q : MvPolynomial D L, Q.IsHomogeneous d ∧
    ∀ x : D → ℂ, x a ≠ 0 → eval₂Hom (algebraMap L ℂ) x Q = (x a)^d * f x
variable {f g : (D → ℂ) → ℂ}

lemma Frac.add (h : Frac L a f) (k : Frac L a g) : Frac L a (fun x => f x + g x) := by
  obtain ⟨d,P,hP,eP⟩ := h
  obtain ⟨e,Q,hQ,eQ⟩ := k
  refine ⟨d+e,P*X a^e + X a^d*Q, (hP.mul (isHomogeneous_X_pow _ _)).add
    ((isHomogeneous_X_pow _ _).mul hQ),?_⟩
  intro x hx
  simp only [map_add,map_mul,map_pow,eP x hx,eQ x hx,pow_add]
  simp
  ring

lemma Frac.mul (h : Frac L a f) (k : Frac L a g) : Frac L a (fun x => f x * g x) := by
  obtain ⟨d,P,hP,eP⟩ := h
  obtain ⟨e,Q,hQ,eQ⟩ := k
  refine ⟨d+e,P*Q,hP.mul hQ,?_⟩
  intro x hx
  rw [map_mul,eP x hx,eQ x hx,pow_add]
  ring

lemma constant (a : D) (c : L) : Frac L a (fun _ => algebraMap L ℂ c) := by
  refine ⟨0,C c,isHomogeneous_C _ _,?_⟩
  intro x hx
  simp

lemma ratio (L : Type) [CommRing L] [Algebra L ℂ] (a b : D) :
    Frac L a (fun x => x b / x a) := by
  refine ⟨1,X b,isHomogeneous_X _ _,?_⟩
  intro x hx
  simp
  field_simp

lemma lift {ι R : Type} [CommRing R]
    (k : (D → ℂ) → R →+* ℂ) (v : (D → ℂ) → ι → ℂ)
    (hk : ∀ c, Frac L a (fun x => k x c)) (hv : ∀ j, Frac L a (fun x => v x j))
    (P : MvPolynomial ι R) : Frac L a (fun x => eval₂Hom (k x) (v x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hk c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hv i)

lemma test (h : Frac L a f) :
    ∃ Q : MvPolynomial D L, (∃ d, Q.IsHomogeneous d) ∧
      ∀ x : D → ℂ, eval₂Hom (algebraMap L ℂ) x Q = 0 ↔ (x a ≠ 0 → f x = 0) := by
  obtain ⟨d,P,hP,eP⟩ := h
  refine ⟨X a * P,⟨1+d,(isHomogeneous_X _ _).mul hP⟩,?_⟩
  intro x
  by_cases ha : x a = 0
  · simp [ha]
  rw [map_mul,eP x ha]
  simp [ha]

end Dehom
end Orbit
open Set MvPolynomial
namespace Orbit.Dehom
variable {s n : ℕ} {R : Type} [CommRing R]

lemma scales (k : R →+* ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) R) :
    ∃ Q : MvPolynomial Bool ℂ, ∀ x : Bool → ℂ,
      eval x Q = eval₂Hom k (Sum.elim (x true • z) (x false • w)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C (k c),fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun x => by rw [map_add,map_add,ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    cases i with
    | inl j =>
      exact ⟨a * (X true * C (z j)),fun x => by simp [ha, Pi.smul_apply]⟩
    | inr j =>
      exact ⟨a * (X false * C (w j)),fun x => by simp [ha, Pi.smul_apply]⟩

lemma grid (k : R →+* ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) R)
    (h : ∀ c d : ℕ, eval₂Hom k (Sum.elim (((c:ℂ)+1) • z) (((d:ℂ)+1) • w)) P = 0)
    (u b : ℂ) : eval₂Hom k (Sum.elim (u • z) (b • w)) P = 0 := by
  obtain ⟨Q,e⟩ := scales k z w P
  let A := Set.range (fun i : ℕ => (i : ℂ) + 1)
  have inf : A.Infinite := Set.infinite_range_of_injective fun i j h =>
    Nat.cast_injective (R := ℂ) (add_right_cancel h)
  have van : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => A) (fun _ => inf)
    intro x hx
    obtain ⟨c,hc⟩ := hx true (mem_univ _)
    obtain ⟨d,hd⟩ := hx false (mem_univ _)
    rw [e,map_zero,← hc,← hd]
    exact h c d
  have he := e (fun i => if i then u else b)
  rw [van,map_zero] at he
  exact he.symm
end Orbit.Dehom
open Set MvPolynomial
namespace Orbit.Dehom
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
noncomputable def nums (i : Fin (s+1)) (j : Fin (n+1))
    (c d : ℕ) (x : Cube s n → ℂ) : Fin (s+1) ⊕ Fin (n+1) → ℂ :=
  Sum.elim (fun l => ((c:ℂ)+1) * (x (0,l,j) / x (0,i,j)))
    (fun l => ((d:ℂ)+1) * (x (0,i,l) / x (0,i,j)))

noncomputable def pars (i : Fin (s+1)) (j : Fin (n+1))
    (x : Cube s n → ℂ) (l : Bool) := if l then x (1,i,j) / x (0,i,j) else x (2,i,j) / x (0,i,j)

lemma patch_test (i : Fin (s+1)) (j : Fin (n+1)) (c d : ℕ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)) :
    ∃ Q : MvPolynomial (Cube s n) L, (∃ e, Q.IsHomogeneous e) ∧
      ∀ x, eval₂Hom (algebraMap L ℂ) x Q = 0 ↔ (x (0,i,j) ≠ 0 →
        eval₂Hom (eval₂Hom (algebraMap L ℂ) (pars i j x)) (nums i j c d x) P = 0) := by
  apply test
  apply lift (fun x => eval₂Hom (algebraMap L ℂ) (pars i j x)) (nums i j c d)
  · intro p
    refine lift (fun _ => algebraMap L ℂ) (pars i j) (constant _) ?_ p
    intro k
    cases k
    · exact ratio L _ (2,i,j)
    · exact ratio L _ (1,i,j)
  rintro (k|k)
  · simpa [nums] using (constant (0,i,j) ((c:L)+1)).mul (ratio L _ (0,k,j))
  · simpa [nums] using (constant (0,i,j) ((d:L)+1)).mul (ratio L _ (0,i,k))

lemma patch_value (i : Fin (s+1)) (j : Fin (n+1)) (c d : ℕ)
    (P : MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)) :
    ∃ Q : MvPolynomial (Cube s n) L, (∃ e, Q.IsHomogeneous e) ∧
      ∀ u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ),
      eval₂Hom (algebraMap L ℂ) (segre u b z w) Q = 0 ↔
      (z i ≠ 0 → w j ≠ 0 →
        eval₂Hom (pt L u b)
          (Sum.elim (((c:ℂ)+1) • ((z i)⁻¹ • z)) (((d:ℂ)+1) • ((w j)⁻¹ • w))) P = 0) := by
  obtain ⟨Q,hQ,eq⟩ := patch_test i j c d P
  refine ⟨Q,hQ,?_⟩
  intro u b z w
  rw [eq]
  have h : segre u b z w (0,i,j) = z i * w j := by simp [segre]
  rw [h,mul_ne_zero_iff,and_imp]
  by_cases hi : z i = 0
  · simp [hi]
  by_cases hj : w j = 0
  · simp [hj]
  have en : nums i j c d (segre u b z w) =
      Sum.elim (((c:ℂ)+1) • ((z i)⁻¹ • z)) (((d:ℂ)+1) • ((w j)⁻¹ • w)) := by
    funext k
    cases k <;> simp [nums,segre] <;> field_simp <;> simp
  have ep : pars i j (segre u b z w) = (fun l => if l then u else b) := by
    funext l
    cases l <;> simp [pars,segre] <;> field_simp
  rw [en,ep]
  rfl
end Orbit.Dehom
open Set MvPolynomial
namespace Orbit
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]

theorem segre_homogeneous
    (E : Set (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L))) :
    ∃ T : Set (MvPolynomial (Cube s n) L), (∀ Q ∈ T, ∃ e, Q.IsHomogeneous e) ∧
      ∀ u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 → w ≠ 0 →
      ((∀ Q ∈ T, eval₂Hom (algebraMap L ℂ) (segre u b z w) Q = 0) ↔
        ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → ∀ P ∈ E,
          eval₂Hom (pt L u b) (Sum.elim (c • z) (d • w)) P = 0) := by
  choose Q hQ eq using Dehom.patch_value (s := s) (n := n) (L := L)
  let T := {q | ∃ i j c d P, P ∈ E ∧ q = Q i j c d P}
  refine ⟨T,?_,?_⟩
  · rintro _ ⟨i,j,c,d,P,_,rfl⟩
    exact hQ i j c d P
  intro u b z w nz nw
  constructor
  · intro test c d _ _ P hP
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact nw (funext h)
    have all := Dehom.grid (pt L u b) ((z i)⁻¹ • z) ((w j)⁻¹ • w) P
      (fun r s => (eq i j r s P u b z w).mp (test _ ⟨i,j,r,s,P,hP,rfl⟩) hi hj)
      (c * z i) (d * w j)
    simpa only [mul_smul,smul_inv_smul₀ hi,smul_inv_smul₀ hj] using all
  · rintro van _ ⟨i,j,c,d,P,hP,rfl⟩
    apply (eq i j c d P u b z w).mpr
    intro hi hj
    rw [smul_smul,smul_smul]
    exact van _ _ (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero c) (inv_ne_zero hi))
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d) (inv_ne_zero hj)) P hP
end Orbit
open Set MvPolynomial
namespace Orbit
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]

noncomputable def tensor (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (i : Cube s n) : ℂ := r i.1 * z i.2.1 * w i.2.2

noncomputable def cubic (L : Type) [CommRing L] (p q : Cube s n) : MvPolynomial (Cube s n) L :=
  X q * (X p)^2 - X (q.1,p.2.1,p.2.2) * X (p.1,q.2.1,p.2.2) * X (p.1,p.2.1,q.2.2)

omit [Algebra L ℂ] in
lemma cubic_hom (p q : Cube s n) : (cubic L p q).IsHomogeneous 3 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X_pow _ _)).sub
    (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _))

lemma cubic_van (L : Type) [CommRing L] [Algebra L ℂ]
    (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ) (p q : Cube s n) :
    eval₂Hom (algebraMap L ℂ) (tensor r z w) (cubic L p q) = 0 := by
  simp [cubic,tensor]
  ring

lemma cubic_eq {x : Cube s n → ℂ}
    (h : ∀ p q, eval₂Hom (algebraMap L ℂ) x (cubic L p q) = 0) (p q : Cube s n) :
    x q * (x p)^2 = x (q.1,p.2.1,p.2.2) * x (p.1,q.2.1,p.2.2) * x (p.1,p.2.1,q.2.2) := by
  simpa [cubic,sub_eq_zero] using h p q

lemma cubic_tensor {x : Cube s n → ℂ}
    (h : ∀ p q, eval₂Hom (algebraMap L ℂ) x (cubic L p q) = 0)
    (p : Cube s n) (ne : x p ≠ 0) :
    x = tensor (fun l => x (l,p.2.1,p.2.2) / x p)
      (fun i => x (p.1,i,p.2.2)) (fun j => x (p.1,p.2.1,j) / x p) := by
  funext q
  unfold tensor
  field_simp
  linear_combination cubic_eq h p q

lemma cubic_pure {x : Cube s n → ℂ}
    (h : ∀ p q, eval₂Hom (algebraMap L ℂ) x (cubic L p q) = 0) :
    ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), x = tensor r z w := by
  by_cases e : x = 0
  · exact ⟨0,0,0,by ext; simp [tensor,e]⟩
  obtain ⟨p,ne⟩ : ∃ p, x p ≠ 0 := by
    by_contra! n
    exact e (funext n)
  exact ⟨_,_,_,cubic_tensor h p ne⟩

theorem segre_closure
    (E : Set (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L))) :
    ∃ T : Set (MvPolynomial (Cube s n) L), (∀ Q ∈ T, ∃ e, Q.IsHomogeneous e) ∧
      (∀ x, (∀ Q ∈ T, eval₂Hom (algebraMap L ℂ) x Q = 0) →
        ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ),
          ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) ∧
      ∀ u b (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 → w ≠ 0 →
      ((∀ Q ∈ T, eval₂Hom (algebraMap L ℂ) (segre u b z w) Q = 0) ↔
        ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → ∀ P ∈ E,
          eval₂Hom (pt L u b) (Sum.elim (c • z) (d • w)) P = 0) := by
  obtain ⟨T,hom,ok⟩ := segre_homogeneous E
  refine ⟨T ∪ {Q | ∃ p q, Q = cubic L p q},?_,?_,?_⟩
  · rintro Q (h|⟨p,q,rfl⟩)
    · exact hom Q h
    exact ⟨3,cubic_hom p q⟩
  · intro x h
    obtain ⟨r,z,w,e⟩ := cubic_pure (L := L) (x := x) fun p q => h _ (.inr ⟨p,q,rfl⟩)
    exact ⟨r,z,w,fun i => congrFun e i⟩
  intro u b z w nz nw
  rw [← ok u b z w nz nw]
  refine ⟨fun h Q hQ => h Q (.inl hQ),?_⟩
  rintro h Q (hQ|⟨p,q,rfl⟩)
  · exact h _ hQ
  exact cubic_van L ![1,u,b] z w p q
end Orbit
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro s n K L V D h E
  exact Orbit.segre_closure (s := s) (n := n) (L := L) (E : Set _)
