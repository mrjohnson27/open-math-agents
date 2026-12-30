import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Moment ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open MvPolynomial
section Degree
variable {σ : Type*} {R : Type*} [CommSemiring R]
lemma restrictTotalDegree_le_pow {S : Submodule R (MvPolynomial σ R)}
    (hX : ∀ i, X i ∈ S) (h1 : (1 : MvPolynomial σ R) ∈ S) (d : ℕ) :
    restrictTotalDegree σ R d ≤ S ^ d := by
  classical
  intro p hp
  rw [mem_restrictTotalDegree] at hp
  rw [p.as_sum]
  refine sum_mem fun i hi => ?_
  rw [monomial_eq, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply pow_le_pow_right' (Submodule.one_le.mpr h1) ((le_totalDegree hi).trans hp)
  unfold Finsupp.prod Finsupp.sum
  induction i.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
    exact Submodule.mul_mem_mul (S.pow_mem_pow (hX x) _) ih
lemma pow_le_restrictTotalDegree {S : Submodule R (MvPolynomial σ R)}
    (h : S ≤ restrictTotalDegree σ R 1) (d : ℕ) :
    S ^ d ≤ restrictTotalDegree σ R d := by
  induction d with
  | zero => simp [Submodule.one_le, mem_restrictTotalDegree]
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul x y).trans (Nat.add_le_add
      ((mem_restrictTotalDegree ..).mp (ih hx)) ((mem_restrictTotalDegree ..).mp (h hy)))
lemma restrictTotalDegree_eq_span_pow (d : ℕ) :
    restrictTotalDegree σ R d =
      Submodule.span R (insert 1 (Set.range (X (σ := σ)))) ^ d := by
  refine le_antisymm (restrictTotalDegree_le_pow
    (fun i => Submodule.subset_span (Or.inr (Set.mem_range_self i)))
    (Submodule.subset_span (Set.mem_insert ..)) d)
    (pow_le_restrictTotalDegree (Submodule.span_le.mpr ?_) d)
  rintro x (rfl | ⟨i, rfl⟩)
  · exact (mem_restrictTotalDegree ..).mpr (by simp)
  · rcases subsingleton_or_nontrivial R with h | h
    · erw [Subsingleton.elim (X (R := R) i) 0]
      exact Submodule.zero_mem _
    · exact (mem_restrictTotalDegree ..).mpr (by simp)
lemma restrictTotalDegree_mul (i j : ℕ) :
    restrictTotalDegree σ R i * restrictTotalDegree σ R j =
      restrictTotalDegree σ R (i + j) := by
  rw [restrictTotalDegree_eq_span_pow, restrictTotalDegree_eq_span_pow,
    restrictTotalDegree_eq_span_pow, pow_add]
end Degree
open Matrix
structure Moment (n : Type) [DecidableEq n] [Fintype n] where
  e : TensorExpr
  p : e.idx n → MvPolynomial (Bool × n × n) ℤ
variable {n : Type} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
namespace Moment
variable (μ ν : Moment n)
abbrev idx := μ.e.idx n
def value (g : GL n R) : μ.idx → R :=
  fun i => aeval (glEntries g) (μ.p i)
lemma value_map (f : R →+* S) (g : GL n R) :
    μ.value (GeneralLinearGroup.map f g) = f ∘ μ.value g :=
  funext fun i => aeval_glEntries_map_int f g (μ.p i)
def input : μ.idx → ℤ := μ.value 1
lemma value_one : μ.value (1 : GL n R) = fun i => (μ.input i : R) := by
  have h := μ.value_map (Int.castRingHom R) 1
  rw [_root_.map_one] at h
  exact h
def Works (g : GL n R) : Prop :=
  (μ.e.eval g).val *ᵥ μ.value 1 = μ.value g
lemma Works.input_eq {μ : Moment n} {g : GL n R} (h : μ.Works g) :
    (μ.e.eval g).val *ᵥ (fun i => (μ.input i : R)) = μ.value g := by
  rw [← value_one]
  exact h
def poly (T : Type*) [CommRing T] : μ.idx → MvPolynomial (Bool × n × n) T :=
  fun i => MvPolynomial.map (Int.castRingHom T) (μ.p i)
lemma poly_int : μ.poly ℤ = μ.p := by
  ext1 i
  simp [poly, MvPolynomial.map_id, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]
lemma poly_map (f : R →+* S) (i) :
    MvPolynomial.map f (μ.poly R i) = μ.poly S i := by
  simp [poly, MvPolynomial.map_map, show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
lemma aeval_poly [Algebra R S] (g : GL n S) (i) :
    aeval (glEntries g) (μ.poly R i) = μ.value g i :=
  aeval_map_algebraMap R (glEntries g) (μ.p i)
def one : Moment n := ⟨.one, fun _ => 1⟩
lemma value_one_moment (g : GL n R) : one.value g = fun _ => 1 :=
  funext fun _ => _root_.map_one (aeval (glEntries g))
lemma works_one (g : GL n R) : one.Works g := by
  rw [Works, value_one_moment, value_one_moment]
  exact one_mulVec _
def plus : Moment n := ⟨μ.e.plus ν.e, Sum.elim μ.p ν.p⟩
lemma value_plus (g : GL n R) :
    (μ.plus ν).value g = Sum.elim (μ.value g) (ν.value g) :=
  funext fun i => by cases i <;> rfl
variable {μ ν} in
lemma Works.plus {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.plus ν).Works g := by
  rw [Works, value_plus, value_plus]
  exact (fromBlocks_mulVec_sumElim_diag ..).trans (congrArg₂ Sum.elim hμ hν)
def tens : Moment n := ⟨μ.e.tens ν.e, fun i => μ.p i.1 * ν.p i.2⟩
lemma value_tens (g : GL n R) :
    (μ.tens ν).value g = vecTensor (μ.value g) (ν.value g) :=
  funext fun _ => _root_.map_mul (aeval (glEntries g)) _ _
variable {μ ν} in
lemma Works.tens {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.tens ν).Works g := by
  rw [Works, value_tens, value_tens]
  exact (kronecker_mulVec_vecTensor ..).trans
    (congrArg₂ (fun x y => vecTensor x y) hμ hν)
lemma poly_tens (i : μ.idx) (j : ν.idx) :
    (μ.tens ν).poly R (i,j) = μ.poly R i * ν.poly R j :=
  _root_.map_mul (MvPolynomial.map (Int.castRingHom R)) _ _
def span (T : Type*) [CommRing T] : Submodule T (MvPolynomial (Bool × n × n) T) :=
  Submodule.span T (Set.range (μ.poly T))
open scoped Pointwise in
lemma span_tens :
    (μ.tens ν).span R = μ.span R * ν.span R := by
  unfold span
  rw [Submodule.span_mul_span]
  have h : Set.range ((μ.tens ν).poly R) =
      Set.range (μ.poly R) * Set.range (ν.poly R) := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (poly_tens ..).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), poly_tens ..⟩
  rw [h]
lemma range_one_poly :
    Set.range ((one (n := n)).poly R) = {1} := by
  change Set.range (fun _ : Unit => MvPolynomial.map _ 1) = _
  simp
lemma span_one : (one (n := n)).span R = 1 := by
  rw [span, range_one_poly]
  exact Submodule.one_eq_span.symm
def col (j : n) : Moment n := ⟨.x, fun i => X (false,i,j)⟩
def dualCol (j : n) : Moment n := ⟨.dual .x, fun i => X (true,j,i)⟩
lemma value_col (g : GL n R) (j : n) :
    (col j).value g = g.val.col j :=
  funext fun i => aeval_X (glEntries g) (false,i,j)
lemma value_dualCol (g : GL n R) (j : n) :
    (dualCol j).value g = (glDual g).val.col j :=
  funext fun i => aeval_X (glEntries g) (true,j,i)
lemma works_col (g : GL n R) (j : n) : (col j).Works g := by
  rw [Works, value_col, value_col, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one g.val)
lemma works_dualCol (g : GL n R) (j : n) : (dualCol j).Works g := by
  rw [Works, value_dualCol, value_dualCol, _root_.map_one, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one (glDual g).val)
def seed (l : List n) : Moment n :=
  l.foldr (fun j ν => ((col j).plus (dualCol j)).plus ν) one
lemma works_seed (g : GL n R) (l : List n) : (seed l).Works g := by
  induction l with
  | nil => exact works_one g
  | cons j l ih => exact ((works_col g j).plus (works_dualCol g j)).plus ih
open Set in
lemma range_seed_poly_aux (l : List n) :
    range ((seed l).poly R) =
      insert 1 (⋃ j ∈ l, range (fun i => X (false,i,j)) ∪ range (fun i => X (true,j,i))) := by
  induction l with
  | nil => simpa [seed] using (range_one_poly (n := n) (R := R))
  | cons j l ih =>
    have hadd (a b : Moment n) :
        range ((a.plus b).poly R) = range (a.poly R) ∪ range (b.poly R) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => by
        cases i with
        | inl i => exact .inl ⟨i, hi⟩
        | inr i => exact .inr ⟨i, hi⟩,
        fun h => by
          rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨.inl i, hi⟩
          · exact ⟨.inr i, hi⟩⟩
    change range ((((col j).plus (dualCol j)).plus (seed l)).poly R) = _
    rw [hadd, hadd, ih, union_insert]
    unfold poly
    simp [col, dualCol]
open Set in
lemma range_seed_poly {l : List n} (hl : ∀ i, i ∈ l) :
    range ((seed l).poly R) = insert 1 (range X) := by
  rw [range_seed_poly_aux]
  apply congrArg
  ext q
  simp only [mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨j, _, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨b, i, j⟩, rfl⟩
    cases b
    · exact ⟨j, hl _, .inl ⟨i, rfl⟩⟩
    · exact ⟨i, hl _, .inr ⟨j, rfl⟩⟩
def full (l : List n) : ℕ → Moment n
  | 0 => one
  | d+1 => (full l d).tens (seed l)
theorem works_full (g : GL n R) (l : List n) (d : ℕ) :
    (full l d).Works g := by
  induction d with
  | zero => exact works_one _
  | succ d ih => exact ih.tens (works_seed ..)
theorem span_full {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ) :
    (full l d).span R = restrictTotalDegree (Bool × n × n) R d := by
  rw [restrictTotalDegree_eq_span_pow]
  induction d with
  | zero => rw [full, span_one, pow_zero]
  | succ d ih => rw [full, span_tens, ih, pow_succ, span, range_seed_poly hl]
def expand : (μ.idx → R) →ₗ[R] MvPolynomial (Bool × n × n) R :=
  Fintype.linearCombination R (μ.poly R)
theorem expand_apply (v : μ.idx → R) :
    μ.expand v = ∑ i, v i • μ.poly R i :=
  Fintype.linearCombination_apply ..
theorem range_expand :
    (μ.expand (R := R)).range = μ.span R :=
  Fintype.range_linearCombination ..
theorem map_expand (f : R →+* S) (v : μ.idx → R) :
    MvPolynomial.map f (μ.expand v) = μ.expand (f ∘ v) := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, map_C,
    Function.comp_apply, poly_map]
theorem aeval_expand [Algebra R S] (g : GL n S) (v : μ.idx → R) :
    aeval (glEntries g) (μ.expand v) = (algebraMap R S ∘ v) ⬝ᵥ μ.value g := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, aeval_C,
    aeval_poly, dotProduct, Function.comp_apply]
theorem exists_expand_full_iff {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ)
    (p : MvPolynomial (Bool × n × n) R) :
    (∃ v, (full l d).expand v = p) ↔ p.totalDegree ≤ d := by
  rw [← LinearMap.mem_range, range_expand, span_full hl, mem_restrictTotalDegree]
end Moment
theorem exists_coeff_polys (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) :
    ∃ (e : TensorExpr) (u : e.idx n → ℤ),
      ∀ (K : Type*) [CommRing K] (p : MvPolynomial (Bool × n × n) K),
        p.totalDegree ≤ d → ∃ v : e.idx n → K,
          ∀ (L : Type*) [CommRing L] [Algebra K L] (g : GL n L),
            aeval (glEntries g) p =
              (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (fun i => (u i : L))) := by
  let l : List n := Finset.univ.toList
  let μ := Moment.full l d
  refine ⟨μ.e, μ.input, ?_⟩
  intro K _ p hp
  have hl : ∀ i, i ∈ l := by simp [l]
  obtain ⟨v, rfl⟩ := (Moment.exists_expand_full_iff hl d p).mpr hp
  refine ⟨v, ?_⟩
  intro L _ _ g
  rw [Moment.aeval_expand, ← (Moment.works_full g l d).input_eq]
universe u v in
theorem exists_coeff_poly {K : Type u} [CommRing K] (p : MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u v : e.idx n → K),
      ∀ (L : Type v) [CommRing L] [Algebra K L] (g : GL n L),
        aeval (glEntries g) p =
          (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K L ∘ u)) := by
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{u,v} n p.totalDegree
  obtain ⟨w, hw⟩ := h K p le_rfl
  refine ⟨e, fun i => (u i : K), w, ?_⟩
  intro L _ _ g
  rw [hw L g, show algebraMap K L ∘ (fun i => (u i : K)) = (fun i => (u i : L)) from
    funext fun _ => _root_.map_intCast _ _]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Coordinates ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type} [DecidableEq n] [Fintype n]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_val (Y := Matrix n n ℂ)))
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_inv (Y := Matrix n n ℂ)))
theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    exact regular_pi fun i => regular_pi fun j => regular_apply (b, i, j)
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)
theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl
theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x
theorem regular_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_iff_polynomial
theorem regular_GL_on_iff {s : Set (GL n ℂ)} {f : s → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_iff_polynomial
theorem Regular.exists_coeff {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g, f g = v ⬝ᵥ ((e.eval g).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g)⟩
theorem Regular.exists_coeff_on {s : Set (GL n ℂ)} {f : s → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g : s, f g = v ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_on_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g.val)⟩
variable {ι : Type*} [Finite ι]
lemma exists_coeff_poly_family {K : Type} [CommRing K] [Algebra K ℂ]
    (p : ι → MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : GL n ℂ), aeval (glEntries g) (p i) =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{0,0} n d
  choose v hv using fun i => h K (p i) (hd ⟨i, rfl⟩)
  refine ⟨e, fun j => (u j : K), v, fun i g => ?_⟩
  rw [hv i ℂ g, show algebraMap K ℂ ∘ (fun i => (u i : K)) = (fun i => (u i : ℂ)) from
    funext fun _ => _root_.map_intCast _ _]
lemma exists_coeff_on_family {s : Set (GL n ℂ)} {f : ι → s → ℂ} (hf : ∀ i, Regular (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → ℂ) (v : ι → e.idx n → ℂ),
      ∀ i (g : s), f i g = v i ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  choose p hp using fun i => regular_GL_on_iff.mp (hf i)
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Rational ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
open scoped TensorProduct
variable {X : Type} [HasSigma X] {K : Type} [Field K] [Algebra K ℂ]
variable {s : Set X} {ι : Type}
theorem DefinedOver.mem_span_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Submodule.span ℂ u ↔ f ∈ Submodule.span K u := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span K ℂ u h⟩
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ u
  rw [← e, ← Subtype.range_val (s := b)] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  rw [Finsupp.sum] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hci : IsRationalPoint K (c i) := by
    intro σ hσ
    apply sub_eq_zero.mp
    refine linearIndependent_iff'.mp li _ (fun j => σ (c j) - c j) ?_ i hi
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hc, sub_eq_zero]
    funext x
    let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
    have hy : twist σ y.val = x.val := twist_twist_symm ..
    rw [← hf.twist_eq hσ hy, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_complex, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (hu _ (hb j.prop)).twist_eq hσ hy]
    rfl
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp hci
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i.prop))
theorem DefinedOver.linearIndependent_iff (hs : DefinedOver K s)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i)) :
    LinearIndependent ℂ f ↔ LinearIndependent K f := by
  simp only [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr (hs.mem_span_iff (hf i) ?_)
  rintro _ ⟨j,-,rfl⟩
  exact hf j
theorem DefinedOver.mem_adjoin_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Algebra.adjoin ℂ u ↔ f ∈ Algebra.adjoin K u := by
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule (Algebra.adjoin K u),
    Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  apply hs.mem_span_iff hf
  intro g hg
  exact Submonoid.closure_induction hu (rationalOn_const isRationalPoint_one)
    (fun _ _ _ _ ha hb => ha.mul hb) hg
theorem eq_zero_of_conjugates {c : ι → ℂ} (li : LinearIndependent K c)
    {I : Finset ι} {a : ι → ℂ}
    (h : ∀ σ : GalC, Fixes σ K → ∑ i ∈ I, σ (c i) * a i = 0) :
    ∀ i ∈ I, a i = 0 := by
  let s := {x | ∃ σ : GalC, Fixes σ K ∧ twist σ c = x}
  have hs : DefinedOver K s := by
    rintro τ hτ _ ⟨σ,hσ,rfl⟩
    exact ⟨σ.trans τ, hσ.trans hτ, twist_trans ..⟩
  let x : s := ⟨c, .refl _, .refl _, twist_refl c⟩
  let f (i : ι) (y : s) := y.val i
  have lf : LinearIndependent ℂ f :=
    (hs.linearIndependent_iff (fun _ _ _ _ _ _ => rfl)).mpr
      (LinearIndependent.of_comp (LinearMap.proj x) li)
  refine linearIndependent_iff'.mp lf I a ?_
  funext y
  obtain ⟨_, σ, hσ, rfl⟩ := y
  simpa [Finset.sum_apply, f, mul_comm] using h σ hσ
theorem DefinedOver.eq_zero_of_sum (hs : DefinedOver K s)
    {I : Finset ι} {c : ι → ℂ} (li : LinearIndependent K c)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i))
    (h : ∀ x, ∑ i ∈ I, c i * f i x = 0) :
    ∀ i ∈ I, f i = 0 := by
  intro i hi
  funext x
  refine eq_zero_of_conjugates li (a := fun j => f j x) ?_ i hi
  intro σ hσ
  let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
  have hy : twist σ y.val = x.val := twist_twist_symm ..
  simp_rw [← fun j => (hf j).twist_eq hσ hy, twist_complex,
    ← map_mul, ← map_sum, h, map_zero]
theorem twist_mv_aeval {σ : GalC} (h : Fixes σ K) (x : ι → ℂ) (p : MvPolynomial ι K) :
    twist σ (MvPolynomial.aeval x p) = MvPolynomial.aeval (twist σ x) p :=
  MvPolynomial.comp_aeval_apply x h.algEquiv.toAlgHom p
theorem EquivariantOver.mv_aeval {g : X → ι → ℂ}
    (hg : EquivariantOver K g) (p : MvPolynomial ι K) :
    EquivariantOver K (fun x => MvPolynomial.aeval (g x) p) := by
  intro σ h x
  rw [twist_mv_aeval h, hg σ h]
theorem RationalOn.mv_aeval {g : s → ι → ℂ}
    (hg : RationalOn K g) (p : MvPolynomial ι K) :
    RationalOn K (fun x => MvPolynomial.aeval (g x) p) :=
  (equivariantOver_id.mv_aeval p).comp_rationalOn hg
variable [Preaffine X]
theorem mem_rcoords_iff {f : s → ℂ} :
    f ∈ rcoords K s ↔ Regular f ∧ RationalOn K f := by rw [regular_iff]; rfl
theorem Regular.mem_rcoords {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    f ∈ rcoords K s := mem_rcoords_iff.mpr ⟨hf, hr⟩
theorem regular_rcoord (f : rcoords K s) : Regular f.val :=
  (mem_rcoords_iff.mp f.prop).1
theorem rationalOn_rcoord (f : rcoords K s) : RationalOn K f.val := f.prop.2
def Regular.rcoord {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) : rcoords K s :=
  ⟨f, hf.mem_rcoords hr⟩
@[simp] theorem Regular.rcoord_val {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    (hf.rcoord hr).val = f := rfl
theorem rcoords_complex : rcoords ℂ s = coords s := by
  ext
  simp [mem_rcoords_iff, regular_iff]
def rcoordsMap (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    rcoords K s →ₐ[K] coords s :=
  (rcoords K s).val.codRestrict ((coords s).restrictScalars K) (fun f => f.prop.1)
@[simp] theorem rcoordsMap_val (f : rcoords K s) :
    (rcoordsMap K s f).val = f.val := rfl
theorem rcoordsMap_injective : Function.Injective (rcoordsMap K s) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : coords s => f.val) h)
def rpoint (K : Type) [Field K] [Algebra K ℂ] (x : s) :
    rcoords K s →ₐ[K] ℂ :=
  ((point x).restrictScalars K).comp (rcoordsMap K s)
@[simp] theorem rpoint_apply (x : s) (f : rcoords K s) : rpoint K x f = f.val x := rfl
theorem rcoord_mv_aeval_apply (f : ι → rcoords K s) (p : MvPolynomial ι K) (x : s) :
    (MvPolynomial.aeval f p).val x = MvPolynomial.aeval (fun i => (f i).val x) p :=
  MvPolynomial.comp_aeval_apply f (rpoint K x) p
theorem DefinedOver.adjoin_rcoords (hs : DefinedOver K s)
    {u : Set (s → ℂ)} (hu : ∀ f ∈ u, RationalOn K f) (h : Algebra.adjoin ℂ u = coords s) :
    Algebra.adjoin K u = rcoords K s := by
  apply le_antisymm
  · refine Algebra.adjoin_le (fun f hf => ⟨?_, hu _ hf⟩)
    rw [← h]
    exact Algebra.subset_adjoin hf
  · intro f hf
    apply (hs.mem_adjoin_iff hf.2 hu).mp
    rw [h]
    exact hf.1
theorem ZInducing.adjoin_rcoords {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s) :
    Algebra.adjoin K (range fun i x => g x i) = rcoords K s :=
  hs.adjoin_rcoords (forall_mem_range.mpr (rationalOn_pi_iff.mp hr))
    (zInducing_pi_complex_iff.mp hg)
theorem ZInducing.adjoin_eq_top_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Algebra.adjoin K (range f) = ⊤ := by
  apply Subalgebra.map_injective (f := (rcoords K s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  exact hf.adjoin_rcoords (rationalOn_pi_iff.mpr fun _ => rationalOn_rcoord _) hs
theorem ZInducing.surjective_aeval_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Function.Surjective (MvPolynomial.aeval (R := K) f) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact hf.adjoin_eq_top_rcoords hs
theorem ZInducing.mem_rcoords_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    f ∈ rcoords K s ↔ ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · intro hf
    let v i := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
    obtain ⟨p,hp⟩ := hg.surjective_aeval_rcoords (f := v) hs ⟨f,hf⟩
    exact ⟨p, fun x => (rcoord_mv_aeval_apply v p x).symm.trans
      (congrFun (congrArg Subtype.val hp) x)⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact (hg.regular.mv_aeval p).mem_rcoords (hr.mv_aeval p)
theorem ZInducing.regular_rationalOn_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x :=
  Groups.mem_rcoords_iff.symm.trans (hg.mem_rcoords_iff hr hs)
theorem ZInducing.regular_equivariantOver_iff {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) {f : X → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨p,hp⟩ := ((hg.restrict univ).regular_rationalOn_iff
      (hr.restrict _) definedOver_univ).mp ⟨hf.restrict univ, he.restrict _⟩
    exact ⟨p, fun x => hp ⟨x,trivial⟩⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact ⟨hg.regular.mv_aeval p, hr.mv_aeval p⟩
variable [RationalFrame X]
theorem Regular.exists_extend_equivariantOver (hs : DefinedOver K s)
    {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    ∃ g : X → ℂ, Regular g ∧ EquivariantOver K g ∧ ∀ x : s, g x = f x := by
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  obtain ⟨q,hq⟩ := ((hp.restrict s).regular_rationalOn_iff
    ((hpr.of_rat K).restrict s) hs).mp ⟨hf,hr⟩
  exact ⟨_, hp.regular.mv_aeval q, (hpr.of_rat K).mv_aeval q, hq⟩
theorem DefinedOver.fg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    (rcoords K s).FG := by
  obtain ⟨n,p,hp,hpr⟩ := exists_zInducing_fin_rat (ZFiniteType.fg X)
  exact Subalgebra.fg_def.mpr
    ⟨_, finite_range _, (hp.restrict s).adjoin_rcoords ((hpr.of_rat K).restrict s) hs⟩
theorem DefinedOver.finiteType_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.FiniteType K (rcoords K s) :=
  (Subalgebra.fg_iff_finiteType _).mp hs.fg_rcoords
theorem adjoin_rcoords_eq_coords :
    Algebra.adjoin ℂ (rcoords K s : Set (s → ℂ)) = coords s := by
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  rw [← zInducing_pi_complex_iff.mp (hp.restrict s)]
  exact Algebra.adjoin_mono (range_subset_iff.mpr fun i =>
    ((hp.regular.apply i).restrict s).mem_rcoords
      ((equivariantOver_pi_iff.mp hpr i).of_rat K |>.restrict s))
theorem zInducing_rcoords :
    ZInducing (fun x (f : rcoords K s) => f.val x) :=
  zInducing_of_adjoin (adjoin_rcoords_eq_coords (K := K))
theorem adjoin_range_rcoordsMap :
    Algebra.adjoin ℂ (range (rcoordsMap K s)) = ⊤ :=
  zInducing_coord_iff.mp zInducing_rcoords
theorem span_range_rcoordsMap :
    Submodule.span ℂ (range (rcoordsMap K s)) = ⊤ := by
  rw [← show (⊤ : Subalgebra ℂ (coords s)).toSubmodule = ⊤ from rfl,
    ← adjoin_range_rcoordsMap (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (coords s) => Submodule.span ℂ (u : Set (coords s)))
    (Submonoid.closure_eq (rcoordsMap K s).range.toSubmonoid).symm
theorem span_rcoords :
    Submodule.span ℂ (rcoords K s : Set (s → ℂ)) = (coords s).toSubmodule := by
  rw [← adjoin_rcoords_eq_coords (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (s → ℂ) => Submodule.span ℂ (u : Set (s → ℂ)))
    (Submonoid.closure_eq (rcoords K s).toSubmonoid).symm
theorem surjective_baseChange_rcoordsMap :
    Function.Surjective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  conv_lhs => rw [← adjoin_range_rcoordsMap (K := K)]
  exact Algebra.adjoin_le (range_subset_iff.mpr fun f =>
    ⟨1 ⊗ₜ f, (AlgHom.liftEquiv_tmul ..).trans (one_smul ..)⟩)
omit [RationalFrame X] in
theorem DefinedOver.injective_baseChange_rcoordsMap (hs : DefinedOver K s) :
    Function.Injective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  let b := Module.Free.chooseBasis K ℂ
  intro z hz
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  rw [Finsupp.sum, map_sum] at hz
  simp_rw [AlgHom.liftEquiv_tmul] at hz
  have he (x : s) : ∑ i ∈ f.support, b i * (f i).val x = 0 := by
    simpa [smul_eq_mul] using congrArg (point x) hz
  apply Finset.sum_eq_zero
  intro i hi
  have hv := hs.eq_zero_of_sum b.linearIndependent (fun j => rationalOn_rcoord (f j)) he i hi
  rw [show f i = 0 from Subtype.ext hv]
  exact TensorProduct.tmul_zero _ _
def DefinedOver.baseChange (hs : DefinedOver K s) :
    ℂ ⊗[K] rcoords K s ≃ₐ[ℂ] coords s :=
  AlgEquiv.ofBijective _
    ⟨hs.injective_baseChange_rcoordsMap, surjective_baseChange_rcoordsMap⟩
@[simp] theorem DefinedOver.baseChange_tmul (hs : DefinedOver K s)
    (z : ℂ) (f : rcoords K s) :
    hs.baseChange (z ⊗ₜ f) = z • rcoordsMap K s f :=
  AlgHom.liftEquiv_tmul (rcoordsMap K s) z f
@[simp] theorem DefinedOver.baseChange_symm_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s) :
    hs.baseChange.symm (rcoordsMap K s f) = 1 ⊗ₜ f :=
  hs.baseChange.injective (by simp)
theorem exists_rcoords_sum (b : Module.Basis ι K ℂ) (f : coords s) :
    ∃ (I : Finset ι) (g : ι → rcoords K s),
      ∑ i ∈ I, b i • rcoordsMap K s (g i) = f := by
  obtain ⟨z,rfl⟩ := surjective_baseChange_rcoordsMap (K := K) f
  obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨g.support, g, by simp [Finsupp.sum, AlgHom.liftEquiv_tmul]⟩
theorem Regular.exists_rationalOn_sum (b : Module.Basis ι K ℂ)
    {f : s → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → s → ℂ), (∀ i, Regular (g i)) ∧ (∀ i, RationalOn K (g i)) ∧
      ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg⟩ := exists_rcoords_sum b hf.coord
  refine ⟨I, fun i => (g i).val, fun _ => regular_rcoord _, fun _ => rationalOn_rcoord _,
    fun x => ?_⟩
  simpa [smul_eq_mul] using congrArg (point x) hg
theorem Regular.exists_equivariantOver_sum (b : Module.Basis ι K ℂ)
    {f : X → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → X → ℂ), (∀ i, Regular (g i)) ∧
      (∀ i, EquivariantOver K (g i)) ∧ ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg,hr,h⟩ := (hf.restrict univ).exists_rationalOn_sum b
  have he : Regular (fun x => (⟨x,trivial⟩ : (univ : Set X))) := regular_id.subtype_mk _
  exact ⟨I, _, fun i => (hg i).comp he, fun i σ hσ x => hr i σ hσ x _ _, fun x => h _⟩
variable {x : X}
omit [RationalFrame X] in
theorem Regular.eq_zero_of_mem_zClosureOver {f : X → ℂ} (hf : Regular f)
    (he : EquivariantOver K f) (h : ∀ y ∈ s, f y = 0) (hx : x ∈ zClosureOver K s) :
    f x = 0 :=
  zClosureOver_minimal h hf.zClosed_eq_zero
    ((definedOver_singleton_iff.mpr isRationalPoint_zero).preimage he) hx
theorem ZClosed.exists_equivariantOver (hs : ZClosed s) (hd : DefinedOver K s) (hx : x ∉ s) :
    ∃ f : X → ℂ, Regular f ∧ EquivariantOver K f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  obtain ⟨f,hf,hfx⟩ := hs.exists_coord hx
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I,g,hg,hr,h⟩ := (regular_coord f).exists_equivariantOver_sum b
  have hz := hd.eq_zero_of_sum (I := I) b.linearIndependent (fun i => (hr i).restrict s)
    (fun y => (h _).trans (hf _ y.prop))
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ I, g i x ≠ 0 := by
    by_contra! hc
    exact hfx ((h x).symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]))
  exact ⟨_,hg i,hr i,fun y hy => congrFun (hz i hi) ⟨y,hy⟩,hix⟩
theorem mem_zClosureOver_iff :
    x ∈ zClosureOver K s ↔
      ∀ f : X → ℂ, Regular f → EquivariantOver K f → (∀ y ∈ s, f y = 0) → f x = 0 := by
  refine ⟨fun hx _ hf he h => hf.eq_zero_of_mem_zClosureOver he h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨f,hf,he,hz,hn⟩ :=
    zClosed_zClosureOver.exists_equivariantOver definedOver_zClosureOver hc
  exact hn (h f hf he fun _ hy => hz _ (subset_zClosureOver hy))
theorem ZInducing.mem_zClosureOver_iff_polynomial {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) :
    x ∈ zClosureOver K s ↔
      ∀ p : MvPolynomial ι K, (∀ y ∈ s, MvPolynomial.aeval (g y) p = 0) →
        MvPolynomial.aeval (g x) p = 0 := by
  rw [mem_zClosureOver_iff]
  refine ⟨fun h p => h _ (hg.regular.mv_aeval p) (hr.mv_aeval p), fun h f hf he => ?_⟩
  obtain ⟨p,hp⟩ := (hg.regular_equivariantOver_iff hr).mp ⟨hf,he⟩
  rw [← funext hp]
  exact h p
theorem DefinedOver.mem_zClosureOver_iff_rcoords
    (hs : DefinedOver K s) {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ f : rcoords K s, (∀ z ∈ t, f.val z = 0) → f.val y = 0 := by
  rw [mem_zClosureOver_iff]
  constructor
  · intro h f hf
    obtain ⟨g,hg,he,e⟩ := (regular_rcoord f).exists_extend_equivariantOver hs (rationalOn_rcoord f)
    rw [← e y]
    apply h g hg he
    rintro _ ⟨z,hz,rfl⟩
    rw [e z, hf z hz]
  · intro h f hf he hf0
    exact h ((hf.restrict s).rcoord (he.restrict s)) (fun _ hz => hf0 _ (mem_image_of_mem _ hz))
theorem ZInducing.mem_zClosureOver_iff_polynomial_on {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ p : MvPolynomial ι K, (∀ z ∈ t, MvPolynomial.aeval (g z) p = 0) →
        MvPolynomial.aeval (g y) p = 0 := by
  rw [hs.mem_zClosureOver_iff_rcoords]
  refine ⟨fun h p => h ((hg.regular.mv_aeval p).rcoord (hr.mv_aeval p)), fun h f => ?_⟩
  obtain ⟨p,hp⟩ := (hg.mem_rcoords_iff hr hs).mp f.prop
  rw [← funext hp]
  exact h p
section
variable {A : Type*} [Semiring A] [Algebra K A] [Algebra ℂ A] [IsScalarTower K ℂ A]
def DefinedOver.lift (hs : DefinedOver K s) (f : rcoords K s →ₐ[K] A) :
    coords s →ₐ[ℂ] A :=
  (AlgHom.liftEquiv K ℂ _ _ f).comp hs.baseChange.symm.toAlgHom
@[simp] theorem DefinedOver.lift_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s →ₐ[K] A) (g : rcoords K s) :
    hs.lift f (rcoordsMap K s g) = f g := by
  simp [lift, AlgHom.liftEquiv_tmul]
end
theorem rcoordsMap_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : coords s →ₐ[ℂ] A} (h : ∀ i, f (rcoordsMap K s i) = g (rcoordsMap K s i)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_rcoordsMap (K := K))
  rintro _ ⟨i,rfl⟩
  exact h i
theorem rpoint_injective [ZSeparated s] :
    Function.Injective (rpoint K : s → _) :=
  fun _ _ h => (zInducing_rcoords (K := K)).injective (funext (DFunLike.congr_fun h))
theorem DefinedOver.bijective_rpoint [Affine s] (hs : DefinedOver K s) :
    Function.Bijective (rpoint K : s → _) := by
  refine ⟨rpoint_injective, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (Affine.bijective_point _).2 (hs.lift f)
  exact ⟨x, AlgHom.ext fun g =>
    (DFunLike.congr_fun hx (rcoordsMap K s g)).trans (hs.lift_rcoordsMap f g)⟩
theorem exists_extension_complex (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra ℂ A)
      (_ : IsScalarTower K ℂ A) (j : R →ₐ[K] A), Function.Injective j :=
  ⟨ℂ ⊗[K] R, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℂ).injective⟩
theorem DefinedOver.comap_map_rcoordsMap (hs : DefinedOver K s) (I : Ideal (rcoords K s)) :
    Ideal.comap (rcoordsMap K s) (I.map (rcoordsMap K s)) = I := by
  obtain ⟨A,_,_,_,_,j,hj⟩ := exists_extension_complex (K := K) (rcoords K s ⧸ I)
  let f := hs.lift (j.comp (Ideal.Quotient.mkₐ K I))
  have hf (g : rcoords K s) : rcoordsMap K s g ∈ RingHom.ker f ↔ g ∈ I := by
    rw [RingHom.mem_ker, hs.lift_rcoordsMap, AlgHom.comp_apply,
      map_eq_zero_iff j hj]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (rcoordsMap K s) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun g hg => (hf g).mpr hg
  exact le_antisymm (fun g hg => (hf g).mp (le hg)) Ideal.le_comap_map
theorem DefinedOver.rcoordsMap_mem_map_iff (hs : DefinedOver K s)
    {I : Ideal (rcoords K s)} {f : rcoords K s} :
    rcoordsMap K s f ∈ I.map (rcoordsMap K s) ↔ f ∈ I := by
  rw [← Ideal.mem_comap, hs.comap_map_rcoordsMap]
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Equations ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial Set
variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]
theorem regular_equivariantOver_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_equivariantOver_iff equivariantOver_glEntries
theorem regular_rationalOn_GL_iff (hs : DefinedOver K s) {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_rationalOn_iff (equivariantOver_glEntries.restrict s) hs
theorem DefinedOver.exists_coeff_family {ι : Type*} [Finite ι]
    (hs : DefinedOver K s) {f : ι → s → ℂ}
    (hf : ∀ i, Regular (f i)) (hr : ∀ i, RationalOn K (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : s), f i g =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g.val).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  choose p hp using fun i => (regular_rationalOn_GL_iff hs).mp ⟨hf i, hr i⟩
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
theorem mem_zClosureOver_iff_GLRelations :
    x ∈ zClosureOver K s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries
theorem ZClosed.mem_iff_GLRelations (hs : ZClosed s) (hr : DefinedOver K s) :
    x ∈ s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 := by
  rw [← mem_zClosureOver_iff_GLRelations, hs.zClosureOver_eq hr]
theorem mem_zClosure_iff_GLRelations :
    x ∈ zClosure s ↔ ∀ p ∈ GLRelations ℂ s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosure_iff_polynomial
theorem GLRelations_anti (h : s ⊆ t) : GLRelations R t ≤ GLRelations R s :=
  fun _ hp _ hx => hp _ (h hx)
theorem GLRelations_le_iff :
    GLRelations K s ≤ GLRelations K t ↔ t ⊆ zClosureOver K s :=
  ⟨fun h _ hx => mem_zClosureOver_iff_GLRelations.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_iff_GLRelations.mp (h hx) _ hp⟩
theorem GLRelations_le_iff_zClosureOver :
    GLRelations K s ≤ GLRelations K t ↔ zClosureOver K t ⊆ zClosureOver K s :=
  GLRelations_le_iff.trans
    ⟨fun h => zClosureOver_minimal h zClosed_zClosureOver definedOver_zClosureOver,
      subset_zClosureOver.trans⟩
theorem GLRelations_eq_iff :
    GLRelations K s = GLRelations K t ↔ zClosureOver K s = zClosureOver K t :=
  le_antisymm_iff.trans ((and_comm.trans (and_congr
    GLRelations_le_iff_zClosureOver GLRelations_le_iff_zClosureOver)).trans le_antisymm_iff.symm)
@[simp] theorem GLRelations_zClosureOver :
    GLRelations K (zClosureOver K s) = GLRelations K s :=
  GLRelations_eq_iff.mpr zClosureOver_zClosureOver
@[simp] theorem GLRelations_zClosure :
    GLRelations R (zClosure s) = GLRelations R s :=
  le_antisymm (GLRelations_anti subset_zClosure) (fun p hp =>
    zClosure_minimal hp (regular_glEntries.mv_aeval p).zClosed_eq_zero)
section
variable {ι σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
theorem exists_poly_sum_map (b : Module.Basis ι A B) (p : MvPolynomial σ B) :
    ∃ (I : Finset ι) (q : ι → MvPolynomial σ A),
      p = ∑ i ∈ I, b i • MvPolynomial.map (algebraMap A B) (q i) := by
  obtain ⟨z, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv A B).surjective p
  obtain ⟨q, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨q.support, q, by simp [Finsupp.sum]⟩
theorem support_subset_of_eq_sum_map {c : ι → B} (hli : LinearIndependent A c)
    {p : MvPolynomial σ B} {I : Finset ι} {q : ι → MvPolynomial σ A}
    (hp : p = ∑ i ∈ I, c i • MvPolynomial.map (algebraMap A B) (q i))
    {i} (hi : i ∈ I) :
    (q i).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd ⊢
  intro h
  apply hd
  refine linearIndependent_iff'.mp hli I (fun j => coeff d (q j)) ?_ i hi
  simpa [hp, coeff_sum, coeff_map, Algebra.smul_def, mul_comm] using h
end
section
variable {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
theorem DefinedOver.eq_zero_of_poly_sum
    {X : Type} [HasSigma X] {u : Set X} (hu : DefinedOver K u)
    {σ ι : Type} {g : u → σ → ℂ} (hg : RationalOn K g)
    {c : ι → L} (hli : LinearIndependent K c) {q : ι → MvPolynomial σ K} {I : Finset ι}
    (h : ∀ x, aeval (g x) (∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i)) = 0) :
    ∀ i ∈ I, ∀ x, aeval (g x) (q i) = 0 := by
  have hl' : LinearIndependent K (algebraMap L ℂ ∘ c) :=
    hli.map' (IsScalarTower.toAlgHom K L ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  intro i hi x
  refine congrFun (hu.eq_zero_of_sum hl' (fun i => hg.mv_aeval (q i)) ?_ i hi) x
  intro y
  simpa only [_root_.map_sum, _root_.map_mul, AlgHom.commutes, aeval_map_algebraMap,
    Algebra.smul_def, Function.comp_apply] using h y
theorem DefinedOver.mem_GLRelations_of_sum (hs : DefinedOver K s)
    {ι : Type} {c : ι → L} (hli : LinearIndependent K c)
    {q : ι → MvPolynomial (Bool × n × n) K} {I : Finset ι}
    (h : ∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i) ∈ GLRelations L s) :
    ∀ i ∈ I, q i ∈ GLRelations K s :=
  fun i hi x hx => hs.eq_zero_of_poly_sum (equivariantOver_glEntries.restrict s)
    hli (fun y => h _ y.prop) i hi ⟨x, hx⟩
variable (L)
theorem DefinedOver.map_GLRelations (hs : DefinedOver K s) :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) = GLRelations L s := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (comap_GLRelations K L s).symm.le)
  intro p hp
  let b := Module.Free.chooseBasis K L
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map b p
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
    (Ideal.mem_map_of_mem _ (hs.mem_GLRelations_of_sum b.linearIndependent hp i hi))
theorem map_GLRelations :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) =
      GLRelations L (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.map_GLRelations L, GLRelations_zClosureOver]
end
theorem ZClosed.definedOver_iff_GLRelations (hs : ZClosed s) :
    DefinedOver K s ↔
      (GLRelations K s).map (MvPolynomial.map (algebraMap K ℂ)) = GLRelations ℂ s := by
  refine ⟨fun h => h.map_GLRelations ℂ, ?_⟩
  rw [map_GLRelations, GLRelations_eq_iff, zClosureOver_complex, zClosureOver_complex,
    zClosed_zClosureOver.zClosure_eq, hs.zClosure_eq]
  intro h
  rw [← h]
  exact definedOver_zClosureOver
section
variable (K)
theorem map_GLRelations_from_int :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) =
      GLRelations K (zClosureOver ℚ s) := by
  have : CharZero K := CharZero.of_module ℂ
  rw [← map_GLRelations, ← map_GLRelations_int, Ideal.map_map]
  congr 1
  ext <;> simp
theorem DefinedOver.map_GLRelations_from_int (hs : DefinedOver ℚ s) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) = GLRelations K s := by
  rw [Groups.map_GLRelations_from_int, hs.zClosureOver_eq, GLRelations_zClosure]
end
theorem isModelPoint_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : GL n A} :
    IsModelPoint s x ↔ ∀ p ∈ GLRelations ℚ s, aeval (glEntries x) p = 0 := by
  change _ ↔ GLRelations ℚ s ≤ RingHom.ker (aeval (glEntries x))
  rw [← map_GLRelations_int, Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
  rfl
theorem mem_zClosureOver_rat_iff :
    x ∈ zClosureOver ℚ s ↔ IsModelPoint s x :=
  mem_zClosureOver_iff_GLRelations.trans isModelPoint_iff.symm
theorem ZClosed.mem_iff_isModelPoint (hs : ZClosed s) (hr : DefinedOver ℚ s) :
    x ∈ s ↔ IsModelPoint s x := by
  rw [← mem_zClosureOver_rat_iff, hs.zClosureOver_eq hr]
theorem GLRelations_int_le_iff :
    GLRelations ℤ s ≤ GLRelations ℤ t ↔ t ⊆ zClosureOver ℚ s :=
  ⟨fun h _ hx => mem_zClosureOver_rat_iff.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_rat_iff.mp (h hx) _ hp⟩
theorem GLRelations_int_zClosureOver :
    GLRelations ℤ (zClosureOver ℚ s) = GLRelations ℤ s :=
  le_antisymm (GLRelations_anti subset_zClosureOver) (GLRelations_int_le_iff.mpr Subset.rfl)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Smooth ===
section
section
namespace OAI.NumberTheory.Transcendence
open Function
variable {R S : Type*} [CommRing R] [CommRing S]
section Generic
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
theorem formallySmooth_of_isField [Algebra R S] (hR : IsField R) (hS : IsField S) [CharZero S] :
    Algebra.FormallySmooth R S := by
  let := hR.toField
  let := hS.toField
  exact formallySmooth_charZero _ _
theorem isField_localization_of_mem_minimalPrimes [IsReduced R]
    {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced
theorem isSmoothAt_of_mem_minimalPrimes [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] {q : Ideal S} [q.IsPrime] (hq : q ∈ minimalPrimes S)
    (hp : q.under R ∈ minimalPrimes R) : Algebra.IsSmoothAt R q := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero (Localization.AtPrime q) := algebraRat.charZero _
  have := formallySmooth_of_isField (isField_localization_of_mem_minimalPrimes hp)
    (isField_localization_of_mem_minimalPrimes hq)
  have : Algebra.FormallySmooth R (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) _
theorem nonempty_smoothLocus [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [Nontrivial R] (h : Injective (algebraMap R S)) :
    (Algebra.smoothLocus R S).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := R) bot_ne_top
  obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (I := ⊥) (algebraMap R S) p
    (by rwa [Ideal.comap_bot_of_injective _ h])
  have := hq.1.1
  exact ⟨⟨q, this⟩, isSmoothAt_of_mem_minimalPrimes hq hp⟩
end Generic
theorem isSmoothAt_of_equiv {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S']
    {p : Ideal S} [p.IsPrime] {p' : Ideal S'} [p'.IsPrime]
    (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ x, f (algebraMap R S x) = algebraMap R' S' (e x))
    (h : p = p'.comap f) (hp : Algebra.IsSmoothAt R p) :
    Algebra.IsSmoothAt R' p' := by
  let g := Localization.localRingEquiv p p' f h
  have he : algebraMap R' (Localization.AtPrime p') =
      (g : _ →+* _).comp ((algebraMap R (Localization.AtPrime p)).comp e.symm) := by
    ext x
    change _ = g (algebraMap R (Localization.AtPrime p) (e.symm x))
    rw [IsScalarTower.algebraMap_apply R' S', IsScalarTower.algebraMap_apply R S]
    change _ = Localization.localRingHom p p' f h _
    erw [Localization.localRingHom_to_map]
    change _ = algebraMap S' (Localization.AtPrime p') (f _)
    rw [hf, e.apply_symm_apply]
  apply RingHom.formallySmooth_algebraMap.mp
  rw [he]
  exact .comp (.comp (.of_bijective e.symm.bijective) (RingHom.formallySmooth_algebraMap.mpr hp))
    (.of_bijective g.bijective)
theorem smooth_of_homogeneous [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [IsJacobsonRing S] [Algebra.FinitePresentation R S]
    (hi : Injective (algebraMap R S))
    (h : ∀ p q : Ideal S, p.IsMaximal → q.IsMaximal →
      ∃ (e : R ≃+* R) (f : S ≃+* S), (∀ x, f (algebraMap R S x) = algebraMap R S (e x)) ∧
        p = q.comap f) :
    Algebra.Smooth R S := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  by_contra hn
  have ho : IsOpen (Algebra.smoothLocus R S) := Algebra.isOpen_smoothLocus
  obtain ⟨q, hq, hqm⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    ho.isClosed_compl.isLocallyClosed
  have : Nontrivial S := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  obtain ⟨p, hp, hpm⟩ := nonempty_inter_closedPoints (nonempty_smoothLocus hi) ho.isLocallyClosed
  obtain ⟨e, f, hf, hpq⟩ := h _ _ (p.isClosed_singleton_iff_isMaximal.mp hpm)
    (q.isClosed_singleton_iff_isMaximal.mp hqm)
  exact hq (isSmoothAt_of_equiv e f hf hpq hp)
section Reduced
open Polynomial TensorProduct
theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])
variable (R S) [Algebra R S]
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall
end Reduced
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Rational ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {K L : Type} [Field K] [Algebra K ℂ] [Field L] [Algebra L ℂ]
variable {X Y : Type} [Group X] [Group Y] [HasSigma X] [HasSigma Y]
variable {G H : Subgroup X} {s t : Set X}
@[simp] theorem definedOver_subgroup_top :
    DefinedOver K ((⊤ : Subgroup X) : Set X) :=
  definedOver_univ
theorem DefinedOver.map (hG : DefinedOver K (G : Set X))
    {f : X →* Y} (hf : EquivariantOver K f) :
    DefinedOver K (G.map f : Set Y) :=
  hG.image hf
theorem DefinedOver.comap (hG : DefinedOver K (G : Set X))
    {f : Y →* X} (hf : EquivariantOver K f) :
    DefinedOver K (G.comap f : Set Y) :=
  hG.preimage hf
theorem RationalOn.definedOver_range {f : G →* Y} (hf : RationalOn K f)
    (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (f.range : Set Y) :=
  hG.range hf
theorem DefinedOver.map_on (hG : DefinedOver K (G : Set X))
    (h : G ≤ H) {f : H →* Y} (hf : RationalOn K f) :
    DefinedOver K ((G.subgroupOf H).map f : Set Y) := by
  intro σ hσ
  rintro _ ⟨⟨x, hx⟩, hxG, rfl⟩
  have hx' := hG σ hσ (show x ∈ G from hxG)
  exact ⟨⟨_, h hx'⟩, hx', (hf σ hσ x hx (h hx')).symm⟩
theorem DefinedOver.comap_on {H : Subgroup Y} (hH : DefinedOver K (H : Set Y))
    (hG : DefinedOver K (G : Set X)) {f : G →* Y} (hf : RationalOn K f) :
    DefinedOver K ((H.comap f).map G.subtype : Set X) :=
  hH.preimage_on hG hf
theorem DefinedOver.inf (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH
theorem definedOver_iInf {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact definedOver_iInter h
theorem DefinedOver.prod_subgroup (hG : DefinedOver K (G : Set X)) {H : Subgroup Y}
    (hH : DefinedOver K (H : Set Y)) :
    DefinedOver K (G.prod H : Set (X × Y)) :=
  hG.prod hH
section
variable [TwistMul X]
instance : HasSigma (Subgroup X) where
  twist σ G := G.map (twistMulEquiv σ : X ≃* X)
  twist_refl G := SetLike.coe_injective (by
    change twist (.refl _) '' (G : Set X) = _
    rw [show twist (.refl _) = (id : X → X) from funext twist_refl, image_id])
  twist_trans σ τ G := SetLike.coe_injective (by
    change twist (σ.trans τ) '' (G : Set X) = twist τ '' twist σ '' (G : Set X)
    rw [image_image, show (twist (σ.trans τ) : X → X) = _ from funext (twist_trans σ τ)])
theorem twist_subgroup (σ : GalC) (G : Subgroup X) :
    twist σ G = G.map (twistMulEquiv σ : X ≃* X) :=
  rfl
theorem coe_twist_subgroup (σ : GalC) (G : Subgroup X) :
    ((twist σ G : Subgroup X) : Set X) = twist σ '' (G : Set X) :=
  rfl
@[simp] theorem twist_mem_twist (σ : GalC) {x : X} :
    twist σ x ∈ twist σ G ↔ x ∈ G :=
  (twist_injective σ).mem_set_image
theorem mem_twist_subgroup {σ : GalC} {x : X} :
    x ∈ twist σ G ↔ twist σ.symm x ∈ G := by
  rw [← twist_mem_twist σ (G := G), twist_twist_symm]
theorem twist_subgroup_mono (σ : GalC) (h : G ≤ H) : twist σ G ≤ twist σ H :=
  image_mono h
theorem twist_subgroup_le {σ : GalC} :
    twist σ G ≤ H ↔ G ≤ twist σ.symm H :=
  ⟨fun h => by simpa using twist_subgroup_mono σ.symm h,
   fun h => by simpa using twist_subgroup_mono σ h⟩
def twistSubgroupOrderIso (σ : GalC) : Subgroup X ≃o Subgroup X where
  toEquiv := twistEquiv σ
  map_rel_iff' := twist_subgroup_le.trans (by simp)
theorem twist_subgroup_inf (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊓ H) = twist σ G ⊓ twist σ H :=
  (twistSubgroupOrderIso σ).map_inf G H
theorem twist_subgroup_sup (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊔ H) = twist σ G ⊔ twist σ H :=
  (twistSubgroupOrderIso σ).map_sup G H
theorem twist_subgroup_closure (σ : GalC) (s : Set X) :
    twist σ (Subgroup.closure s) = Subgroup.closure (twist σ '' s) := by
  rw [twist_subgroup, MonoidHom.map_closure]
  rfl
theorem DefinedOver.twist_subgroup (hG : DefinedOver K (G : Set X))
    {σ : GalC} (h : Fixes σ K) :
    twist σ G = G :=
  SetLike.coe_injective (hG.image_twist h)
theorem definedOver_subgroup_iff :
    DefinedOver K (G : Set X) ↔ IsRationalPoint K G :=
  ⟨fun hG _ h => hG.twist_subgroup h,
    fun hG σ h _ hx => hG σ h ▸ (twist_mem_twist σ).mpr hx⟩
theorem twist_normalizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.normalizer s) = Subgroup.normalizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist]
  change (∀ y, y ∈ s ↔ x * y * x⁻¹ ∈ s) ↔
    (∀ y, y ∈ twist σ '' s ↔ twist σ x * y * (twist σ x)⁻¹ ∈ twist σ '' s)
  conv_rhs => rw [(twist_surjective σ).forall]
  simp only [← twist_inv, ← twist_mul, (twist_injective σ).mem_set_image]
theorem twist_centralizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.centralizer s) = Subgroup.centralizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  simp only [forall_mem_image, ← twist_mul, twist_inj]
theorem twist_subgroupCenter (σ : GalC) (G : Subgroup X) :
    twist σ (subgroupCenter G) = subgroupCenter (twist σ G) := by
  rw [subgroupCenter, subgroupCenter, twist_subgroup_inf, twist_centralizer, coe_twist_subgroup]
theorem twist_commutator (σ : GalC) (G H : Subgroup X) :
    twist σ ⁅G, H⁆ = ⁅twist σ G, twist σ H⁆ :=
  Subgroup.map_commutator _ _ _
@[simp] theorem definedOver_subgroup_bot :
    DefinedOver K ((⊥ : Subgroup X) : Set X) :=
  definedOver_singleton_iff.mpr isRationalPoint_one
theorem DefinedOver.subgroup_closure (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.closure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_closure, hs.image_twist h]
theorem DefinedOver.sup (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊔ H : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_sup, hG.twist_subgroup h, hH.twist_subgroup h]
theorem DefinedOver.commutator (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((⁅G, H⁆ : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_commutator, hG.twist_subgroup h, hH.twist_subgroup h]
theorem definedOver_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨆ i, G i : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun σ hσ => ((twistSubgroupOrderIso σ).map_iSup G).trans
    (iSup_congr fun i => (h i).twist_subgroup hσ)
theorem DefinedOver.normalizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.normalizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_normalizer, hs.image_twist h]
theorem DefinedOver.centralizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.centralizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_centralizer, hs.image_twist h]
theorem DefinedOver.subgroupCenter (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (subgroupCenter G : Set X) :=
  hG.inf hG.centralizer
end
variable [Preaffine X] [Preaffine Y]
omit [Group X] in
theorem ZConnected.image_twist [RationalFrame X] (hs : ZConnected s) (σ : GalC) :
    ZConnected (twist σ '' s) := by
  let := zariski X
  exact hs.isConnected.image _ (zariski_continuous_twist σ).continuousOn
section
variable [TwistMul X] [RationalFrame X]
theorem ZClosed.twist_subgroup (hG : ZClosed (G : Set X)) (σ : GalC) :
    ZClosed ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem ZConnected.twist_subgroup (hG : ZConnected (G : Set X)) (σ : GalC) :
    ZConnected ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem twist_zSubgroupClosure (σ : GalC) (s : Set X) :
    twist σ (zSubgroupClosure s) = zSubgroupClosure (twist σ '' s) := by
  apply le_antisymm _ (zSubgroupClosure_minimal (image_mono (subset_zSubgroupClosure s))
    ((zClosed_zSubgroupClosure s).twist_subgroup σ))
  rw [twist_subgroup_le, zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure _).twist_subgroup _)]
  intro x hx
  rw [SetLike.mem_coe, mem_twist_subgroup]
  exact subset_zSubgroupClosure _ (mem_image_of_mem _ hx)
theorem DefinedOver.zSubgroupClosure (hs : DefinedOver K s) :
    DefinedOver K (zSubgroupClosure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zSubgroupClosure, hs.image_twist h]
variable [RegularMul X] [RegularInv X]
theorem twist_zIdentityComponent (σ : GalC) (G : Subgroup X) :
    twist σ (zIdentityComponent G) = zIdentityComponent (twist σ G) := by
  have h (τ : GalC) (H : Subgroup X) :
      twist τ (zIdentityComponent H) ≤ zIdentityComponent (twist τ H) :=
    ((zConnected_zIdentityComponent H).twist_subgroup τ).le_zIdentityComponent
      (twist_subgroup_mono _ (zIdentityComponent_le H))
  apply le_antisymm (h σ G)
  simpa using twist_subgroup_mono σ (h σ.symm (twist σ G))
theorem DefinedOver.zIdentityComponent (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (zIdentityComponent G : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zIdentityComponent, hG.twist_subgroup h]
end
theorem zSubgroupClosureOver_le_iff (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosureOver K s).trans h, fun h => zSubgroupClosureOver_minimal h hc hr⟩
theorem zSubgroupClosureOver_le_of_subset (h : s ⊆ zSubgroupClosureOver K t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal h (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
theorem zSubgroupClosureOver_eq_of_subset (h : s ⊆ t) (h' : t ⊆ zSubgroupClosureOver K s) :
    zSubgroupClosureOver K s = zSubgroupClosureOver K t :=
  le_antisymm (zSubgroupClosureOver_mono K h) (zSubgroupClosureOver_le_of_subset h')
theorem zClosureOver_subset_zSubgroupClosureOver :
    zClosureOver K s ⊆ zSubgroupClosureOver K s :=
  zClosureOver_minimal (subset_zSubgroupClosureOver K s)
    (zClosed_zSubgroupClosureOver K s) (definedOver_zSubgroupClosureOver K s)
@[simp] theorem zSubgroupClosureOver_complex :
    zSubgroupClosureOver ℂ s = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) (definedOver_complex _)) (zSubgroupClosure_le_zSubgroupClosureOver ℂ s)
@[simp] theorem zSubgroupClosureOver_zSubgroupClosureOver :
    zSubgroupClosureOver K (zSubgroupClosureOver K s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosureOver K s) (Subset.refl _)).symm
@[simp] theorem zSubgroupClosureOver_zClosureOver :
    zSubgroupClosureOver K (zClosureOver K s) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset subset_zClosureOver zClosureOver_subset_zSubgroupClosureOver).symm
@[simp] theorem zSubgroupClosureOver_zSubgroupClosure :
    zSubgroupClosureOver K (zSubgroupClosure s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosure s)
    (zSubgroupClosure_le_zSubgroupClosureOver K s)).symm
@[simp] theorem zSubgroupClosureOver_closure :
    zSubgroupClosureOver K (Subgroup.closure s : Set X) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_closure, zSubgroupClosureOver_zSubgroupClosure]
@[simp] theorem zSubgroupClosureOver_zClosure :
    zSubgroupClosureOver K (zClosure s) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_zClosure, zSubgroupClosureOver_zSubgroupClosure]
instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zSubgroupClosureOver K s) :=
  (zClosed_zSubgroupClosureOver K s).affine_subgroup
theorem zSubgroupClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
    (fun σ hσ => definedOver_zSubgroupClosureOver K s σ (h σ hσ))
theorem zSubgroupClosureOver_anti_range (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zSubgroupClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
section
variable [TwistMul X] [RationalFrame X]
theorem DefinedOver.zSubgroupClosureOver_eq (hs : DefinedOver K s) :
    zSubgroupClosureOver K s = Groups.zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) hs.zSubgroupClosure) (zSubgroupClosure_le_zSubgroupClosureOver K s)
theorem zSubgroupClosureOver_eq :
    zSubgroupClosureOver K s = zSubgroupClosure (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.zSubgroupClosureOver_eq, zSubgroupClosureOver_zClosureOver]
theorem zSubgroupClosureOver_eq_iUnion :
    zSubgroupClosureOver K s = zSubgroupClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s) := by
  rw [zSubgroupClosureOver_eq, zClosureOver, zSubgroupClosure_zClosure]
variable [RegularMul X] [RegularInv X]
theorem ZConnected.zSubgroupClosureOver (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosureOver K s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (zSubgroupClosureOver_minimal
    (hs.subset_zIdentityComponent (subset_zSubgroupClosureOver K s) h1)
    (zClosed_zSubgroupClosureOver K s).zIdentityComponent
    (definedOver_zSubgroupClosureOver K s).zIdentityComponent)
end
theorem Regular.mapsTo_zSubgroupClosureOver {f : X →* Y} {u : Set Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zSubgroupClosureOver K s) (zSubgroupClosureOver K u) :=
  (zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K u).comap hf)
    ((definedOver_zSubgroupClosureOver K u).comap he)).mpr
    (fun _ hx => subset_zSubgroupClosureOver K u (h hx))
theorem Regular.map_zSubgroupClosureOver_le {f : X →* Y}
    (hf : Regular f) (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f ≤ zSubgroupClosureOver K (f '' s) :=
  (hf.mapsTo_zSubgroupClosureOver he (mapsTo_image _ _)).image_subset
theorem Regular.mapsTo_zSubgroupClosureOver_on {t : Set G} {u : Set Y} {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f)
    (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X))
    (h : MapsTo f t u) :
    MapsTo f (Subtype.val ⁻¹' (zSubgroupClosureOver K (Subtype.val '' t) : Set X))
      (zSubgroupClosureOver K u) := by
  have ht : zSubgroupClosureOver K (Subtype.val '' t) ≤
      ((zSubgroupClosureOver K u).comap f).map G.subtype :=
    zSubgroupClosureOver_minimal
      (image_subset_iff.mpr fun x hx => ⟨x, subset_zSubgroupClosureOver K u (h hx), rfl⟩)
      (hc.map_subtype ((zClosed_zSubgroupClosureOver K u).comap hf))
      ((definedOver_zSubgroupClosureOver K u).comap_on hr he)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := ht hx
  have : y = x := Subtype.ext hyx
  subst y
  exact hy
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Image ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}
theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)
theorem Regular.zClosed_monoidHom_range (hf : Regular f) :
    ZClosed (f.range : Set Y) :=
  ZConstructible.zClosed_subgroup hf.zConstructible_range
theorem Regular.zClosed_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZClosed (G : Set X)) :
    ZClosed (f.range : Set Y) :=
  have := hG.affine_subgroup
  hf.zClosed_monoidHom_range
theorem Regular.zClosure_range (hf : Regular f) :
    zClosure (range f) = range f :=
  hf.zClosed_monoidHom_range.zClosure_eq
theorem Regular.surjective_monoidHom (hf : Regular f)
    (hd : zClosure (range f) = univ) : Function.Surjective f :=
  range_eq_univ.mp (hf.zClosure_range.symm.trans hd)
open scoped Pointwise in
theorem ZClosed.sup_of_le_normalizer [RegularMul X] [RegularInv X]
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X))
    (h : G ≤ Subgroup.normalizer (H : Set X)) :
    ZClosed ((G ⊔ H : Subgroup X) : Set X) := by
  apply ZConstructible.zClosed_subgroup
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ h]
  change ZConstructible (Set.image2 (· * ·) (G : Set X) (H : Set X))
  rw [← Set.image_prod]
  exact (hG.prod hH).zConstructible.image regular_mul
theorem Regular.map_zSubgroupClosure (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f = zSubgroupClosure (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosure_le s) ((zSubgroupClosure_le_iff
    ((zClosed_zSubgroupClosure s).map hf)).mpr (image_mono (subset_zSubgroupClosure s)))
theorem Regular.image_zClosure_subgroup [RegularMul X] [RegularInv X]
    (hf : Regular f) (G : Subgroup X) :
    f '' zClosure (G : Set X) = zClosure (f '' (G : Set X)) := by
  rw [← coe_zSubgroupClosure, ← Subgroup.coe_map, hf.map_zSubgroupClosure,
    ← Subgroup.coe_map, coe_zSubgroupClosure]
theorem Regular.map_zSubgroupClosure_subgroup (hf : Regular f) (G : Subgroup X) :
    (zSubgroupClosure (G : Set X)).map f = zSubgroupClosure (G.map f : Set Y) :=
  hf.map_zSubgroupClosure _
section
variable [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
theorem Regular.map_zSubgroupClosureOver (hf : Regular f)
    (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f = zSubgroupClosureOver K (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosureOver_le he s)
    ((zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K s).map hf)
      ((definedOver_zSubgroupClosureOver K s).map he)).mpr
        (image_mono (subset_zSubgroupClosureOver K s)))
theorem Regular.map_zSubgroupClosureOver_on {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f) (hc : ZClosed (G : Set X))
    (hr : DefinedOver K (G : Set X)) (t : Set G) :
    ((zSubgroupClosureOver K (Subtype.val '' t)).subgroupOf G).map f =
      zSubgroupClosureOver K (f '' t) := by
  have := hc.affine_subgroup
  apply le_antisymm
  · exact (hf.mapsTo_zSubgroupClosureOver_on he hc hr (mapsTo_image _ _)).image_subset
  apply zSubgroupClosureOver_minimal
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_zSubgroupClosureOver _ _ (mem_image_of_mem _ hx), rfl⟩
  · exact ((zClosed_zSubgroupClosureOver _ _).subgroupOf G).map hf
  · exact (definedOver_zSubgroupClosureOver _ _).map_on
      (zSubgroupClosureOver_minimal (image_subset_iff.mpr fun x _ => x.prop) hc hr) he
end
theorem Regular.map_zSubgroupClosure_on [RegularMul X] [RegularInv X] {f : G →* Y}
    (hf : Regular f) (hc : ZClosed (G : Set X)) (t : Set G) :
    ((zSubgroupClosure (Subtype.val '' t)).subgroupOf G).map f = zSubgroupClosure (f '' t) := by
  have := hc.affine_subgroup
  rw [← hf.map_zSubgroupClosure]
  congr 1
  change (zSubgroupClosure (G.subtype '' t)).subgroupOf G = zSubgroupClosure t
  rw [← (regular_subgroup_subtype G).map_zSubgroupClosure]
  exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
variable [RegularMul X] [RegularInv X]
theorem Regular.map_zIdentityComponent (hf : Regular f) (hG : ZClosed (G : Set X)) :
    (zIdentityComponent G).map f = zIdentityComponent (G.map f) := by
  apply le_antisymm (hf.map_zIdentityComponent_le G)
  apply (hG.zIdentityComponent.map hf).zIdentityComponent_le
  rw [← Subgroup.relIndex_comap]
  exact ne_zero_of_dvd_ne_zero (zIdentityComponent_relIndex_ne_zero G)
    (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _))
theorem Regular.map_zIdentityComponent_top (hf : Regular f) :
    (zIdentityComponent ⊤).map f = zIdentityComponent f.range := by
  rw [hf.map_zIdentityComponent zClosed_subgroup_top, MonoidHom.range_eq_map]
theorem Regular.map_zIdentityComponent_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X)) :
    ((zIdentityComponent G).subgroupOf G).map f = zIdentityComponent f.range := by
  have := hG.affine_subgroup
  rw [← zIdentityComponent_top, hf.map_zIdentityComponent_top]
theorem Regular.zConnected_of_ker_range (hf : Regular f)
    (hk : ZConnected (f.ker : Set X)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (univ : Set X) := by
  change ZConnected ((⊤ : Subgroup X) : Set X)
  rw [zConnected_iff_zIdentityComponent,
    ← Subgroup.comap_map_eq_self (hk.le_zIdentityComponent le_top),
    hf.map_zIdentityComponent_top, hr.zIdentityComponent_eq]
  exact top_unique (fun x _ => ⟨x, rfl⟩)
theorem Regular.zConnected_subgroup_of_ker_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected (f.ker : Set G)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (G : Set X) :=
  have := hG.affine_subgroup
  zConnected_subgroup_iff.mp (hf.zConnected_of_ker_range hk hr)
theorem Regular.zConnected_map_iff (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected ((f.ker ⊓ G : Subgroup X) : Set X)) :
    ZConnected (G.map f : Set Y) ↔ ZConnected (G : Set X) := by
  refine ⟨fun hr => (hf.monoidHom_restrict G).zConnected_subgroup_of_ker_range hG ?_ ?_,
    fun h => h.map hf⟩
  · simpa using hk.subgroupOf (inf_le_right (b := G))
  · simpa using hr
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Descent ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Function
variable {X Y : Type} [Preaffine X] [Preaffine Y]
noncomputable local instance _linst_8d60_ker_isPrime_1.{_su0, _su1, _su2} : ∀ {R : Type _su0} {S : Type _su1} {F : Type _su2} [inst : Semiring.{_su0} R] [inst_1 : Semiring.{_su1} S] [IsDomain.{_su1} S] [inst_3 : FunLike.{_su2 + 1, _su0 + 1, _su1 + 1} F R S] [inst_4 : RingHomClass.{_su2, _su0, _su1} F R S] (f : F), Ideal.IsPrime.{_su0} (RingHom.ker.{_su0, _su1, _su2} f) := @_root_.RingHom.ker_isPrime.{_su0, _su1, _su2}
section
variable [Affine X] [ZFiniteType Y]
private theorem coord_jacobson : IsJacobsonRing (coords X) :=
  isJacobsonRing_of_finiteType (A := ℂ)
theorem Regular.exists_zOpen_isSmoothAt [Nonempty Y] {f : X → Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) :
    letI := hf.pullAlgebra
    ∃ s : Set X, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s, Algebra.IsSmoothAt (coords Y) (RingHom.ker (point x)) := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  have h := nonempty_smoothLocus (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  have ho : IsOpen (Algebra.smoothLocus (coords Y) (coords X)) := Algebra.isOpen_smoothLocus
  let := zariski X
  refine ⟨_, ho.preimage continuous_toSpec, ?_, fun x hx => hx⟩
  obtain ⟨p, hp, hm⟩ := nonempty_inter_closedPoints h ho.isLocallyClosed
  obtain ⟨x, hx⟩ := isMaximal_iff_ker_point.mp (p.isClosed_singleton_iff_isMaximal.mp hm)
  replace hx : toSpec x = p := PrimeSpectrum.ext hx
  exact ⟨x, show toSpec x ∈ _ from hx.symm ▸ hp⟩
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y]
def leftTranslation (a : X) : coords X ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofAlgHom
    ((regular_const (y := a)).mul regular_id').pull
    ((regular_const (y := a⁻¹)).mul regular_id').pull
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (inv_mul_cancel_left _ _)))
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (mul_inv_cancel_left _ _)))
@[simp] theorem leftTranslation_apply (a : X) (g : coords X) (x : X) :
    (leftTranslation a g).val x = g.val (a * x) := rfl
theorem exists_leftTranslation_ideal [Affine X] {p q : Ideal (coords X)}
    (hp : p.IsMaximal) (hq : q.IsMaximal) :
    ∃ a, p = q.comap (leftTranslation a).toRingEquiv := by
  obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hq
  refine ⟨x * y⁻¹, Ideal.ext fun g => ?_⟩
  change g.val x = 0 ↔ g.val (x * y⁻¹ * y) = 0
  simp
variable [Affine X]
variable (X) in
theorem smooth_group : Algebra.Smooth ℂ (coords X) := by
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation ℂ (coords X) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply smooth_of_homogeneous (algebraMap ℂ (coords X)).injective
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  exact ⟨RingEquiv.refl _, (leftTranslation a).toRingEquiv, (leftTranslation a).commutes, ha⟩
theorem Regular.smooth_of_dense [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) : hf.pull.toRingHom.Smooth := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  apply smooth_of_homogeneous (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  refine ⟨(leftTranslation (f a)).toRingEquiv, (leftTranslation a).toRingEquiv, fun g => ?_, ha⟩
  exact Subtype.ext (funext fun x => congrArg g.val (map_mul f a x))
theorem Regular.smooth_of_surjective [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.Smooth :=
  hf.smooth_of_dense (by simp [range_eq_univ.mpr hs])
end
section
variable [Affine Y]
theorem Regular.faithfullyFlat_of_flat {f : X → Y} (hf : Regular f)
    (hs : Surjective f) (h : hf.pull.toRingHom.Flat) :
    hf.pull.toRingHom.FaithfullyFlat := by
  let := hf.pullAlgebra
  have : Module.Flat (coords Y) (coords X) := h
  change Module.FaithfullyFlat (coords Y) (coords X)
  constructor
  intro p hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨x, rfl⟩ := hs y
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact ne_top_of_le_ne_top (isMaximal_ker_point x).ne_top
    (Ideal.map_le_iff_le_comap.mpr (fun _ hz => hz))
variable [Affine X]
theorem Regular.faithfullyFlat_iff {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FaithfullyFlat ↔ Surjective f ∧ hf.pull.toRingHom.Flat := by
  refine ⟨fun h => ⟨?_, h.flat⟩, fun ⟨hs, h⟩ => hf.faithfullyFlat_of_flat hs h⟩
  rw [← range_eq_univ, hf.range_eq_preimage_toSpec,
    range_eq_univ.mpr (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2, preimage_univ]
open scoped TensorProduct in
private theorem descent_aux (R S : Type) [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType ℂ S] [IsReduced S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (b : S)
    (h : ∀ u v : S →ₐ[ℂ] ℂ, (∀ a : R, u (algebraMap R S a) = v (algebraMap R S a)) → u b = v b) :
    b ∈ range (algebraMap R S) := by
  have : Algebra.FiniteType ℂ (S ⊗[R] S) := .trans (S := S) inferInstance inferInstance
  have := isReduced_of_smooth S (S ⊗[R] S)
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply eq_zero_of_forall_algHom ℂ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  exact h (φ.comp (i.restrictScalars ℂ)) (φ.comp (j.restrictScalars ℂ)) fun a =>
    congrArg φ ((i.commutes a).trans (j.commutes a).symm)
theorem Regular.range_pull_of_smooth {f : X → Y} (hf : Regular f) (hs : Surjective f)
    (h : hf.pull.toRingHom.Smooth) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x x', f x = f x' → b.val x = b.val x' := by
  constructor
  · rintro ⟨a, rfl⟩ x x' hx
    exact congrArg a.val hx
  intro hb
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have : Algebra.Smooth (coords Y) (coords X) := h
  have : Module.FaithfullyFlat (coords Y) (coords X) := hf.faithfullyFlat_of_flat hs h.flat
  apply descent_aux (coords Y) (coords X) b
  intro u v he
  obtain ⟨x, rfl⟩ := point_surjective u
  obtain ⟨x', rfl⟩ := point_surjective v
  exact hb x x' (point_injective (AlgHom.ext he))
theorem Regular.of_comp_smooth {Z : Type} [Preaffine Z] {f : X → Y} {g : Y → Z}
    (hf : Regular f) (hs : Surjective f) (h : hf.pull.toRingHom.Smooth)
    (hg : Regular (g ∘ f)) : Regular g := by
  intro b hb
  obtain ⟨a, ha⟩ := (hf.range_pull_of_smooth hs h ⟨_, hg hb⟩).mpr
    (fun _ _ hx => congrArg (b ∘ g) hx)
  have he : a.val = b ∘ g := hs.injective_comp_right (congrArg Subtype.val ha)
  rw [← he]
  exact a.prop
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [Affine X] [Affine Y]
theorem Regular.faithfullyFlat_of_surjective {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.FaithfullyFlat :=
  hf.faithfullyFlat_of_flat hs (hf.smooth_of_surjective hs).flat
theorem Regular.of_comp_surjective {Z : Type} [Preaffine Z] {f : Y → Z}
    (q : X →* Y) (hq : Regular q) (hs : Surjective q) (hf : Regular (f ∘ q)) :
    Regular f :=
  hq.of_comp_smooth hs (hq.smooth_of_surjective hs) hf
theorem Regular.symm_mulEquiv {f : X ≃* Y} (hf : Regular f) : Regular f.symm :=
  Regular.of_comp_surjective f.toMonoidHom hf f.surjective
    (regular_id.congr fun x => (f.symm_apply_apply x).symm)
theorem Regular.range_pull_iff_of_surjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  rw [hf.range_pull_of_smooth hs (hf.smooth_of_surjective hs)]
  refine ⟨fun h x k (hk : f k = 1) => h _ _ (by rw [map_mul, hk, mul_one]), ?_⟩
  intro h x x' he
  simpa using h x' (x'⁻¹ * x) (show f _ = 1 by simp [he])
variable {Z : Type} [Preaffine Z] [Group Z]
theorem Regular.liftOfSurjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    Regular (f.liftOfSurjective hs ⟨g, h⟩) :=
  Regular.of_comp_surjective f hf hs (hg.congr fun x =>
    (f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hs) ⟨g, h⟩ x).symm)
theorem Regular.exists_factor {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    ∃ k : Y →* Z, Regular k ∧ k.comp f = g :=
  ⟨_, hf.liftOfSurjective hs hg h, f.liftOfRightInverse_comp _ (rightInverse_surjInv hs) ⟨g, h⟩⟩
variable [RegularInv Y]
theorem Regular.range_pull_iff {f : X →* Y} (hf : Regular f) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  constructor
  · rintro ⟨a, rfl⟩ x k (hk : f k = 1)
    exact congrArg a.val (show f (x * k) = f x by rw [map_mul, hk, mul_one])
  intro h
  have := hf.zClosed_monoidHom_range.affine_subgroup
  obtain ⟨a, rfl⟩ := (hf.monoidHom_rangeRestrict.range_pull_iff_of_surjective
    f.rangeRestrict_surjective b).mpr fun x k hk => h x k (congrArg Subtype.val hk)
  obtain ⟨a, rfl⟩ := zInducing_subtype_val.surjective_pull a
  exact ⟨a, rfl⟩
theorem Regular.zInducing_of_injective {f : X →* Y} (hf : Regular f) (hi : Injective f) :
    ZInducing f := by
  refine hf.zInducing_iff.mpr fun b => (hf.range_pull_iff b).mpr ?_
  intro x k hk
  rw [show k = 1 from hi ((show f k = 1 from hk).trans (map_one f).symm), mul_one]
end
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Descent ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Preaffine X] {s t u : Set X}
theorem ZIrreducible.of_dense (hs : ZIrreducible s) (h : s ⊆ Groups.zClosure t)
    (h' : t ⊆ Groups.zClosure s) : ZIrreducible t := by
  rw [← zIrreducible_zClosure_iff, ← Set.Subset.antisymm
    (zClosure_minimal h zClosed_zClosure) (zClosure_minimal h' zClosed_zClosure)]
  exact hs.zClosure
theorem ZIrreducible.of_subset_zClosure (hs : ZIrreducible s)
    (h : s ⊆ t) (h' : t ⊆ Groups.zClosure s) : ZIrreducible t :=
  hs.of_dense (h.trans subset_zClosure) h'
theorem ZIrreducible.inter_zClosure (hs : ZIrreducible s) (h : s ⊆ t) :
    ZIrreducible (t ∩ Groups.zClosure s) :=
  hs.of_subset_zClosure (subset_inter h subset_zClosure) inter_subset_right
theorem ZIsComponent.inter_zClosure_eq (hs : ZIsComponent s t) :
    t ∩ zClosure s = s :=
  (hs.eq (hs.irreducible.inter_zClosure hs.subset) inter_subset_left
    (subset_inter hs.subset subset_zClosure)).symm
section
namespace ZIsComponent
variable [ZFiniteType X]
theorem zClosure_dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    zClosure (s ∩ u) = zClosure u := by
  apply Set.Subset.antisymm (zClosure_mono inter_subset_right)
  obtain ⟨v,hv,hne,hsub⟩ := hu.exists_open
  rw [← hu.irreducible.zClosure_inter hv (hne.mono (subset_inter hsub inter_subset_right))]
  apply zClosure_minimal _ zClosed_zClosure
  calc u ∩ v
    _ ⊆ v ∩ zClosure s := subset_inter inter_subset_right
      (inter_subset_left.trans (hu.subset.trans hd))
    _ ⊆ zClosure (v ∩ s) := hv.inter_zClosure
    _ ⊆ zClosure (s ∩ u) :=
      zClosure_mono fun _ ⟨hx,hy⟩ => ⟨hy, hsub ⟨h hy,hx⟩⟩
theorem dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (s ∩ u) s := by
  have e := hu.zClosure_dense_inter h hd
  refine ⟨?_, inter_subset_left, fun v hv hvs huv => subset_inter hvs ?_⟩
  · rw [← zIrreducible_zClosure_iff, e]
    exact hu.irreducible.zClosure
  · refine (subset_inter (hvs.trans h) subset_zClosure).trans <|
      hu.maximal (hv.inter_zClosure (hvs.trans h)) inter_subset_left
        (subset_inter hu.subset ?_)
    exact subset_zClosure.trans (e ▸ zClosure_mono huv)
theorem extend (hu : ZIsComponent u s) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (t ∩ zClosure u) t := by
  obtain ⟨v,hv,huv⟩ := hu.irreducible.exists_component (hu.subset.trans h)
  rw [hu.eq (hv.dense_inter h hd).irreducible inter_subset_left (subset_inter hu.subset huv),
    hv.zClosure_dense_inter h hd, hv.inter_zClosure_eq]
  exact hv
theorem zClosure_component (hu : ZIsComponent u s) : ZIsComponent (zClosure u) (zClosure s) := by
  have := hu.extend subset_zClosure (Subset.rfl (s := Groups.zClosure s))
  rwa [inter_eq_self_of_subset_right (zClosure_mono hu.subset)] at this
end ZIsComponent
end
variable [HasSigma X] [RationalFrame X]
variable {K : Type} [Field K] [Algebra K ℂ]
omit [RationalFrame X] in
instance : IsReduced (rcoords K s) :=
  isReduced_of_injective (rcoordsMap K s) rcoordsMap_injective
theorem DefinedOver.isRationalPoint_iff_rcoords [ZSeparated s]
    (hs : DefinedOver K s) {x : s} :
    IsRationalPoint K x.val ↔
      ∀ f : rcoords K s, f.val x ∈ Set.range (algebraMap K ℂ) := by
  simp only [← isRationalPoint_iff]
  refine ⟨fun h f => (rationalOn_rcoord f).isRationalPoint h, fun h σ hσ => ?_⟩
  let y : s := ⟨_, hs σ hσ x.prop⟩
  have e : y = x := (zInducing_rcoords (K := K)).injective <| funext fun f =>
    ((rationalOn_rcoord f).twist_eq hσ (x := x) (x' := y) rfl).symm.trans (h f σ hσ)
  exact congrArg Subtype.val e
theorem DefinedOver.exists_isRationalPoint_algHom [Affine s]
    (hs : DefinedOver K s) (φ : rcoords K s →ₐ[K] K) :
    ∃ x : s, IsRationalPoint K x.val ∧ ∀ f : rcoords K s, f.val x = algebraMap K ℂ (φ f) := by
  obtain ⟨x,hx⟩ := hs.bijective_rpoint.2 ((Algebra.ofId K ℂ).comp φ)
  exact ⟨x, hs.isRationalPoint_iff_rcoords.mpr fun f => ⟨φ f, (DFunLike.congr_fun hx f).symm⟩,
    DFunLike.congr_fun hx⟩
section
variable [Affine X] [IsAlgClosed K]
theorem ZClosed.zClosure_isRationalPoint (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = s := by
  set t := {x | x ∈ s ∧ IsRationalPoint K x}
  have ht : DefinedOver K t := .of_isRationalPoint fun _ h => h.2
  apply Set.Subset.antisymm (zClosure_minimal (fun _ h => h.1) hs)
  rw [← ht.zClosureOver_eq]
  have := hs.affine
  have := hd.finiteType_rcoords
  refine fun x hx => mem_zClosureOver_iff.mpr fun f hf he hz => ?_
  let g := (hf.restrict s).rcoord (he.restrict s)
  have hg : g = 0 := by
    apply eq_zero_of_forall_algHom K K
    intro φ
    obtain ⟨y,hy,e⟩ := hd.exists_isRationalPoint_algHom φ
    apply (algebraMap K ℂ).injective
    rw [← e, map_zero]
    exact hz _ ⟨y.prop,hy⟩
  exact congrFun (congrArg Subtype.val hg) ⟨x,hx⟩
theorem zClosure_isRationalPoint :
    zClosure {x : X | IsRationalPoint K x} = univ := by
  simpa using (zClosed_univ (X := X)).zClosure_isRationalPoint (definedOver_univ (K := K))
theorem ZConstructible.zClosure_isRationalPoint_of_closure (hs : ZConstructible s)
    (hd : DefinedOver K (zClosure s)) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s := by
  apply Set.Subset.antisymm (zClosure_mono fun _ h => h.1)
  obtain ⟨u,hu,hsub,hde⟩ := hs.exists_relative_dense_open subset_zClosure (Subset.refl _)
  refine hde.trans (zClosure_minimal ?_ zClosed_zClosure)
  rw [inter_comm, ← zClosed_zClosure.zClosure_isRationalPoint hd]
  exact hu.inter_zClosure.trans (zClosure_mono fun _ h => ⟨hsub ⟨h.2.1,h.1⟩,h.2.2⟩)
theorem ZConstructible.zClosure_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s :=
  hs.zClosure_isRationalPoint_of_closure hd.zClosure
theorem ZConstructible.exists_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x := by
  change Set.Nonempty {x | x ∈ s ∧ IsRationalPoint K x}
  rwa [← zClosure_nonempty, hs.zClosure_isRationalPoint hd, zClosure_nonempty]
theorem ZClosed.exists_isRationalPoint (hs : ZClosed s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x :=
  hs.zConstructible.exists_isRationalPoint hd hn
theorem ZIsComponent.definedOver (ht : ZIsComponent t s)
    (hs : DefinedOver K s) :
    DefinedOver K t := by
  let q := {x | x ∈ zClosure s ∧ IsRationalPoint K x}
  have hq : zClosure q = zClosure s := zClosed_zClosure.zClosure_isRationalPoint hs.zClosure
  have ht' := ht.zClosure_component
  have e := ht'.zClosure_dense_inter (fun x (hx : x ∈ q) => hx.1) hq.ge
  rw [zClosure_zClosure] at e
  rw [← ht.inter_zClosure_eq, ← e]
  exact hs.inter (DefinedOver.of_isRationalPoint fun _ h => h.1.2).zClosure
theorem ZIrreducible.zClosureOver_irreducible (hs : ZIrreducible s) :
    ZIrreducible (zClosureOver K s) := by
  obtain ⟨t,ht,hst⟩ := hs.exists_component (subset_zClosureOver (K := K))
  have h := zClosureOver_minimal hst (ht.zClosed zClosed_zClosureOver)
    (ht.definedOver definedOver_zClosureOver)
  rw [h.antisymm ht.subset]
  exact ht.irreducible
theorem zIrreducible_zClosureOver_singleton (x : X) :
    ZIrreducible (zClosureOver K {x}) :=
  zIrreducible_singleton.zClosureOver_irreducible
end
section
variable [ZFiniteType X]
theorem ZInducing.finite_equations_zClosureOver {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) (s : Set X) :
    ∃ p : Finset (MvPolynomial ι K),
      zClosureOver K s = {x | ∀ f ∈ p, MvPolynomial.aeval (g x) f = 0} := by
  classical
  let u := {f : MvPolynomial ι K | ∀ y ∈ s, MvPolynomial.aeval (g y) f = 0}
  let S (f : MvPolynomial ι K) := {x | MvPolynomial.aeval (g x) f = 0}
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed (f := fun f : u => S f.val)
    (fun _ => (hg.regular.mv_aeval _).zClosed_eq_zero)
  refine ⟨t.image Subtype.val, ?_⟩
  calc
    _ = ⋂ f : u, S f.val := by
      ext x
      rw [hg.mem_zClosureOver_iff_polynomial hr, mem_iInter, Subtype.forall]
      rfl
    _ = _ := by
      rw [← ht]
      ext
      simp [S]
theorem ZClosed.exists_finite_params (hs : ZClosed s) (hd : DefinedOver K s) :
    ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
      MapsTo (twist σ) s s := by
  classical
  obtain ⟨ι,g,hg,hr⟩ := exists_zInducing_rat X
  obtain ⟨p,hp⟩ := hg.finite_equations_zClosureOver (hr.of_rat K) s
  rw [hs.zClosureOver_eq hd] at hp
  have H (f : MvPolynomial ι K) :
      ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
        ∀ x : X,
          σ (MvPolynomial.aeval (g x) f) = MvPolynomial.aeval (g (twist σ x)) f := by
    induction f using MvPolynomial.induction_on with
    | C k =>
      exact ⟨{k}, fun _ h _ => by simpa using h k (by simp)⟩
    | add _ _ ha hb =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      refine ⟨a ∪ b, fun σ h x => ?_⟩
      rw [map_add, map_add, map_add,
        ha σ (fun _ hk => h _ (Finset.mem_union_left _ hk)),
        hb σ (fun _ hk => h _ (Finset.mem_union_right _ hk))]
    | mul_X _ i ha =>
      obtain ⟨a,ha⟩ := ha
      refine ⟨a, fun σ h x => ?_⟩
      rw [map_mul, map_mul, map_mul, ha σ h, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, ← hr σ (.rat _)]
      rfl
  choose a ha using H
  rw [hp]
  refine ⟨p.biUnion a, fun σ h x hx f hf => ?_⟩
  rw [← ha f σ (fun _ hk => h _ (Finset.mem_biUnion.mpr ⟨f,hf,hk⟩)), hx f hf, map_zero]
end
variable {L : Type} [Field L] [Algebra L ℂ]
def zConjugates (K : Type) [Field K] [Algebra K ℂ] (s : Set X) : Set (Set X) :=
  {t | ∃ σ : GalC, Fixes σ K ∧ twist σ '' s = t}
omit [RationalFrame X] in
theorem zClosureOver_eq_zClosure_sUnion (s : Set X) :
    zClosureOver K s = zClosure (⋃₀ zConjugates K s) := by
  unfold zClosureOver
  congr 1
  ext
  simp [zConjugates]
theorem ZClosed.zClosureOver_eq_sUnion (hs : ZClosed s) (hf : (zConjugates K s).Finite) :
    zClosureOver K s = ⋃₀ zConjugates K s := by
  have := hf.to_subtype
  rw [zClosureOver_eq_zClosure_sUnion, sUnion_eq_iUnion]
  apply ZClosed.zClosure_eq
  apply zClosed_iUnion
  rintro ⟨_,σ,-,rfl⟩
  exact hs.image_twist σ
section Finite
omit [Preaffine X] [RationalFrame X]
theorem DefinedOver.image_twist_eq_of_agree (hs : DefinedOver L s)
    {σ τ : GalC} (h : ∀ x : L, σ (algebraMap L ℂ x) = τ (algebraMap L ℂ x)) :
    twist σ '' s = twist τ '' s := by
  have hfix : Fixes (σ.trans τ.symm) L := fun x => by
    rw [RingEquiv.trans_apply, h, τ.symm_apply_apply]
  conv_rhs => rw [← hs.image_twist hfix, image_image]
  simp only [twist_trans, twist_twist_symm]
variable (K) [Algebra K L] [IsScalarTower K L ℂ]
theorem DefinedOver.finite_zConjugates [FiniteDimensional K L] (hs : DefinedOver L s) :
    (zConjugates K s).Finite := by
  choose σ hσ e using fun t : zConjugates K s => t.prop
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective
    (fun t => (hσ t).algEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K L ℂ)) ?_
  intro t u h
  apply Subtype.ext
  rw [← e t, ← e u]
  exact hs.image_twist_eq_of_agree (DFunLike.congr_fun h)
end Finite
section
variable [ZFiniteType X]
variable (K) [Algebra K L] [Algebra.IsAlgebraic K L]
omit [Algebra K ℂ] in
theorem ZClosed.definedOver_finite (hs : ZClosed s) (hd : DefinedOver L s) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ DefinedOver E s := by
  obtain ⟨a,ha⟩ := hs.exists_finite_params hd
  let E := IntermediateField.adjoin K (a : Set L)
  exact ⟨E, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral,
    fun σ h => ha σ (fun k hk =>
      h ⟨k, IntermediateField.subset_adjoin K (a : Set L) hk⟩)⟩
variable (L)
omit [Algebra K ℂ] in
theorem exists_zClosureOver_finite (s : Set X) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ zClosureOver E s = zClosureOver L s := by
  obtain ⟨E,hE,hd⟩ := (zClosed_zClosureOver (K := L) (s := s)).definedOver_finite K
    definedOver_zClosureOver
  exact ⟨E,hE,(zClosureOver_minimal subset_zClosureOver zClosed_zClosureOver hd).antisymm
    zClosureOver_anti⟩
variable [IsScalarTower K L ℂ]
theorem ZClosed.finite_zConjugates (hs : ZClosed s) (hd : DefinedOver L s) :
    (zConjugates K s).Finite := by
  obtain ⟨E,hE,he⟩ := hs.definedOver_finite K hd
  exact he.finite_zConjugates K
theorem finite_zConjugates_zClosureOver (s : Set X) :
    (zConjugates K (zClosureOver L s)).Finite :=
  zClosed_zClosureOver.finite_zConjugates K L definedOver_zClosureOver
theorem zClosureOver_eq_sUnion (s : Set X) :
    zClosureOver K s = ⋃₀ zConjugates K (zClosureOver L s) := by
  rw [← zClosed_zClosureOver.zClosureOver_eq_sUnion (finite_zConjugates_zClosureOver K L s)]
  exact (zClosureOver_mono subset_zClosureOver).antisymm
    (zClosureOver_minimal zClosureOver_anti zClosed_zClosureOver definedOver_zClosureOver)
end
section
variable [Affine X]
variable (K L) [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
theorem ZIrreducible.component_mem_zConjugates (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) :
    t ∈ zConjugates K (zClosureOver L s) := by
  have sub := ht.subset
  rw [zClosureOver_eq_sUnion K L] at sub
  have hclosed : ∀ u ∈ zConjugates K (zClosureOver L s), ZClosed u := by
    rintro _ ⟨σ,-,rfl⟩
    exact zClosed_zClosureOver.image_twist _
  obtain ⟨_,⟨σ,hσ,rfl⟩,hu⟩ := ht.irreducible.subset_sUnion
    (finite_zConjugates_zClosureOver K L s) hclosed sub
  exact ⟨σ,hσ,(ht.eq (hs.zClosureOver_irreducible.image_twist _)
    (image_subset_iff.mpr fun _ hx => definedOver_zClosureOver σ hσ
      (zClosureOver_anti hx)) hu).symm⟩
theorem ZIrreducible.isComponent_zClosureOver (hs : ZIrreducible s) :
    ZIsComponent (zClosureOver L s) (zClosureOver K s) := by
  obtain ⟨t,ht,-⟩ := hs.exists_component (subset_zClosureOver (K := K))
  obtain ⟨σ,hσ,rfl⟩ := hs.component_mem_zConjugates K L ht
  have h := ht.image_twist σ.symm
  rwa [definedOver_zClosureOver.image_twist hσ.symm, image_image,
    show (fun x : X => twist σ.symm (twist σ x)) = id from
      funext (twist_symm_twist σ), image_id] at h
theorem ZIrreducible.zComponents_zClosureOver (hs : ZIrreducible s) :
    zComponents (zClosureOver K s) = zConjugates K (zClosureOver L s) := by
  refine Set.ext fun t => ⟨hs.component_mem_zConjugates K L, ?_⟩
  rintro ⟨σ,hσ,rfl⟩
  have h := (hs.isComponent_zClosureOver K L).image_twist σ
  rw [definedOver_zClosureOver.image_twist hσ] at h
  exact h
theorem ZIrreducible.component_eq_zClosureOver (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) (h : s ⊆ t) :
    t = zClosureOver L s :=
  ((hs.isComponent_zClosureOver K L).eq ht.irreducible ht.subset
    (zClosureOver_minimal h (ht.zClosed zClosed_zClosureOver)
      (ht.definedOver (definedOver_zClosureOver.mono L)))).symm
end
open Matrix
omit [RationalFrame X] [HasSigma X] in
theorem PrincipalChart.zClosure_preimage {Y : Type} [Preaffine Y]
    {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d) (v : Set Y) :
    zClosure (f ⁻¹' v) = f ⁻¹' zClosure v :=
  letI := zariski X
  letI := zariski Y
  (h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage h.regular.continuous v).symm
variable {ι m n : Type}
theorem zClosure_pi_grid {u : ι → Set ℂ} (hu : ∀ i, (u i).Infinite) :
    zClosure {x : ι → ℂ | ∀ i, x i ∈ u i} = univ := by
  refine eq_univ_of_forall fun x => zInducing_id.mem_zClosure_iff_polynomial.mpr fun p hp => ?_
  have h : p = 0 := by
    apply MvPolynomial.funext_set u hu
    intro y hy
    rw [map_zero]
    exact hp y (fun i => hy i (mem_univ i))
  rw [h, map_zero]
theorem zClosure_matrix_grid {u : m → n → Set ℂ} (hu : ∀ i j, (u i j).Infinite) :
    zClosure {x : Matrix m n ℂ | ∀ i j, x i j ∈ u i j} = univ := by
  let f (x : m × n → ℂ) := Matrix.of fun i j => x (i,j)
  have hf : Regular f := regular_matrix_iff.mpr fun i j => regular_apply (i,j)
  have hm : MapsTo f {x | ∀ ij, x ij ∈ u ij.1 ij.2} {x | ∀ i j, x i j ∈ u i j} :=
    fun _ hx i j => hx (i,j)
  have h := hf.mapsTo_zClosure hm
  rw [zClosure_pi_grid (fun ij : m × n => hu ij.1 ij.2)] at h
  exact eq_univ_of_forall fun x => h (mem_univ (fun ij : m × n => x ij.1 ij.2))
variable (K)
theorem infinite_isRationalPoint :
    Set.Infinite {x : ℂ | IsRationalPoint K x} := by
  have : CharZero K := CharZero.of_module ℂ
  simp only [isRationalPoint_iff, ofPred_mem_eq]
  exact infinite_range_of_injective (algebraMap K ℂ).injective
theorem zClosure_complex_isRationalPoint :
    zClosure {x : ℂ | IsRationalPoint K x} = univ :=
  zClosure_eq_univ_of_infinite (infinite_isRationalPoint K)
theorem zClosure_units_isRationalPoint :
    zClosure {x : ℂˣ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_units_iff]
  change zClosure (Units.val ⁻¹' {x : ℂ | IsRationalPoint K x}) = _
  rw [principalChart_units.zClosure_preimage, zClosure_complex_isRationalPoint, preimage_univ]
theorem zClosure_pi_isRationalPoint :
    zClosure {x : ι → ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_pi_iff]
  exact zClosure_pi_grid (fun _ => infinite_isRationalPoint K)
theorem zClosure_matrix_isRationalPoint :
    zClosure {x : Matrix m n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_matrix_iff]
  exact zClosure_matrix_grid (fun _ _ => infinite_isRationalPoint K)
variable [Fintype n] [DecidableEq n]
theorem zClosure_GL_isRationalPoint :
    zClosure {x : GL n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_gl_iff]
  change zClosure (Units.val ⁻¹' {x : Matrix n n ℂ | IsRationalPoint K x}) = _
  rw [principalChart_GL.zClosure_preimage, zClosure_matrix_isRationalPoint, preimage_univ]
theorem zClosure_range_GL_map :
    zClosure (range (GeneralLinearGroup.map (algebraMap K ℂ) : GL n K → GL n ℂ)) = univ := by
  simpa only [isRationalPoint_gl_iff_range, ← mem_range, ofPred_mem_eq] using
    zClosure_GL_isRationalPoint K (n := n)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs ===
section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups
private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := regular_id.pow n
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩
theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end


section
open OAI.NumberTheory.Transcendence.Exponential.Displacement
theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R3_H1_R1_H3_R1_H3_R1.H2 :=
  CancelToChar.assemblyStep CharacterInputs.assemblyStep
end
