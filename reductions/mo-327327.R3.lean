import OMAStatements.S_mo_327327
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat

-- Credit: @mikkolaaks0
-- Source: https://mathoverflow.net/questions/327327/a-group-of-all-whose-elements-are-distorted
-- Background: Hull and Osin, https://arxiv.org/abs/1107.1826
-- See also the translation-length approach in
-- https://pure.mpg.de/rest/items/item_3086297/component/file_3135984/content#page=8
-- Related approaches by @para1lel in #259030 (finitely many conjugacy
-- classes) and @koganei in #414947 and #415621 (conjugacy to the square).

/-!
# Sparse conjugacy growth along a subsequence suffices

An undistorted element has pairwise nonconjugate nonnegative powers.
This uses the generating hypothesis even for the conjugating element.
The proof below works directly with words and integer bounds. It also
handles conjugate powers x^a and x^b when neither exponent divides
the other. Consequently if x has length L, any cover of the radius
N ball by c conjugacy classes satisfies N < L*c.

The first open input asks for an infinite finitely presented group
where the ratio of conjugacy growth to radius is arbitrarily small.
There can be infinitely many conjugacy classes. The second input is
the non-torsion question restricted to such groups. No control of
word lengths of the class representatives or conjugators is required.
-/

namespace OMA.R_mo_327327_R3

open OMA.S_mo_327327

def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Infinite G ∧
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ K : ℕ, ∃ (N : ℕ) (T : Finset G), K*T.card < N ∧
        ∀ x : G, wordLength S x ≤ N → ∃ t ∈ T, IsConj x t

def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Infinite G →
    ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      (∀ K : ℕ, ∃ (N : ℕ) (T : Finset G), K*T.card < N ∧
        ∀ x : G, wordLength S x ≤ N → ∃ t ∈ T, IsConj x t) →
      ∃ g : G, ¬ IsOfFinOrder g

variable {G : Type} [Group G] {S : Finset G}

-- The existence of a shortest representative requires S to generate.
private lemma shortest (gen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.length = wordLength S x ∧ w.prod = x ∧
      ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S := by
  refine Nat.sInf_mem (s := {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
    ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S}) ?_
  have hx : x ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨1,[x],rfl,mul_one _,?_⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact .inl hx
  | one => exact ⟨0,[],rfl,rfl,by simp⟩
  | mul x y _ _ ix iy =>
    obtain ⟨_,u,_,rfl,hu⟩ := ix
    obtain ⟨_,v,_,rfl,hv⟩ := iy
    refine ⟨_,u++v,rfl,List.prod_append,?_⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hu a) (hv a)
  | inv x _ ix =>
    obtain ⟨_,u,_,rfl,hu⟩ := ix
    refine ⟨_,(u.map (fun x => x⁻¹)).reverse,rfl,(List.prod_inv_reverse _).symm,?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    rw [inv_inv]
    exact (hu b hb).symm

private lemma mulBound (gen : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    wordLength S (x*y) ≤ wordLength S x + wordLength S y := by
  obtain ⟨u,eu,pu,hu⟩ := shortest gen x
  obtain ⟨v,ev,pv,hv⟩ := shortest gen y
  apply Nat.sInf_le
  refine ⟨u++v,by rw [List.length_append,eu,ev],by rw [List.prod_append,pu,pv],?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

private lemma powerBound (gen : Subgroup.closure (S : Set G) = ⊤) (x : G) (m : ℕ) :
    wordLength S (x^m) ≤ m * wordLength S x := by
  induction m with
  | zero =>
    rw [pow_zero, zero_mul]
    exact Nat.sInf_le ⟨[],rfl,rfl,by simp⟩
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mulBound gen _ _).trans (Nat.add_le_add_right ih _)

-- No divisibility between the two powers is required.
theorem amplify (gen : Subgroup.closure (S : Set G) = ⊤)
    (x c : G) (a b : ℕ) (e : c * x^a * c⁻¹ = x^b) (j n : ℕ) :
    wordLength S (x^(n*b^j)) ≤
      wordLength S (x^(n*a^j)) + j * (wordLength S c + wordLength S c⁻¹) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have step : x^(n*b^(j+1)) = c * x^((n*a)*b^j) * c⁻¹ := by
      rw [pow_succ b, show n*(b^j*b) = b*(n*b^j) by ring, pow_mul x b, ← e,conj_pow,
        ← pow_mul,show a*(n*b^j)=n*a*b^j by ring]
    have h := ih (n*a)
    rw [pow_succ a,mul_comm (a^j) a,← mul_assoc,step]
    rw [Nat.succ_mul]
    have l := mulBound gen c (x^(n*a*b^j))
    have r := mulBound gen (c*x^(n*a*b^j)) c⁻¹
    omega

private lemma gap (a b j : ℕ) (lt : a < b) :
    (a+j)*a^j ≤ a*b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    calc
      _ ≤ (a+j)*a^j*b := by
        have h := Nat.mul_le_mul_right ((a+j)*a^j) lt
        nlinarith [Nat.zero_le (j*a^j)]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private lemma uniform (x : G) (h : Undistorted S x) :
    ∃ C D : ℕ, ∀ n : ℕ, n ≤ C * wordLength S (x^n) + D := by
  obtain ⟨A,B,hA,_,hl⟩ := h
  obtain ⟨C,hC⟩ := exists_nat_gt A
  obtain ⟨D,hD⟩ := exists_nat_gt (A*B)
  refine ⟨C,D,?_⟩
  intro n
  have bound := hl (n : ℤ)
  rw [zpow_natCast,Int.cast_natCast] at bound
  have hpos : 0 < A := by linarith
  have l := (div_le_iff₀ hpos).mp (sub_le_iff_le_add.mp bound)
  have hc := mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg (α := ℝ) (wordLength S (x^n)))
  have : (n : ℝ) ≤ (C : ℝ) * (wordLength S (x^n) : ℝ) + (D : ℝ) := by linarith
  exact_mod_cast this

-- A collision at ANY two distinct nonnegative powers obstructs undistortion.
-- First choose a fixed number j of conjugations making the expansion exceed
-- the putative linear factor. Then scale the exponent by n to absorb the
-- fixed additive cost of conjugation.
private lemma bigger (a b L : ℕ) (lt : a < b) :
    ∃ j : ℕ, L*a^j < b^j := by
  by_cases ha : a = 0
  · exact ⟨1,by subst a; simpa using lt⟩
  let j := a*L+1
  refine ⟨j,?_⟩
  have exp := gap a b j lt
  have pos : 0 < a^j := by positivity
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (show a*L < a+j by unfold j;omega) pos).trans_le exp

private lemma strict (gen : Subgroup.closure (S : Set G) = ⊤)
    (x : G) (hu : Undistorted S x) (a b : ℕ) (lt : a < b)
    (conj : IsConj (x^a) (x^b)) : False := by
  obtain ⟨c,e⟩ := isConj_iff.mp conj
  obtain ⟨C,D,bound⟩ := uniform x hu
  obtain ⟨j,hj⟩ := bigger a b (C * wordLength S x) lt
  let cost := j * (wordLength S c + wordLength S c⁻¹)
  let n := C*cost + D + 1
  have low := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
  have high : n*b^j ≤ n*(C * wordLength S x*a^j) + (C*cost+D) := by
    calc
      _ ≤ C*wordLength S (x^(n*b^j)) + D := bound _
      _ ≤ C*((n*a^j)*wordLength S x + cost) + D :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C ((amplify gen x c a b e j n).trans
          (Nat.add_le_add_right (powerBound gen x _) cost))) _
      _ = _ := by ring
  rw [Nat.mul_succ] at low
  omega

theorem separated_powers (gen : Subgroup.closure (S : Set G) = ⊤)
    (x : G) (hu : Undistorted S x) :
    Function.Injective (fun n : ℕ => ConjClasses.mk (x^n)) := by
  intro a b eq
  have h := ConjClasses.mk_eq_mk_iff_isConj.mp eq
  rcases lt_trichotomy a b with l|e|g
  · exact (strict gen x hu a b l h).elim
  · exact e
  · exact (strict gen x hu b a g h.symm).elim

theorem cover_bound (gen : Subgroup.closure (S : Set G) = ⊤)
    (x : G) (hu : Undistorted S x) (N : ℕ) (T : Finset G)
    (covers : ∀ y : G, wordLength S y ≤ N → ∃ t ∈ T, IsConj y t) :
    N < wordLength S x * T.card := by
  classical
  by_contra! h
  have sub : (Finset.range (T.card+1)).image (fun n => ConjClasses.mk (x^n)) ⊆
      T.image ConjClasses.mk := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    have le : n ≤ T.card := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have len : wordLength S (x^n) ≤ N := by
      calc
        _ ≤ n * wordLength S x := powerBound gen x n
        _ ≤ T.card * wordLength S x := Nat.mul_le_mul_right _ le
        _ ≤ N := by rwa [Nat.mul_comm]
    obtain ⟨t,ht,c⟩ := covers _ len
    exact Finset.mem_image.mpr ⟨t,ht,(ConjClasses.mk_eq_mk_iff_isConj.mpr c).symm⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (separated_powers gen x hu), Finset.card_range] at hc
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_327327.main := by
  rintro ⟨A,inst,fp,inf,S,gen,growth⟩ torsion
  let : Group A := inst
  refine ⟨A,inst,fp,torsion A fp inf S gen growth,S,gen,?_⟩
  intro x _ hu
  obtain ⟨N,T,small,cov⟩ := growth (wordLength S x)
  exact (cover_bound gen x hu N T cov).not_ge small.le

end OMA.R_mo_327327_R3
