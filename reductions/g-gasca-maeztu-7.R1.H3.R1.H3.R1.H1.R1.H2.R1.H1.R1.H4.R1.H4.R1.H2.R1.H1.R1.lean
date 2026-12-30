import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Split the two-point cut case by fibre class and cut ordering

Eliminate the Gaussian-elimination matrix `M`, the link list, and the `S`- vs
`E`-invariance dichotomy (via `extract`, `simultaneous`, `two_cut`, and
`sorted_block`), normalizing the two-point cut to `{5, 6}` with sorted rows
`R`, columns `C`, and sums `U`, and extracting the interlaced pair `(a, b, d, e)`
with low-fibre cardinality `k = |{h | P h 5 = b}| ∈ {2, 3, 4}`.

Then partition into four balanced subcases along `(k ∈ {2, 4} vs k = 3)` and
`(b < d vs d < b)`:
- `H1`: fibre class `2+4` (`k = 2` or `k = 4`) and `b < d`.
- `H2`: fibre class `2+4` (`k = 2` or `k = 4`) and `d < b`.
- `H3`: fibre class `3+3` (`k = 3`) and `b < d`.
- `H4`: fibre class `3+3` (`k = 3`) and `d < b`.

This lets each leaf discard half of the normalized choice list and the entire
complementary clique family (`triples` vs `quads`), cutting the `Two.keys`,
`Canonical`, `RawTwo`, and `order` tables cleanly by roughly 3x to 4x per leaf.
Original degree-seven problem by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
open Finset Function Module
open scoped Classical

/-- Normalized two-point cut, fibre class 2+4 (`k = 2` or `k = 4`), with `b < d`. -/
def H1 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (a b d e : Fin 7),
    (∀ h i, (S h i).val < 5 ↔ i.val < 5) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧ Injective P ∧
    (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ h k u v, h ≠ k → (∀ i, (P h i = P k i ∧ P u i = P v i) ∨ (P h i = P u i ∧ P k i = P v i)) → h = u) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P h u) = Z i + Y (P h i) ∧ Z v + Y (P h v) = Z i + Y (P h i)) →
      (∃ u, Z u + Y (P k u) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P k u) = Z i + Y (P h i) ∧ Z v + Y (P k v) = Z i + Y (P h i)) → False) ∧
    a < b ∧ a < d ∧ b ≠ d ∧ b < e ∧ d < e ∧
    (∀ h, (P h 5 = b ∧ P h 6 = d) ∨ (P h 5 = e ∧ P h 6 = a)) ∧
    b < d ∧ ((univ.filter fun h => P h 5 = b).card = 2 ∨ (univ.filter fun h => P h 5 = b).card = 4)

/-- Normalized two-point cut, fibre class 2+4 (`k = 2` or `k = 4`), with `d < b`. -/
def H2 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (a b d e : Fin 7),
    (∀ h i, (S h i).val < 5 ↔ i.val < 5) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧ Injective P ∧
    (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ h k u v, h ≠ k → (∀ i, (P h i = P k i ∧ P u i = P v i) ∨ (P h i = P u i ∧ P k i = P v i)) → h = u) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P h u) = Z i + Y (P h i) ∧ Z v + Y (P h v) = Z i + Y (P h i)) →
      (∃ u, Z u + Y (P k u) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P k u) = Z i + Y (P h i) ∧ Z v + Y (P k v) = Z i + Y (P h i)) → False) ∧
    a < b ∧ a < d ∧ b ≠ d ∧ b < e ∧ d < e ∧
    (∀ h, (P h 5 = b ∧ P h 6 = d) ∨ (P h 5 = e ∧ P h 6 = a)) ∧
    d < b ∧ ((univ.filter fun h => P h 5 = b).card = 2 ∨ (univ.filter fun h => P h 5 = b).card = 4)

/-- Normalized two-point cut, fibre class 3+3 (`k = 3`), with `b < d`. -/
def H3 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (a b d e : Fin 7),
    (∀ h i, (S h i).val < 5 ↔ i.val < 5) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧ Injective P ∧
    (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ h k u v, h ≠ k → (∀ i, (P h i = P k i ∧ P u i = P v i) ∨ (P h i = P u i ∧ P k i = P v i)) → h = u) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P h u) = Z i + Y (P h i) ∧ Z v + Y (P h v) = Z i + Y (P h i)) →
      (∃ u, Z u + Y (P k u) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P k u) = Z i + Y (P h i) ∧ Z v + Y (P k v) = Z i + Y (P h i)) → False) ∧
    a < b ∧ a < d ∧ b ≠ d ∧ b < e ∧ d < e ∧
    (∀ h, (P h 5 = b ∧ P h 6 = d) ∨ (P h 5 = e ∧ P h 6 = a)) ∧
    b < d ∧ (univ.filter fun h => P h 5 = b).card = 3

/-- Normalized two-point cut, fibre class 3+3 (`k = 3`), with `d < b`. -/
def H4 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (a b d e : Fin 7),
    (∀ h i, (S h i).val < 5 ↔ i.val < 5) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j, (i.val < 5 ↔ j.val < 5) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧ Injective P ∧
    (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ h k u v, h ≠ k → (∀ i, (P h i = P k i ∧ P u i = P v i) ∨ (P h i = P u i ∧ P k i = P v i)) → h = u) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P h u) = Z i + Y (P h i) ∧ Z v + Y (P h v) = Z i + Y (P h i)) →
      (∃ u, Z u + Y (P k u) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P k u) = Z i + Y (P h i) ∧ Z v + Y (P k v) = Z i + Y (P h i)) → False) ∧
    a < b ∧ a < d ∧ b ≠ d ∧ b < e ∧ d < e ∧
    (∀ h, (P h 5 = b ∧ P h 6 = d) ∨ (P h 5 = e ∧ P h 6 = a)) ∧
    d < b ∧ (univ.filter fun h => P h 5 = b).card = 3

theorem sweep {I : Type} [Fintype I] [DecidableEq I]
    (keys : List I) (full : ∀ i, i ∈ keys)
    (rows : List ((I → ℚ) → ℚ))
    (lin : ∀ f ∈ rows, ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ u, f u = F u) :
    let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
    let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
      match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none => Q
      | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
    let B := rows.foldl step unit
    (∀ i, ∀ f ∈ rows, f (B i) = 0) ∧
      ∀ x : I → ℚ, (∀ f ∈ rows, f x = 0) → x = ∑ i, x i • B i := by
  let one := fun (i j : I) => if i = j then (1:ℚ) else 0
  let pivot := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  change (∀ i, ∀ f ∈ rows, f ((rows.foldl pivot one) i) = 0) ∧
      ∀ x : I → ℚ, (∀ f ∈ rows, f x = 0) → x = ∑ i, x i • (rows.foldl pivot one) i
  induction rows using List.reverseRecOn with
  | nil =>
      refine ⟨by simp, ?_⟩
      intro x _
      funext k
      simp [Finset.sum_apply,one,mul_ite]
  | append_singleton rows f ih =>
      have prev (g) (hg : g ∈ rows) : g ∈ rows ++ [f] := List.mem_append_left _ hg
      have last : f ∈ rows ++ [f] := by simp
      obtain ⟨F,hF⟩ := lin f last
      obtain ⟨sat,rep⟩ := ih (fun g hg => lin g (prev g hg))
      let Q := rows.foldl pivot one
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (∀ i, ∀ g ∈ rows ++ [f], g (pivot Q f i) = 0) ∧
        ∀ x : I → ℚ, (∀ g ∈ rows ++ [f], g x = 0) → x = ∑ i, x i • pivot Q f i
      dsimp only [pivot]
      cases h : keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none =>
        refine ⟨?_,fun x hx => rep x (fun g hg => hx g (prev g hg))⟩
        intro i g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact sat i g hg
        · obtain rfl := List.mem_singleton.mp hg
          simpa using List.find?_eq_none.mp h i (full i)
      | some j =>
        dsimp only
        have ht := List.find?_some h
        have nz : f (Q j) ≠ 0 := of_decide_eq_true ht
        constructor
        · intro i g hg
          obtain ⟨G,hG⟩ := lin g hg
          rw [hG, map_sub, map_smul, ← hG, ← hG, smul_eq_mul]
          rcases List.mem_append.mp hg with hg | hg
          · rw [show g (Q i) = 0 from sat _ _ hg, show g (Q j) = 0 from sat _ _ hg,
                mul_zero, sub_zero]
          · obtain rfl := List.mem_singleton.mp hg
            rw [div_mul_cancel₀ _ nz, sub_self]
        · intro x hx
          have formula : x = ∑ i, x i • Q i := rep x (fun g hg => hx g (prev g hg))
          have vanish : ∑ i, x i * f (Q i) = 0 := by
            have t := congrArg F formula
            rw [← hF,hx _ last,map_sum] at t
            simp only [map_smul,smul_eq_mul] at t
            simp only [← hF] at t
            exact t.symm
          simp_rw [smul_sub,smul_smul,← mul_div_assoc]
          rw [sum_sub_distrib,← sum_smul,← sum_div,vanish,zero_div,zero_smul,sub_zero]
          exact formula
set_option maxHeartbeats 1500000 in

theorem no_trade (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (ci : Injective c)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (t : Fin 6 → ℚ) (total : ∑ h,t h = 0)
    (cancel : ∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (u h i) = 0) : ∀ h, t h = 0 := by
  let C := univ.image c
  let V := C ∪ univ.image (fun p : Fin 6 × Fin 7 => u p.1 p.2)
  let I := fun h z => univ.filter fun i => u h i = z
  let occ := fun h z => ((I h z).card : ℚ)
  let required := fun (h : Fin 6) (z : ℚ) => if z ∈ C.erase (c h) then (1:ℚ) else 0
  let spill := fun h z => occ h z - required h z
  have have_cell (h z) (hz : z ∈ C.erase (c h)) : (I h z).Nonempty := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    obtain ⟨i,hi⟩ := (cover h j).mpr (fun e => ne (congrArg c e))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have nonneg (h z) : 0 ≤ spill h z := by
    dsimp only [spill,occ,required]
    by_cases hz : z ∈ C.erase (c h)
    · rw [if_pos hz,sub_nonneg]
      exact_mod_cast card_pos.mpr (have_cell h z hz)
    · rw [if_neg hz,sub_zero]
      positivity
  have active (h z) (nz : spill h z ≠ 0) :
      (∃ i, u h i = z) ∧ ((∀ j, c j ≠ z) ∨ ∃ a b, a ≠ b ∧ u h a = z ∧ u h b = z) := by
    have pos := lt_of_le_of_ne (nonneg h z) (Ne.symm nz)
    change 0 < ((I h z).card : ℚ) - (if z ∈ C.erase (c h) then 1 else 0) at pos
    have hit : 0 < (I h z).card := by
      have hh : 0 < ((I h z).card : ℚ) := by split at pos <;> linarith only [pos]
      exact_mod_cast hh
    obtain ⟨i,hi⟩ := card_pos.mp hit
    have e := (mem_filter.mp hi).2
    refine ⟨⟨i,e⟩,?_⟩
    by_cases hz : z ∈ C
    · right
      have ne : z ≠ c h := fun he => (cover h h).mp ⟨i,e.trans he⟩ rfl
      rw [if_pos (mem_erase.mpr ⟨ne,hz⟩), sub_pos] at pos
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (I h z).card by exact_mod_cast pos)
      exact ⟨a,b,ab,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
    · exact Or.inl fun j eq => hz (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  have separate (z : ℚ) :
      (∑ h, |t h| * spill h z) = |∑ h, t h * spill h z| := by
    by_cases live : ∃ h, spill h z ≠ 0
    · obtain ⟨h,hh⟩ := live
      obtain ⟨⟨i,e⟩,eh⟩ := active h z hh
      have unique (k) (ne : k ≠ h) : spill k z = 0 := by
        by_contra hk
        obtain ⟨hit,ek⟩ := active k z hk
        subst z
        exact apart h k ne.symm i eh hit ek
      rw [sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          abs_mul,abs_of_nonneg (nonneg _ _)]
    · push Not at live
      simp [live]
  have occ_sum (h z) : occ h z = ∑ i, if u h i = z then (1:ℚ) else 0 := by
    rw [sum_boole]
  have mass (h) : ∑ z ∈ V, spill h z = 2 := by
    dsimp only [spill,required]
    simp_rw [occ_sum]
    rw [sum_sub_distrib,sum_comm]
    have val (i) : ∑ z ∈ V, (if u h i = z then (1:ℚ) else 0) = 1 := by
      have m : u h i ∈ V := mem_union_right _ (mem_image.mpr ⟨(h,i),mem_univ _,rfl⟩)
      simp [m]
    have subset : C.erase (c h) ⊆ V := fun x hx => mem_union_left _ (mem_erase.mp hx).2
    have size : C.card = 6 := by rw [show C = univ.image c from rfl,card_image_of_injective _ ci]; simp
    have cm : c h ∈ C := mem_image_of_mem _ (mem_univ _)
    simp_rw [val]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr subset,card_erase_of_mem cm,size]
    norm_num
  have erase (z) : (∑ h, t h * spill h z) =
      ∑ h, if c h = z then t h else 0 := by
    have zero := cancel (fun x => if x = z then 1 else 0)
    dsimp only [spill]
    simp_rw [occ_sum,mul_sub]
    rw [sum_sub_distrib,zero]
    have part (h) : t h * required h z =
        t h * (if z ∈ C then 1 else 0) - (if c h = z then t h else 0) := by
      by_cases e : c h = z
      · have hz : z ∈ C := mem_image.mpr ⟨h,mem_univ _,e⟩
        simp [required,e,hz]
      · simp [required,mem_erase,e,Ne.symm e]
    simp_rw [part]
    rw [sum_sub_distrib,← sum_mul,total,zero_mul,zero_sub,zero_sub,neg_neg]
  have abs_part (z) : |∑ h, if c h = z then t h else 0| =
      ∑ h, if c h = z then |t h| else 0 := by
    by_cases hz : ∃ h, c h = z
    · obtain ⟨h,rfl⟩ := hz
      simp [ci.eq_iff]
    · push Not at hz
      simp [hz]
  have v (h) : c h ∈ V := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have net : ∑ h, |t h| * 2 = ∑ h, |t h| := by
    calc
      _ = ∑ h, ∑ z ∈ V, |t h| * spill h z := sum_congr rfl fun h _ => by rw [← mul_sum,mass]
      _ = ∑ z ∈ V, ∑ h, if c h = z then |t h| else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [separate,erase,abs_part]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun h _ => by simp [v h]
  rw [← sum_mul] at net
  have eq : ∑ h, |t h| = 0 := by linarith only [net]
  exact fun h => abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (t i))).mp eq h (mem_univ _))

theorem grid_trade (L : Fin 6 → Equiv.Perm (Fin 7)) (f : Fin 7 → Fin 7 → ℚ)
    (t : Fin 6 → ℚ) (vanish : ∀ i j, (∑ h, if L h i = j then t h else 0) = 0) :
    (∑ h, t h * ∑ i, f i (L h i)) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = ∑ h, ∑ j, (if L h i = j then t h else 0) * f i j :=
      sum_congr rfl fun h _ => by simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul,vanish,zero_mul]

theorem three_trades (X Y Z W : Fin 7 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (sep : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (Z i + Y (P h i)) = 0) → ∀ h, t h = 0) :
    let independent := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
      ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
        (∀ i j, (∑ h, if L h i = j then t h else 0) = 0) → ∀ h, t h = 0
    independent P ∧ independent S ∧ independent (fun h => (P h).symm.trans (S h)) := by
  refine ⟨?_,?_,?_⟩
  · intro t total vanish
    exact sep t total fun f => grid_trade P (fun i j => f (Z i + Y j)) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    have eq (h i) : Z i + Y (P h i) = Z i - X i + (X (S h i) + Y (S h i)) := by
      linarith only [add h i]
    simp_rw [eq]
    exact grid_trade S (fun i j => f (Z i - X i + (X j + Y j))) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    let E := fun h => (P h).symm.trans (S h)
    have eq (h) : (∑ i, f (Z i + Y (P h i))) =
        ∑ i, f (Z ((P h).symm i) + Y i) := by
      rw [← Equiv.sum_comp (P h) (fun i => f (Z ((P h).symm i) + Y i))]
      simp
    simp_rw [eq]
    have transform (h i) : Z ((P h).symm i) + Y i =
        Z (E h i) + W (E h i) - W i + Y i := by
      have z := dual h ((P h).symm i)
      rw [Equiv.apply_symm_apply] at z
      simp only [E,Equiv.trans_apply]
      linarith only [z]
    simp_rw [transform]
    exact grid_trade E (fun i j => f (Z j + W j - W i + Y i)) t vanish

theorem forced_pair (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (T : Finset (Fin 6)) (a b : ℚ)
    (pair : ∀ h ∈ T, ∃ i j, i ≠ j ∧ u h i = a ∧ u h j = b) :
    T.card ≤ 4 ∧
    (2 ≤ T.card → ∃ r s : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ c r = a ∧ c s = b) := by
  by_cases size : 2 ≤ T.card
  · obtain ⟨h,hh,k,hk,ne⟩ := one_lt_card.mp size
    obtain ⟨i,j,ij,hi,hj⟩ := pair h hh
    obtain ⟨v,w,vw,kv,kw⟩ := pair k hk
    have diff : a ≠ b := by
      intro eq
      exact apart h k ne i (Or.inr ⟨i,j,ij,rfl,hj.trans (eq.symm.trans hi.symm)⟩)
        ⟨v,kv.trans hi.symm⟩
        (Or.inr ⟨v,w,vw,kv.trans hi.symm,kw.trans (eq.symm.trans hi.symm)⟩)
    have target (i j) (e : u h i = u k j) : ∃ t, c t = u h i := by
      by_contra! no
      exact apart h k ne i (Or.inl no) ⟨j,e.symm⟩ (Or.inl no)
    obtain ⟨r,hr⟩ := target i v (hi.trans kv.symm)
    obtain ⟨s,hs⟩ := target j w (hj.trans kw.symm)
    have ca := hr.trans hi
    have cb := hs.trans hj
    have rs : r ≠ s := fun e => diff (ca.symm.trans ((congrArg c e).trans cb))
    have nr : r ∉ T := by
      intro yes
      obtain ⟨m,_,_,hm,_⟩ := pair r yes
      exact (cover r r).mp ⟨m,hm.trans ca.symm⟩ rfl
    have ns : s ∉ T := by
      intro yes
      obtain ⟨_,m,_,_,hm⟩ := pair s yes
      exact (cover s s).mp ⟨m,hm.trans cb.symm⟩ rfl
    have bound : 1 < (univ \ T).card := one_lt_card.mpr
      ⟨r,mem_sdiff.mpr ⟨mem_univ _,nr⟩,s,mem_sdiff.mpr ⟨mem_univ _,ns⟩,rs⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
    exact ⟨by omega,fun _ => ⟨r,s,nr,ns,rs,ca,cb⟩⟩
  · exact ⟨by omega,fun h => (size h).elim⟩

theorem two_cut (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (L : Fin 6 → Equiv.Perm (Fin 7))
    (F : Fin 6 → Equiv.Perm (Fin 7)) (a b : Fin 7 → ℚ)
    (form : ∀ h i, u h (F h i) = a i + b (L h i))
    (i j : Fin 7) (ij : i ≠ j) (closed : ∀ h, L h i ∈ ({i,j} : Finset (Fin 7)) ∧
      L h j ∈ ({i,j} : Finset (Fin 7))) :
    let T := univ.filter fun h => L h i = i
    2 ≤ T.card ∧ T.card ≤ 4 ∧
    ∃ r s t v : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ t ∈ T ∧ v ∈ T ∧ t ≠ v ∧
      c r + c s = c t + c v ∧
      (∀ h ∈ T, u h (F h i) = c r ∧ u h (F h j) = c s) ∧
      (∀ h ∉ T, u h (F h i) = c t ∧ u h (F h j) = c v) := by
  intro T
  have stay (h) (hh : h ∈ T) : u h (F h i) = a i + b i ∧ u h (F h j) = a j + b j := by
    have e := (mem_filter.mp hh).2
    have f : L h j = j := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact (ij ((L h).injective (e.trans f.symm))).elim
      · exact mem_singleton.mp f
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  have flip (h) (hh : h ∉ T) : u h (F h i) = a i + b j ∧ u h (F h j) = a j + b i := by
    have e : L h i = j := by
      rcases mem_insert.mp (closed h).1 with f | f
      · exact (hh (mem_filter.mpr ⟨mem_univ _,f⟩)).elim
      · exact mem_singleton.mp f
    have f : L h j = i := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact f
      · exact (ij ((L h).injective (e.trans (mem_singleton.mp f).symm))).elim
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  obtain ⟨lo,diagonal⟩ := forced_pair u c cover apart T (a i + b i) (a j + b j)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,stay h hh⟩)
  obtain ⟨hi,cross⟩ := forced_pair u c cover apart (univ \ T) (a i + b j) (a j + b i)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,flip h (mem_sdiff.mp hh).2⟩)
  have count : (univ \ T).card = 6 - T.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨r,s,nr,ns,rs,cr,cs⟩ := diagonal (by omega)
  obtain ⟨t,v,nt,nv,tv,ct,cv⟩ := cross (by omega)
  simp only [mem_sdiff,mem_univ,true_and,not_not] at nt nv
  refine ⟨by omega,lo,r,s,t,v,nr,ns,rs,nt,nv,tv,?_⟩
  rw [cr,cs,ct,cv]
  exact ⟨by ring,stay,flip⟩

theorem no_rectangle (P : Fin 6 → Equiv.Perm (Fin 7))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0)
    (a b c d : Fin 6) (ab : a ≠ b)
    (switches : ∀ i, (P a i = P b i ∧ P c i = P d i) ∨
      (P a i = P c i ∧ P b i = P d i)) : a = c := by
  let δ := fun h k : Fin 6 => if h=k then (1:ℚ) else 0
  let t := fun h => δ h a - δ h b - δ h c + δ h d
  have zero : ∑ h, t h = 0 := by
    simp [t,δ,sum_sub_distrib,sum_add_distrib]
  have val (i j k) : (∑ h, if P h i = j then δ h k else 0) =
      (if P k i = j then (1:ℚ) else 0) := by
    rw [sum_eq_single k]
    · simp [δ]
    · intro l _ lk
      simp [δ,lk]
    · simp
  have rel (i j) : (∑ h, if P h i = j then t h else 0) = 0 := by
    have expand (h : Fin 6) :
        (if P h i = j then t h else 0) =
          (if P h i = j then δ h a else 0) - (if P h i = j then δ h b else 0) -
          (if P h i = j then δ h c else 0) + (if P h i = j then δ h d else 0) := by
      by_cases e : P h i = j <;> simp [t,e]
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,val,val,val,val]
    rcases switches i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> ring
  have h := ind t zero rel a
  by_contra ac
  by_cases ad : a = d
  · subst d
    norm_num [t,δ,ab,ac] at h
  · norm_num [t,δ,ab,ac,ad] at h

theorem avoid {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ s, x ≠ 0 → f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hz : x = 0
    · refine ⟨f,?_⟩
      intro y hy ny
      exact hf y ((mem_insert.mp hy).resolve_left (fun e => ny (e.trans hz))) ny
    have a : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i,hi⟩ := a
    let b := (insert x s).image (fun z => -(f z) / z i)
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset b
    refine ⟨f + t • (LinearMap.proj i : (I → ℚ) →ₗ[ℚ] ℚ),?_⟩
    intro y hy ny eq
    change f y + t * y i = 0 at eq
    by_cases yi : y i = 0
    · rw [yi,mul_zero,add_zero] at eq
      exact hf y ((mem_insert.mp hy).resolve_left (fun e => hi (e ▸ yi))) ny eq
    · apply ht
      exact mem_image.mpr ⟨y,hy, (div_eq_iff yi).mpr (by linarith only [eq])⟩
theorem rational_projection {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, Set.InjOn f ↑s := by
  obtain ⟨f,hf⟩ := avoid ((s ×ˢ s).image (fun z => z.1 - z.2))
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  by_contra ne
  exact hf (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (sub_ne_zero.mpr ne) (by rw [map_sub,hxy,sub_self])

theorem of_vector {I : Type} [Fintype I] (P S : Fin 6 → Equiv.Perm (Fin 7))
    (x y z w : Fin 7 → I → ℚ)
    (aa : ∀ h i, x i + y (P h i) = x (S h i) + y (S h i))
    (bb : ∀ h i, z i + w (P h i) = z (S h i) + w (S h i))
    (xi : Injective x) (yi : Injective y) (zi : Injective z) (wi : Injective w)
    (di : Injective (fun i => x i - z i))
    (sz : 6 ≤ (univ.image fun i => x i + y i).card)
    (d : Fin 6 → Fin 6 × Fin 7) :
    let g := fun e : Fin 6 × Fin 7 => z e.2 + y (P e.1 e.2)
    (∀ h j, (∃ i, g (h,i) = g (d j)) ↔ j ≠ h) →
    (∀ h k, h ≠ k → ∀ i l, g (h,i) = g (k,l) →
      (∃ j, g (h,i) = g (d j)) ∧
      ((∀ a, g (h,a) = g (h,i) → a = i) ∨
      (∀ a, g (k,a) = g (k,l) → a = l))) →
    ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ), ((∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
  (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
  Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧
  Injective (fun i => X i - Z i) ∧
  6 ≤ (univ.image fun i => X i + Y i).card ∧
  Injective c ∧
  (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
  (∀ h k, h ≠ k → ∀ i,
    ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
    (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
    ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) → False)) := by
  intro g cover sep
  let A := ({x,y,z,w,fun i => x i-z i,fun i => x i+y i} : Finset (Fin 7 → I → ℚ))
  let s := A.biUnion fun a => univ.image a
  obtain ⟨f,hf⟩ := rational_projection (s ∪ univ.image g)
  have mem (a) (ha : a ∈ A) i : a i ∈ (s ∪ univ.image g : Finset _) :=
    mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem a (mem_univ i)⟩)
  have inj (a) (ha : a ∈ A) (ia : Injective a) : Injective (f ∘ a) :=
    fun i j e => ia (hf (mem a ha i) (mem a ha j) e)
  have ti : Injective (fun j => g (d j)) := by
    intro h j e
    by_contra ne
    obtain ⟨i,hi⟩ := (cover h j).mpr (Ne.symm ne)
    exact (cover h h).mp ⟨i,hi.trans e.symm⟩ rfl
  have gm (e) : g e ∈ (s ∪ univ.image g : Finset _) :=
    mem_union_right _ (mem_image_of_mem g (mem_univ e))
  let u := fun h i => f (z i) + f (y (P h i))
  let c := fun j => f (g (d j))
  have eq (h i) : u h i = f (g (h,i)) := (map_add f _ _).symm
  have refl (e e') : f (g e) = f (g e') ↔ g e = g e' :=
    ⟨fun h => hf (gm e) (gm e') h,congrArg f⟩
  refine ⟨f ∘ x,f ∘ y,f ∘ z,f ∘ w,c,?_,?_,inj x (by simp [A]) xi,inj y (by simp [A]) yi,
    inj z (by simp [A]) zi,inj w (by simp [A]) wi,?_,?_,?_,?_,?_⟩
  · intro h i
    simp only [comp_apply,← map_add,aa]
  · intro h i
    simp only [comp_apply,← map_add,bb]
  · simp only [comp_apply,← map_sub]
    exact inj _ (by simp [A]) di
  · let m := fun i => x i + y i
    have t : Set.InjOn f ↑(univ.image m) := by
      have sm : univ.image m ⊆ s ∪ univ.image g := by
        intro b hb
        obtain ⟨i,_,rfl⟩ := mem_image.mp hb
        exact mem m (by simp [A,m]) i
      exact hf.mono sm
    simp only [comp_apply,← map_add]
    change 6 ≤ (univ.image (f ∘ m)).card
    rw [← image_image,card_image_iff.mpr t]
    exact sz
  · exact fun i j h => ti ((refl _ _).mp h)
  · intro h j
    change (∃ i, u h i = c j) ↔ j ≠ h
    simp only [c,eq,refl,cover]
  · intro h k ne i bad seen bad'
    obtain ⟨l,hl⟩ := seen
    change u k l = u h i at hl
    have same := (refl _ _).mp ((eq h i).symm.trans (hl.symm.trans (eq k l)))
    obtain ⟨⟨j,hj⟩,one⟩ := sep h k ne i l same
    have cj : c j = u h i := (congrArg f hj.symm).trans (eq h i).symm
    rcases one with left | right
    · obtain ⟨a,b,ab,ha,hb⟩ := bad.resolve_left (fun no => no j cj)
      have unique (a) (ha : u h a = u h i) : a = i :=
        left a ((refl _ _).mp ((eq h a).symm.trans (ha.trans (eq h i))))
      exact ab ((unique _ ha).trans (unique _ hb).symm)
    · obtain ⟨a,b,ab,ha,hb⟩ := bad'.resolve_left (fun no => no j cj)
      have unique (a) (ha : u k a = u h i) : a = l :=
        right a ((refl _ _).mp ((eq k a).symm.trans (ha.trans (hl.symm.trans (eq k l)))))
      exact ab ((unique _ ha).trans (unique _ hb).symm)
theorem extractAux (P S : Fin 6 → Equiv.Perm (Fin 7))

    (M : (Fin 4 × Fin 7) → (Fin 4 × Fin 7) → ℚ)
    (aa : ∀ k h i, M k (0,i) + M k (1,P h i) = M k (0,S h i) + M k (1,S h i))
    (bb : ∀ k h i, M k (2,i) + M k (3,P h i) = M k (2,S h i) + M k (3,S h i)) :
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let g := fun (a : A) (k : I) => M k (2,a.2) + M k (1,P a.1 a.2)
  (∃ pos : Bool,
    let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
    let m := fun i k => x 0 i k+x 1 i k
    let o := fun (L N : Fin 7→I→ℚ) =>
      ∀ i j,i≠j→∀ p,
        (∀ q,(L i p-L j p)*(N i q-N j q)=(N i p-N j p)*(L i q-L j q))→
        if pos then 0≤(L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p)≤0
    Injective (x 0)∧Injective (x 1)∧Injective (x 2)∧Injective (x 3)∧
    Injective (fun i k => x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3)) →
  (∃ d : Fin 6→A,
  (∀ h j,(∃ i,g (h,i)=g (d j))↔j≠h)∧
  (∀ h k,h≠k→∀ i l,g (h,i)=g (k,l)→
    (∃ j,g (h,i)=g (d j))∧
    ((∀ a,g (h,a)=g (h,i)→a=i)∨
      (∀ a,g (k,a)=g (k,l)→a=l)))) →
  ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ), ((∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
  (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
  Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧
  Injective (fun i => X i - Z i) ∧
  6 ≤ (univ.image fun i => X i + Y i).card ∧
  Injective c ∧
  (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
  (∀ h k, h ≠ k → ∀ i,
    ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
    (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
    ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) → False)) := by
  intro I A g
  rintro ⟨_,xi,yi,zi,wi,di,sz,_⟩ ⟨d,cover,sep⟩
  let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
  exact of_vector P S (x 0) (x 1) (x 2) (x 3)
    (fun h i => funext fun k => aa k h i)
    (fun h i => funext fun k => bb k h i)
    xi yi zi wi di sz d cover sep
set_option maxHeartbeats 300000 in
theorem extract (P S : Fin 6 → Equiv.Perm (Fin 7))
    (links : List ((Fin 6 × Fin 7) × (Fin 6 × Fin 7))) :

  let I := Fin 4×Fin 7
  let A := Fin 6×Fin 7
  let K := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i,j)).flatten
  let C := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h,i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I→ℚ) =>
    x (j,a.2)+x (k,P a.1 a.2)-(x (j,S a.1 a.2)+x (k,S a.1 a.2))
  let v := fun (x : I→ℚ) (a : A) => x (2,a.2)+x (1,P a.1 a.2)
  let rows := C.map (law 0 1)++C.map (law 2 3)++
    links.map (fun e x => v x e.1-v x e.2)
  let unit := fun (i j : I) => if i=j then (1:ℚ) else 0
  let step := fun (Q : I→I→ℚ) (f : (I→ℚ)→ℚ) =>
    match K.find? (fun j => decide (f (Q j)≠0)) with
    | none => Q
    | some j => fun i => Q i-(f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  let g := fun (a : A) (k : I) => v (M k) a
  (∃ pos : Bool,
    let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
    let m := fun i k => x 0 i k+x 1 i k
    let o := fun (L N : Fin 7→I→ℚ) =>
      ∀ i j,i≠j→∀ p,
        (∀ q,(L i p-L j p)*(N i q-N j q)=(N i p-N j p)*(L i q-L j q))→
        if pos then 0≤(L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p)≤0
    Injective (x 0)∧Injective (x 1)∧Injective (x 2)∧Injective (x 3)∧
    Injective (fun i k => x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3)) →
  (∃ d : Fin 6→A,
  (∀ h j,(∃ i,g (h,i)=g (d j))↔j≠h)∧
  (∀ h k,h≠k→∀ i l,g (h,i)=g (k,l)→
    (∃ j,g (h,i)=g (d j))∧
    ((∀ a,g (h,a)=g (h,i)→a=i)∨
      (∀ a,g (k,a)=g (k,l)→a=l)))) →
  ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ), ((∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
  (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
  Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧
  Injective (fun i => X i - Z i) ∧
  6 ≤ (univ.image fun i => X i + Y i).card ∧
  Injective c ∧
  (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
  (∀ h k, h ≠ k → ∀ i,
    ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
    (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
    ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) → False)) := by
  intro I A keys cells law v rows unit step M sig
  have flat (i j k l : I) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ,
      ∀ y : I → ℚ, y i + y j - (y k + y l) = F y := by
    let p := fun t : I => (LinearMap.proj t : (I → ℚ) →ₗ[ℚ] ℚ)
    exact ⟨p i + p j - (p k + p l),fun _ => rfl⟩
  have lin (f) (hf : f ∈ rows) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ y, f y = F y := by
    simp only [rows,List.mem_append,List.mem_map] at hf
    rcases hf with ((⟨a,_,rfl⟩ | ⟨a,_,rfl⟩) | ⟨e,_,rfl⟩)
    · exact flat (0,a.2) (1,P a.1 a.2) (0,S a.1 a.2) (1,S a.1 a.2)
    · exact flat (2,a.2) (3,P a.1 a.2) (2,S a.1 a.2) (3,S a.1 a.2)
    · exact flat (2,e.1.2) (1,P e.1.1 e.1.2) (2,e.2.2) (1,P e.2.1 e.2.2)
  have sat (x : I → ℚ) : (∀ f ∈ rows, f x = 0) ↔
      (∀ h i, x (0,i) + x (1,P h i) = x (0,S h i) + x (1,S h i)) ∧
      (∀ h i, x (2,i) + x (3,P h i) = x (2,S h i) + x (3,S h i)) ∧
      (∀ e ∈ links, v x e.1 = v x e.2) := by
    simp only [rows,List.forall_mem_append,List.forall_mem_map,law,sub_eq_zero]
    have allCells : ∀ a : A, a ∈ cells := by
      rintro ⟨i,j⟩
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      exact ⟨fun h i => p (h,i) (allCells _),fun h i => q (h,i) (allCells _),r⟩
    · rintro ⟨p,q,r⟩
      exact ⟨⟨fun a _ => p a.1 a.2,fun a _ => q a.1 a.2⟩,r⟩
  have full : ∀ i : I, i ∈ keys := by
    rintro ⟨i,j⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  have good : ∀ k, ∀ f ∈ rows, f (M k) = 0 := (sweep keys full rows lin).1
  clear_value M
  exact extractAux P S M
    (fun k => ((sat (M k)).mp (good k)).1)
    (fun k => ((sat (M k)).mp (good k)).2.1)

theorem reorder {u v : Fin 6 → Fin 7 → ℚ} {c : Fin 6 → ℚ}
    (mcover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (mapart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (p : Equiv.Perm (Fin 6)) (a : Fin 6 → Equiv.Perm (Fin 7))
    (r : ℚ → ℚ) (inj : Injective r)
    (h : ∀ k i, v k i = r (u (p k) (a k i))) :
    (∀ k j, (∃ i, v k i = r (c (p j))) ↔ j ≠ k) ∧
    (∀ k l, k ≠ l → ∀ i,
      ((∀ j, r (c (p j)) ≠ v k i) ∨ ∃ x y, x ≠ y ∧ v k x = v k i ∧ v k y = v k i) →
      (∃ j, v l j = v k i) →
      ((∀ j, r (c (p j)) ≠ v k i) ∨ ∃ x y, x ≠ y ∧ v l x = v k i ∧ v l y = v k i) → False) := by
  constructor
  · intro k j
    simp only [h,inj.eq_iff]
    constructor
    · rintro ⟨i,hi⟩ eq
      exact (mcover (p k) (p j)).mp ⟨a k i,hi⟩ (congrArg p eq)
    · intro ne
      obtain ⟨i,hi⟩ := (mcover (p k) (p j)).mpr (p.injective.ne ne)
      exact ⟨(a k).symm i,by rw [Equiv.apply_symm_apply]; exact hi⟩
  · intro k l kl i h1 h2 h3
    simp only [h,inj.eq_iff] at h1 h2 h3
    apply mapart (p k) (p l) (p.injective.ne kl) (a k i)
    · rcases h1 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a k x,a k y,(a k).injective.ne ne,hx,hy⟩
    · obtain ⟨j,hj⟩ := h2
      exact ⟨a l j,hj⟩
    · rcases h3 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a l x,a l y,(a l).injective.ne ne,hx,hy⟩

theorem simultaneous (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ)
    (xi : Injective X) (yi : Injective Y)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (sz : 6 ≤ (univ.image fun i => (X i + Y i, Z i + W i)).card) :
    ∃ A B : Fin 7 → ℚ, (∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧ Injective A ∧ Injective B ∧
      6 ≤ (univ.image fun i => A i+B i).card ∧
      (∀ i j k l, A i + B j = A k + B l → X i + Y j = X k + Y l) ∧
      (∀ i j k l, A i + B j = A k + B l → Z i + W j = Z k + W l) := by
  let r := fun i => ![X i,Z i]
  let c := fun j => ![Y j,W j]
  let s := univ.image fun p : Fin 7 × Fin 7 => r p.1 + c p.2
  obtain ⟨f,hf⟩ := rational_projection s
  have mem (i j) : r i + c j ∈ s := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  let A := f ∘ r
  let B := f ∘ c
  have law : ∀ h i, A i + B (P h i) = A (S h i) + B (S h i) := by
    intro h i
    simp only [A,B,comp_apply,← map_add]
    apply congrArg f
    funext k
    fin_cases k
    · exact add h i
    · exact dual h i
  have both (i j k l) (he : A i + B j = A k + B l) : r i + c j = r k + c l :=
    hf (mem i j) (mem k l) (by rw [map_add,map_add]; exact he)
  have l : ∀ i j k l, A i + B j = A k + B l → X i + Y j = X k + Y l := fun i j k m he => congrFun (both i j k m he) 0
  have d : ∀ i j k l, A i + B j = A k + B l → Z i + W j = Z k + W l := fun i j k m he => congrFun (both i j k m he) 1
  have ai : Injective A := fun i j he =>
    xi (add_right_cancel (l i 0 j 0 (by rw [he])))
  have bi : Injective B := fun i j he =>
    yi (add_left_cancel (l 0 i 0 j (by rw [he])))
  let T := fun i => r i + c i
  let g := fun x : Fin 2 → ℚ => (x 0,x 1)
  have card : 6 ≤ (univ.image T).card := by
    have low : 6 ≤ ((univ.image T).image g).card := by rw [image_image]; exact sz
    exact low.trans card_image_le
  have sub : univ.image T ⊆ s := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem i i
  refine ⟨A,B,law,ai,bi,?_,l,d⟩
  have e : (fun i => A i+B i) = f ∘ T := by
    funext i
    simp only [A,B,T,comp_apply,map_add]
  rw [e,←image_image,card_image_iff.mpr (hf.mono sub)]
  exact card

theorem sorted_block (n : ℕ) (T : Finset (Fin 7)) (X : Fin 7 → ℚ)
    (card : T.card = (univ.filter fun i : Fin 7 => n ≤ i.val).card) :
    ∃ e : Equiv.Perm (Fin 7), (∀ i, e i ∈ T ↔ n ≤ i.val) ∧
      ∀ i j : Fin 7, (i.val < n ↔ j.val < n) → i ≤ j → X (e i) ≤ X (e j) := by
  let flag := fun i : Fin 7 => if i ∈ T then (1 : ℕ) else 0
  let f := fun i : Fin 7 => toLex (flag i,X i)
  let e := Tuple.sort f
  have ord (i j : Fin 7) (le : i ≤ j) :
      flag (e i) < flag (e j) ∨ flag (e i) = flag (e j) ∧ X (e i) ≤ X (e j) :=
    Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort f le)
  have same : (univ.filter fun i : Fin 7 => n ≤ i.val).image e = T := by
    have eq : ((univ.filter fun i : Fin 7 => n ≤ i.val).image e).card = T.card := by rw [card_image_of_injective _ e.injective,card]
    by_contra ne
    have a : ¬(univ.filter fun i : Fin 7 => n ≤ i.val).image e ⊆ T := fun h => ne (eq_of_subset_of_card_le h eq.ge)
    have b : ¬T ⊆ (univ.filter fun i : Fin 7 => n ≤ i.val).image e := fun h => ne (eq_of_subset_of_card_le h eq.le).symm
    obtain ⟨x,hx,nx⟩ := not_subset.mp a
    obtain ⟨y,hy,ny⟩ := not_subset.mp b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,rfl⟩ := e.surjective y
    have nj : j ∉ (univ.filter fun i : Fin 7 => n ≤ i.val) := fun h => ny (mem_image_of_mem e h)
    simp only [mem_filter,mem_univ,true_and,not_le] at hi nj
    have z := ord j i (Fin.le_def.mpr (nj.le.trans hi))
    simp [flag,hy,nx] at z
  have mem (i : Fin 7) : e i ∈ T ↔ n ≤ i.val := by
    rw [← same]
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      rw [← e.injective eq]
      exact (mem_filter.mp hj).2
    exact fun h => mem_image_of_mem e (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨e,mem,fun i j h le => ?_⟩
  have z : flag (e i) = flag (e j) := by
    have eq : n ≤ i.val ↔ n ≤ j.val := by omega
    simp only [flag,mem,eq]
  exact ((ord i j le).resolve_left (not_lt_of_ge z.ge)).2

private theorem finish_split
    (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (T : Finset (Fin 7)) (hT : T.card = 2)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (p0 : P 0 = Equiv.refl _) (_s0 : S 0 = Equiv.refl _)
    (move : ∀ i, ∃ h, P h i ≠ i)
    (st : ∀ h i, S h i ∈ T ↔ i ∈ T)
    (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (xi : Injective X) (yi : Injective Y) (zi : Injective Z) (wi : Injective W)
    (ci : Injective c)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (sz : 6 ≤ (univ.image fun i => (X i + Y i, Z i + W i)).card)
    (cover : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P h u) = Z i + Y (P h i) ∧ Z v + Y (P h v) = Z i + Y (P h i)) →
      (∃ u, Z u + Y (P k u) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ u v, u ≠ v ∧ Z u + Y (P k u) = Z i + Y (P h i) ∧ Z v + Y (P k v) = Z i + Y (P h i)) → False) :
    False := by
  obtain ⟨A, B, law, ai, bi, count, left, right⟩ := simultaneous P S X Y Z W xi yi add dual sz
  have ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0 :=
    (three_trades X Y Z W P S add dual (no_trade (fun h i => Z i + Y (P h i)) c ci cover apart)).1
  have dist : Injective P := by
    intro h k eq
    by_contra ne
    obtain ⟨i, hi⟩ := (cover h k).mpr (Ne.symm ne)
    rw [eq] at hi
    exact (cover k k).mp ⟨i, hi⟩ rfl
  -- Extract splitPair on T = {i0, j0}
  obtain ⟨i0, j0, ij, rfl⟩ := card_eq_two.mp hT
  have closed (h : Fin 6) : S h i0 ∈ ({i0, j0} : Finset (Fin 7)) ∧ S h j0 ∈ ({i0, j0} : Finset (Fin 7)) :=
    ⟨(st h i0).mpr (by simp), (st h j0).mpr (by simp)⟩
  have form (h : Fin 6) (k : Fin 7) : Z k + Y (P h k) = Z k - X k + (X (S h k) + Y (S h k)) := by
    rw [← left _ _ _ _ (law h k)]
    ring
  obtain ⟨lo0, hi0, _⟩ := two_cut (fun h i => Z i + Y (P h i)) c cover apart S (fun _ => Equiv.refl _)
    (fun k => Z k - X k) (fun k => X k + Y k) form i0 j0 ij closed
  have stay (h : Fin 6) (k : Fin 7) : S h k = k → P h k = k := by
    intro e
    have l := law h k
    rw [e] at l
    exact bi (add_left_cancel l)
  have go (h : Fin 6) (e : P h i0 ≠ i0) : S h i0 = j0 ∧ S h j0 = i0 := by
    obtain ⟨x, y⟩ := closed h
    simp only [mem_insert, mem_singleton] at x y
    have p := x.resolve_left (mt (stay h i0) e)
    exact ⟨p, y.resolve_right (fun q => ij ((S h).injective (p.trans q.symm)))⟩
  obtain ⟨g, ne⟩ := move i0
  obtain ⟨pg, _⟩ := go g ne
  have stay' (h : Fin 6) (e : P h i0 = i0) : S h i0 = i0 := by
    obtain ⟨x, y⟩ := closed h
    simp only [mem_insert, mem_singleton] at x y
    apply x.resolve_right
    intro r
    have l := law h i0
    rw [r, e] at l
    have m := law g i0
    rw [pg] at m
    exact ne (bi (add_left_cancel (m.trans l.symm)))
  have eqF : (univ.filter fun h => P h i0 = i0) = (univ.filter fun h => S h i0 = i0) := by
    ext h
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨stay' h, stay h i0⟩
  have loP : 2 ≤ (univ.filter fun h => P h i0 = i0).card := by rwa [eqF]
  have hiP : (univ.filter fun h => P h i0 = i0).card ≤ 4 := by rwa [eqF]
  -- Normalize T to {5, 6} and sort R, C, U
  have hcardT : ({i0, j0} : Finset (Fin 7)).card = (univ.filter fun i : Fin 7 => 5 ≤ i.val).card := by
    rw [card_pair ij]
    decide
  obtain ⟨r, hr, ir⟩ := sorted_block 5 {i0, j0} A hcardT
  obtain ⟨t, ht, it⟩ := sorted_block 5 {i0, j0} (fun i => A i + B i) hcardT
  let cl := Tuple.sort B
  have ic : StrictMono (B ∘ cl) := fun i j l =>
    lt_of_le_of_ne (Tuple.monotone_sort B l.le) ((bi.comp cl.injective).ne l.ne)
  let P' : Fin 6 → Equiv.Perm (Fin 7) := fun h => (r.trans (P h)).trans cl.symm
  let S' : Fin 6 → Equiv.Perm (Fin 7) := fun h => (r.trans (S h)).trans t.symm
  let R' : Fin 7 → ℚ := A ∘ r
  let C' : Fin 7 → ℚ := B ∘ cl
  let U' : Fin 7 → ℚ := fun i => A (t i) + B (t i)
  let X' : Fin 7 → ℚ := X ∘ r
  let Y' : Fin 7 → ℚ := Y ∘ cl
  let Z' : Fin 7 → ℚ := Z ∘ r
  let W' : Fin 7 → ℚ := W ∘ cl
  have st' : ∀ h i, (S' h i).val < 5 ↔ i.val < 5 := by
    intro h i
    have z := ht (t.symm (S h (r i)))
    rw [Equiv.apply_symm_apply, st, hr] at z
    change (t.symm (S h (r i))).val < 5 ↔ i.val < 5
    omega
  have law' : ∀ h i, R' i + C' (P' h i) = U' (S' h i) := by
    intro h i
    change A (r i) + B (cl (cl.symm (P h (r i)))) = A (t (t.symm (S h (r i)))) + B (t (t.symm (S h (r i))))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, law]
  have row' : ∀ i j : Fin 7, (i.val < 5 ↔ j.val < 5) → i < j → R' i < R' j :=
    fun i j b l => lt_of_le_of_ne (ir i j b l.le) ((ai.comp r.injective).ne l.ne)
  have count' : 6 ≤ (univ.image U').card := by
    have eqU : univ.image U' = univ.image fun i => A i + B i := by
      ext x
      simp only [mem_image, mem_univ, true_and, U']
      exact ⟨fun ⟨i, hi⟩ => ⟨t i, hi⟩, fun ⟨i, hi⟩ => ⟨t.symm i, by rw [Equiv.apply_symm_apply]; exact hi⟩⟩
    rw [eqU]
    exact count
  have dist' : Injective P' := by
    intro h k e
    apply dist
    apply Equiv.ext
    intro i
    obtain ⟨j, rfl⟩ := r.surjective i
    exact cl.symm.injective (congrArg (fun f : Equiv.Perm (Fin 7) => f j) e)
  have move' : ∀ i, ∃ h k, P' h i ≠ P' k i := by
    intro i
    obtain ⟨h, hne⟩ := move (r i)
    refine ⟨h, 0, cl.symm.injective.ne ?_⟩
    rw [p0]
    exact hne
  have rect' : ∀ h k u v, h ≠ k →
      (∀ i, (P' h i = P' k i ∧ P' u i = P' v i) ∨ (P' h i = P' u i ∧ P' k i = P' v i)) → h = u := by
    intro h k u v hk z
    apply no_rectangle P ind h k u v hk
    intro i
    obtain ⟨j, rfl⟩ := r.surjective i
    rcases z j with ⟨x, y⟩ | ⟨x, y⟩
    · exact .inl ⟨cl.symm.injective x, cl.symm.injective y⟩
    · exact .inr ⟨cl.symm.injective x, cl.symm.injective y⟩
  have left' : ∀ i j k l, R' i + C' j = R' k + C' l → X' i + Y' j = X' k + Y' l :=
    fun i j k l e => left (r i) (cl j) (r k) (cl l) e
  have right' : ∀ i j k l, R' i + C' j = R' k + C' l → Z' i + W' j = Z' k + W' l :=
    fun i j k l e => right (r i) (cl j) (r k) (cl l) e
  have fit' := reorder cover apart (Equiv.refl (Fin 6)) (fun _ => r) id injective_id (fun k i => by
    change Z (r i) + Y (cl (cl.symm (P k (r i)))) = id (Z (r i) + Y (P k (r i)))
    rw [Equiv.apply_symm_apply, id_eq])
  -- Extract Deck.swap, fibre, orient, interlace, and bounded on {5, 6}
  have swap' (h : Fin 6) : (S' h 5 = 5 ∧ S' h 6 = 6) ∨ (S' h 5 = 6 ∧ S' h 6 = 5) := by
    have m5 : 5 ≤ (S' h 5).val := by
      have := (st' h 5).not.mpr (by decide : ¬(5 : Fin 7).val < 5)
      omega
    have m6 : 5 ≤ (S' h 6).val := by
      have := (st' h 6).not.mpr (by decide : ¬(6 : Fin 7).val < 5)
      omega
    have hne : S' h 5 ≠ S' h 6 := (S' h).injective.ne (by decide)
    have h5 : S' h 5 = 5 ∨ S' h 5 = 6 := by
      rcases (show (S' h 5).val = 5 ∨ (S' h 5).val = 6 by omega) with e | e
      · exact .inl (Fin.ext e)
      · exact .inr (Fin.ext e)
    have h6 : S' h 6 = 5 ∨ S' h 6 = 6 := by
      rcases (show (S' h 6).val = 5 ∨ (S' h 6).val = 6 by omega) with e | e
      · exact .inl (Fin.ext e)
      · exact .inr (Fin.ext e)
    rcases h5 with e5 | e5 <;> rcases h6 with e6 | e6
    · exact (hne (e5.trans e6.symm)).elim
    · exact .inl ⟨e5, e6⟩
    · exact .inr ⟨e5, e6⟩
    · exact (hne (e5.trans e6.symm)).elim
  have fibre' (h k : Fin 6) : P' h 5 = P' k 5 ↔ P' h 6 = P' k 6 := by
    have e (l : Fin 6) : R' 5 + C' (P' l 5) + (R' 6 + C' (P' l 6)) = U' 5 + U' 6 := by
      rw [law', law']
      rcases swap' l with ⟨x, y⟩ | ⟨x, y⟩
      · rw [x, y]
      · rw [x, y, add_comm]
    have sum := (e h).trans (e k).symm
    constructor
    · intro s
      rw [s] at sum
      exact ic.injective (add_left_cancel (add_left_cancel sum))
    · intro s
      rw [s] at sum
      exact ic.injective (add_left_cancel (add_right_cancel sum))
  have orient' {h k : Fin 6} (lt : P' h 5 < P' k 5) :
      S' h 5 = 5 ∧ S' h 6 = 6 ∧ S' k 5 = 6 ∧ S' k 6 = 5 := by
    have low : U' (S' h 5) < U' (S' k 5) := by
      rw [← law', ← law']
      exact add_lt_add_of_le_of_lt le_rfl (ic lt)
    have le : U' 5 ≤ U' 6 := it 5 6 (by decide) (by decide)
    rcases swap' h with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases swap' k with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [x, u] at low
    · exact (lt_irrefl _ low).elim
    · exact ⟨x, y, u, v⟩
    · exact (not_lt_of_ge le low).elim
    · exact (lt_irrefl _ low).elim
  have interlace' {h k : Fin 6} (lt : P' h 5 < P' k 5) :
      P' k 6 < P' h 5 ∧ P' k 6 < P' h 6 ∧ P' h 5 ≠ P' h 6 ∧ P' h 6 < P' k 5 ∧
      ∀ l, (P' l 5 = P' h 5 ∧ P' l 6 = P' h 6) ∨ (P' l 5 = P' k 5 ∧ P' l 6 = P' k 6) := by
    obtain ⟨x, y, u, v⟩ := orient' lt
    have r56 := row' 5 6 (by decide) (by decide)
    have aa := law' h 5; rw [x] at aa
    have bb := law' k 6; rw [v] at bb
    have cc := law' h 6; rw [y] at cc
    have dd := law' k 5; rw [u] at dd
    have clt := ic lt
    refine ⟨ic.lt_iff_lt.mp (by linarith), ic.lt_iff_lt.mp (by linarith),
      (P' h).injective.ne (by decide), ic.lt_iff_lt.mp (by linarith), ?_⟩
    intro l
    have eq (m : Fin 6) (z : S' l 5 = S' m 5) : P' l 5 = P' m 5 ∧ P' l 6 = P' m 6 := by
      have lw := law' l 5
      rw [z, ← law'] at lw
      have same := ic.injective (add_left_cancel lw)
      exact ⟨same, (fibre' l m).mp same⟩
    rcases swap' l with ⟨p, _⟩ | ⟨p, _⟩
    · exact .inl (eq h (p.trans x.symm))
    · exact .inr (eq k (p.trans u.symm))
  -- Transfer the bounded fibre size from i0 to 5
  obtain ⟨k0, hk0⟩ := r.surjective i0
  have hk0_ge : 5 ≤ k0.val := (hr k0).mp (by rw [hk0]; simp)
  have bnd_k0 : 2 ≤ (univ.filter fun h => P' h k0 = P' 0 k0).card ∧
      (univ.filter fun h => P' h k0 = P' 0 k0).card ≤ 4 := by
    have same : (univ.filter fun h => P' h k0 = P' 0 k0) = (univ.filter fun h => P h i0 = i0) := by
      ext h
      simp only [mem_filter, mem_univ, true_and, P', Equiv.trans_apply, hk0, p0, Equiv.refl_apply,
        cl.symm.injective.eq_iff]
    rw [same]
    exact ⟨loP, hiP⟩
  have bnd5 : 2 ≤ (univ.filter fun h => P' h 5 = P' 0 5).card ∧
      (univ.filter fun h => P' h 5 = P' 0 5).card ≤ 4 := by
    rcases (show k0.val = 5 ∨ k0.val = 6 by omega) with e | e
    · have hk5 : k0 = 5 := Fin.ext e
      rwa [hk5] at bnd_k0
    · have hk6 : k0 = 6 := Fin.ext e
      rw [hk6] at bnd_k0
      have same : (univ.filter fun h => P' h 5 = P' 0 5) = (univ.filter fun h => P' h 6 = P' 0 6) := by
        ext h
        simp only [mem_filter, mem_univ, true_and]
        exact fibre' h 0
      rwa [same]
  -- Extract (a, b, d, e) with 2 ≤ |{h | P' h 5 = b}| ≤ 4
  have other : ∃ k, P' 0 5 ≠ P' k 5 := by
    obtain ⟨h, k, hne⟩ := move' 5
    by_cases e : P' 0 5 = P' h 5
    · exact ⟨k, fun f => hne (e.symm.trans f)⟩
    · exact ⟨h, e⟩
  have pairs_ex : ∃ a b d e : Fin 7, a < b ∧ a < d ∧ b ≠ d ∧ b < e ∧ d < e ∧
      (∀ h, (P' h 5 = b ∧ P' h 6 = d) ∨ (P' h 5 = e ∧ P' h 6 = a)) ∧
      2 ≤ (univ.filter fun h => P' h 5 = b).card ∧
      (univ.filter fun h => P' h 5 = b).card ≤ 4 := by
    obtain ⟨k, hne⟩ := other
    rcases lt_or_gt_of_ne hne with l | l
    · obtain ⟨x, y, z, w, eq⟩ := interlace' l
      exact ⟨P' k 6, P' 0 5, P' 0 6, P' k 5, x, y, z, l, w, eq, bnd5.1, bnd5.2⟩
    · obtain ⟨x, y, z, w, eq⟩ := interlace' l
      have e : (univ.filter fun h => P' h 5 = P' k 5) = (univ.filter fun h => ¬P' h 5 = P' 0 5) := by
        ext h
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun t u => hne (u.symm.trans t), fun v => ((eq h).resolve_right fun t => v t.1).1⟩
      have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun h => P' h 5 = P' 0 5)
      rw [card_univ, Fintype.card_fin, ← e] at total
      exact ⟨P' 0 6, P' k 5, P' k 6, P' 0 5, x, y, z, l, w, eq, by omega, by omega⟩
  obtain ⟨a, b, d, e, hab, had, hbd, hbe, hde, hall, hlo, hhi⟩ := pairs_ex
  have hk_cases : (univ.filter fun h => P' h 5 = b).card = 2 ∨
      (univ.filter fun h => P' h 5 = b).card = 3 ∨
      (univ.filter fun h => P' h 5 = b).card = 4 := by omega
  rcases lt_or_gt_of_ne hbd with hlt | hgt <;> rcases hk_cases with hk2 | hk3 | hk4
  · exact h1 ⟨P', S', R', C', U', X', Y', Z', W', c, a, b, d, e,
      st', law', row', ic, it, ai.comp r.injective, ic.injective, count', dist', move', rect',
      left', right', xi.comp r.injective, yi.comp cl.injective, zi.comp r.injective, wi.comp cl.injective, ci,
      fit'.1, fit'.2, hab, had, hbd, hbe, hde, hall, hlt, Or.inl hk2⟩
  · exact h3 ⟨P', S', R', C', U', X', Y', Z', W', c, a, b, d, e,
      st', law', row', ic, it, ai.comp r.injective, ic.injective, count', dist', move', rect',
      left', right', xi.comp r.injective, yi.comp cl.injective, zi.comp r.injective, wi.comp cl.injective, ci,
      fit'.1, fit'.2, hab, had, hbd, hbe, hde, hall, hlt, hk3⟩
  · exact h1 ⟨P', S', R', C', U', X', Y', Z', W', c, a, b, d, e,
      st', law', row', ic, it, ai.comp r.injective, ic.injective, count', dist', move', rect',
      left', right', xi.comp r.injective, yi.comp cl.injective, zi.comp r.injective, wi.comp cl.injective, ci,
      fit'.1, fit'.2, hab, had, hbd, hbe, hde, hall, hlt, Or.inr hk4⟩
  · exact h2 ⟨P', S', R', C', U', X', Y', Z', W', c, a, b, d, e,
      st', law', row', ic, it, ai.comp r.injective, ic.injective, count', dist', move', rect',
      left', right', xi.comp r.injective, yi.comp cl.injective, zi.comp r.injective, wi.comp cl.injective, ci,
      fit'.1, fit'.2, hab, had, hbd, hbe, hde, hall, hgt, Or.inl hk2⟩
  · exact h4 ⟨P', S', R', C', U', X', Y', Z', W', c, a, b, d, e,
      st', law', row', ic, it, ai.comp r.injective, ic.injective, count', dist', move', rect',
      left', right', xi.comp r.injective, yi.comp cl.injective, zi.comp r.injective, wi.comp cl.injective, ci,
      fit'.1, fit'.2, hab, had, hbd, hbe, hde, hall, hgt, hk3⟩
  · exact h2 ⟨P', S', R', C', U', X', Y', Z', W', c, a, b, d, e,
      st', law', row', ic, it, ai.comp r.injective, ic.injective, count', dist', move', rect',
      left', right', xi.comp r.injective, yi.comp cl.injective, zi.comp r.injective, wi.comp cl.injective, ci,
      fit'.1, fit'.2, hab, had, hbd, hbe, hde, hall, hgt, Or.inr hk4⟩

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨P, S, p0, s0, move, ⟨T, hT, cut⟩, links, _, _, shape, d, hits, sep⟩
  obtain ⟨X, Y, Z, W, c, add, dual, xi, yi, zi, wi, _, sz, ci, cover, apart⟩ :=
    extract P S links shape ⟨d, hits, sep⟩
  rcases cut with st | st
  · refine finish_split h1 h2 h3 h4 T hT P S p0 s0 move st X Y Z W c xi yi zi wi ci add dual ?_ cover apart
    let f := fun i => (X i + Y i, Z i + W i)
    have h : 6 ≤ ((univ.image f).image Prod.fst).card := by rw [image_image]; exact sz
    exact h.trans card_image_le
  · let Q := fun h => (P h).symm
    let E := fun h => (P h).symm.trans (S h)
    have q0 : Q 0 = Equiv.refl _ := by simp only [Q, p0]; rfl
    have e0 : E 0 = Equiv.refl _ := by simp only [E, p0, s0]; rfl
    have mv (i : Fin 7) : ∃ h, Q h i ≠ i := by
      obtain ⟨h, hne⟩ := move i
      refine ⟨h, fun e => hne ?_⟩
      exact (congrArg (P h) e.symm).trans ((P h).apply_symm_apply i)
    have add' : ∀ h i, W i + Z (Q h i) = W (E h i) + Z (E h i) := by
      intro h i
      have e := dual h ((P h).symm i)
      rw [Equiv.apply_symm_apply] at e
      simp only [Q, E, Equiv.trans_apply]
      linarith only [e]
    have dual' : ∀ h i, Y i + X (Q h i) = Y (E h i) + X (E h i) := by
      intro h i
      have e := add h ((P h).symm i)
      rw [Equiv.apply_symm_apply] at e
      simp only [Q, E, Equiv.trans_apply]
      linarith only [e]
    have fit' := reorder (v := fun k i => Y i + Z (Q k i)) cover apart (Equiv.refl (Fin 6)) Q id injective_id (fun k i => by
      simp only [Q, Equiv.refl_apply, id_eq, Equiv.apply_symm_apply, add_comm])
    have sz' : 6 ≤ (univ.image fun i => (W i + Z i, Y i + X i)).card := by
      let f := fun i => (W i + Z i, Y i + X i)
      have h : 6 ≤ ((univ.image f).image Prod.snd).card := by
        rw [image_image]
        change 6 ≤ (univ.image fun i => Y i + X i).card
        simp_rw [show ∀ i, Y i + X i = X i + Y i from fun i => add_comm _ _]
        exact sz
      exact h.trans card_image_le
    exact finish_split h1 h2 h3 h4 T hT Q E q0 e0 mv st W Z Y X c wi zi yi xi ci add' dual' sz' fit'.1 fit'.2

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
