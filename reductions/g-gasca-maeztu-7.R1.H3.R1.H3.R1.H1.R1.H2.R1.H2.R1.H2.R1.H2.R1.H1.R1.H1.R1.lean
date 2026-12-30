import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Centred shifts with at most two positive labels (four-way split of the finite chart search)

Original degree-seven problem by @thatoneguy006.

Reduces the target via the centred-shift chain argument (`H1_of_chains`/`H2_of_chains`)
and `bridge_half` to four disjoint real-arithmetic certificate cases (`H1`..`H4`).
Each of the four heaviest finite chart obligations (`chart345`, `chart347`, `chart390`,
`chart392`) is isolated in its own leaf via its exact linear subspace:
- `H1`: `holds3q0`, `holds3q5 \ {chart345, chart347}`, and `chart390`
- `H2`: `holds3q1`, `holds3q6 \ {chart390, chart392}`, and `chart392`
- `H3`: `holds2q0`, `holds2q1`, `holds3q4`, and `chart345`
- `H4`: `holds3q2`, `holds3q3`, and `chart347`
-/

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def small (A B : Finset ℝ) : Finset ℝ :=
  ((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2

end
end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical
noncomputable section

variable {A : Finset ℝ} {x : ℝ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def res (x : ℝ) (a : ℝ) : AddCircle x := a

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem short_unique (xl : 4 ≤ x) {d e : ℝ}
    (d0 : 0 < d) (d2 : d ≤ 2) (e0 : 0 < e) (e2 : e ≤ 2)
    (h : res x d = res x e ∨ res x d = -res x e) : d = e := by
  let _ : Fact (0 < x) := ⟨by linarith⟩
  have eq {a b : ℝ} (ha : 0 < a) (ax : a ≤ x) (hb : 0 < b) (bx : b ≤ x)
      (t : res x a = res x b) : a = b :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := a) (y := b) ⟨ha,by linarith⟩ ⟨hb,by linarith⟩).mp t
  rcases h with h|h
  · exact eq d0 (by linarith) e0 (by linarith) h
  have t : res x (d+e) = res x x := by
    change res x d + res x e = (x : AddCircle x)
    rw [h,neg_add_cancel,AddCircle.coe_period]
  have : d+e = x := eq (by linarith) (by linarith) (by linarith) le_rfl t
  linarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem pairing {G : Type} [AddCommGroup G] [DecidableEq G] {a b c d : G}
    (ne : a ≠ b) (h : ({a,b} : Finset G) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have m : a ∈ ({c,d} : Finset G) := by rw [← h]; simp
  have n : b ∈ ({c,d} : Finset G) := by rw [← h]; simp
  simp only [mem_insert,mem_singleton] at m n
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem classify (xl : 4 ≤ x) (limit : (A.image (res x)).card ≤ 4)
    (many : 6 ≤ (small A A).card) :
    (A.image (res x)).card = 4 ∧
    ∀ a ∈ A.image (res x), ∀ b ∈ A.image (res x),
      ∀ c ∈ A.image (res x), ∀ d ∈ A.image (res x),
      b - a = d - c → b - a ≠ 0 → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let R := A.image (res x)
  let D := small A A
  have rn : R.card ≤ 4 := limit
  have pick : ∀ d ∈ D, ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ b-a = res x d := by
    intro d hd
    obtain ⟨m,d0,d2⟩ := mem_filter.mp hd
    obtain ⟨⟨b,a⟩,ab,rfl⟩ := mem_image.mp m
    obtain ⟨hb,ha⟩ := mem_product.mp ab
    refine ⟨res x a,mem_image_of_mem _ ha,res x b,mem_image_of_mem _ hb,?_,rfl⟩
    intro eq
    have ev : res x (b-a) = res x ((b-a)+(b-a)) := by
      change res x b - res x a = res x b - res x a + (res x b - res x a)
      rw [eq,sub_self,add_zero]
    let _ : Fact (0 < x) := ⟨by linarith⟩
    change 0 < b-a at d0
    change b-a ≤ 2 at d2
    have q := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := b-a) (y := b-a+(b-a)) ⟨d0,by linarith⟩ ⟨by linarith,by linarith⟩).mp ev
    linarith
  choose! s hs t ht ne val using pick
  let f (d : ℝ) : Finset (AddCircle x) := {s d,t d}
  have inj : Set.InjOn f ↑D := by
    intro d hd e he h
    obtain ⟨_,p,q⟩ := mem_filter.mp (show d ∈ D from hd)
    obtain ⟨_,r,u⟩ := mem_filter.mp (show e ∈ D from he)
    apply short_unique xl p q r u
    rw [← val d hd,← val e he]
    rcases pairing (c := s e) (d := t e) (ne d hd) h with ⟨a,b⟩|⟨a,b⟩
    · left; rw [a,b]
    right; rw [a,b,neg_sub]
  have sub : D.image f ⊆ R.powersetCard 2 := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨insert_subset (hs d hd) (singleton_subset_iff.mpr (ht d hd)),
      card_pair (ne d hd)⟩
  have bound := card_le_card sub
  rw [card_image_iff.mpr inj,card_powersetCard] at bound
  change 6 ≤ D.card at many
  have count : R.card = 4 := by
    by_contra h
    have l := Nat.choose_le_choose 2 (show R.card ≤ 3 by omega)
    have t : Nat.choose 3 2 = 3 := by decide
    omega
  have eq : D.image f = R.powersetCard 2 := by
    apply eq_of_subset_of_card_le sub
    rw [card_powersetCard,count,card_image_iff.mpr inj]
    exact many
  have info {a b : AddCircle x} (ha : a ∈ R) (hb : b ∈ R) (h : b - a ≠ 0) :
      ∃ z ∈ D, f z = {a,b} ∧ (b-a = res x z ∨ b-a = -res x z) := by
    have neq : a ≠ b := by intro e; apply h; rw [e,sub_self]
    have m : ({a,b} : Finset (AddCircle x)) ∈ R.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair neq⟩
    rw [← eq] at m
    obtain ⟨z,hz,ez⟩ := mem_image.mp m
    refine ⟨z,hz,ez,?_⟩
    rw [← val z hz]
    rcases pairing (c := a) (d := b) (ne z hz) ez with ⟨p,q⟩|⟨p,q⟩
    · left; rw [p,q]
    right; rw [p,q,neg_sub]
  refine ⟨count,?_⟩
  intro a ha b hb c hc d hd h e
  obtain ⟨z,hz,ez,pz⟩ := info ha hb e
  obtain ⟨w,hw,ew,pw⟩ := info hc hd (by rw [← h]; exact e)
  obtain ⟨_,z0,z2⟩ := mem_filter.mp hz
  obtain ⟨_,w0,w2⟩ := mem_filter.mp hw
  have zw := short_unique xl z0 z2 w0 w2 (by
    rw [h] at pz
    rcases pz with p|p <;> rcases pw with q|q <;> rw [p] at q
    · exact Or.inl q
    · exact Or.inr q
    · exact Or.inr (by rw [← q,neg_neg])
    · exact Or.inl (neg_inj.mp q))
  have pair : ({a,b} : Finset (AddCircle x)) = {c,d} := by rw [← ez,← ew,zw]
  exact pairing (show a ≠ b by intro t; apply e; rw [t,sub_self]) pair

end
end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem directed_mass {A : Finset ℝ} {x : ℝ} (xl : 4 ≤ x)
    (many : 6 ≤ (small A A).card) :
    let R := A.image (res x)
    12 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card := by
  intro R
  let T := small A A
  let P := T.image (res x)
  let N := T.image (fun d => -res x d)
  let D := (R ×ˢ R).image fun p => p.2 - p.1
  let _ : Fact (0 < x) := ⟨by linarith⟩
  have inj : Set.InjOn (res x) ↑T := by
    intro d hd e he eq
    obtain ⟨_,d0,d2⟩ := mem_filter.mp (show d ∈ T from hd)
    obtain ⟨_,e0,e2⟩ := mem_filter.mp (show e ∈ T from he)
    exact short_unique xl d0 d2 e0 e2 (Or.inl eq)
  have pi : P.card = T.card := card_image_iff.mpr inj
  have ni : N.card = T.card := card_image_iff.mpr
    (fun _ ha _ hb h => inj ha hb (neg_inj.mp h))
  have nz (d : ℝ) (hd : d ∈ T) : res x d ≠ 0 := by
    intro e
    obtain ⟨_,d0,d2⟩ := mem_filter.mp hd
    have q := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := x) (a := (0 : ℝ))
      (x := d) (y := 0) ⟨d0.le,by linarith⟩ ⟨le_rfl,by linarith⟩).mp e
    exact d0.ne' q
  have no : 0 ∉ P ∪ N := by
    intro h
    rcases mem_union.mp h with q|q
    · obtain ⟨d,hd,e⟩ := mem_image.mp q
      exact nz d hd e
    obtain ⟨d,hd,e⟩ := mem_image.mp q
    exact nz d hd (neg_eq_zero.mp e)
  have same : P ∩ N ⊆ {res x (x/2)} := by
    intro w hw
    obtain ⟨p,n⟩ := mem_inter.mp hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp p
    obtain ⟨e,he,eq⟩ := mem_image.mp n
    obtain ⟨_,d0,d2⟩ := mem_filter.mp hd
    obtain ⟨_,e0,e2⟩ := mem_filter.mp he
    change -res x e = res x d at eq
    have de := short_unique xl d0 d2 e0 e2 (Or.inr eq.symm)
    have t : res x (d+e) = res x x := by
      change res x d + res x e = (x : AddCircle x)
      rw [← eq,neg_add_cancel,AddCircle.coe_period]
    have q := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := d+e) (y := x) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩).mp t
    exact mem_singleton.mpr (congrArg (res x) (by linarith : d = x/2))
  have sub : insert 0 (P ∪ N) ⊆ D := by
    apply insert_subset
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (small A A).card by omega)
      obtain ⟨⟨b,a⟩,h,_⟩ := mem_image.mp (mem_filter.mp hd).1
      have ar : res x a ∈ R := mem_image_of_mem _ (mem_product.mp h).2
      exact mem_image.mpr ⟨(res x a,res x a),mem_product.mpr ⟨ar,ar⟩,sub_self _⟩
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨⟨b,a⟩,k,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
      obtain ⟨hb,ha⟩ := mem_product.mp k
      exact mem_image.mpr ⟨(res x a,res x b),mem_product.mpr
        ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩,rfl⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨⟨b,a⟩,k,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hb,ha⟩ := mem_product.mp k
    exact mem_image.mpr ⟨(res x b,res x a),mem_product.mpr
      ⟨mem_image_of_mem _ hb,mem_image_of_mem _ ha⟩,(neg_sub (res x b) (res x a)).symm⟩
  have q := card_le_card sub
  rw [card_insert_of_notMem no] at q
  have eq := card_union_add_card_inter P N
  have l := card_le_card same
  rw [card_singleton] at l
  change 6 ≤ T.card at many
  change 12 ≤ D.card
  omega

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem strict_mass {A : Finset ℝ} {x : ℝ} (xl : 4 < x)
    (many : 6 ≤ (small A A).card) :
    let R := A.image (res x)
    13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card := by
  intro R
  let T := small A A
  let P := T.image (res x)
  let N := T.image (fun d => -res x d)
  let D := (R ×ˢ R).image fun p => p.2 - p.1
  let _ : Fact (0 < x) := ⟨by linarith⟩
  have inj : Set.InjOn (res x) ↑T := by
    intro d hd e he eq
    obtain ⟨_,d0,d2⟩ := mem_filter.mp (show d ∈ T from hd)
    obtain ⟨_,e0,e2⟩ := mem_filter.mp (show e ∈ T from he)
    exact short_unique xl.le d0 d2 e0 e2 (Or.inl eq)
  have pi : P.card = T.card := card_image_iff.mpr inj
  have ni : N.card = T.card := card_image_iff.mpr
    (fun _ ha _ hb h => inj ha hb (neg_inj.mp h))
  have nz (d : ℝ) (hd : d ∈ T) : res x d ≠ 0 := by
    intro e
    obtain ⟨_,d0,d2⟩ := mem_filter.mp hd
    have q := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := x) (a := (0 : ℝ))
      (x := d) (y := 0) ⟨d0.le,by linarith⟩ ⟨le_rfl,by linarith⟩).mp e
    exact d0.ne' q
  have no : 0 ∉ P ∪ N := by
    intro h
    rcases mem_union.mp h with q|q
    · obtain ⟨d,hd,e⟩ := mem_image.mp q
      exact nz d hd e
    obtain ⟨d,hd,e⟩ := mem_image.mp q
    exact nz d hd (neg_eq_zero.mp e)
  have same : P ∩ N ⊆ (∅ : Finset (AddCircle x)) := by
    intro w hw
    obtain ⟨p,n⟩ := mem_inter.mp hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp p
    obtain ⟨e,he,eq⟩ := mem_image.mp n
    obtain ⟨_,d0,d2⟩ := mem_filter.mp hd
    obtain ⟨_,e0,e2⟩ := mem_filter.mp he
    change -res x e = res x d at eq
    have t : res x (d+e) = res x x := by
      change res x d + res x e = (x : AddCircle x)
      rw [← eq,neg_add_cancel,AddCircle.coe_period]
    have q := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := (0 : ℝ))
      (x := d+e) (y := x) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩).mp t
    exfalso
    linarith
  have sub : insert 0 (P ∪ N) ⊆ D := by
    apply insert_subset
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (small A A).card by omega)
      obtain ⟨⟨b,a⟩,h,_⟩ := mem_image.mp (mem_filter.mp hd).1
      have ar : res x a ∈ R := mem_image_of_mem _ (mem_product.mp h).2
      exact mem_image.mpr ⟨(res x a,res x a),mem_product.mpr ⟨ar,ar⟩,sub_self _⟩
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨⟨b,a⟩,k,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
      obtain ⟨hb,ha⟩ := mem_product.mp k
      exact mem_image.mpr ⟨(res x a,res x b),mem_product.mpr
        ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩,rfl⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨⟨b,a⟩,k,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hb,ha⟩ := mem_product.mp k
    exact mem_image.mpr ⟨(res x b,res x a),mem_product.mpr
      ⟨mem_image_of_mem _ hb,mem_image_of_mem _ ha⟩,(neg_sub (res x b) (res x a)).symm⟩
  have q := card_le_card sub
  rw [card_insert_of_notMem no] at q
  have eq := card_union_add_card_inter P N
  have l := card_le_card same
  rw [card_empty] at l
  change 6 ≤ T.card at many
  change 13 ≤ D.card
  omega

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem excess_budget {G : Type} [AddCommGroup G] [DecidableEq G] {R T : Finset G}
    (nr : R.card = 5) (nz : 0 ∉ T) :
    (∑ t ∈ T, ((R.filter fun a => a+t ∈ R).card - 1)) +
      ((R ×ˢ R).image fun p => p.2 - p.1).card ≤ 21 := by
  let W := R ×ˢ R
  let f : G × G → G := fun p => p.2 - p.1
  let D := W.image f
  let F := fun d => (W.filter fun p => f p = d).card
  have total : ∑ d ∈ D, F d = 25 := by
    have q := card_eq_sum_card_fiberwise
      (show Set.MapsTo f ↑W ↑D from fun _ m => mem_image_of_mem _ m)
    change W.card = ∑ d ∈ D, F d at q
    rw [← q]
    dsimp [W]
    rw [card_product,nr]
  have low : ∀ d ∈ D, 1 ≤ F d := by
    intro d hd
    obtain ⟨p,hp,e⟩ := mem_image.mp hd
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
  have mem (d : G) (h : 0 < F d) : d ∈ D := by
    obtain ⟨p,hp⟩ := card_pos.mp h
    exact mem_image.mpr ⟨p,mem_filter.mp hp⟩
  have rich (d : G) : (R.filter fun a => a+d ∈ R).card ≤ F d := by
    apply card_le_card_of_injOn (fun a => (a,a+d))
    · intro a ha
      obtain ⟨ar,ad⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ar,ad⟩,by change a+d-a = d; abel⟩
    intro a _ b _ h
    exact congrArg Prod.fst h
  have zero := rich 0
  have zfilter : (R.filter fun a => a+0 ∈ R) = R := by ext a; simp
  rw [zfilter,nr] at zero
  let E := fun d => F d - 1
  have all : (∑ d ∈ D, E d) + D.card = 25 := by
    calc
      _ = ∑ d ∈ D, (E d + 1) := by rw [sum_add_distrib]; simp
      _ = ∑ d ∈ D, F d := sum_congr rfl (fun d hd => Nat.sub_add_cancel (low d hd))
      _ = 25 := total
  have four : 4 ≤ E 0 := Nat.sub_le_sub_right zero 1
  have bound : (∑ t ∈ insert 0 T, E t) ≤ ∑ t ∈ D, E t := by
    apply le_of_le_of_eq (b := ∑ t ∈ D ∪ insert 0 T, E t)
    · exact sum_le_sum_of_subset subset_union_right
    symm
    apply sum_subset subset_union_left
    intro t _ h
    have eq : F t = 0 := by
      by_contra ne
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      exact h (mem_image.mpr ⟨p,mem_filter.mp hp⟩)
    exact congrArg (fun n : ℕ => n - 1) eq
  rw [sum_insert nz] at bound
  have sub : (∑ t ∈ T, ((R.filter fun a => a+t ∈ R).card - 1)) ≤ ∑ t ∈ T, E t :=
    sum_le_sum (fun d _ => Nat.sub_le_sub_right (rich d) 1)
  change (∑ t ∈ T, ((R.filter fun a => a+t ∈ R).card - 1)) + D.card ≤ 21
  omega

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem res_strict {x : ℝ} {M : Finset ℝ}
    (bound : ∀ y ∈ M, 0 < y ∧ y < x) :
    Set.InjOn (res x) ↑M ∧ ∀ y ∈ M, res x y ≠ 0 := by
  constructor
  · intro a ha b hb eq
    obtain ⟨a0,ax⟩ := bound a ha
    obtain ⟨b0,bx⟩ := bound b hb
    let _ : Fact (0 < x) := ⟨a0.trans ax⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := x) (a := (0 : ℝ))
      (x := a) (y := b) ⟨a0.le,by linarith⟩ ⟨b0.le,by linarith⟩).mp eq
  intro a ha eq
  obtain ⟨a0,ax⟩ := bound a ha
  let _ : Fact (0 < x) := ⟨a0.trans ax⟩
  exact a0.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := x) (a := (0 : ℝ))
    (x := a) (y := 0) ⟨a0.le,by linarith⟩ ⟨le_rfl,by linarith⟩).mp eq)

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem project_rich {G : Type} [AddCommGroup G] [DecidableEq G]
    {A : Finset ℝ} {u : ℝ → G} {b v : G} {y : ℝ}
    (one : ∀ a ∈ A, ∀ c ∈ A, u a = u c → a ≠ c → u a = b)
    (vn : v ≠ 0) (step : ∀ z : ℝ, u (z+y) = u z + v) :
    ((A.filter fun a => a+y ∈ A).image u).card =
      (A.filter fun a => a+y ∈ A).card := by
  apply card_image_iff.mpr
  intro a ha c hc e
  obtain ⟨aa,ay⟩ := mem_filter.mp ha
  obtain ⟨ca,cy⟩ := mem_filter.mp hc
  by_contra ne
  have left := one _ aa _ ca e ne
  have right := one _ ay _ cy (by rw [step,step,e]) (fun eq => ne (add_right_cancel eq))
  rw [step,left] at right
  exact vn (add_left_cancel (right.trans (add_zero _).symm))

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem all_signs {A B C : Finset ℝ} {x : ℝ}
    (nz : 0 ∉ C) (top : ∀ y ∈ C, |y| ≤ x)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a + y ∈ B).card)
    (many : 6 ≤ (small A B).card) :
    let U := A ∪ B
    let M := (C.image fun y => |y|).erase x
    6 ≤ (small U U).card ∧
    ∀ y ∈ M, 0 < y ∧ y < x ∧
      3 ≤ (U.filter fun a => a+y ∈ U).card ∧ 3 ≤ (U.filter fun a => a+(-y) ∈ U).card := by
  intro U M
  constructor
  · refine many.trans (card_le_card ?_)
    intro d hd
    obtain ⟨p,q⟩ := mem_filter.mp hd
    obtain ⟨⟨b,a⟩,ab,rfl⟩ := mem_image.mp p
    obtain ⟨hb,ha⟩ := mem_product.mp ab
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(b,a),mem_product.mpr
      ⟨mem_union_right _ hb,mem_union_left _ ha⟩,rfl⟩,q⟩
  intro y hy
  obtain ⟨ne,m⟩ := mem_erase.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp m
  have cn : c ≠ 0 := fun h => nz (h ▸ hc)
  have up : 3 ≤ (U.filter fun a => a+c ∈ U).card := by
    refine (rich c hc).trans (card_le_card ?_)
    intro a ha
    obtain ⟨p,q⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_union_left _ p,mem_union_right _ q⟩
  have dn : 3 ≤ (U.filter fun a => a+(-c) ∈ U).card := by
    apply up.trans
    apply card_le_card_of_injOn (fun a => a+c)
    · intro a ha
      obtain ⟨p,q⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨q,by change a+c + -c ∈ U; rw [add_neg_cancel_right]; exact p⟩
    intro a _ b _ h
    exact add_right_cancel h
  refine ⟨abs_pos.mpr cn,lt_of_le_of_ne (top c hc) ne,?_⟩
  rcases lt_or_gt_of_ne cn with h|h
  · rw [abs_of_neg h,neg_neg]
    exact ⟨dn,up⟩
  rw [abs_of_pos h]
  exact ⟨up,dn⟩

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem different {A B : Finset ℝ}
    (n : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7) :
    (∑ b ∈ B, b) - (∑ a ∈ A, a) ≠ 0 := by
  have ni := card_union_add_card_inter A B
  have l := card_sdiff_add_card_inter A B
  have r := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at r
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have sa := sum_sdiff (show A ∩ B ⊆ A from inter_subset_left) (f := fun z => z)
  have sb := sum_sdiff (show A ∩ B ⊆ B from inter_subset_right) (f := fun z => z)
  have ea : A \ (A ∩ B) = A \ B := by ext; simp
  have eb : B \ (A ∩ B) = B \ A := by ext; simp
  rw [ea,ha,sum_singleton] at sa
  rw [eb,hb,sum_singleton] at sb
  have am : a ∈ A \ B := by rw [ha]; simp
  have bm : b ∈ B \ A := by rw [hb]; simp
  intro eq
  have ab : a = b := by linarith
  exact (mem_sdiff.mp am).2 (ab.symm ▸ (mem_sdiff.mp bm).1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem magnitudes {A B C : Finset ℝ} {x : ℝ}
    (n : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y) (top : ∀ y ∈ C, |y| ≤ x) :
    4 ≤ (C.image fun y => |y|).card ∧ (x = 4 → 5 ≤ (C.image fun y => |y|).card) := by
  let P := C.filter fun y => 0 < y
  let N := C.filter fun y => ¬0 < y
  let M := C.image fun y => |y|
  have parts : P.card + N.card = C.card := card_filter_add_card_filter_not _
  have ps : P ⊆ M := by
    intro y h
    obtain ⟨hy,hp⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨y,hy,abs_of_pos hp⟩
  have ns : N.image Neg.neg ⊆ M := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    exact mem_image.mpr ⟨z,hz,abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) (fun e => nz (e ▸ hz)))⟩
  have nn : (N.image Neg.neg).card = N.card := card_image_of_injective N neg_injective
  have p := card_le_card ps
  have q := card_le_card ns
  change 4 ≤ M.card ∧ (x = 4 → 5 ≤ M.card)
  constructor
  · by_contra! h
    have ep := eq_of_subset_of_card_le ps (by omega)
    have en := eq_of_subset_of_card_le ns (by omega)
    have sz : (∑ y ∈ P, y) = -(∑ y ∈ N, y) := by
      rw [ep,← en,sum_image (neg_injective.injOn),sum_neg_distrib]
    have s : (∑ y ∈ P, y) + (∑ y ∈ N, y) = ∑ y ∈ C, y :=
      sum_filter_add_sum_filter_not _ _ _
    exact different n na nb (by linarith)
  intro eq
  have sub : P ⊆ {4} := by
    intro y h
    obtain ⟨hy,hp⟩ := mem_filter.mp h
    have t := top y hy
    rw [abs_of_pos hp] at t
    exact mem_singleton.mpr (by linarith [large y hy hp])
  have k := card_le_card sub
  rw [card_singleton] at k
  omega

end OMA.S_g_gasca_maeztu_7.Many
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem unique_tall {G : Type} [DecidableEq G] {U : Finset ℝ} {u : ℝ → G} {b : G}
    (nu : U.card = 8) (nr : (U.image u).card = 5)
    (big : 4 ≤ (U.filter fun a => u a = b).card) :
    ∀ a ∈ U, ∀ c ∈ U, u a = u c → a ≠ c → u a = b := by
  let S := U.filter fun a => ¬u a = b
  have parts : (U.filter fun a => u a = b).card + S.card = U.card :=
    card_filter_add_card_filter_not _
  have sub : U.image u ⊆ insert b (S.image u) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    apply mem_insert.mpr
    by_cases h : u a = b
    · exact Or.inl h
    exact Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩))
  have l := (card_le_card sub).trans (card_insert_le _ _)
  have r : (S.image u).card ≤ S.card := card_image_le
  have inj : Set.InjOn u ↑S := card_image_iff.mp (by omega)
  intro a ha c hc eq ne
  by_contra h
  exact ne (inj (mem_filter.mpr ⟨ha,h⟩) (mem_filter.mpr ⟨hc,eq ▸ h⟩) eq)

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

end OMA.S_g_gasca_maeztu_7.Audit
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem three_differences {G : Type} [AddCommGroup G] [DecidableEq G]
    {R T : Finset G} (nr : R.card = 3) (nt : T.card = 3) (nz : 0 ∉ T)
    (many : ∀ t ∈ T, 2 ≤ (R.filter fun a => a+t ∈ R).card) :
    let D := (R ×ˢ R).image fun p => p.2 - p.1
    D.card = 4 ∧ ∀ d ∈ D, ∀ e ∈ D, d-e ∈ D := by
  intro D
  let W := R ×ˢ R
  let f : G × G → G := fun p => p.2 - p.1
  let F := fun d => (W.filter fun p => f p = d).card
  have total : ∑ d ∈ D, F d = 9 := by
    have q := card_eq_sum_card_fiberwise
      (show Set.MapsTo f ↑W ↑D from fun _ m => mem_image_of_mem _ m)
    change W.card = ∑ d ∈ D, F d at q
    rw [← q]
    dsimp [W]
    rw [card_product,nr]
  have low : ∀ d ∈ D, 1 ≤ F d := by
    intro d hd
    obtain ⟨p,hp,e⟩ := mem_image.mp hd
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
  have mem (d : G) (h : 0 < F d) : d ∈ D := by
    obtain ⟨p,hp⟩ := card_pos.mp h
    exact mem_image.mpr ⟨p,mem_filter.mp hp⟩
  have rich (d : G) : (R.filter fun a => a+d ∈ R).card ≤ F d := by
    apply card_le_card_of_injOn (fun a => (a,a+d))
    · intro a ha
      obtain ⟨ar,ad⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ar,ad⟩,by change a+d-a = d; abel⟩
    intro a _ b _ h
    exact congrArg Prod.fst h
  have zero := rich 0
  have zfilter : (R.filter fun a => a+0 ∈ R) = R := by ext a; simp
  rw [zfilter,nr] at zero
  have sub : insert 0 T ⊆ D := insert_subset (mem _ (by omega : 0 < F 0))
    (fun d hd => mem d (lt_of_lt_of_le (by decide : 0 < 2) ((many d hd).trans (rich d))))
  have big : (∑ _t ∈ T, 2 : ℕ) ≤ ∑ d ∈ T, F d :=
    sum_le_sum (fun d hd => (many d hd).trans (rich d))
  rw [sum_const,smul_eq_mul,nt] at big
  have rest : (∑ _d ∈ D \ insert 0 T, 1 : ℕ) ≤ ∑ d ∈ D \ insert 0 T, F d :=
    sum_le_sum (fun d hd => low d (mem_sdiff.mp hd).1)
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub,card_insert_of_notMem nz,nt] at rest
  have splitSum := sum_sdiff sub (f := F)
  rw [total,sum_insert nz] at splitSum
  have eq : insert 0 T = D := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem nz,nt]
    omega)
  have starts (t : G) (ht : t ∈ D) : 2 ≤ (R.filter fun a => a+t ∈ R).card := by
    rw [← eq] at ht
    rcases mem_insert.mp ht with h|h
    · rw [h,zfilter,nr]
      decide
    exact many _ h
  refine ⟨by rw [← eq,card_insert_of_notMem nz,nt],?_⟩
  intro d hd e he
  let A := R.filter fun a => a+d ∈ R
  let B := R.filter fun a => a+e ∈ R
  have l : 2 ≤ A.card := starts d hd
  have r : 2 ≤ B.card := starts e he
  have u : (A ∪ B).card ≤ R.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have count := card_union_add_card_inter A B
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨p,q⟩ := mem_inter.mp hz
  exact mem_image.mpr ⟨(z+e,z+d),mem_product.mpr ⟨(mem_filter.mp q).2,(mem_filter.mp p).2⟩,
    by change z+d-(z+e) = d-e; abel⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem orbit_bound {G : Type} [AddCommGroup G] [DecidableEq G]
    {R T : Finset G} {a b r s : G}
    (nr : R.card = 3) (nt : T.card = 3) (nz : 0 ∉ T)
    (many : ∀ t ∈ T, 2 ≤ (R.filter fun z => z+t ∈ R).card)
    (hr : r ∈ (R ×ˢ R).image fun p => p.2 - p.1)
    (hs : s ∈ (R ×ˢ R).image fun p => p.2 - p.1)
    (ab : a-b = r+s) :
    let U := insert a (insert b R)
    ((U ×ˢ U).image fun p => p.2 - p.1).card ≤ 12 := by
  intro U
  let D := (R ×ˢ R).image fun p => p.2 - p.1
  obtain ⟨nd,cl⟩ := three_differences nr nt nz many
  change D.card = 4 at nd
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < R.card by omega)
  have zero : (0 : G) ∈ D :=
    mem_image.mpr ⟨(c,c),mem_product.mpr ⟨hc,hc⟩,sub_self _⟩
  have neg : b-a ∈ D := by
    have h := cl _ (cl _ zero _ hr) _ hs
    rw [show b-a = 0-r-s by rw [← neg_sub a b,ab]; abel]
    exact h
  have cover (x : G) (hx : x ∈ U) : x-c ∈ D ∨ x-a ∈ D := by
    rcases mem_insert.mp hx with h|h
    · right; rw [h,sub_self]; exact zero
    rcases mem_insert.mp h with h|h
    · right; rw [h]; exact neg
    exact Or.inl (mem_image.mpr ⟨(c,x),mem_product.mpr ⟨hc,h⟩,rfl⟩)
  let P := D.image fun d => a-c+d
  let N := D.image fun d => c-a+d
  have sub : ((U ×ˢ U).image fun p => p.2 - p.1) ⊆ D ∪ (P ∪ N) := by
    intro t ht
    obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    change y-x ∈ D ∪ (P ∪ N)
    rcases cover x hx with l|l <;> rcases cover y hy with h|h
    · apply mem_union_left
      rw [show y-x = y-c-(x-c) by abel]
      exact cl _ h _ l
    · apply mem_union_right
      apply mem_union_left
      exact mem_image.mpr ⟨_,cl _ h _ l,by abel⟩
    · apply mem_union_right
      apply mem_union_right
      exact mem_image.mpr ⟨_,cl _ h _ l,by abel⟩
    apply mem_union_left
    rw [show y-x = y-a-(x-a) by abel]
    exact cl _ h _ l
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_union_le P N
  have p : P.card ≤ D.card := card_image_le
  have q : N.card ≤ D.card := card_image_le
  omega

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def steps (U : Finset ℝ) (y : ℝ) := U.filter fun a => a+y ∈ U

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reverse_count (U : Finset ℝ) (y : ℝ) :
    (steps U (-y)).card = (steps U y).card := by
  have im : (steps U y).image (fun a => a+y) = steps U (-y) := by
    ext a
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hb,h⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨h,by rw [add_neg_cancel_right]; exact hb⟩
    intro h
    obtain ⟨ha,h⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨a + -y,mem_filter.mpr ⟨h,by rw [neg_add_cancel_right]; exact ha⟩,
      neg_add_cancel_right _ _⟩
  rw [← im,card_image_of_injective]
  exact fun _ _ e => add_right_cancel e

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem unique_step {U : Finset ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (np : U.card ≤ (steps U p).card + 1)
    (nq : U.card ≤ (steps U q).card + 1)
    (nu : 2 ≤ U.card) : p = q := by
  have ne := card_pos.mp (show 0 < U.card by omega)
  let a := U.max' ne
  let L := U.erase a
  have h : L.card + 1 = U.card := card_erase_add_one (max'_mem U ne)
  have full (z : ℝ) (hz : 0 < z) (n : U.card ≤ (steps U z).card + 1) :
      steps U z = L := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro t ht
    obtain ⟨u,v⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨?_,u⟩
    have : t+z ≤ a := le_max' _ _ v
    linarith
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < L.card by omega)
  let c := L.max' ⟨b,hb⟩
  have last (z : ℝ) (hz : 0 < z) (n : U.card ≤ (steps U z).card + 1) :
      c+z = a := by
    have hc : c ∈ steps U z := (full z hz n).symm ▸ max'_mem L _
    by_contra e
    have up : c+z ∈ L := mem_erase.mpr ⟨e,(mem_filter.mp hc).2⟩
    have : c+z ≤ c := le_max' L _ up
    linarith
  exact add_left_cancel ((last _ hp np).trans (last _ hq nq).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem endpoints {G : Type} [DecidableEq G] {U : Finset ℝ} (f : ℝ → G)
    {p : ℝ} (hp : 0 < p) (per : ∀ a, f (a+p) = f a) :
    (U.image f).card + (steps U p).card ≤ U.card ∧
    ((U.image f).card + (steps U p).card = U.card →
      ∀ a ∈ U, ∀ b ∈ U, f a = f b → a < b → a+p ∈ U) := by
  let K := steps U p
  let E := U \ K
  have sub : U.image f ⊆ E.image f := by
    intro t ht
    obtain ⟨a,ha,e⟩ := mem_image.mp ht
    let R := U.filter fun b => f b = t
    have ne : R.Nonempty := ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
    let b := R.max' ne
    have hb : b ∈ R := max'_mem R ne
    obtain ⟨bu,be⟩ := mem_filter.mp hb
    refine mem_image.mpr ⟨b,mem_sdiff.mpr ⟨bu,?_⟩,be⟩
    intro h
    have step : b+p ∈ R := mem_filter.mpr ⟨(mem_filter.mp h).2,(per _).trans be⟩
    have le : b+p ≤ b := le_max' R _ step
    linarith
  have k : K ⊆ U := filter_subset _ _
  have n := card_le_card k
  have e : E.card = U.card - K.card := card_sdiff_of_subset k
  have j := card_le_card sub
  have m : (E.image f).card ≤ E.card := card_image_le
  change (U.image f).card + K.card ≤ U.card ∧ ((U.image f).card + K.card = U.card → _)
  refine ⟨by omega,?_⟩
  intro eq a ha b hb ab lt
  by_contra miss
  have inj : Set.InjOn f ↑E := card_image_iff.mp (by omega)
  have ae : a ∈ E := mem_sdiff.mpr ⟨ha,fun h => miss (mem_filter.mp h).2⟩
  let R := U.filter fun c => f c = f a
  have ne : R.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let c := R.max' ne
  have hc : c ∈ R := max'_mem R ne
  obtain ⟨cu,ce⟩ := mem_filter.mp hc
  have ec : c ∈ E := by
    refine mem_sdiff.mpr ⟨cu,?_⟩
    intro h
    have step : c+p ∈ R := mem_filter.mpr ⟨(mem_filter.mp h).2,(per _).trans ce⟩
    have le : c+p ≤ c := le_max' R _ step
    linarith
  have ac := inj ec ae ce
  have bc : b ≤ c := le_max' R _ (mem_filter.mpr ⟨hb,ab.symm⟩)
  linarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem top {U : Finset ℝ} {p : ℝ} (hp : 0 < p) :
    (U.image (res p)).card + (steps U p).card ≤ U.card :=
  (endpoints (U := U) (res p) hp (fun _ => AddCircle.coe_add_period _ _)).1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem backwards_endpoints {G : Type} [DecidableEq G] {U : Finset ℝ} (f : ℝ → G)
    {p : ℝ} (hp : 0 < p) (per : ∀ a, f (a+p) = f a)
    (eq : (U.image f).card + (steps U p).card = U.card) :
    ∀ a ∈ U, ∀ b ∈ U, f a = f b → a < b → b-p ∈ U := by
  intro a ha b hb ab lt
  let V := U.image Neg.neg
  let g : ℝ → G := fun z => f (-z)
  have v : V.card = U.card := card_image_of_injective U neg_injective
  have gv : V.image g = U.image f := by
    dsimp [V,g]
    rw [image_image]
    exact image_congr (fun z _ => congrArg f (neg_neg z))
  have cnt : (steps V p).card = (steps U p).card := by
    rw [← reverse_count U p]
    have im : steps V p = (steps U (-p)).image Neg.neg := by
      ext t
      constructor
      · intro h
        obtain ⟨l,r⟩ := mem_filter.mp h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp l
        obtain ⟨w,hw,e⟩ := mem_image.mp r
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [show z + -p = w by linarith]; exact hw⟩,rfl⟩
      intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨l,r⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem _ l,mem_image.mpr ⟨z + -p,r,by abel⟩⟩
    rw [im,card_image_of_injective _ neg_injective]
  have gp : ∀ z, g (z+p) = g z := by
    intro z
    exact (per (-(z+p))).symm.trans (by rw [show -(z+p)+p = -z by abel])
  have k := (endpoints (U := V) g hp gp).2 (by rw [gv,cnt,v]; exact eq)
    (-b) (mem_image_of_mem _ hb) (-a) (mem_image_of_mem _ ha)
    (by simpa [g] using ab.symm) (by linarith)
  obtain ⟨t,ht,et⟩ := mem_image.mp k
  rwa [show b-p = t by linarith]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem shave {U : Finset ℝ} {p y : ℝ}
    (hp : 0 < p) (hy : 0 < y) (yp : y ≠ p) (yz : res p y = 0)
    (eq : (U.image (res p)).card + (steps U p).card = U.card) :
    p < y ∧ (steps U y).card ≤ (steps (steps U p) (y-p)).card := by
  have gt : p < y := by
    by_contra! h
    have ne := (res_strict (M := {y}) (x := p) (by
      intro t ht
      rw [mem_singleton.mp ht]
      exact ⟨hy,h.lt_of_ne yp⟩)).2 y (mem_singleton_self _)
    exact ne yz
  refine ⟨gt,card_le_card ?_⟩
  intro a ha
  obtain ⟨aU,bU⟩ := mem_filter.mp ha
  have per : ∀ z, res p (z+p) = res p z := fun _ => AddCircle.coe_add_period _ _
  have ab : res p a = res p (a+y) := by
    change res p a = res p a + res p y
    rw [yz,add_zero]
  have f := (endpoints (res p) hp per).2 eq a aU _ bU ab (by linarith)
  have r := backwards_endpoints (res p) hp per eq a aU _ bU ab (by linarith)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨aU,f⟩,mem_filter.mpr ⟨?_,?_⟩⟩
  · rw [← add_sub_assoc]
    exact r
  rw [show a+(y-p)+p = a+y by abel]
  exact bU

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem cross_extreme {A B : Finset ℝ} {d : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ B, |b-a| ≤ d) :
    ((A ×ˢ B).filter fun ab => |ab.2-ab.1| = d).card ≤ 2 := by
  let W := A ×ˢ B
  let P := W.filter fun ab => ab.2-ab.1 = d
  let N := W.filter fun ab => ab.2-ab.1 = -d
  have sub : (W.filter fun ab => |ab.2-ab.1| = d) ⊆ P ∪ N := by
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    by_cases l : 0 ≤ z.2-z.1
    · rw [abs_of_nonneg l] at e
      exact mem_union_left _ (mem_filter.mpr ⟨m,e⟩)
    rw [abs_of_neg (lt_of_not_ge l)] at e
    exact mem_union_right _ (mem_filter.mpr ⟨m,by linarith⟩)
  have p : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨u,s⟩ := mem_filter.mp ha
    obtain ⟨v,t⟩ := mem_filter.mp hb
    obtain ⟨i,j⟩ := mem_product.mp u
    obtain ⟨k,l⟩ := mem_product.mp v
    have m := (abs_le.mp (h _ i _ l)).2
    have n := (abs_le.mp (h _ k _ j)).2
    exact Prod.ext (by linarith) (by linarith)
  have n : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨u,s⟩ := mem_filter.mp ha
    obtain ⟨v,t⟩ := mem_filter.mp hb
    obtain ⟨i,j⟩ := mem_product.mp u
    obtain ⟨k,l⟩ := mem_product.mp v
    have m := (abs_le.mp (h _ i _ l)).1
    have n := (abs_le.mp (h _ k _ j)).1
    exact Prod.ext (by linarith) (by linarith)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem cross_limit {U M A B : Finset ℝ}
    (size : A.card + B.card ≤ 6)
    (rich : ∀ y ∈ M, 0 < y ∧ 3 ≤ (steps U y).card)
    (cross : ∀ y ∈ M, ∀ a ∈ steps U y, (a ∈ A ∧ a+y ∈ B) ∨ (a ∈ B ∧ a+y ∈ A))
    (dis : Disjoint A B) :
    M.card ≤ 2 := by
  by_contra! bad
  let W := A ×ˢ B
  let f : ℝ × ℝ → ℝ := fun z => |z.2-z.1|
  let F := fun y => (W.filter fun z => f z = y).card
  have low (y : ℝ) (hy : y ∈ M) : 3 ≤ F y := by
    obtain ⟨yp,n⟩ := rich y hy
    refine n.trans ?_
    apply card_le_card_of_injOn (fun a => if a ∈ A then (a,a+y) else (a+y,a))
    · intro a ha
      dsimp only
      rcases cross y hy a ha with ⟨i,j⟩|⟨i,j⟩
      · rw [if_pos i]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨i,j⟩,by simp [f,abs_of_pos yp]⟩
      rw [if_neg (disjoint_right.mp dis i)]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨j,i⟩,by
        change |a-(a+y)| = y
        rw [show a-(a+y) = -y by abel,abs_neg,abs_of_pos yp]⟩
    intro a _ b _ eq
    dsimp only at eq
    split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> obtain ⟨s,t⟩ := eq <;>
      linarith
  have high : W.card ≤ 9 := by
    rw [show W = A ×ˢ B from rfl,card_product]
    have le : A.card ≤ 6 := by omega
    interval_cases A.card <;> omega
  let V := W.filter fun z => f z ∈ M
  have tot : V.card = ∑ y ∈ M, F y := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo f ↑V ↑M from
      fun _ m => (mem_filter.mp m).2)]
    refine sum_congr rfl ?_
    intro y hy
    have eq : (V.filter fun z => f z = y) = W.filter fun z => f z = y := by
      ext z
      simp only [V,mem_filter]
      grind
    rw [eq]
  have mass : (∑ _y ∈ M, 3 : ℕ) ≤ ∑ y ∈ M, F y := sum_le_sum low
  rw [sum_const,smul_eq_mul,← tot] at mass
  have eq := eq_of_subset_of_card_le (show V ⊆ W from filter_subset _ _) (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < V.card by omega)
  let D := W.image f
  have ne : D.Nonempty := ⟨f z,mem_image_of_mem _ (mem_filter.mp hz).1⟩
  let d := D.max' ne
  have dm : d ∈ M := by
    obtain ⟨w,hw,e⟩ := mem_image.mp (max'_mem D ne)
    rw [← eq] at hw
    change D.max' ne ∈ M
    rw [← e]
    exact (mem_filter.mp hw).2
  have small : F d ≤ 2 := cross_extreme (fun a ha b hb =>
    le_max' D _ (mem_image_of_mem f (show (a,b) ∈ W from mem_product.mpr ⟨ha,hb⟩)))
  exact (by omega : ¬3 ≤ 2) ((low _ dm).trans small)

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def fibre {G : Type} [DecidableEq G] (U : Finset ℝ) (f : ℝ → G) (r : G) :=
  U.filter fun a => f a = r

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem fibre_disjoint {G : Type} [DecidableEq G] {U : Finset ℝ} {f : ℝ → G} {r s : G}
    (ne : r ≠ s) : Disjoint (fibre U f r) (fibre U f s) := by
  exact disjoint_left.mpr fun _ ha hb => ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem pair_size {G : Type} [DecidableEq G] {U : Finset ℝ} {f : ℝ → G} {r s : G}
    (nu : U.card = 8) (nr : (U.image f).card = 4) (ne : r ≠ s) :
    (fibre U f r).card + (fibre U f s).card ≤ 6 ∧
    ((fibre U f r).card + (fibre U f s).card = 6 →
      ∀ t, 2 ≤ (fibre U f t).card → t = r ∨ t = s) := by
  let A := fibre U f r
  let B := fibre U f s
  let W := U \ (A ∪ B)
  have ab : (A ∪ B).card = A.card + B.card := card_union_of_disjoint (fibre_disjoint ne)
  have sub : A ∪ B ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have total : W.card + (A ∪ B).card = U.card := card_sdiff_add_card_eq_card sub
  have cover : U.image f ⊆ insert r (insert s (W.image f)) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    simp only [mem_insert]
    by_cases h : f a = r
    · exact Or.inl h
    by_cases k : f a = s
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨ha,by simp [A,B,fibre,h,k]⟩)))
  have b := card_le_card cover
  have c := card_insert_le r (insert s (W.image f))
  have d := card_insert_le s (W.image f)
  have e : (W.image f).card ≤ W.card := card_image_le
  change A.card + B.card ≤ 6 ∧ (A.card + B.card = 6 → _)
  refine ⟨by omega,?_⟩
  intro eq t ht
  by_contra! bad
  have inj : Set.InjOn f ↑W := card_image_iff.mp (by omega)
  have tw : fibre U f t ⊆ W := by
    intro a ha
    obtain ⟨u,v⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨u,by simp [A,B,fibre,v,bad.1,bad.2]⟩
  have : (fibre U f t).card ≤ 1 := card_le_one.mpr (fun _ ha _ hb =>
    inj (tw ha) (tw hb) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem hit_tall {G : Type} [DecidableEq G] {U : Finset ℝ} {f : ℝ → G} {r : G}
    {p : ℝ} (hp : 0 < p) (per : ∀ a, f (a+p) = f a)
    (eq : (U.image f).card + (steps U p).card = U.card)
    (big : 2 ≤ (fibre U f r).card) : r ∈ (steps U p).image f := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp big
  obtain ⟨u,s⟩ := mem_filter.mp ha
  obtain ⟨v,t⟩ := mem_filter.mp hb
  have hi := (endpoints f hp per).2 eq
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨u,hi a u b v (s.trans t.symm) lt⟩,s⟩
  exact mem_image.mpr ⟨b,mem_filter.mpr ⟨v,hi b v a u (t.trans s.symm) lt⟩,t⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem antipode {p y : ℝ} (nz : res p y ≠ 0) (h : res p y = -res p y) :
    res p y = res p (p/2) := by
  have e : ((↑(y+y) : AddCircle p)) = 0 := eq_neg_iff_add_eq_zero.mp h
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := p)).mp e
  rw [zsmul_eq_mul] at hk
  rcases show (∃ m : ℤ, k = m+m) ∨ ∃ m : ℤ, k = m+m+1 from by
    by_cases a : k % 2 = 0
    · exact Or.inl ⟨k/2,by omega⟩
    exact Or.inr ⟨k/2,by omega⟩ with ⟨m,rfl⟩|⟨m,rfl⟩
  · exfalso
    apply nz
    apply (AddCircle.coe_eq_zero_iff (p := p)).mpr
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul]
    push_cast at hk
    linarith
  apply sub_eq_zero.mp
  change res p (y-p/2) = 0
  apply (AddCircle.coe_eq_zero_iff (p := p)).mpr
  refine ⟨m,?_⟩
  rw [zsmul_eq_mul]
  push_cast at hk
  linarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem cross_tall {U A : Finset ℝ} {y : ℝ}
    (rich : 3 ≤ (steps U y).card)
    (hit : ∀ a ∈ steps U y, a ∈ A ∨ a+y ∈ A) : 2 ≤ A.card := by
  have sub : steps U y ⊆ A ∪ A.image (fun z => z-y) := by
    intro a ha
    rcases hit a ha with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨a+y,h,add_sub_cancel_right _ _⟩)
  have q := (card_le_card sub).trans (card_union_le _ _)
  have m : (A.image fun z => z-y).card ≤ A.card := card_image_le
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem shift (p a y : ℝ) : res p (a+y) - res p a = res p y := by
  change res p a + res p y - res p a = res p y
  abel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem cross_fibres {U : Finset ℝ} {p y : ℝ}
    (nu : U.card = 8) (nr : (U.image (res p)).card = 4) (pl : 4 ≤ p)
    (many : 6 ≤ (small U U).card) (rich : 3 ≤ (steps U y).card)
    (nz : res p y ≠ 0) :
    ∃ r s, r ≠ s ∧ s-r = res p y ∧
      2 ≤ (fibre U (res p) r).card ∧ 2 ≤ (fibre U (res p) s).card ∧
      (res p y ≠ -res p y → (fibre U (res p) r).card + (fibre U (res p) s).card = 6) ∧
      ∀ a ∈ steps U y, (res p a = r ∧ res p (a+y) = s) ∨
        (res p a = s ∧ res p (a+y) = r) := by
  have unique := (classify pl nr.le many).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (steps U y).card by omega)
  obtain ⟨u,v⟩ := mem_filter.mp ha
  let r := res p a
  let s := res p (a+y)
  have sr : s-r = res p y := shift p a y
  have ne : r ≠ s := fun e => nz (by rw [← sr,e,sub_self])
  let A := fibre U (res p) r
  let B := fibre U (res p) s
  have pair : ∀ b ∈ steps U y, (res p b = r ∧ res p (b+y) = s) ∨
      (res p b = s ∧ res p (b+y) = r) := by
    intro b hb
    obtain ⟨c,d⟩ := mem_filter.mp hb
    exact unique _ (mem_image_of_mem _ c) _ (mem_image_of_mem _ d)
      _ (mem_image_of_mem _ u) _ (mem_image_of_mem _ v) ((shift _ _ _).trans sr.symm)
      (by rw [shift]; exact nz)
  refine ⟨r,s,ne,sr,cross_tall rich ?_,cross_tall rich ?_,?_,pair⟩
  · intro b hb
    obtain ⟨c,d⟩ := mem_filter.mp hb
    rcases pair b hb with h|h
    · exact Or.inl (mem_filter.mpr ⟨c,h.1⟩)
    exact Or.inr (mem_filter.mpr ⟨d,h.2⟩)
  · intro b hb
    obtain ⟨c,d⟩ := mem_filter.mp hb
    rcases pair b hb with h|h
    · exact Or.inr (mem_filter.mpr ⟨d,h.2⟩)
    exact Or.inl (mem_filter.mpr ⟨c,h.1⟩)
  intro ordinary
  have fixed (b : ℝ) (hb : b ∈ steps U y) : res p b = r ∧ res p (b+y) = s := by
    rcases pair b hb with h|⟨h,k⟩
    · exact h
    exfalso
    apply ordinary
    calc
      res p y = res p (b+y) - res p b := (shift _ _ _).symm
      _ = r-s := by rw [h,k]
      _ = -res p y := by rw [← sr,neg_sub]
  have m : 3 ≤ A.card := rich.trans (card_le_card (fun b hb =>
    mem_filter.mpr ⟨(mem_filter.mp hb).1,(fixed b hb).1⟩))
  have n : 3 ≤ B.card := by
    refine rich.trans ?_
    apply card_le_card_of_injOn (fun b => b+y)
    · exact fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).2,(fixed b hb).2⟩
    exact fun _ _ _ _ e => add_right_cancel e
  exact le_antisymm (pair_size nu nr ne).1 (add_le_add m n)

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem concentration {U M : Finset ℝ} {p : ℝ}
    (nu : U.card = 8) (nr : (U.image (res p)).card = 4) (pl : 4 ≤ p)
    (many : 6 ≤ (small U U).card)
    (rich : ∀ y ∈ M, 0 < y ∧ 3 ≤ (steps U y).card ∧ res p y ≠ 0)
    (nm : M.Nonempty) :
    M.card ≤ 2 ∧ ∃ r s, r ≠ s ∧ 2 ≤ (fibre U (res p) r).card ∧
      2 ≤ (fibre U (res p) s).card := by
  have pick : ∃ y ∈ M, res p y ≠ -res p y ∨ ∀ z ∈ M, res p z = -res p z := by
    by_cases h : ∃ z ∈ M, res p z ≠ -res p z
    · obtain ⟨y,hy,e⟩ := h
      exact ⟨y,hy,Or.inl e⟩
    push Not at h
    obtain ⟨y,hy⟩ := nm
    exact ⟨y,hy,Or.inr h⟩
  obtain ⟨y,hy,reg⟩ := pick
  have data (z : ℝ) (hz : z ∈ M) :=
    cross_fibres nu nr pl many (rich z hz).2.1 (rich z hz).2.2
  obtain ⟨r,s,ne,sr,hr,hs,big,_⟩ := data y hy
  let A := fibre U (res p) r
  let B := fibre U (res p) s
  obtain ⟨size,only⟩ := pair_size nu nr ne
  refine ⟨cross_limit (A := A) (B := B) size (U := U)
    (fun z hz => ⟨(rich z hz).1,(rich z hz).2.1⟩) ?_ (fibre_disjoint ne),r,s,ne,hr,hs⟩
  intro z hz a ha
  obtain ⟨c,d⟩ := mem_filter.mp ha
  have pair : (res p a = r ∧ res p (a+z) = s) ∨ (res p a = s ∧ res p (a+z) = r) := by
    rcases reg with h|h
    · obtain ⟨u,v,uv,_,hu,hv,_,edges⟩ := data z hz
      have ru := only (big h) _ hu
      have rv := only (big h) _ hv
      have e := edges a ha
      grind
    have ze := (antipode (rich z hz).2.2 (h z hz)).trans
      (antipode (rich y hy).2.2 (h y hy)).symm
    have rm : r ∈ U.image (res p) := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (fibre U (res p) r).card by omega)
      exact mem_image.mpr ⟨b,mem_filter.mp hb⟩
    have sm : s ∈ U.image (res p) := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (fibre U (res p) s).card by omega)
      exact mem_image.mpr ⟨b,mem_filter.mp hb⟩
    exact (classify pl nr.le many).2 _ (mem_image_of_mem _ c) _ (mem_image_of_mem _ d)
      _ rm _ sm ((shift _ _ _).trans (ze.trans sr.symm))
      (by rw [shift]; exact (rich z hz).2.2)
  rcases pair with h|h
  · exact Or.inl ⟨mem_filter.mpr ⟨c,h.1⟩,mem_filter.mpr ⟨d,h.2⟩⟩
  exact Or.inr ⟨mem_filter.mpr ⟨c,h.1⟩,mem_filter.mpr ⟨d,h.2⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem at_most_three {U M : Finset ℝ} {p : ℝ}
    (nu : U.card = 8) (pl : 4 ≤ p) (many : 6 ≤ (small U U).card)
    (rich : ∀ y ∈ M, 0 < y ∧ 3 ≤ (steps U y).card) (nm : 4 ≤ M.card) :
    (steps U p).card ≤ 3 := by
  by_contra! bad
  have hp : 0 < p := by linarith
  have n := top (U := U) hp
  have nr := (classify pl (show (U.image (res p)).card ≤ 4 by omega) many).1
  have eq : (U.image (res p)).card + (steps U p).card = U.card := by omega
  let L := M.erase p
  let Z := L.filter fun y => res p y = 0
  let N := L.filter fun y => ¬res p y = 0
  have nL : 3 ≤ L.card := by
    dsimp [L]
    rw [card_erase_eq_ite]
    split <;> omega
  have parts : Z.card + N.card = L.card := card_filter_add_card_filter_not _
  have long (y : ℝ) (hy : y ∈ Z) :
      p < y ∧ 3 ≤ (steps (steps U p) (y-p)).card := by
    obtain ⟨m,e⟩ := mem_filter.mp hy
    obtain ⟨ne,t⟩ := mem_erase.mp m
    obtain ⟨yp,r⟩ := rich y t
    obtain ⟨q,b⟩ := shave hp yp ne e eq
    exact ⟨q,r.trans b⟩
  have one : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨h,i⟩ := long y hy
    obtain ⟨j,k⟩ := long z hz
    have eq' := (unique_step (U := steps U p) (sub_pos.mpr h)
      (sub_pos.mpr j) (by omega) (by omega) (by omega))
    linarith
  have data (y : ℝ) (hy : y ∈ N) : 0 < y ∧ 3 ≤ (steps U y).card ∧ res p y ≠ 0 := by
    obtain ⟨m,e⟩ := mem_filter.mp hy
    obtain ⟨a,b⟩ := rich y (mem_erase.mp m).2
    exact ⟨a,b,e⟩
  obtain ⟨nn,r,s,ne,hr,hs⟩ := concentration nu nr pl many data
    (card_pos.mp (show 0 < N.card by omega))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨gt,cnt⟩ := long y hy
  have hit {c : AddCircle p} (h : 2 ≤ (fibre U (res p) c).card) := hit_tall hp (fun _ => AddCircle.coe_add_period _ _) eq h
  have sub : ({r,s} : Finset (AddCircle p)) ⊆ (steps U p).image (res p) :=
    insert_subset (hit hr) (singleton_subset_iff.mpr (hit hs))
  have low := card_le_card sub
  rw [card_pair ne] at low
  have per : ∀ a, res p (a+(y-p)) = res p a := by
    intro a
    change res p a + (res p y - (p : AddCircle p)) = res p a
    rw [(mem_filter.mp hy).2,AddCircle.coe_period,sub_zero,add_zero]
  have upper := (endpoints (U := steps U p) (res p) (sub_pos.mpr gt) per).1
  omega

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

variable {G : Type} [AddCommGroup G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def box (t h : G) (L : ℤ) (v : G) : Prop :=
  ∃ i j : ℤ, -L ≤ i ∧ i ≤ L ∧ v = i • t + j • h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem box_sum {t h a b : G} {L : ℤ} (ha : box t h L a) (hb : box t h L b) :
    box t h (2*L) (a+b) := by
  obtain ⟨i,j,l,r,h1⟩ := ha
  obtain ⟨u,v,m,s,h2⟩ := hb
  exact ⟨i+u,j+v,by omega,by omega,by rw [h1,h2,add_smul,add_smul]; abel⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem box_difference {t h a b c : G} {L : ℤ}
    (ha : ∃ i j : ℤ, 0 ≤ i ∧ i ≤ L ∧ a = c + i • t + j • h)
    (hb : ∃ i j : ℤ, 0 ≤ i ∧ i ≤ L ∧ b = c + i • t + j • h) :
    box t h L (a-b) := by
  obtain ⟨i,j,l,r,h1⟩ := ha
  obtain ⟨u,v,m,s,h2⟩ := hb
  exact ⟨i-u,j-v,by omega,by omega,by rw [h1,h2,sub_smul,sub_smul]; abel⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem box_size {D : Finset G} {t h : G} {L : ℤ}
    (kind : (L = 2 ∧ h = 0) ∨ (L = 1 ∧ h+h = 0))
    (sub : ∀ z ∈ D, box t h (2*L) z) : D.card ≤ 10 := by
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,hh⟩
  · let I : Finset ℤ := Icc (-4) 4
    have cover : D ⊆ I.image (fun i => i • t) := by
      intro z hz
      obtain ⟨i,j,a,b,e⟩ := sub z hz
      exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega,by omega⟩,by simpa using e.symm⟩
    exact ((card_le_card cover).trans card_image_le).trans (by dsimp [I]; decide)
  let I : Finset ℤ := Icc (-2) 2
  let J : Finset ℤ := Icc 0 1
  have cover : D ⊆ (I ×ˢ J).image (fun ij => ij.1 • t + ij.2 • h) := by
    intro z hz
    obtain ⟨i,j,a,b,e⟩ := sub z hz
    have eq : j • h = (j%2) • h := by
      calc
        j • h = (j%2 + j/2*2) • h := by rw [show j%2 + j/2*2 = j by omega]
        _ = (j%2) • h := by rw [add_smul,mul_smul,two_zsmul,hh,smul_zero,add_zero]
    rw [eq] at e
    exact mem_image.mpr ⟨(i,j%2),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,e.symm⟩
  exact ((card_le_card cover).trans card_image_le).trans (by rw [card_product]; dsimp [I,J]; decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def shape (R : Finset G) : Prop :=
  ∃ c t h : G, ∃ L : ℤ, ((L = 2 ∧ h = 0) ∨ (L = 1 ∧ h+h = 0)) ∧
    ∀ a ∈ R, ∃ i j : ℤ, 0 ≤ i ∧ i ≤ L ∧ a = c + i • t + j • h

variable [DecidableEq G]

omit [AddCommGroup G] in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem pair_extra {R : Finset G} {a b : G}
    (n : R.card ≤ 3) (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b) :
    ∃ c : G, ∀ u ∈ R, u = a ∨ u = b ∨ u = c := by
  have sub : ({a,b} : Finset G) ⊆ R := insert_subset ha (singleton_subset_iff.mpr hb)
  have one : (R \ {a,b}).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,card_pair ne]
    omega
  by_cases h : (R \ {a,b}).Nonempty
  · obtain ⟨c,hc⟩ := h
    refine ⟨c,?_⟩
    intro u hu
    by_cases m : u ∈ ({a,b} : Finset G)
    · simp only [mem_insert,mem_singleton] at m
      grind
    exact Or.inr (Or.inr (card_le_one.mp one _ (mem_sdiff.mpr ⟨hu,m⟩) _ hc))
  refine ⟨a,?_⟩
  intro u hu
  have m : u ∈ ({a,b} : Finset G) := by
    by_contra e
    exact h ⟨u,mem_sdiff.mpr ⟨hu,e⟩⟩
  simp only [mem_insert,mem_singleton] at m
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem short_shape {R : Finset G} (n : R.card ≤ 2) : shape R := by
  have cover : ∃ a b : G, ∀ u ∈ R, u = a ∨ u = b := by
    by_cases e : R.Nonempty
    · obtain ⟨a,ha⟩ := e
      have q : (R.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
      by_cases v : (R.erase a).Nonempty
      · obtain ⟨b,hb⟩ := v
        exact ⟨a,b,fun u hu => or_iff_not_imp_left.mpr (fun h =>
          card_le_one.mp q _ (mem_erase.mpr ⟨h,hu⟩) _ hb)⟩
      exact ⟨a,a,fun u hu => Or.inl (by
        by_contra h
        exact v ⟨u,mem_erase.mpr ⟨h,hu⟩⟩)⟩
    exact ⟨0,0,fun u hu => (e ⟨u,hu⟩).elim⟩
  obtain ⟨a,b,c⟩ := cover
  refine ⟨a,b-a,0,2,Or.inl ⟨rfl,rfl⟩,?_⟩
  intro u hu
  rcases c u hu with e|e
  · exact ⟨0,0,by decide,by decide,by simp [e]⟩
  exact ⟨1,0,by decide,by decide,by simp [e]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem chain_shape {R : Finset G} {a t : G} (n : R.card = 3)
    (ha : a ∈ R) (hb : a+t ∈ R) (hc : a+t+t ∈ R) (tn : t ≠ 0) : shape R := by
  have ne (x : G) : x ≠ x+t := by intro eq; exact tn (add_left_cancel (by rw [add_zero]; exact eq.symm : x+t=x+0))
  by_cases e : a+t+t = a
  · obtain ⟨c,h⟩ := pair_extra n.le ha hb (ne a)
    have hh : t+t = 0 := add_left_cancel (by rw [← add_assoc,e,add_zero] : a+(t+t)=a+0)
    refine ⟨a,c-a,t,1,Or.inr ⟨rfl,hh⟩,?_⟩
    intro u hu
    rcases h u hu with g|g|g
    · exact ⟨0,0,by decide,by decide,by simp [g]⟩
    · exact ⟨0,1,by decide,by decide,by simp [g]⟩
    exact ⟨1,0,by decide,by decide,by simp [g]⟩
  have sub : ({a,a+t,a+t+t} : Finset G) ⊆ R :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have eq := eq_of_subset_of_card_le sub (by
    have h : a ∉ ({a+t,a+t+t} : Finset G) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ne a,Ne.symm e⟩
    rw [card_insert_of_notMem h,card_pair (ne (a+t)),n])
  refine ⟨a,t,0,2,Or.inl ⟨rfl,rfl⟩,?_⟩
  intro u hu
  rw [← eq] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with g|g|g
  · exact ⟨0,0,by decide,by decide,by simp [g]⟩
  · exact ⟨1,0,by decide,by decide,by simp [g]⟩
  exact ⟨2,0,by decide,by decide,by rw [two_zsmul]; simp [g,add_assoc]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem three_shape {R : Finset G} {t : G} (n : R.card = 3) (tn : t ≠ 0)
    (many : 2 ≤ (R.filter fun a => a+t ∈ R).card) : shape R := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
  obtain ⟨i,j⟩ := mem_filter.mp ha
  obtain ⟨k,l⟩ := mem_filter.mp hb
  have ne (x : G) : x ≠ x+t := by intro eq; exact tn (add_left_cancel (by rw [add_zero]; exact eq.symm : x+t=x+0))
  by_cases e : a+t = b
  · exact chain_shape n i j (by rw [e]; exact l) tn
  by_cases f : b+t = a
  · exact chain_shape n k l (by rw [f]; exact j) tn
  have sub : ({a,a+t,b,b+t} : Finset G) ⊆ R :=
    insert_subset i (insert_subset j (insert_subset k (singleton_subset_iff.mpr l)))
  have z := card_le_card sub
  have m : a ∉ ({a+t,b,b+t} : Finset G) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne a,ab,Ne.symm f⟩
  have o : a+t ∉ ({b,b+t} : Finset G) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨e,fun x => ab (add_right_cancel x)⟩
  rw [card_insert_of_notMem m,card_insert_of_notMem o,card_pair (ne b),n] at z
  omega

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def dist (R : Finset G) := (R ×ˢ R).image fun p => p.2 - p.1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem diff {R : Finset G} {a b : G} (ha : a ∈ R) (hb : b ∈ R) :
    b-a ∈ dist R := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem opp {R : Finset G} {a : G} (ha : a ∈ dist R) : -a ∈ dist R := by
  obtain ⟨⟨u,v⟩,uv,rfl⟩ := mem_image.mp ha
  obtain ⟨i,j⟩ := mem_product.mp uv
  exact mem_image.mpr ⟨(v,u),mem_product.mpr ⟨j,i⟩,(neg_sub v u).symm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem path_bound {R : Finset G} {a b v : G} (s : shape R)
    (hv : v ∈ R) (va : v-a ∈ dist R) (bv : b-v ∈ dist R) :
    (dist (insert a (insert b R))).card ≤ 10 := by
  obtain ⟨c,t,h,L,kind,params⟩ := s
  let U := insert a (insert b R)
  have sub (x : G) (hx : x ∈ U) : x-v ∈ dist R := by
    rcases mem_insert.mp hx with e|e
    · rw [e,← neg_sub v a]
      exact opp va
    rcases mem_insert.mp e with e|e
    · rw [e]
      exact bv
    exact diff hv e
  have inside (x : G) (hx : x ∈ dist R) : box t h L x := by
    obtain ⟨⟨u,w⟩,uw,rfl⟩ := mem_image.mp hx
    obtain ⟨i,j⟩ := mem_product.mp uw
    exact box_difference (params _ j) (params _ i)
  apply box_size (t := t) kind
  intro z hz
  obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp hz
  obtain ⟨i,j⟩ := mem_product.mp xy
  have q := box_sum (inside _ (sub _ j)) (inside _ (opp (sub _ i)))
  rw [show y-v + -(x-v) = y-x by abel] at q
  exact q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem two_starts {S : Finset ℝ} {f : ℝ → G} {y : ℝ} {t : G}
    (n : S.card = 6) (nr : (S.image f).card = 3) (tn : t ≠ 0)
    (shift : ∀ a, f (a+y) = f a + t)
    (rich : 3 ≤ (S.filter fun a => a+y ∈ S).card) :
    2 ≤ ((S.image f).filter fun u => u+t ∈ S.image f).card := by
  let K := S.filter fun a => a+y ∈ S
  let R := S.image f
  let T := R.filter fun u => u+t ∈ R
  have hs (a : ℝ) (ha : a ∈ K) : f a ∈ T := by
    obtain ⟨i,j⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ i,mem_image.mpr ⟨a+y,j,shift a⟩⟩
  change 2 ≤ T.card
  by_contra! one
  have only : T.card ≤ 1 := by omega
  change 3 ≤ K.card at rich
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
  have eq (z : ℝ) (hz : z ∈ K) : f z = f a := card_le_one.mp only _ (hs z hz) _ (hs a ha)
  let L := K.image (fun z => z+y)
  have eq' (z : ℝ) (hz : z ∈ L) : f z = f a+t := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    rw [shift,eq b hb]
  have nl : L.card = K.card := card_image_of_injective K (fun _ _ e => add_right_cancel e)
  have dis : Disjoint K L := disjoint_left.mpr (fun z i j => tn (by
    have e := (eq z i).symm.trans (eq' z j)
    exact add_left_cancel (by rw [add_zero]; exact e.symm : f a+t = f a+0)))
  have sub : K ∪ L ⊆ S := by
    refine union_subset (filter_subset _ _) ?_
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hb).2
  have all := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis]; omega)
  have few : S.image f ⊆ ({f a,f a+t} : Finset G) := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    rw [← all] at hz
    rcases mem_union.mp hz with m|m
    · exact mem_insert.mpr (Or.inl (eq z m))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq' z m)))
  have b := (card_le_card few).trans card_le_two
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem rich_shape {S : Finset ℝ} {p q : ℝ} (ns : S.card = 6)
    (pp : 0 < p) (pq : p < q) (nr : (S.image (res q)).card ≤ 3)
    (rich : 3 ≤ (S.filter fun a => a+p ∈ S).card) : shape (S.image (res q)) := by
  by_cases h : (S.image (res q)).card ≤ 2
  · exact short_shape h
  have n : (S.image (res q)).card = 3 := by omega
  have nz := (res_strict (M := {p}) (x := q) (by
    intro a ha
    rw [mem_singleton.mp ha]
    exact ⟨pp,pq⟩)).2 p (mem_singleton_self _)
  exact three_shape n nz (two_starts ns n nz (fun _ => rfl) rich)

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def live (S : Finset ℝ) (r : ℝ) := ∃ u ∈ S, u+r ∈ S

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def good (A B : Finset ℝ) (r : ℝ) := 3 ≤ (A.filter fun u => u+r ∈ B).card

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem live_internal {S : Finset ℝ} {a b r : ℝ}
    (rich : good (insert a S) (insert b S) r) : live S r := by
  by_contra h
  have sub : ((insert a S).filter fun u => u+r ∈ insert b S) ⊆ ({a,b-r} : Finset ℝ) := by
    intro u hu
    obtain ⟨c,d⟩ := mem_filter.mp hu
    rcases mem_insert.mp c with e|e
    · exact mem_insert.mpr (Or.inl e)
    rcases mem_insert.mp d with f|f
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by linarith)))
    exact (h ⟨u,e,f⟩).elim
  have n := (card_le_card sub).trans card_le_two
  unfold good at rich
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem live_image {S : Finset ℝ} {r q : ℝ} (h : live S r) :
    res q r ∈ dist (S.image (res q)) := by
  obtain ⟨u,hu,hv⟩ := h
  refine mem_image.mpr ⟨(res q u,res q (u+r)),mem_product.mpr
    ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hv⟩,?_⟩
  change res q u + res q r - res q u = res q r
  abel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem good_or_path {S : Finset ℝ} {a b r s : ℝ}
    (rich : good (insert a S) (insert b S) r)
    (sum : b-a = r+s) (sn : s ≠ 0)
    (lr : live S r) (ls : live S s) :
    good S S r ∨ (∃ v ∈ S, live S (v-a) ∧ live S (b-v)) := by
  by_cases h : a+r ∈ S
  · exact Or.inr ⟨a+r,h,by rwa [show a+r-a = r by abel],by rwa [show b-(a+r) = s by linarith]⟩
  by_cases g : b-r ∈ S
  · exact Or.inr ⟨b-r,g,by rwa [show b-r-a = s by linarith],by rwa [show b-(b-r) = r by abel]⟩
  left
  apply le_trans rich
  apply card_le_card
  intro u hu
  obtain ⟨i,j⟩ := mem_filter.mp hu
  rcases mem_insert.mp i with e|e
  · rw [e] at j
    rcases mem_insert.mp j with f|f
    · exact (sn (by linarith)).elim
    exact (h f).elim
  rcases mem_insert.mp j with f|f
  · exact (g (by rwa [show b-r = u by linarith])).elim
  exact mem_filter.mpr ⟨e,f⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem separated {S : Finset ℝ} {a b r s p q : ℝ}
    (ns : S.card = 6) (pp : 0 < p) (pq : p < q) (ql : 4 < q)
    (nr : (S.image (res q)).card ≤ 3) (rp : good S S p)
    (many : 6 ≤ (small (insert a (insert b S)) (insert a (insert b S))).card)
    (rr : good (insert a S) (insert b S) r) (rs : good (insert a S) (insert b S) s)
    (sum : b-a = r+s) (rn : r ≠ 0) (sn : s ≠ 0) :
    good S S r ∧ good S S s := by
  have no : ¬∃ v ∈ S, live S (v-a) ∧ live S (b-v) := by
    rintro ⟨v,hv,x,y⟩
    have sh := rich_shape ns pp pq nr rp
    have small' := path_bound (a := res q a) (b := res q b) sh (mem_image_of_mem _ hv)
      (live_image x) (live_image y)
    have big : 13 ≤ (dist ((insert a (insert b S)).image (res q))).card := strict_mass ql many
    rw [image_insert,image_insert] at big
    omega
  have lr := live_internal rr
  have ls := live_internal rs
  exact ⟨(good_or_path rr sum sn lr ls).resolve_right no,
    (good_or_path rs (sum.trans (add_comm _ _)) rn ls lr).resolve_right no⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem all_internal {S M : Finset ℝ} {a b x r s : ℝ}
    (ns : S.card = 6) (nm : M.card = 4) (xm : x ∈ M) (xl : 4 < x)
    (top : ∀ y ∈ M, 0 < y ∧ y ≤ x) (rich : ∀ y ∈ M, good S S y)
    (many : 6 ≤ (small (insert a (insert b S)) (insert a (insert b S))).card)
    (nr : ((insert a (insert b S)).image (res x)).card = 5)
    (lim : (S.image (res x)).card ≤ 3)
    (lr : live S r) (ls : live S s) (sum : b-a = r+s) : False := by
  let R := S.image (res x)
  let L := M.erase x
  let T := L.image (res x)
  rw [image_insert,image_insert] at nr
  have j := card_insert_le (res x a) (insert (res x b) R)
  have k := card_insert_le (res x b) R
  change (insert (res x a) (insert (res x b) R)).card = 5 at nr
  change R.card ≤ 3 at lim
  have n : R.card = 3 := by omega
  have bound (y : ℝ) (hy : y ∈ L) : 0 < y ∧ y < x := by
    obtain ⟨e,m⟩ := mem_erase.mp hy
    exact ⟨(top y m).1,(top y m).2.lt_of_ne e⟩
  obtain ⟨inj,nz⟩ := res_strict bound
  have nt : T.card = 3 := by
    dsimp [T,L]
    rw [card_image_iff.mpr inj,card_erase_of_mem xm,nm]
  have no : 0 ∉ T := by
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact nz _ hy e
  have starts : ∀ t ∈ T, 2 ≤ (R.filter fun z => z+t ∈ R).card := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact two_starts ns n (nz _ hy) (fun _ => rfl) (rich y (mem_erase.mp hy).2)
  have eq : res x b - res x a = res x r + res x s := congrArg (res x) sum
  have low := orbit_bound n nt no starts (live_image lr) (live_image ls) eq
  have high : 13 ≤ (dist ((insert a (insert b S)).image (res x))).card := strict_mass xl many
  rw [image_insert,image_insert,insert_comm] at high
  exact (by omega : ¬13 ≤ 12) (high.trans low)

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem exceptions {A B : Finset ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7) :
    ∃ (S : Finset ℝ) (a b : ℝ), S.card = 6 ∧ A = insert a S ∧ B = insert b S ∧
      A ∪ B = insert a (insert b S) ∧ (∑ b ∈ B, b) - (∑ a ∈ A, a) = b-a := by
  have ni := card_union_add_card_inter A B
  have l := card_sdiff_add_card_inter A B
  have r := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at r
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  let S := A ∩ B
  have am : a ∈ A \ B := by rw [ha]; simp
  have bm : b ∈ B \ A := by rw [hb]; simp
  have an : a ∉ S := fun h => (mem_sdiff.mp am).2 (mem_inter.mp h).2
  have bn : b ∉ S := fun h => (mem_sdiff.mp bm).2 (mem_inter.mp h).1
  have ae : A = insert a S := by
    ext t
    simp only [S,mem_insert,mem_inter,← mem_singleton,← ha,mem_sdiff]
    grind
  have be : B = insert b S := by
    ext t
    simp only [S,mem_insert,mem_inter,← mem_singleton,← hb,mem_sdiff]
    grind
  refine ⟨S,a,b,by dsimp [S]; omega,ae,be,?_,?_⟩
  · rw [ae,be]
    ext t
    simp only [mem_union,mem_insert]
    grind
  rw [ae,be,sum_insert an,sum_insert bn]
  abel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem paired {C : Finset ℝ} (nc : C.card = 6) (nz : 0 ∉ C)
    (nm : (C.image fun y => |y|).card = 4) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ p ∈ C ∧ -p ∈ C ∧ q ∈ C ∧ -q ∈ C := by
  let P := C.filter fun y => 0 < y
  let N := C.filter fun y => ¬0 < y
  let M := C.image fun y => |y|
  have parts : P.card + N.card = C.card := card_filter_add_card_filter_not _
  have ps : P ⊆ M := by
    intro y h
    obtain ⟨hy,hp⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨y,hy,abs_of_pos hp⟩
  have ns : N.image Neg.neg ⊆ M := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    exact mem_image.mpr ⟨z,hz,abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) (fun e => nz (e ▸ hz)))⟩
  have nn : (N.image Neg.neg).card = N.card := card_image_of_injective N neg_injective
  have m := card_le_card (union_subset ps ns)
  have u := card_union_add_card_inter P (N.image Neg.neg)
  change M.card = 4 at nm
  have get (p : ℝ) (hp : p ∈ P ∩ N.image Neg.neg) : 0 < p ∧ p ∈ C ∧ -p ∈ C := by
    obtain ⟨i,j⟩ := mem_inter.mp hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp j
    rw [neg_neg]
    exact ⟨(mem_filter.mp i).2,(mem_filter.mp i).1,(mem_filter.mp ht).1⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp
    (show 1 < (P ∩ N.image Neg.neg).card by omega)
  obtain ⟨ap,ai,aj⟩ := get a ha
  obtain ⟨bp,bi,bj⟩ := get b hb
  rcases lt_or_gt_of_ne ab with h|h
  · exact ⟨a,b,ap,h,ai,aj,bi,bj⟩
  exact ⟨b,a,bp,h,bi,bj,ai,aj⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem leftover {C : Finset ℝ} {p q : ℝ} (nc : C.card = 6)
    (pp : 0 < p) (pq : p < q) (pi : p ∈ C) (pj : -p ∈ C) (qi : q ∈ C) (qj : -q ∈ C) :
    ∃ r ∈ C, ∃ s ∈ C, (∑ y ∈ C, y) = r+s ∧
      ∀ y ∈ C, y = p ∨ y = -p ∨ y = q ∨ y = -q ∨ y = r ∨ y = s := by
  let D : Finset ℝ := {p,-p,q,-q}
  have sub : D ⊆ C := insert_subset pi
    (insert_subset pj (insert_subset qi (singleton_subset_iff.mpr qj)))
  have np : p ∉ ({-p,q,-q} : Finset ℝ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨by linarith,by linarith,by linarith⟩
  have mp : -p ∉ ({q,-q} : Finset ℝ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨by linarith,by linarith⟩
  have nq : q ∉ ({-q} : Finset ℝ) := by rw [mem_singleton]; linarith
  have nd : D.card = 4 := by
    dsimp [D]
    rw [card_insert_of_notMem np,card_insert_of_notMem mp,card_insert_of_notMem nq,card_singleton]
  have sd : (∑ y ∈ D, y) = 0 := by
    dsimp [D]
    rw [sum_insert np,sum_insert mp,sum_insert nq,sum_singleton]
    abel
  obtain ⟨r,s,rs,e⟩ := card_eq_two.mp (show (C \ D).card = 2 by rw [card_sdiff_of_subset sub,nc,nd])
  have m : ({r,s} : Finset ℝ) ⊆ C := by rw [← e]; exact sdiff_subset
  have sum := sum_sdiff sub (f := fun z => z)
  rw [sd,add_zero,e,sum_insert (by simpa using rs),sum_singleton] at sum
  refine ⟨r,m (by simp),s,m (by simp),sum.symm,?_⟩
  intro y hy
  by_cases h : y ∈ D
  · simp only [D,mem_insert,mem_singleton] at h
    grind
  have z : y ∈ C \ D := mem_sdiff.mpr ⟨hy,h⟩
  rw [e] at z
  simp only [mem_insert,mem_singleton] at z
  grind

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reverse_good {A B : Finset ℝ} {r : ℝ}
    (h : good A B r) : good B A (-r) := by
  apply le_trans h
  apply card_le_card_of_injOn (fun a => a+r)
  · intro a ha
    obtain ⟨i,j⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨j,by change a+r + -r ∈ A; rw [add_neg_cancel_right]; exact i⟩
  exact fun _ _ _ _ e => add_right_cancel e

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem abs_good {S : Finset ℝ} {r : ℝ} (h : good S S r) : good S S |r| := by
  rcases le_total 0 r with e|e
  · rwa [abs_of_nonneg e]
  rw [abs_of_nonpos e]
  exact reverse_good h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem both_good {A B : Finset ℝ} {r : ℝ}
    (up : good A B r) (dn : good A B (-r))
    (bound : ((A ∪ B).filter fun a => a+r ∈ A ∪ B).card ≤ 3) :
    good (A ∩ B) (A ∩ B) r := by
  have rev := reverse_good dn
  rw [neg_neg] at rev
  let U := A ∪ B
  let T := U.filter fun a => a+r ∈ U
  have full {X Y : Finset ℝ} (h : good X Y r) (x : X ⊆ U) (y : Y ⊆ U) :
      (X.filter fun a => a+r ∈ Y) = T := by
    apply eq_of_subset_of_card_le _ (bound.trans h)
    intro a ha
    obtain ⟨i,j⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨x i,y j⟩
  have e := full up subset_union_left subset_union_right
  have f := full rev subset_union_right subset_union_left
  apply le_trans up
  apply card_le_card
  intro a ha
  have hb := ha
  rw [e,← f] at hb
  obtain ⟨i,j⟩ := mem_filter.mp ha
  obtain ⟨k,l⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨i,k⟩,mem_inter.mpr ⟨l,j⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem union_good {A B C : Finset ℝ}
    (nz : 0 ∉ C) (rich : ∀ y ∈ C, good A B y) :
    ∀ y ∈ C.image (fun y => |y|), 0 < y ∧ good (A ∪ B) (A ∪ B) y := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  refine ⟨abs_pos.mpr (fun e => nz (e ▸ hz)),abs_good ?_⟩
  apply le_trans (rich z hz)
  apply card_le_card
  intro a ha
  obtain ⟨i,j⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_union_left _ i,mem_union_right _ j⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem four_core {A B C : Finset ℝ} {x : ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, good A B y)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y)
    (many : 6 ≤ (small (A ∪ B) (A ∪ B)).card)
    (top : ∀ y ∈ C, |y| ≤ x) (xm : x ∈ C.image (fun y => |y|))
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nm : (C.image fun y => |y|).card = 4)
    (rigid : ∀ y : ℝ, 4 ≤ y → ((A ∪ B).filter fun a => a+y ∈ A ∪ B).card ≤ 3)
    (terminal : ∀ (S : Finset ℝ) (y : ℝ), S.card = 6 → 0 < y → good S S y →
      (S.image (res y)).card ≤ 3) : False := by
  obtain ⟨p,q,pp,pq,pi,pj,qi,qj⟩ := paired nc nz nm
  obtain ⟨r,ri,s,si,eq,cover⟩ := leftover nc pp pq pi pj qi qj
  have pl := large p pi pp
  have ql : 4 < q := pl.trans_lt pq
  have px := both_good (rich p pi) (rich _ pj) (rigid p pl)
  have qx := both_good (rich q qi) (rich _ qj) (rigid q ql.le)
  obtain ⟨S,a,b,ns,ae,be,ue,d⟩ := exceptions nu na nb
  have is : S = A ∩ B := by
    have n := card_union_add_card_inter A B
    apply eq_of_subset_of_card_le _ (by omega)
    rw [ae,be]
    exact subset_inter (subset_insert _ _) (subset_insert _ _)
  rw [← is] at px qx
  rw [ue] at many nr
  have rr := rich r ri
  have rs := rich s si
  rw [ae,be] at rr rs
  have ab : b-a = r+s := d.symm.trans (sum.symm.trans eq)
  obtain ⟨ir,js⟩ := separated ns pp pq ql (terminal S q ns (pp.trans pq) qx)
    px many rr rs ab (fun e => nz (e ▸ ri)) (fun e => nz (e ▸ si))
  let M := C.image (fun y => |y|)
  have common : ∀ y ∈ M, good S S y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    apply abs_good
    rcases cover z hz with e|e|e|e|e|e
    · rwa [e]
    · rw [e]; exact reverse_good px
    · rwa [e]
    · rw [e]; exact reverse_good qx
    · rwa [e]
    rwa [e]
  have xl : 4 < x := by
    have le := top q qi
    rw [abs_of_pos (pp.trans pq)] at le
    exact ql.trans_le le
  have upper : ∀ y ∈ M, 0 < y ∧ y ≤ x := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact ⟨abs_pos.mpr (fun e => nz (e ▸ hz)),top z hz⟩
  exact all_internal ns nm xm xl upper common many nr
    (terminal S x ns (by linarith) (common _ xm)) (live_internal rr) (live_internal rs) ab

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem five_magnitudes {A B C : Finset ℝ} {c : ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ B).card)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y)
    (many : 6 ≤ (((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2).card)
    (cm : c ∈ C) (upper : ∀ y ∈ C, |y| ≤ |c|)
    (nr : ((A ∪ B).image fun z : ℝ => (z : AddCircle |c|)).card = 5) :
    5 ≤ (C.image fun y => |y|).card := by
  obtain ⟨low,_⟩ := Many.magnitudes nu na nb nc nz sum large upper
  by_contra! bad
  have nm : (C.image fun y => |y|).card = 4 := by omega
  have short := (all_signs nz upper rich many).1
  refine four_core nu na nb nc nz rich sum large short upper
    (mem_image_of_mem (fun y => |y|) cm) nr nm ?_ ?_
  · intro y hy
    exact at_most_three nu hy short (union_good nz rich) low
  intro S y ns yp r
  have k := top (U := S) yp
  change 3 ≤ (steps S y).card at r
  omega

end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem edge_bound {F : Finset ℝ} (n : F.Nonempty) {x : ℝ} (xp : 0 < x) :
    (steps F x).card + 1 ≤ F.card := by
  have sub : steps F x ⊆ F.erase (F.max' n) := by
    intro a ha
    obtain ⟨m,e⟩ := mem_filter.mp ha
    have h := le_max' F _ e
    exact mem_erase.mpr ⟨by linarith,m⟩
  have b := card_le_card sub
  have j := card_erase_add_one (max'_mem F n)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem triple_cost {F : Finset ℝ} (n : F.Nonempty) {x y z : ℝ}
    (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (steps F x).card + (steps F y).card + (steps F z).card + 3 +
      (if 2 ≤ F.card then 2 else 0) ≤ 3*F.card := by
  have a := edge_bound n xp
  have b := edge_bound n yp
  have c := edge_bound n zp
  split
  · rename_i h
    by_cases i : F.card ≤ (steps F x).card + 1
    · have j : ¬F.card ≤ (steps F y).card + 1 := fun q => xy (unique_step xp yp i q h)
      have k : ¬F.card ≤ (steps F z).card + 1 := fun q => xz (unique_step xp zp i q h)
      omega
    by_cases j : F.card ≤ (steps F y).card + 1
    · have k : ¬F.card ≤ (steps F z).card + 1 := fun q => yz (unique_step yp zp j q h)
      omega
    omega
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem fibre_steps {p y : ℝ} (U : Finset ℝ) (yz : res p y = 0) :
    (steps U y).card = ∑ r ∈ U.image (res p), (steps (fibre U (res p) r) y).card := by
  have sub : steps U y ⊆ U := filter_subset _ _
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo (res p) ↑(steps U y) ↑(U.image (res p)) from
    fun _ h => mem_image_of_mem _ (sub h))]
  refine sum_congr rfl ?_
  intro r _
  apply congrArg Finset.card
  ext a
  have per : res p (a+y) = res p a := by
    change res p a + res p y = res p a
    rw [yz,add_zero]
  simp only [steps,fibre,mem_filter,per]
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem triple_impossible {U : Finset ℝ} {p : ℝ} {r s : AddCircle p}
    (nu : U.card = 8) (nr : (U.image (res p)).card = 4) (rs : r ≠ s)
    (rt : 2 ≤ (fibre U (res p) r).card) (st : 2 ≤ (fibre U (res p) s).card)
    {Z : Finset ℝ} (nz : 3 ≤ Z.card)
    (rich : ∀ y ∈ Z, 0 < y ∧ 3 ≤ (steps U y).card ∧ res p y = 0) : False := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < Z.card by omega)
  have sub : ({x,y} : Finset ℝ) ⊆ Z := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z \ {x,y}).card by
    rw [card_sdiff_of_subset sub,card_pair xy]
    omega)
  obtain ⟨m,bad⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at bad
  obtain ⟨xp,a,i⟩ := rich x hx
  obtain ⟨yp,b,j⟩ := rich y hy
  obtain ⟨zp,c,k⟩ := rich z m
  let R := U.image (res p)
  let F := fibre U (res p)
  let H := fun t => if 2 ≤ (F t).card then 2 else 0
  have mem (t : AddCircle p) (ht : 2 ≤ (F t).card) : t ∈ R := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (F t).card by omega)
    exact mem_image.mpr ⟨u,mem_filter.mp hu⟩
  have lo : 4 ≤ ∑ t ∈ R, H t := by
    have sub' : ({r,s} : Finset (AddCircle p)) ⊆ R :=
      insert_subset (mem r rt) (singleton_subset_iff.mpr (mem s st))
    apply le_trans _ (sum_le_sum_of_subset sub')
    have ne : r ∉ ({s} : Finset (AddCircle p)) := by simpa using rs
    rw [sum_insert ne,sum_singleton]
    dsimp [H,F]
    rw [if_pos rt,if_pos st]
  have cost : ∑ t ∈ R, ((steps (F t) x).card + (steps (F t) y).card +
      (steps (F t) z).card + 3 + H t) ≤ ∑ t ∈ R, 3*(F t).card := by
    refine sum_le_sum ?_
    intro t ht
    have ne : (F t).Nonempty := by
      obtain ⟨u,hu,e⟩ := mem_image.mp ht
      exact ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
    exact triple_cost ne xp yp zp xy (Ne.symm bad.1) (Ne.symm bad.2)
  have total : U.card = ∑ t ∈ R, (F t).card := card_eq_sum_card_fiberwise
    (show Set.MapsTo (res p) ↑U ↑R from fun _ h => mem_image_of_mem _ h)
  have m1 : (steps U x).card = ∑ t ∈ R, (steps (F t) x).card := fibre_steps U i
  have m2 : (steps U y).card = ∑ t ∈ R, (steps (F t) y).card := fibre_steps U j
  have m3 : (steps U z).card = ∑ t ∈ R, (steps (F t) z).card := fibre_steps U k
  change R.card = 4 at nr
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← m1,← m2,← m3,sum_const,smul_eq_mul,← mul_sum,← total] at cost
  omega

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem sum_zero_mod {C : Finset ℝ} {p : ℝ} (h : ∀ y ∈ C, res p y = 0) :
    res p (∑ y ∈ C, y) = 0 := by
  induction C using Finset.induction_on with
  | empty => rw [sum_empty]; rfl
  | @insert a C ha ih =>
    rw [sum_insert ha]
    change res p a + res p (∑ y ∈ C, y) = 0
    rw [h a (mem_insert_self _ _),ih (fun _ m => h _ (mem_insert_of_mem m)),add_zero]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem two_tall_of_equal {U S : Finset ℝ} {p a b : ℝ}
    (nu : U.card = 8) (ns : S.card = 6) (ue : U = insert a (insert b S))
    (nr : (U.image (res p)).card = 4) (lim : (S.image (res p)).card ≤ 3)
    (same : res p b = res p a) (step : good S S p) (pp : 0 < p) :
    ∃ r s, r ≠ s ∧ 2 ≤ (fibre U (res p) r).card ∧ 2 ≤ (fibre U (res p) s).card := by
  have su : S ⊆ U := by
    rw [ue]
    exact Subset.trans (subset_insert _ _) (subset_insert _ _)
  have ab : a ≠ b := by
    intro h
    rw [ue,h,insert_eq_of_mem (mem_insert_self _ _)] at nu
    have := card_insert_le b S
    omega
  have outside : res p a ∉ S.image (res p) := by
    intro m
    rw [ue,image_insert,image_insert,same,insert_eq_of_mem (mem_insert_self _ _),insert_eq_of_mem m] at nr
    omega
  unfold good at step
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) step)
  obtain ⟨i,j⟩ := mem_filter.mp hy
  refine ⟨res p a,res p y,fun e => outside (by rw [e]; exact mem_image_of_mem _ i),?_,?_⟩
  · have sub : ({a,b} : Finset ℝ) ⊆ fibre U (res p) (res p a) := by
      rw [ue]
      exact insert_subset (mem_filter.mpr ⟨mem_insert_self _ _,rfl⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr
          ⟨mem_insert_of_mem (mem_insert_self _ _),same⟩))
    exact (card_pair ab).symm.trans_le (card_le_card sub)
  have sub : ({y,y+p} : Finset ℝ) ⊆ fibre U (res p) (res p y) :=
    insert_subset (mem_filter.mpr ⟨su i,rfl⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨su j,AddCircle.coe_add_period _ _⟩))
  exact (card_pair (show y ≠ y+p by linarith)).symm.trans_le (card_le_card sub)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem regular_pair {U S C : Finset ℝ} {p a b : ℝ}
    (nu : U.card = 8) (ns : S.card = 6) (ue : U = insert a (insert b S))
    (sum : (∑ y ∈ C, y) = b-a) (step : good S S p) (pl : 4 ≤ p)
    (many : 6 ≤ (small U U).card) (nm : 5 ≤ (C.image fun y => |y|).card)
    (rich : ∀ y ∈ C.image (fun y => |y|), 0 < y ∧ 3 ≤ (steps U y).card) :
    (U.image (res p)).card = 5 ∧ (S.image (res p)).card = 3 ∧
      (steps S p).card = 3 := by
  have pp : 0 < p := by linarith
  have cnt := top (U := S) pp
  change 3 ≤ (steps S p).card at step
  have lim : (S.image (res p)).card ≤ 3 := by omega
  have bound : (U.image (res p)).card ≤ (S.image (res p)).card + 2 := by
    rw [ue,image_insert,image_insert]
    have j := card_insert_le (res p a) (insert (res p b) (S.image (res p)))
    have k := card_insert_le (res p b) (S.image (res p))
    omega
  suffices h : 5 ≤ (U.image (res p)).card from ⟨by omega,by omega,by omega⟩
  by_contra! low
  have nr := (classify pl (show (U.image (res p)).card ≤ 4 by omega) many).1
  let M := C.image fun y => |y|
  let Z := M.filter fun y => res p y = 0
  let N := M.filter fun y => ¬res p y = 0
  have parts : Z.card + N.card = M.card := card_filter_add_card_filter_not _
  change 5 ≤ M.card at nm
  have data (y : ℝ) (hy : y ∈ N) : 0 < y ∧ 3 ≤ (steps U y).card ∧ res p y ≠ 0 := by
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact ⟨(rich y m).1,(rich y m).2,e⟩
  have more (y : ℝ) (hy : y ∈ Z) : 0 < y ∧ 3 ≤ (steps U y).card ∧ res p y = 0 := by
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact ⟨(rich y m).1,(rich y m).2,e⟩
  by_cases h : N.Nonempty
  · obtain ⟨n,r,s,e,i,j⟩ := concentration nu nr pl many data h
    exact triple_impossible nu nr e i j (show 3 ≤ Z.card by omega) more
  have n : N.card = 0 := by by_contra! bad; exact h (card_pos.mp (by omega))
  have zero (y : ℝ) (hy : y ∈ C) : res p y = 0 := by
    have k : res p |y| = 0 := by
      by_contra q
      exact h ⟨|y|,mem_filter.mpr ⟨mem_image_of_mem _ hy,q⟩⟩
    rcases le_total 0 y with i|i
    · rwa [abs_of_nonneg i] at k
    rw [abs_of_nonpos i] at k
    exact neg_eq_zero.mp k
  have same : res p b = res p a := by
    apply sub_eq_zero.mp
    change res p (b-a) = 0
    rw [← sum]
    exact sum_zero_mod zero
  obtain ⟨r,s,e,i,j⟩ := two_tall_of_equal nu ns ue nr lim same step pp
  rw [n] at parts
  exact triple_impossible nu nr e i j (show 3 ≤ Z.card by omega) more

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem one_pair {C : Finset ℝ} (nc : C.card = 6) (nz : 0 ∉ C)
    (nm : (C.image fun y => |y|).card = 5) :
    ∃ p ∈ C, 0 < p ∧ -p ∈ C := by
  have bad : ¬Set.InjOn (fun y : ℝ => |y|) ↑C := by
    intro h
    have eq := card_image_iff.mpr h
    omega
  by_contra h
  apply bad
  intro x hx y hy e
  rcases abs_eq_abs.mp e with g|g
  · exact g
  have ne : x ≠ 0 := fun ex => nz (by rw [← ex]; exact hx)
  rcases lt_or_gt_of_ne ne with l|l
  · exact (h ⟨y,hy,by linarith,by rwa [← g]⟩).elim
  exact (h ⟨x,hx,l,by rw [g,neg_neg]; exact hy⟩).elim

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem unpaired {C : Finset ℝ} {p : ℝ} (nc : C.card = 6)
    (nm : (C.image fun y => |y|).card = 5)
    (pi : p ∈ C) (pp : 0 < p) (pj : -p ∈ C) :
    let D := C \ {p,-p}
    D.card = 4 ∧ Set.InjOn (fun x : ℝ => |x|) ↑D ∧
      (∀ y ∈ D, |y| ≠ p) ∧ (∑ y ∈ D, y) = (∑ y ∈ C, y) := by
  intro D
  have sub : ({p,-p} : Finset ℝ) ⊆ C := insert_subset pi (singleton_subset_iff.mpr pj)
  have ne : p ≠ -p := by linarith
  have nd : D.card = 4 := by
    dsimp [D]
    rw [card_sdiff_of_subset sub,card_pair ne,nc]
  have incl : C.image (fun y => |y|) ⊆ insert p (D.image fun y => |y|) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    by_cases h : y ∈ ({p,-p} : Finset ℝ)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with e|e <;> simp [e,abs_of_pos pp]
    exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_sdiff.mpr ⟨hy,h⟩)))
  have q := card_le_card incl
  have r := card_insert_le p (D.image fun y => |y|)
  refine ⟨nd,card_image_iff.mp (le_antisymm card_image_le (by omega)),?_,?_⟩
  · intro y hy g
    have t := (mem_sdiff.mp hy).2
    have eq : |y| = |p| := by rwa [abs_of_pos pp]
    exact t (by simpa only [mem_insert,mem_singleton] using abs_eq_abs.mp eq)
  have sum := sum_sdiff sub (f := fun y => y)
  rw [sum_insert (show p ∉ ({-p} : Finset ℝ) by simpa using ne),sum_singleton,
    add_neg_cancel,add_zero] at sum
  exact sum

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem nonzero_residue {S : Finset ℝ} {a b p y : ℝ}
    (ns : S.card = 6) (rs : (S.image (res p)).card = 3)
    (ru : ((insert a (insert b S)).image (res p)).card = 5)
    (k : (steps S p).card = 3)
    (xp : 0 < p) (yn : y ≠ 0) (yp : |y| ≠ p)
    (rich : good (insert a S) (insert b S) y) :
    res p y ≠ 0 := by
  intro zero
  rw [image_insert,image_insert] at ru
  let R := S.image (res p)
  have e : res p a ∉ insert (res p b) R := by
    intro h
    rw [insert_eq_of_mem h] at ru
    have q := card_insert_le (res p b) R
    change R.card = 3 at rs
    change (insert (res p b) R).card = 5 at ru
    omega
  have f : res p b ∉ R := by
    intro h
    rw [insert_eq_of_mem h] at ru
    have q := card_insert_le (res p a) R
    change R.card = 3 at rs
    change (insert (res p a) R).card = 5 at ru
    omega
  have inside : good S S y := by
    apply le_trans rich
    apply card_le_card
    intro u hu
    obtain ⟨l,r⟩ := mem_filter.mp hu
    have per : res p (u+y) = res p u := by
      change res p u + res p y = _
      rw [zero,add_zero]
    rcases mem_insert.mp l with h|h
    · exfalso
      apply e
      rw [← h,← per,← image_insert]
      exact mem_image_of_mem _ r
    rcases mem_insert.mp r with g|g
    · exfalso
      apply f
      rw [← g,per]
      exact mem_image_of_mem _ h
    exact mem_filter.mpr ⟨h,g⟩
  have z : res p |y| = 0 := by
    rcases le_total 0 y with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    change -res p y = 0
    rw [zero,neg_zero]
  obtain ⟨gt,lo⟩ := shave xp (abs_pos.mpr yn) yp z
    (show (S.image (res p)).card + (steps S p).card = S.card by omega)
  have rich' : 3 ≤ (steps S |y|).card := abs_good inside
  have bnd := edge_bound (card_pos.mp (show 0 < (steps S p).card by omega)) (sub_pos.mpr gt)
  omega

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def chain (base p : ℝ) (n : ℕ) := (range n).image (fun i : ℕ => base + (i : ℝ)*p)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem chain_step {p a b : ℝ} (pp : 0 < p) (same : res p b = res p a) (le : a ≤ b) :
    ∃ k : ℕ, a + k*p = b := by
  have e : res p (b-a) = 0 := sub_eq_zero.mpr same
  obtain ⟨m,h⟩ := (AddCircle.coe_eq_zero_iff (p := p)).mp e
  rw [zsmul_eq_mul] at h
  have nonneg : (0 : ℝ) ≤ m := (mul_le_mul_iff_left₀ pp).mp (by linarith)
  have nm : (0 : ℤ) ≤ m := by exact_mod_cast nonneg
  refine ⟨m.toNat,?_⟩
  have c : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg nm
  rw [c,h]
  abel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem exact_chain {S : Finset ℝ} {p : ℝ} (pp : 0 < p)
    (eq : (S.image (res p)).card + (steps S p).card = S.card)
    (t : AddCircle p) (ht : t ∈ S.image (res p)) :
    ∃ z : ℝ, res p z = t ∧
      fibre S (res p) t = chain z p (fibre S (res p) t).card := by
  let F := fibre S (res p) t
  have ne : F.Nonempty := by
    obtain ⟨x,hx,e⟩ := mem_image.mp ht
    exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  let a := F.min' ne
  let b := F.max' ne
  have la : a ∈ F := min'_mem F ne
  have rb : b ∈ F := max'_mem F ne
  obtain ⟨_,at'⟩ := mem_filter.mp la
  obtain ⟨bu,bt⟩ := mem_filter.mp rb
  obtain ⟨k,hk⟩ := chain_step pp (bt.trans at'.symm) (min'_le F b rb)
  let f : ℕ → ℝ := fun i => a + i*p
  have inj : Function.Injective f := by
    intro i j e
    have g := mul_right_cancel₀ pp.ne' (add_left_cancel e : (i:ℝ)*p = (j:ℝ)*p)
    exact_mod_cast g
  have forward := (endpoints (res p) pp (fun _ => AddCircle.coe_add_period _ _)).2 eq
  have all (i : ℕ) (hi : i ≤ k) : f i ∈ F := by
    induction i with
    | zero => simpa [f] using la
    | succ i ih =>
      obtain ⟨iu,ie⟩ := mem_filter.mp (ih (by omega))
      have lt : (i : ℝ) < k := by exact_mod_cast (show i < k by omega)
      have less : f i < b := by
        dsimp [f]
        rw [← hk]
        linarith [mul_lt_mul_of_pos_right lt pp]
      have next := forward _ iu _ bu (ie.trans bt.symm) less
      rw [show f (i+1) = f i + p by dsimp [f]; push_cast; ring]
      exact mem_filter.mpr ⟨next,(show res p (f i + p) = res p (f i) from AddCircle.coe_add_period _ _).trans ie⟩
  have cover : F = (range (k+1)).image f := by
    ext y
    constructor
    · intro hy
      have ye := (mem_filter.mp hy).2
      obtain ⟨j,hj⟩ := chain_step pp (ye.trans at'.symm) (min'_le F y hy)
      have le : (j : ℝ) ≤ k := (mul_le_mul_iff_left₀ pp).mp (by linarith [le_max' F y hy])
      exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast le)),hj⟩
    intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact all _ (Nat.le_of_lt_succ (mem_range.mp hi))
  have n : F.card = k+1 := by rw [cover,card_image_of_injective _ inj,card_range]
  refine ⟨a,at',?_⟩
  change F = chain a p F.card
  rw [n]
  exact cover

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def ThreeChains : Prop :=
  ∀ (S D : Finset ℝ) (p a b : ℝ), 4 ≤ p → S.card = 6 → D.card = 4 →
    Set.InjOn (fun x : ℝ => |x|) ↑D →
    (S.image (res p)).card = 3 →
    ((insert a (insert b S)).image (res p)).card = 5 →
    (∀ t ∈ S.image (res p), ∃ z : ℝ, res p z = t ∧
      fibre S (res p) t = chain z p (fibre S (res p) t).card) →
    (∑ y ∈ D, y) = b-a →
    (∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y) →
    (∀ y ∈ D, 0 < y → 4 ≤ y) →
    6 ≤ (small (insert a S) (insert b S)).card → False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem five_to_chains (terminal : ThreeChains) {A B C : Finset ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ B).card)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y)
    (many : 6 ≤ (small A B).card)
    (nm : (C.image fun y => |y|).card = 5) : False := by
  obtain ⟨p,pi,pp,pj⟩ := one_pair nc nz nm
  have pl := large p pi pp
  have short : 6 ≤ (small (A ∪ B) (A ∪ B)).card := by
    let M := C.image fun y => |y|
    have h : M.Nonempty := ⟨|p|,mem_image_of_mem _ pi⟩
    exact (all_signs (x := M.max' h) nz (fun y hy => le_max' M _ (mem_image_of_mem _ hy)) rich many).1
  have data := union_good nz rich
  have bound := at_most_three nu pl short data (show 4 ≤ (C.image fun y => |y|).card by omega)
  have pairedStep := both_good (rich p pi) (rich _ pj) bound
  obtain ⟨S,a,b,ns,ae,be,ue,d⟩ := exceptions nu na nb
  have is : S = A ∩ B := by
    have n := card_union_add_card_inter A B
    apply eq_of_subset_of_card_le _ (by omega)
    rw [ae,be]
    exact subset_inter (subset_insert _ _) (subset_insert _ _)
  rw [← is] at pairedStep
  have ab := sum.trans d
  obtain ⟨nr,rs,k⟩ := regular_pair nu ns ue ab pairedStep pl short nm.ge data
  rw [ue] at nr
  obtain ⟨nd,inj,other,sd⟩ := unpaired nc nm pi pp pj
  let D := C \ {p,-p}
  have sub : D ⊆ C := sdiff_subset
  refine terminal S D p a b pl ns nd inj rs nr (exact_chain pp (by omega))
    (sd.trans ab) ?_ (fun y hy => large y (sub hy)) ?_
  · intro y hy
    have m := sub hy
    have r := rich y m
    rw [ae,be] at r
    exact ⟨nonzero_residue ns rs nr k pp (fun e => nz (e ▸ m)) (other _ hy) r,
      live_internal r,r⟩
  rwa [ae,be] at many

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem six_or_chains (terminal : ThreeChains) {A B C : Finset ℝ} {c : ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ B).card)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y)
    (many : 6 ≤ (small A B).card)
    (cm : c ∈ C) (upper : ∀ y ∈ C, |y| ≤ |c|)
    (nr : ((A ∪ B).image fun z : ℝ => (z : AddCircle |c|)).card = 5) :
    (C.image fun y => |y|).card = 6 := by
  have low := five_magnitudes nu na nb nc nz rich sum large many cm upper nr
  have high : (C.image fun y => |y|).card ≤ C.card := card_image_le
  by_contra e
  exact five_to_chains terminal nu na nb nc nz rich sum large many (by omega)

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset
open scoped Classical

variable {G : Type} [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem fixed_three {S : Finset G} {f : G → G} (ns : S.card = 3)
    (inv : ∀ a, f (f a) = a) (cl : ∀ a ∈ S, f a ∈ S) :
    ∃ a ∈ S, f a = a := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ns
  simp only [mem_insert,mem_singleton] at cl ⊢
  have fa := cl a (by simp)
  have fb := cl b (by simp)
  have fc := cl c (by simp)
  by_contra! bad
  have a0 := bad a (by simp)
  have b0 := bad b (by simp)
  have c0 := bad c (by simp)
  grind

variable [AddCommGroup G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem no_three {R : Finset G} {t : G} (nt : t ≠ 0) (ht : -t = t) :
    (R.filter fun a => a+t ∈ R).card ≠ 3 := by
  intro n
  have tt : t+t = 0 := eq_neg_iff_add_eq_zero.mp ht.symm
  have inv (a : G) : (a+t)+t = a := by rw [add_assoc,tt,add_zero]
  obtain ⟨a,_,h⟩ := fixed_three (f := fun a => a+t) n inv (by
    intro a ha
    obtain ⟨p,q⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨q, by rw [inv]; exact p⟩)
  exact nt (add_left_cancel (h.trans (add_zero a).symm))

end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem four {R T : Finset G} {v : G}
    (nr : R.card = 5) (nz : 0 ∉ T)
    (symm : ∀ t ∈ T, -t ∈ T)
    (proj : ∀ t ∈ T, 2 ≤ (R.filter fun a => a+t ∈ R).card ∧
      (t ∉ ({v,-v} : Finset G) → 3 ≤ (R.filter fun a => a+t ∈ R).card))
    (mass : 13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card) : T.card ≤ 4 := by
  let F (t : G) := (R.filter fun a => a+t ∈ R).card - 1
  let H := ({v,-v} : Finset G)
  let S := T \ H
  let E := T ∩ H
  have bound : (∑ t ∈ T, F t) ≤ 8 := by
    have h := Audit.excess_budget nr nz
    change (∑ t ∈ T, F t) + ((R ×ˢ R).image fun p => p.2 - p.1).card ≤ 21 at h
    omega
  have ne : E.card ≤ 2 := (card_le_card (show E ⊆ H from inter_subset_right)).trans card_le_two
  have ns : S.card + E.card = T.card := card_sdiff_add_card_inter T H
  have parts : (∑ t ∈ S, F t) + (∑ t ∈ E, F t) = ∑ t ∈ T, F t := by
    have p := sum_sdiff (show E ⊆ T from inter_subset_left) (f := F)
    have q : T \ E = S := by ext; simp [S,E]
    rw [q] at p
    exact p
  have low : (∑ _t ∈ E, 1 : ℕ) ≤ ∑ t ∈ E, F t := by
    apply sum_le_sum
    intro t ht
    have h := (proj t (mem_inter.mp ht).1).1
    dsimp [F]
    omega
  have high (t : G) (ht : t ∈ S) : 2 ≤ F t := by
    obtain ⟨m,d⟩ := mem_sdiff.mp ht
    have h := (proj t m).2 d
    dsimp [F]
    omega
  have big : (∑ _t ∈ S, 2 : ℕ) ≤ ∑ t ∈ S, F t := sum_le_sum high
  rw [sum_const,smul_eq_mul,mul_one] at low
  rw [sum_const,smul_eq_mul] at big
  by_contra! bad
  have n : S.card = 3 := by omega
  have cl (t : G) (ht : t ∈ S) : -t ∈ S := by
    obtain ⟨m,d⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨symm _ m,?_⟩
    simp only [H,mem_insert,mem_singleton] at d ⊢
    intro h
    rcases h with h|h
    · exact d (Or.inr (by rw [← h,neg_neg]))
    exact d (Or.inl (neg_inj.mp h))
  obtain ⟨t,ht,eq⟩ := fixed_three (f := fun t => -t) n neg_neg cl
  have no := no_three (R := R) (t := t)
    (fun e => nz (e ▸ (mem_sdiff.mp ht).1)) eq
  have st : 2 < F t := by
    have h := high t ht
    dsimp [F] at h ⊢
    omega
  have endgame := sum_lt_sum high ⟨t,ht,st⟩
  rw [sum_const,smul_eq_mul] at endgame
  omega

end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem complement {M : Finset ℝ} {x : ℝ}
    (bound : ∀ y ∈ M, 0 < y ∧ y < x)
    (nm : 3 ≤ M.card)
    (nt : (M.image (res x) ∪ M.image (fun y => -res x y)).card ≤ 4) :
    M.card ≤ 4 ∧ ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ y + z = x := by
  let P := M.image (res x)
  let N := M.image (fun y => -res x y)
  obtain ⟨inj,_⟩ := res_strict bound
  have mp : P.card = M.card := card_image_iff.mpr inj
  have mn : N.card = M.card := card_image_iff.mpr
    (fun _ ha _ hb h => inj ha hb (neg_inj.mp h))
  change (P ∪ N).card ≤ 4 at nt
  have cnt := card_union_add_card_inter P N
  have ne := card_le_card (show P ⊆ P ∪ N from subset_union_left)
  refine ⟨by omega,?_⟩
  have lift (t : AddCircle x) (ht : t ∈ P ∩ N) :
      ∃ y ∈ M, ∃ z ∈ M, res x y = t ∧ y + z = x := by
    obtain ⟨a,b⟩ := mem_inter.mp ht
    obtain ⟨y,hy,ey⟩ := mem_image.mp a
    obtain ⟨z,hz,ez⟩ := mem_image.mp b
    refine ⟨y,hy,z,hz,ey,?_⟩
    obtain ⟨y0,yx⟩ := bound y hy
    obtain ⟨z0,zx⟩ := bound z hz
    let _ : Fact (0 < x) := ⟨y0.trans yx⟩
    have eq : res x (y+z) = res x x := by
      change res x y + res x z = (x : AddCircle x)
      change -res x z = t at ez
      rw [ey,← ez,neg_add_cancel,AddCircle.coe_period]
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := y)
      (x := y+z) (y := x) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩).mp eq
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (P ∩ N).card by omega)
  obtain ⟨y,hy,z,hz,ey,sy⟩ := lift a ha
  obtain ⟨u,hu,v,hv,eu,su⟩ := lift b hb
  by_cases yz : y = z
  · refine ⟨u,hu,v,hv,?_,su⟩
    intro uv
    have yu : y = u := by linarith
    exact ab (by rw [← ey,← eu,yu])
  exact ⟨y,hy,z,hz,yz,sy⟩

end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem triple {G : Type} [DecidableEq G] {U : Finset ℝ} {u : ℝ → G} {b : G}
    (nu : U.card = 8) (nr : (U.image u).card = 5)
    (bh : 3 ≤ (U.filter fun a => u a = b).card) :
    ∃ c : G, (∀ a ∈ U, ∀ d ∈ U, u a = u d → a ≠ d → u a = b ∨ u a = c) ∧
      ∀ r : G, 3 ≤ (U.filter fun a => u a = r).card → r = b := by
  let R := U.image u
  let N (t : G) := (U.filter fun a => u a = t).card
  let F (t : G) := N t - 1
  have mem (t : G) (ht : 0 < N t) : t ∈ R := by
    obtain ⟨a,ha⟩ := card_pos.mp ht
    exact mem_image.mpr ⟨a,mem_filter.mp ha⟩
  have pos (t : G) (ht : t ∈ R) : 0 < N t := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have allN : U.card = ∑ t ∈ R, N t :=
    card_eq_sum_card_fiberwise (show Set.MapsTo u ↑U ↑R from fun _ h => mem_image_of_mem _ h)
  have total : (∑ t ∈ R, F t) + ∑ _t ∈ R, 1 = U.card := by
    rw [← sum_add_distrib,allN]
    exact sum_congr rfl fun t ht => Nat.sub_add_cancel (pos t ht)
  change R.card = 5 at nr
  rw [sum_const,smul_eq_mul,mul_one,nr,nu] at total
  change 3 ≤ N b at bh
  have e := sum_erase_add _ F (mem b (by omega))
  have fb : 2 ≤ F b := by dsimp [F]; omega
  have rest : (∑ t ∈ R.erase b, F t) ≤ 1 := by omega
  let D := (R.erase b).filter fun t => 2 ≤ N t
  have unit : (∑ _t ∈ D, 1 : ℕ) ≤ ∑ t ∈ D, F t := by
    apply sum_le_sum
    intro t ht
    have h : 2 ≤ N t := (mem_filter.mp ht).2
    dsimp [F]
    omega
  rw [sum_const,smul_eq_mul,mul_one] at unit
  have le : (∑ t ∈ D, F t) ≤ ∑ t ∈ R.erase b, F t :=
    sum_le_sum_of_subset (show D ⊆ R.erase b from filter_subset _ _)
  have sm : D.card ≤ 1 := by omega
  have cover : ∃ c : G, ∀ t ∈ D, t = c := by
    by_cases h : D.Nonempty
    · obtain ⟨c,hc⟩ := h
      exact ⟨c,fun _ ht => card_le_one_iff.mp sm ht hc⟩
    exact ⟨b,fun t ht => (h ⟨t,ht⟩).elim⟩
  obtain ⟨c,hc⟩ := cover
  refine ⟨c,?_,?_⟩
  · intro a ha d hd eq ad
    by_cases p : u a = b
    · exact Or.inl p
    refine Or.inr (hc _ (mem_filter.mpr ⟨mem_erase.mpr ⟨p, mem_image_of_mem _ ha⟩,?_⟩))
    have sub : ({a,d} : Finset ℝ) ⊆ U.filter fun z => u z = u a :=
      insert_subset (mem_filter.mpr ⟨ha,rfl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hd,eq.symm⟩))
    have q := card_le_card sub
    rw [card_pair ad] at q
    exact q
  intro r hr
  change 3 ≤ N r at hr
  by_contra ne
  have rm : r ∈ R.erase b := mem_erase.mpr ⟨ne,mem r (by omega)⟩
  have k : (∑ t ∈ ({r} : Finset G), F t) ≤ ∑ t ∈ R.erase b, F t :=
    sum_le_sum_of_subset (singleton_subset_iff.mpr rm)
  rw [sum_singleton] at k
  have h : 2 ≤ F r := by dsimp [F]; omega
  omega

end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical

end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def steps (U : Finset ℝ) (x : ℝ) := U.filter fun a => a + x ∈ U
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def dif (L : Finset ℝ) := ((L ×ˢ L).image fun z => |z.2 - z.1|).erase 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def links {G : Type} [AddCommGroup G] [DecidableEq G] (R : Finset G) (v : G) :=
  R.filter fun a => a+v ∈ R

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem peak {U : Finset ℝ} {x : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (nr : (U.image (res x)).card = 5)
    (nl : (steps U x).card = 3)
    {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (eq : res x a = res x b) (lt : a < b) :
    a ∈ steps U x := by
  let L := steps U x
  let K := U \ L
  have sub : L ⊆ U := filter_subset _ _
  have nk : K.card = 5 := by
    change L.card = 3 at nl
    rw [show K = U \ L from rfl,card_sdiff_of_subset sub,nu,nl]
  have peakFor (u : ℝ) (hu : u ∈ U) : ∃ w ∈ K, res x w = res x u ∧ u ≤ w := by
    let S := U.filter fun z => res x z = res x u
    have us : u ∈ S := mem_filter.mpr ⟨hu,rfl⟩
    have ne : S.Nonempty := ⟨u,us⟩
    let w := S.max' ne
    have hw : w ∈ S := max'_mem S ne
    obtain ⟨wu,we⟩ := mem_filter.mp hw
    refine ⟨w,mem_sdiff.mpr ⟨wu,?_⟩,we,le_max' S _ us⟩
    intro h
    have h' : w+x ∈ S := mem_filter.mpr ⟨(mem_filter.mp h).2,by
      change res x w + (x : AddCircle x) = _
      rw [AddCircle.coe_period,add_zero,we]⟩
    exact (lt_add_of_pos_right w xp).not_ge (le_max' S _ h')
  have all : U.image (res x) ⊆ K.image (res x) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw,we,_⟩ := peakFor u hu
    exact mem_image.mpr ⟨w,hw,we⟩
  have inj : Set.InjOn (res x) ↑K := card_image_iff.mp
    (le_antisymm card_image_le (by rw [nk,← nr]; exact card_le_card all))
  obtain ⟨w,hw,we,m⟩ := peakFor b hb
  by_contra h
  have e := inj (show a ∈ K from mem_sdiff.mpr ⟨ha,h⟩) hw (eq.trans we.symm)
  exact (lt.trans_le m).ne e

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem dif_three {L : Finset ℝ} (h : L.card = 3) : (dif L).card ≤ 3 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp h
  apply le_trans (b := ({|a-b|,|a-c|,|b-c|} : Finset ℝ).card) _ card_le_three
  apply card_le_card
  intro z hz
  obtain ⟨nz,hz⟩ := mem_erase.mp hz
  obtain ⟨⟨d,e⟩,hde,rfl⟩ := mem_image.mp hz
  simp only [mem_product,mem_insert,mem_singleton] at hde ⊢
  rcases hde with ⟨rfl|rfl|rfl,rfl|rfl|rfl⟩ <;>
    simp_all only [sub_self,abs_zero,ne_eq,not_true_eq_false,abs_sub_comm,or_true,true_or]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem project_or {U : Finset ℝ} {x y : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (nr : (U.image (res x)).card = 5)
    (nl : (steps U x).card = 3) (yp : 0 < y) (ny : 3 ≤ (steps U y).card) :
    3 ≤ (links (U.image (res x)) (res x y)).card ∨ y ∈ dif (steps U x) := by
  let Y := steps U y
  let L := steps U x
  by_cases h : Set.InjOn (res x) ↑Y
  · left
    have sub : Y.image (res x) ⊆ links (U.image (res x)) (res x y) := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨p,q⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ p,mem_image.mpr ⟨a+y,q,rfl⟩⟩
    have m := card_le_card sub
    rw [card_image_iff.mpr h] at m
    exact ny.trans m
  right
  have aux (a b : ℝ) (ha : a ∈ Y) (hb : b ∈ Y) (eq : res x a = res x b) (lt : a < b) :
      y ∈ dif L := by
    obtain ⟨p,q⟩ := mem_filter.mp ha
    obtain ⟨r,s⟩ := mem_filter.mp hb
    have h₁ := peak nu xp nr nl p r eq lt
    have h₂ := peak nu xp nr nl q s
      (show res x a + res x y = res x b + res x y by rw [eq]) (add_lt_add_left lt y)
    exact mem_erase.mpr ⟨yp.ne',mem_image.mpr ⟨(a,a+y),mem_product.mpr ⟨h₁,h₂⟩,by
      change |a+y-a| = y
      rw [add_sub_cancel_left,abs_of_pos yp]⟩⟩
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨a,ha,b,hb,eq,ne⟩ := h
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact aux a b ha hb eq lt
  exact aux b a hb ha eq.symm gt

end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem two_links {U : Finset ℝ} {x y : ℝ}
    (nu : U.card = 8)
    (nr : (U.image (res x)).card = 5)
    (nz : res x y ≠ 0) (ny : 3 ≤ (steps U y).card) :
    2 ≤ (links (U.image (res x)) (res x y)).card := by
  let K := steps U y
  let V := K.image (fun z => z+y)
  have vk : V ⊆ U := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hc).2
  have nk : K.card = V.card := (card_image_of_injective K
    (show Function.Injective (fun z : ℝ => z+y) from fun _ _ e => add_right_cancel e)).symm
  let T := links (U.image (res x)) (res x y)
  have f (z : ℝ) (hz : z ∈ K) : res x z ∈ T := by
    obtain ⟨p,q⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ p, mem_image.mpr ⟨z+y,q,rfl⟩⟩
  by_contra! few
  change T.card < 2 at few
  change 3 ≤ K.card at ny
  have same (z : ℝ) (hz : z ∈ K) (w : ℝ) (hw : w ∈ K) : res x z = res x w :=
    card_le_one_iff.mp (show T.card ≤ 1 by omega) (f z hz) (f w hw)
  have d : Disjoint K V := by
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have h : res x w + res x y = res x w := same (w+y) hz _ hw
    exact nz (add_left_cancel (h.trans (add_zero _).symm))
  have c := card_union_of_disjoint d
  have sub : K ∪ V ⊆ U := union_subset (filter_subset _ _) vk
  have z := card_sdiff_of_subset sub
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
  let Q := (U \ (K ∪ V)).image (res x)
  have p : U.image (res x) ⊆ insert (res x a) (insert (res x a + res x y) Q) := by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    by_cases h : b ∈ K ∪ V
    · rcases mem_union.mp h with h|h
      · exact mem_insert.mpr (Or.inl (same _ h _ ha))
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_insert_of_mem (mem_insert.mpr (Or.inl (congrArg (· + res x y) (same e he a ha))))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨hb,h⟩)))
  have small : Q.card ≤ (U \ (K ∪ V)).card := card_image_le
  have k := (card_le_card p).trans (card_insert_le _ _)
  have m := card_insert_le (res x a + res x y) Q
  omega

end
end OMA.S_g_gasca_maeztu_7.Many
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reverse_links (R : Finset G) (t : G) :
    (links R (-t)).card = (links R t).card := by
  have le (v : G) : (links R v).card ≤ (links R (-v)).card := by
    apply card_le_card_of_injOn (fun z => z+v)
    · intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨b,by change z+v+ -v ∈ R; rw [add_neg_cancel_right]; exact a⟩
    intro _ _ _ _ e
    exact add_right_cancel e
  exact le_antisymm (by simpa only [neg_neg] using le (-t)) (le t)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def heavy (R E : Finset G) := E.filter fun t => 3 ≤ (links R t).card

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem budget_two {R E : Finset G} (nr : R.card = 5)
    (mass : 13 ≤ ((R ×ˢ R).image fun z => z.2 - z.1).card)
    (ne : 5 ≤ E.card) (nz : 0 ∉ E) (symm : ∀ t ∈ E, -t ∈ E)
    (two : ∀ t ∈ E, 2 ≤ (links R t).card)
    (nh : 2 ≤ (heavy R E).card) :
    E.card ≤ 6 ∧ (heavy R E).card = 2 ∧
      ∀ t ∈ heavy R E, -t ∈ heavy R E ∧ -t ≠ t ∧ (links R t).card = 3 := by
  let H := heavy R E
  let K := E \ H
  let F (t : G) := (links R t).card - 1
  have sub : H ⊆ E := filter_subset _ _
  have hk : K.card = E.card-H.card := card_sdiff_of_subset sub
  have rev (t : G) (ht : t ∈ H) : -t ∈ H := by
    obtain ⟨h,e⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨symm t h,by rw [reverse_links]; exact e⟩
  have b : (∑ t ∈ E, F t) ≤ 8 := by
    have q := excess_budget nr nz
    change (∑ t ∈ E, F t) + ((R ×ˢ R).image fun z => z.2 - z.1).card ≤ 21 at q
    omega
  have split : (∑ t ∈ K, F t) + (∑ t ∈ H, F t) = ∑ t ∈ E, F t := sum_sdiff sub
  have lo : (∑ _t ∈ K, 1 : ℕ) ≤ ∑ t ∈ K, F t := by
    apply sum_le_sum
    intro t ht
    have h := two _ (mem_sdiff.mp ht).1
    dsimp [F]
    omega
  have hi (t : G) (ht : t ∈ H) : 2 ≤ F t := by
    have p : 3 ≤ (links R t).card := (mem_filter.mp ht).2
    dsimp [F]
    omega
  have high : (∑ _t ∈ H, 2 : ℕ) ≤ ∑ t ∈ H, F t := sum_le_sum hi
  rw [sum_const,smul_eq_mul,mul_one] at lo
  rw [sum_const,smul_eq_mul] at high
  change 2 ≤ H.card at nh
  have self (t : G) (ht : t ∈ H) (e : -t = t) : 2 < F t := by
    have h := no_three (R := R) (t := t) (fun eq => nz (eq ▸ sub ht)) e
    change (links R t).card ≠ 3 at h
    have p := hi t ht
    dsimp [F] at p ⊢
    omega
  have exactH : H.card = 2 := by
    by_contra bad
    obtain ⟨t,ht,e⟩ := fixed_three (S := H) (f := fun z => -z)
      (by omega) neg_neg rev
    have q := sum_lt_sum hi ⟨t,ht,self t ht e⟩
    rw [sum_const,smul_eq_mul] at q
    omega
  refine ⟨by omega,exactH,?_⟩
  intro t ht
  have mt : -t ∈ H := rev _ ht
  obtain ⟨u,hu,d⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset G).card < H.card by rw [card_singleton]; omega)
  have ut := (show u ≠ t by simpa using d)
  have hpair : H = {t,u} := (eq_of_subset_of_card_le
    (insert_subset ht (singleton_subset_iff.mpr hu))
    (by rw [card_pair ut.symm,exactH])).symm
  have p : F t + F u ≤ 5 := by
    have eq : F t + F u = ∑ z ∈ H, F z := by
      rw [hpair,sum_insert (by simpa using ut.symm),sum_singleton]
    omega
  have nt : -t ≠ t := by
    intro e
    have mu := rev u hu
    rw [hpair] at mu
    rcases mem_insert.mp mu with b|b
    · exact ut (neg_inj.mp (b.trans e.symm))
    have q := self _ hu (mem_singleton.mp b)
    have w := self _ ht e
    omega
  refine ⟨mt,nt,?_⟩
  rw [hpair] at mt
  have tu : -t = u := mem_singleton.mp ((mem_insert.mp mt).resolve_left nt)
  have r : F u = F t := by dsimp [F]; rw [← tu,reverse_links]
  have w := hi t ht
  have f : F t = 2 := by omega
  dsimp [F] at f
  omega

end
end OMA.S_g_gasca_maeztu_7.Many
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem onto {U : Finset ℝ} {x y : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (nr : (U.image (res x)).card = 5)
    (nl : (steps U x).card = 3) (ny : 3 ≤ (steps U y).card)
    (out : |y| ∉ dif (steps U x)) (nz : y ≠ 0)
    (count : (links (U.image (res x)) (res x y)).card = 3) :
    (steps U y).image (res x) = links (U.image (res x)) (res x y) := by
  let Y := steps U y
  have aux (a b : ℝ) (ha : a ∈ Y) (hb : b ∈ Y) (eq : res x a = res x b) (lt : a < b) :
      False := by
    obtain ⟨p,q⟩ := mem_filter.mp ha
    obtain ⟨r,s⟩ := mem_filter.mp hb
    have h₁ := peak nu xp nr nl p r eq lt
    have h₂ := peak nu xp nr nl q s
      (show res x a + res x y = res x b + res x y by rw [eq]) (add_lt_add_left lt y)
    exact out (mem_erase.mpr ⟨abs_ne_zero.mpr nz,mem_image.mpr
      ⟨(a,a+y),mem_product.mpr ⟨h₁,h₂⟩,by change |a+y-a| = |y|; rw [add_sub_cancel_left]⟩⟩)
  have inj : Set.InjOn (res x) ↑Y := by
    intro a ha b hb h
    rcases lt_trichotomy a b with t|t|t
    · exact (aux _ _ ha hb h t).elim
    · exact t
    exact (aux _ _ hb ha h.symm t).elim
  change Y.image (res x) = _
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨p,q⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ p,mem_image.mpr ⟨a+y,q,rfl⟩⟩
  rw [count,card_image_iff.mpr inj]
  exact ny

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem repeat_lifts {U : Finset ℝ} {x : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (nr : (U.image (res x)).card = 5) (nl : (steps U x).card = 3)
    {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (e : res x a = res x b) (d : a ≠ b) :
    res x a ∈ (steps U x).image (res x) := by
  rcases lt_or_gt_of_ne d with l|l
  · exact mem_image_of_mem _ (peak nu xp nr nl ha hb e l)
  exact mem_image.mpr ⟨b,peak nu xp nr nl hb ha e.symm l,e.symm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem hits {U : Finset ℝ} {x y z : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (nr : (U.image (res x)).card = 5) (nl : (steps U x).card = 3)
    (ny : 3 ≤ (steps U y).card) (nz : 3 ≤ (steps U z).card)
    (outY : |y| ∉ dif (steps U x)) (outZ : |z| ∉ dif (steps U x))
    (y0 : y ≠ 0) (z0 : z ≠ 0) (ne : y ≠ z)
    (eq : res x y = res x z) (count : (links (U.image (res x)) (res x y)).card = 3)
    {r : AddCircle x} (h : r ∈ links (U.image (res x)) (res x y)) :
    r ∈ (steps U x).image (res x) ∨ r + res x y ∈ (steps U x).image (res x) := by
  have sy := onto nu xp nr nl ny outY y0 count
  have sz := onto nu xp nr nl nz outZ z0 (by rw [← eq]; exact count)
  rw [← eq] at sz
  obtain ⟨a,ha,ea⟩ := mem_image.mp (sy.symm ▸ h : r ∈ (steps U y).image (res x))
  obtain ⟨b,hb,eb⟩ := mem_image.mp (sz.symm ▸ h : r ∈ (steps U z).image (res x))
  obtain ⟨ua,va⟩ := mem_filter.mp ha
  obtain ⟨ub,vb⟩ := mem_filter.mp hb
  rw [← ea]
  by_cases ab : a = b
  · subst b
    right
    exact repeat_lifts nu xp nr nl va vb
      (congrArg (res x a + ·) eq) (fun e => ne (add_left_cancel e))
  exact Or.inl (repeat_lifts nu xp nr nl ua ub (ea.trans eb.symm) ab)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem signed_mem {L : Finset ℝ} {M : Finset ℝ} {x : ℝ} {a b : ℝ}
    (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) (h : dif L ⊆ M) :
    res x b - res x a ∈ M.image (res x) ∪ M.image (fun y => -res x y) := by
  have q : |b-a| ∈ dif L := mem_erase.mpr
    ⟨abs_ne_zero.mpr (sub_ne_zero.mpr ne.symm),mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  rcases le_total a b with u|u
  · rw [abs_of_nonneg (sub_nonneg.mpr u)] at q
    exact mem_union_left _ (mem_image.mpr ⟨b-a,h q,rfl⟩)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr u)] at q
  exact mem_union_right _ (mem_image.mpr ⟨a-b,h q,neg_sub (res x a) (res x b)⟩)

end
end OMA.S_g_gasca_maeztu_7.Many
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def propAP (T : Finset G) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b = c+c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem lift_oriented {L : Finset ℝ} {y : ℝ} (h : y ∈ dif L) :
    ∃ a ∈ L, ∃ b ∈ L, a-b = y := by
  obtain ⟨_,r⟩ := mem_erase.mp h
  obtain ⟨⟨a,b⟩,pair,rfl⟩ := mem_image.mp r
  obtain ⟨ha,hb⟩ := mem_product.mp pair
  rcases le_total a b with l|l
  · exact ⟨b,hb,a,ha,(abs_of_nonneg (sub_nonneg.mpr l)).symm⟩
  exact ⟨a,ha,b,hb,by change a-b=|b-a|; rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem lifts_ap {L : Finset ℝ} {x : ℝ} (nl : L.card = 3)
    (nd : (dif L).card = 3)
    (bd : ∀ y ∈ dif L, 0 < y ∧ y < x)
    (small : ((dif L).image (res x) ∪ (dif L).image (fun y => -res x y)).card ≤ 4) :
    (L.image (res x)).card = 3 ∧ propAP (L.image (res x)) := by
  have notmem (a b : ℝ) (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) :
      ∃ s ∈ dif L, s = |a-b| := by
    exact ⟨|a-b|,mem_erase.mpr ⟨abs_ne_zero.mpr (sub_ne_zero.mpr ne),
      mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩⟩,rfl⟩
  have inj : Set.InjOn (res x) ↑L := by
    intro a ha b hb eq
    by_contra ne
    obtain ⟨_,nz⟩ := res_strict bd
    obtain ⟨s,hs,hsum⟩ := notmem a b ha hb ne
    rw [hsum] at hs
    apply nz _ hs
    rcases le_total a b with l|l
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
      exact sub_eq_zero.mpr eq.symm
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact sub_eq_zero.mpr eq
  refine ⟨(card_image_iff.mpr inj).trans nl,?_⟩
  obtain ⟨_,y,hy,z,hz,yz,sum⟩ := complement bd nd.ge small
  obtain ⟨a,ha,b,hb,ey⟩ := lift_oriented hy
  obtain ⟨c,hc,d,hd,ez⟩ := lift_oriented hz
  have ab : a ≠ b := by linarith [(bd y hy).1]
  have cd : c ≠ d := by linarith [(bd z hz).1]
  have no (r s : ℝ) (hr : r ∈ L) (hs : s ∈ L) (h : r-s=x) : False := by
    have p : 0 < x := by linarith [(bd y hy).1,(bd z hz).1]
    obtain ⟨w,hw,e⟩ := notmem r s hr hs (by linarith)
    rw [e,h,abs_of_pos p] at hw
    exact (lt_irrefl _) (bd x hw).2
  have ad : a ≠ d := fun h => no c b hc hb (by linarith)
  have bc : b ≠ c := fun h => no a d ha hd (by linarith)
  have eq : (res x a-res x b) + (res x c-res x d) = 0 := by
    change res x ((a-b)+(c-d)) = _
    rw [ey,ez,sum]
    change (x : AddCircle x) = 0
    rw [AddCircle.coe_period]
  have aux (r s q : ℝ) (hr : r ∈ L) (hs : s ∈ L) (hq : q ∈ L)
      (rs : r ≠ s) (rq : r ≠ q) (sq : s ≠ q)
      (e : res x r + res x s = res x q + res x q) :
      propAP (L.image (res x)) :=
    ⟨_,mem_image_of_mem _ hr,_,mem_image_of_mem _ hs,_,mem_image_of_mem _ hq,
     fun h => rs (inj hr hs h),fun h => rq (inj hr hq h),fun h => sq (inj hs hq h),e⟩
  by_cases ac : a = c
  · subst c
    apply aux b d a hb hd ha (by intro h; exact yz (by linarith)) ab.symm ad.symm
    apply sub_eq_zero.mp
    rw [← neg_eq_zero]
    convert eq using 1
    abel
  by_cases bd' : b = d
  · subst d
    apply aux a c b ha hc hb ac ab bc.symm
    apply sub_eq_zero.mp
    convert eq using 1
    abel
  have sub : ({a,b,c,d} : Finset ℝ) ⊆ L := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have big := card_le_card sub
  have c4 : ({a,b,c,d} : Finset ℝ).card = 4 := by simp [ab,ac,ad,bc,bd',cd]
  omega

end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem six_data {U M : Finset ℝ} {x : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (mass : let R := U.image (res x)
            13 ≤ ((R ×ˢ R).image fun z => z.2 - z.1).card)
    (nr : (U.image (res x)).card = 5)
    (nl : (steps U x).card = 3) (nm : 5 ≤ M.card)
    (rich : ∀ y ∈ M, 0 < y ∧ y < x ∧ 3 ≤ (steps U y).card ∧ 3 ≤ (steps U (-y)).card) :
    let R := U.image (res x)
    let T := (steps U x).image (res x)
    T ⊆ R ∧ T.card = 3 ∧ propAP T ∧
    ∃ t : AddCircle x, t ≠ 0 ∧ -t ≠ t ∧ (links R t).card = 3 ∧
      ∀ a ∈ links R t, (a ∈ T ↔ a+t ∉ T) := by
  intro R T
  let L := steps U x
  let E := M.image (res x) ∪ M.image (fun y => -res x y)
  let H := heavy R E
  let N := M.filter fun y => res x y ∉ H
  let J := M \ N
  have bd (y : ℝ) (hy : y ∈ M) := And.intro (rich y hy).1 (rich y hy).2.1
  obtain ⟨inj,nz⟩ := res_strict bd
  have nzE : 0 ∉ E := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact nz y hy e
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact nz y hy (neg_eq_zero.mp e)
  have nE : 5 ≤ E.card := by
    have q := card_le_card (show M.image (res x) ⊆ E from subset_union_left)
    rw [card_image_iff.mpr inj] at q
    exact nm.trans q
  have symm (t : AddCircle x) (ht : t ∈ E) : -t ∈ E := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem _ hy)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [neg_neg]
    exact mem_union_left _ (mem_image_of_mem _ hy)
  have two (t : AddCircle x) (ht : t ∈ E) : 2 ≤ (links R t).card := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact two_links nu nr (nz y hy) (rich y hy).2.2.1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [reverse_links]
    exact two_links nu nr (nz y hy) (rich y hy).2.2.1
  have small : N ⊆ dif L := by
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact (project_or nu xp nr nl (bd y m).1 (rich y m).2.2.1).resolve_left
      (fun r => e (mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ m),r⟩))
  have nN := card_le_card small
  have nD : (dif L).card ≤ 3 := dif_three nl
  have ns : N ⊆ M := filter_subset _ _
  have js : J ⊆ M := sdiff_subset
  have nj : J.card = M.card - N.card := card_sdiff_of_subset ns
  have jh : J.image (res x) ⊆ H := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨m,d⟩ := mem_sdiff.mp hy
    by_contra h
    exact d (mem_filter.mpr ⟨m,h⟩)
  have nji : (J.image (res x)).card = J.card :=
    card_image_iff.mpr (fun _ ha _ hb eq => inj (js ha) (js hb) eq)
  have hh := card_le_card jh
  have nh : 2 ≤ H.card := by omega
  obtain ⟨em,he,rev⟩ := budget_two nr mass nE nzE symm two nh
  change H.card = 2 at he
  have jfull : J.image (res x) = H := eq_of_subset_of_card_le jh (by omega)
  have eq : N = dif L := eq_of_subset_of_card_le small (by omega)
  have q : (dif L).card = 3 := by omega
  have dn : dif L ⊆ M := by rw [← eq]; exact ns
  have hs : H ⊆ E := filter_subset _ _
  have sign : (dif L).image (res x) ∪ (dif L).image (fun y => -res x y) ⊆ E \ H := by
    rw [← eq]
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ (ns hy)),(mem_filter.mp hy).2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ (ns hy)),?_⟩
    intro h
    have k := (rev _ h).1
    rw [neg_neg] at k
    exact (mem_filter.mp hy).2 k
  have sk := card_le_card sign
  rw [card_sdiff_of_subset hs] at sk
  obtain ⟨nT,ap⟩ := lifts_ap (L := L) nl q (fun _ h => bd _ (dn h)) (by omega)
  have sub : T ⊆ R := image_mono (res x) (show steps U x ⊆ U from filter_subset _ _)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨mt,nt,sz⟩ := rev _ ht
  have tn : t ≠ 0 := fun e => nzE (e ▸ hs ht)
  have st : t ∈ J.image (res x) := by rw [jfull]; exact ht
  have sn : -t ∈ J.image (res x) := by rw [jfull]; exact mt
  obtain ⟨y,hy,ey⟩ := mem_image.mp st
  obtain ⟨z,hz,ez⟩ := mem_image.mp sn
  have y0 := (bd _ (js hy)).1
  have z0 := (bd _ (js hz)).1
  have outY : |y| ∉ dif L := by rw [abs_of_pos y0,← eq]; exact (mem_sdiff.mp hy).2
  have outZ : |-z| ∉ dif L := by rw [abs_neg,abs_of_pos z0,← eq]; exact (mem_sdiff.mp hz).2
  have eyz : res x y = res x (-z) := by
    change res x y = -res x z
    rw [ey,ez,neg_neg]
  refine ⟨sub,nT,ap,t,tn,nt,sz,?_⟩
  intro a ha
  have endpoint : a ∈ T ∨ a+t ∈ T := by
    rw [← ey] at ha ⊢
    exact hits nu xp nr nl (rich _ (js hy)).2.2.1 (rich _ (js hz)).2.2.2 outY outZ
      y0.ne' (by linarith) (by linarith) eyz (by rw [ey]; exact sz) ha
  constructor
  · intro p r
    obtain ⟨b,hb,eb⟩ := mem_image.mp p
    obtain ⟨c,hc,ec⟩ := mem_image.mp r
    have d : b ≠ c := by
      intro e
      rw [← e,eb] at ec
      exact tn (add_left_cancel (ec.symm.trans (add_zero _).symm))
    have m := sign (signed_mem (x := x) (M := dif L) hb hc d (fun _ k => k))
    rw [eb,ec,add_sub_cancel_left] at m
    exact (mem_sdiff.mp m).2 ht
  exact fun h => endpoint.resolve_right h

end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def arc (z t : G) (l u : ℤ) (p : G) := ∃ i : ℤ, l ≤ i ∧ i ≤ u ∧ p = z+i • t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem cover_arc {z t : G} {l u : ℤ} {R : Finset G}
    (mass : 13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card)
    (width : u-l ≤ 5) (cover : ∀ p ∈ R, arc z t l u p) : False := by
  let I := Icc (-5 : ℤ) 5
  have sub : ((R ×ˢ R).image fun p => p.2 - p.1) ⊆ I.image (fun i : ℤ => i • t) := by
    intro v hv
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hv
    obtain ⟨i,il,iu,rfl⟩ := cover p (mem_product.mp h).1
    obtain ⟨j,jl,ju,rfl⟩ := cover q (mem_product.mp h).2
    exact mem_image.mpr ⟨j-i,mem_Icc.mpr ⟨by omega,by omega⟩,by
      change (j-i) • t = z+j • t-(z+i • t)
      rw [sub_smul]
      abel⟩
  have n : I.card = 11 := by dsimp [I]; rw [Int.card_Icc]; decide
  have h := mass.trans ((card_le_card sub).trans card_image_le)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem cover_twist {z t h : G} {l u m n : ℤ} {R : Finset G}
    (mass : 13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card)
    (hh : h+h=0) (width : u-l ≤ 3) (small : n-m ≤ 3)
    (left : n-l ≤ 2) (right : u-m ≤ 2)
    (cover : ∀ p ∈ R, arc z t l u p ∨ arc (z+h) t m n p) : False := by
  let A := (Icc (-3 : ℤ) 3).image (fun i : ℤ => i • t)
  let B := (Icc (-2 : ℤ) 2).image (fun i : ℤ => h + i • t)
  have a : A.card ≤ 7 := card_image_le.trans (by rw [Int.card_Icc]; decide)
  have b : B.card ≤ 5 := card_image_le.trans (by rw [Int.card_Icc]; decide)
  have neg : -h = h := (eq_neg_iff_add_eq_zero.mpr hh).symm
  have sub : ((R ×ˢ R).image fun p => p.2 - p.1) ⊆ A ∪ B := by
    intro v hv
    obtain ⟨⟨p,q⟩,e,rfl⟩ := mem_image.mp hv
    change q-p ∈ A ∪ B
    rcases cover p (mem_product.mp e).1 with ⟨i,il,iu,rfl⟩|⟨i,il,iu,rfl⟩ <;>
      rcases cover q (mem_product.mp e).2 with ⟨j,jl,ju,rfl⟩|⟨j,jl,ju,rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j-i,mem_Icc.mpr ⟨by omega,by omega⟩,by
        try dsimp
        rw [sub_smul]; abel⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j-i,mem_Icc.mpr ⟨by omega,by omega⟩,by
        try dsimp
        rw [sub_smul]; abel⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j-i,mem_Icc.mpr ⟨by omega,by omega⟩,by
        try dsimp
        rw [sub_smul]
        calc
          _ = -h + (j • t - i • t) := by rw [neg]
          _ = _ := by abel⟩)
    exact mem_union_left _ (mem_image.mpr ⟨j-i,mem_Icc.mpr ⟨by omega,by omega⟩,by
      try dsimp
      rw [sub_smul]; abel⟩)
  have q := mass.trans ((card_le_card sub).trans (card_union_le A B))
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem outer {z t w : G} {R : Finset G}
    (mass : 13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card)
    (cover : ∀ p ∈ R, p=z-t ∨ p=z ∨ p=z+t ∨ p=z+t+t+t ∨ p=w)
    (edge : ∃ r : G, (r=z-t ∨ r=z+t ∨ r=z+t+t+t) ∧ (w = r+t ∨ w = r-t)) : False := by
  have bound : w=z-t-t ∨ w=z ∨ w=z+t+t ∨ w=z+t+t+t+t := by
    obtain ⟨r,hr,d⟩ := edge
    rcases hr with rfl|rfl|rfl <;> rcases d with rfl|rfl
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inr rfl))
    exact Or.inr (Or.inr (Or.inl (by abel)))
  have finish (l u : ℤ) (a : l ≤ -1) (b : 3 ≤ u) (c : u-l ≤ 5)
      (hw : arc z t l u w) : False := by
    apply cover_arc mass c (z := z) (t := t)
    intro p hp
    rcases cover p hp with rfl|rfl|rfl|rfl|rfl
    · exact ⟨-1,a,by omega,by simp [sub_eq_add_neg]⟩
    · exact ⟨0,by omega,by omega,by simp⟩
    · exact ⟨1,by omega,by omega,by simp⟩
    · exact ⟨3,by omega,b,by abel⟩
    exact hw
  rcases bound with rfl|rfl|rfl|rfl
  · exact finish (-2) 3 (by decide) (by decide) (by decide) ⟨-2,by decide,by decide,by abel⟩
  · exact finish (-2) 3 (by decide) (by decide) (by decide) ⟨0,by decide,by decide,by simp⟩
  · exact finish (-2) 3 (by decide) (by decide) (by decide) ⟨2,by decide,by decide,by abel⟩
  exact finish (-1) 4 (by decide) (by decide) (by decide) ⟨4,by decide,by decide,by abel⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem inner {z t w c : G} {R : Finset G}
    (mass : 13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card)
    (half : c+c=z+z)
    (cover : ∀ p ∈ R, p=z-t ∨ p=z ∨ p=z+t ∨ p=c ∨ p=w)
    (edge : ∃ r : G, (r=z-t ∨ r=z+t ∨ r=c) ∧ (w = r+t ∨ w = r-t)) : False := by
  let h := c-z
  have hh : h+h=0 := by
    change c-z+(c-z)=0
    calc
      _ = c+c-(z+z) := by abel
      _ = _ := sub_eq_zero.mpr half
  have finish (l u m n : ℤ) (a : l ≤ -1) (b : 1 ≤ u) (d : m ≤ 0) (e : 0 ≤ n)
      (width : u-l ≤ 3) (small : n-m ≤ 3) (left : n-l ≤ 2) (right : u-m ≤ 2)
      (hw : arc z t l u w ∨ arc (z+h) t m n w) : False := by
    apply cover_twist mass hh width small left right (z := z) (t := t)
    intro p hp
    rcases cover p hp with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl ⟨-1,a,by omega,by simp [sub_eq_add_neg]⟩
    · exact Or.inl ⟨0,by omega,by omega,by simp⟩
    · exact Or.inl ⟨1,by omega,b,by simp⟩
    · exact Or.inr ⟨0,d,e,by dsimp [h]; rw [zero_smul,add_zero]; abel⟩
    exact hw
  obtain ⟨r,hr,d⟩ := edge
  rcases hr with rfl|rfl|rfl <;> rcases d with rfl|rfl
  · apply finish (-2) 1 0 0 <;> first | decide | exact Or.inl ⟨0,by decide,by decide,by simp⟩
  · apply finish (-2) 1 0 0 <;> first | decide | exact Or.inl ⟨-2,by decide,by decide,by abel⟩
  · apply finish (-1) 2 0 0 <;> first | decide | exact Or.inl ⟨2,by decide,by decide,by abel⟩
  · apply finish (-1) 2 0 0 <;> first | decide | exact Or.inl ⟨0,by decide,by decide,by simp⟩
  · apply finish (-1) 1 (-1) 1 <;> first | decide |
      exact Or.inr ⟨1,by decide,by decide,by dsimp [h]; abel⟩
  apply finish (-1) 1 (-1) 1 <;> first | decide |
    exact Or.inr ⟨-1,by decide,by decide,by dsimp [h]; abel⟩

end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem centre {R T : Finset G} {t : G}
    (nr : R.card = 5) (sub : T ⊆ R) (nt : T.card = 3) (sz : (links R t).card = 3)
    (cross : ∀ a ∈ links R t, (a ∈ T ↔ a+t ∉ T)) :
    ∃ z w : G, z-t ∈ T ∧ z+t ∈ T ∧
      (∃ r ∈ T, w = r+t ∨ w = r-t) ∧ R \ T = {z,w} := by
  let E := links R t
  have size : E.card = 3 := sz
  obtain ⟨a,b,_,eo⟩ := card_eq_two.mp (show (R \ T).card = 2 by
    rw [card_sdiff_of_subset sub,nr,nt])
  have cover (z w : G) (eq : R \ T = {z,w}) :
      E ⊆ ({z,z-t} : Finset G) ∪ {w,w-t} := by
    intro u hu
    obtain ⟨ur,vr⟩ := mem_filter.mp hu
    by_cases p : u ∈ T
    · have m := mem_sdiff.mpr ⟨vr,(cross _ hu).mp p⟩
      rw [eq] at m
      simp only [mem_union,mem_insert,mem_singleton] at m ⊢
      rcases m with m|m
      · exact Or.inl (Or.inr (eq_sub_iff_add_eq.mpr m))
      exact Or.inr (Or.inr (eq_sub_iff_add_eq.mpr m))
    have m := mem_sdiff.mpr ⟨ur,p⟩
    rw [eq] at m
    simp only [mem_union,mem_insert,mem_singleton] at m ⊢
    tauto
  have finish (z w : G) (eq : R \ T = {z,w})
      (n : 2 ≤ (E ∩ {z,z-t}).card) :
      z-t ∈ T ∧ z+t ∈ T ∧ (∃ r ∈ T, w = r+t ∨ w = r-t) := by
    have q : ({z,z-t} : Finset G) ⊆ E := by
      have h : E ∩ {z,z-t} = ({z,z-t} : Finset G) :=
        eq_of_subset_of_card_le inter_subset_right (card_le_two.trans n)
      have s : E ∩ {z,z-t} ⊆ E := inter_subset_left
      rw [h] at s
      exact s
    have zo : z ∉ T := (mem_sdiff.mp (show z ∈ R \ T by rw [eq]; simp)).2
    have wo : w ∉ T := (mem_sdiff.mp (show w ∈ R \ T by rw [eq]; simp)).2
    refine ⟨(cross _ (q (show z-t ∈ ({z,z-t} : Finset G) by simp))).mpr
      (by rw [sub_add_cancel]; exact zo),?_,?_⟩
    · by_contra h
      exact zo ((cross _ (q (mem_insert_self _ _))).mpr h)
    obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z,z-t} : Finset G).card < E.card from lt_of_le_of_lt card_le_two (by omega))
    have uw := (mem_union.mp (cover z w eq hu)).resolve_left out
    rcases mem_insert.mp uw with h|h
    · subst u
      refine ⟨w+t,?_,Or.inr (add_sub_cancel_right w t).symm⟩
      by_contra h
      exact wo ((cross _ hu).mpr h)
    have e := mem_singleton.mp h
    subst u
    exact ⟨w-t,(cross _ hu).mpr (by rw [sub_add_cancel]; exact wo),
      Or.inl (sub_add_cancel w t).symm⟩
  have spl : E ⊆ (E ∩ {a,a-t}) ∪ (E ∩ {b,b-t}) := by
    intro u hu
    rcases mem_union.mp (cover _ _ eo hu) with m|m
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,m⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hu,m⟩)
  have n := (card_le_card spl).trans (card_union_le _ _)
  by_cases k : 2 ≤ (E ∩ {a,a-t}).card
  · obtain ⟨p,q,r⟩ := finish _ _ eo k
    exact ⟨a,b,p,q,r,eo⟩
  have e : R \ T = {b,a} := by rw [eo,pair_comm]
  obtain ⟨p,q,r⟩ := finish _ _ e (by omega)
  exact ⟨b,a,p,q,r,e⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem middle {T : Finset G} {a b c : G} (eq : T = {a,b,c}) (ap : propAP T) :
    a+b=c+c ∨ a+c=b+b ∨ b+c=a+a := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,e⟩ := ap
  rw [eq] at hx hy hz
  simp only [mem_insert,mem_singleton] at hx hy hz
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;>
    first | contradiction | exact Or.inl e | exact Or.inr (Or.inl e) |
      exact Or.inr (Or.inr e) | exact Or.inl ((add_comm _ _).trans e) |
      exact Or.inr (Or.inl ((add_comm _ _).trans e)) |
      exact Or.inr (Or.inr ((add_comm _ _).trans e))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem geometry {R T : Finset G} {t : G}
    (mass : 13 ≤ ((R ×ˢ R).image fun p => p.2 - p.1).card)
    (nr : R.card = 5) (sub : T ⊆ R) (nt : T.card = 3) (ap : propAP T)
    (ne : -t ≠ t) (sz : (links R t).card = 3)
    (cross : ∀ a ∈ links R t, (a ∈ T ↔ a+t ∉ T)) : False := by
  obtain ⟨z,w,lo,hi,edge,out⟩ := centre nr sub nt sz cross
  have diff : z-t ≠ z+t := fun h => ne (add_left_cancel (by rw [← sub_eq_add_neg]; exact h))
  obtain ⟨c,hc,dc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z-t,z+t} : Finset G).card < T.card from lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert,mem_singleton,not_or] at dc
  have eq : T = {z-t,z+t,c} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset lo (insert_subset hi (singleton_subset_iff.mpr hc))
    have e : ({z-t,z+t,c} : Finset G).card = 3 := card_eq_three.mpr ⟨_,_,_,diff,Ne.symm dc.1,Ne.symm dc.2,rfl⟩
    rw [nt,e]
  obtain ⟨r,hr,wr⟩ := edge
  rw [eq] at hr
  simp only [mem_insert,mem_singleton] at hr
  have cover (p : G) (hp : p ∈ R) : p=z-t ∨ p=z ∨ p=z+t ∨ p=c ∨ p=w := by
    by_cases h : p ∈ T
    · rw [eq] at h
      simp only [mem_insert,mem_singleton] at h
      tauto
    have m := mem_sdiff.mpr ⟨hp,h⟩
    rw [out] at m
    simp only [mem_insert,mem_singleton] at m
    tauto
  rcases middle eq ap with h|h|h
  · have half : c+c=z+z := by rw [← h]; abel
    exact inner mass half cover ⟨r,hr,wr⟩
  · have e : c = z+t+t+t := by
      apply add_left_cancel (a := z-t)
      rw [h]
      abel
    subst c
    exact outer mass cover ⟨r,hr,wr⟩
  have e : c = z+(-t)+(-t)+(-t) := by
    apply add_left_cancel (a := z+t)
    rw [h]
    abel
  subst c
  apply outer (z := z) (t := -t) (w := w) mass
  · intro p hp
    have u := cover p hp
    simp only [sub_eq_add_neg,neg_neg] at u ⊢
    tauto
  refine ⟨r,?_,?_⟩
  · rw [sub_neg_eq_add]
    simp only [sub_eq_add_neg] at hr ⊢
    tauto
  simp only [sub_eq_add_neg,neg_neg] at wr ⊢
  tauto

end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem at_most_four {U M : Finset ℝ} {x : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (mass : let R := U.image (res x)
            13 ≤ ((R ×ˢ R).image fun z => z.2 - z.1).card)
    (nr : (U.image (res x)).card = 5)
    (nl : (steps U x).card = 3)
    (rich : ∀ y ∈ M, 0 < y ∧ y < x ∧ 3 ≤ (steps U y).card ∧ 3 ≤ (steps U (-y)).card) :
    M.card ≤ 4 := by
  by_contra! n
  obtain ⟨sub,q,ap,t,_,ne,sz,cross⟩ := six_data nu xp mass nr nl n rich
  exact geometry mass nr sub q ap ne sz cross

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem five_magnitudes {A B C : Finset ℝ} {x : ℝ}
    (nu : (A ∪ B).card = 8) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ B).card)
    (many : 6 ≤ (small A B).card)
    (xl : 4 < x) (top : ∀ y ∈ C, |y| ≤ x)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : ((A ∪ B).filter fun a => a+x ∈ A ∪ B).card = 3) :
    (C.image fun y => |y|).card ≤ 5 := by
  obtain ⟨manyU,shifts⟩ := all_signs nz top rich many
  have m := at_most_four nu (show 0 < x by linarith) (strict_mass xl manyU) nr nl shifts
  rw [card_erase_eq_ite] at m
  split at m <;> omega

end
end OMA.S_g_gasca_maeztu_7.Many
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem switch {R : Finset G} {t h : G} (nr : R.card = 5)
    (nh : (links R h).card = 4) (hh : h+h=0) (nt : t ≠ 0) :
    (links R t).card ≤ (links R (t+h)).card := by
  let S := links R h
  have ns : S.card = 4 := nh
  have ss : S ⊆ R := filter_subset _ _
  have uniq : (R \ S).card ≤ 1 := by rw [card_sdiff_of_subset ss]; omega
  have get (a : G) (ha : a ∈ links R t) (o : a+t ∉ S) : a ∈ S := by
    obtain ⟨p,q⟩ := mem_filter.mp ha
    by_contra outside
    have e : a+t=a := card_le_one_iff.mp uniq (mem_sdiff.mpr ⟨q,o⟩) (mem_sdiff.mpr ⟨p,outside⟩)
    exact nt (add_left_cancel (e.trans (add_zero _).symm))
  let f (a : G) := if a+t ∈ S then a else a+h
  have im (a : G) (ha : a ∈ links R t) :
      f a ∈ links R (t+h) ∧ (a+t ∈ S ↔ f a+(t+h) ∈ S) := by
    have step : f a + (t+h) = if a+t ∈ S then a+t+h else a+t := by
      dsimp [f]
      split
      · exact (add_assoc _ _ _).symm
      calc
        _ = a+t+(h+h) := by abel
        _ = _ := by rw [hh,add_zero]
    rw [links,mem_filter,step]
    obtain ⟨u,v⟩ := mem_filter.mp ha
    by_cases m : a+t ∈ S
    · have q := (mem_filter.mp m).2
      rw [if_pos m]
      exact ⟨⟨by simp [f,m,u],q⟩,iff_of_true m
        (mem_filter.mpr ⟨q,by rw [add_assoc,hh,add_zero]; exact v⟩)⟩
    rw [if_neg m]
    exact ⟨⟨by rw [show f a=a+h from if_neg m]; exact (mem_filter.mp (get a ha m)).2,v⟩,Iff.rfl⟩
  apply card_le_card_of_injOn f
  · exact fun a ha => (im a ha).1
  intro a ha b hb e
  have h₁ := (im a ha).2
  have h₂ := (im b hb).2
  rw [e] at h₁
  have eiff := h₁.trans h₂.symm
  dsimp [f] at e
  by_cases m : a+t ∈ S
  · rw [if_pos m,if_pos (eiff.mp m)] at e
    exact e
  rw [if_neg m,if_neg (mt eiff.mpr m)] at e
  exact add_right_cancel e

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem not_quarter {R : Finset G} {t h : G} (nr : R.card = 5)
    (nh : (links R h).card = 4) (hh : h+h=0) (nz : h ≠ 0)
    (nt : (links R t).card = 3) (tn : t ≠ 0) (th : t ≠ h)
    (eq : t+h = -t) : False := by
  let S := links R h
  let K := links R t
  have ns : S.card = 4 := nh
  have nk : K.card = 3 := nt
  have ss : S ⊆ R := filter_subset _ _
  have uniq : (R \ S).card ≤ 1 := by rw [card_sdiff_of_subset ss]; omega
  let A := K.filter fun z => z ∉ S
  let B := K.filter fun z => z+t ∉ S
  have m : A.card ≤ 1 := by
    refine (card_le_card ?_).trans uniq
    intro z hz
    obtain ⟨p,q⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp p).1,q⟩
  have n : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨a₁,a₂⟩ := mem_filter.mp ha
    obtain ⟨b₁,b₂⟩ := mem_filter.mp hb
    have e : a+t=b+t := card_le_one_iff.mp uniq
      (mem_sdiff.mpr ⟨(mem_filter.mp a₁).2,a₂⟩)
      (mem_sdiff.mpr ⟨(mem_filter.mp b₁).2,b₂⟩)
    exact add_right_cancel e
  have ab := card_union_le A B
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < K.card by omega)
  have p : z ∈ S := by
    by_contra e
    exact ne (mem_union_left _ (mem_filter.mpr ⟨hz,e⟩))
  have q : z+t ∈ S := by
    by_contra e
    exact ne (mem_union_right _ (mem_filter.mpr ⟨hz,e⟩))
  have r₀ := (mem_filter.mp p).1
  have r₂ := (mem_filter.mp p).2
  have r₁ := (mem_filter.mp q).1
  have r₃ := (mem_filter.mp q).2
  have step : t+t=h := by
    have z' : (t+t)+h=h+h := by rw [hh,add_assoc,eq,add_neg_cancel]
    exact add_right_cancel z'
  have k₁ : z+t ∈ K := mem_filter.mpr ⟨r₁,by rw [add_assoc,step]; exact r₂⟩
  have k₂ : z+h ∈ K := mem_filter.mpr ⟨r₂,by rw [add_right_comm]; exact r₃⟩
  have k₃ : z+t+h ∈ K := mem_filter.mpr ⟨r₃,by
    rw [add_assoc z,eq,add_assoc,neg_add_cancel,add_zero]; exact r₀⟩
  have third : z+t+h ∉ ({z,z+t,z+h} : Finset G) := by
    simp only [mem_insert,mem_singleton,not_or]
    refine ⟨?_,?_,?_⟩
    · rw [add_assoc,eq]
      exact fun e => tn (neg_eq_zero.mp (add_left_cancel (e.trans (add_zero _).symm)))
    · exact fun e => nz (add_left_cancel (e.trans (add_zero _).symm))
    exact fun e => tn (add_left_cancel ((add_right_cancel e).trans (add_zero _).symm))
  have q₃ : ({z,z+t,z+h} : Finset G).card = 3 := by
    apply card_eq_three.mpr
    exact ⟨_,_,_,fun e => tn (add_left_cancel (e.symm.trans (add_zero _).symm)),
      fun e => nz (add_left_cancel (e.symm.trans (add_zero _).symm)),
      fun e => th (add_left_cancel e),rfl⟩
  have sub : insert (z+t+h) ({z,z+t,z+h} : Finset G) ⊆ K :=
    insert_subset k₃ (insert_subset hz (insert_subset k₁ (singleton_subset_iff.mpr k₂)))
  have u := card_le_card sub
  rw [card_insert_of_notMem third,q₃,nk] at u
  omega
end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem weak_budget {R E : Finset G} (nr : R.card = 5)
    (mass : 12 ≤ ((R ×ˢ R).image fun z => z.2 - z.1).card)
    (ne : 5 ≤ E.card) (nz : 0 ∉ E)
    (revE : ∀ t ∈ E, -t ∈ E)
    (two : ∀ t ∈ E, 2 ≤ (links R t).card)
    (fixed : ∀ t ∈ E, ∀ u ∈ E, -t=t → -u=u → t=u)
    (stable : E.card = 5 → ∀ t ∈ E, -t=t → 3 ≤ (links R t).card)
    (nh : 2 ≤ (heavy R E).card) :
    (heavy R E).card = 2 ∧
      ∀ t ∈ heavy R E, -t ∈ heavy R E ∧ -t ≠ t ∧ (links R t).card = 3 := by
  let H := heavy R E
  let K := E \ H
  let F (t : G) := (links R t).card - 1
  have sub : H ⊆ E := filter_subset _ _
  have hk : K.card = E.card-H.card := card_sdiff_of_subset sub
  have rev (t : G) (ht : t ∈ H) : -t ∈ H := by
    obtain ⟨h,e⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨revE t h,by rw [reverse_links]; exact e⟩
  have revK (t : G) (ht : t ∈ K) : -t ∈ K := by
    obtain ⟨h,e⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨revE _ h,?_⟩
    intro u
    have m := rev _ u
    rw [neg_neg] at m
    exact e m
  have b : (∑ t ∈ E, F t) ≤ 9 := by
    have q := excess_budget nr nz
    change (∑ t ∈ E, F t) + ((R ×ˢ R).image fun z => z.2 - z.1).card ≤ 21 at q
    omega
  have split : (∑ t ∈ K, F t) + (∑ t ∈ H, F t) = ∑ t ∈ E, F t := sum_sdiff sub
  have lo : (∑ _t ∈ K, 1 : ℕ) ≤ ∑ t ∈ K, F t := by
    apply sum_le_sum
    intro t ht
    have h := two _ (mem_sdiff.mp ht).1
    dsimp [F]
    omega
  have hi (t : G) (ht : t ∈ H) : 2 ≤ F t := by
    have p : 3 ≤ (links R t).card := (mem_filter.mp ht).2
    dsimp [F]
    omega
  have high : (∑ _t ∈ H, 2 : ℕ) ≤ ∑ t ∈ H, F t := sum_le_sum hi
  rw [sum_const,smul_eq_mul,mul_one] at lo
  rw [sum_const,smul_eq_mul] at high
  change 2 ≤ H.card at nh
  have thin (e : E.card = 5) (v : G) (hv : v ∈ K) (f : -v=v) : False :=
    (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,stable e v (mem_sdiff.mp hv).1 f⟩)
  have cap : H.card ≤ 3 := by
    by_contra! large
    obtain ⟨v,hv⟩ := card_eq_one.mp (show K.card = 1 by omega)
    have kv : v ∈ K := by rw [hv]; simp
    have mv := revK _ kv
    rw [hv] at mv
    exact thin (by omega) v kv (mem_singleton.mp mv)
  have exactH : H.card = 2 := by
    by_contra bad
    have h3 : H.card = 3 := by omega
    obtain ⟨d,hd,sd⟩ := fixed_three (S := H) (f := fun z => -z) h3 neg_neg rev
    have dn : d ≠ 0 := fun e => nz (e ▸ sub hd)
    have d0 : d+d=0 := eq_neg_iff_add_eq_zero.mp sd.symm
    obtain ⟨t,ht,x⟩ := exists_mem_notMem_of_card_lt_card
      (show ({d} : Finset G).card < H.card by rw [card_singleton,h3]; decide)
    have td : t ≠ d := fun e => x (mem_singleton.mpr e)
    have tn : t ≠ 0 := fun e => nz (e ▸ sub ht)
    have symt := rev t ht
    have negt : -t ≠ t := fun e => td (fixed t (sub ht) d (sub hd) e sd)
    have negd : -t ≠ d := fun e => td (neg_inj.mp (e.trans sd.symm))
    have eq : H = {d,t,-t} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset hd (insert_subset ht (singleton_subset_iff.mpr symt))
      have m : ({d,t,-t} : Finset G).card = 3 :=
        card_eq_three.mpr ⟨d,t,-t,td.symm,negd.symm,negt.symm,rfl⟩
      rw [h3,m]
    have total : (∑ v ∈ H, F v) = F d + (F t + F t) := by
      have dnot : d ∉ ({t,-t} : Finset G) := by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨td.symm,negd.symm⟩
      have tnot : t ∉ ({-t} : Finset G) := fun e => negt (mem_singleton.mp e).symm
      have flip : F (-t)=F t := by dsimp [F]; rw [reverse_links]
      rw [eq,sum_insert dnot,sum_insert tnot,sum_singleton,flip]
    have q := no_three (R := R) (t := d) dn sd
    change (links R d).card ≠ 3 at q
    have a := hi d hd
    have c := hi t ht
    have more : 3 ≤ F d := by dsimp [F] at a ⊢; omega
    have dscore : F d = 3 := by omega
    have tscore : F t = 2 := by omega
    have ds : (links R d).card = 4 := by dsimp [F] at dscore; omega
    have ts : (links R t).card = 3 := by dsimp [F] at tscore; omega
    have plus := switch nr ds d0 tn
    have tn' : t+d ≠ 0 := by
      intro z
      exact td ((eq_neg_iff_add_eq_zero.mpr z).trans sd)
    have em : t+d ∈ E := by
      by_contra out
      have nn : 0 ∉ insert (t+d) E := by
        simp only [mem_insert,not_or]
        exact ⟨tn'.symm,nz⟩
      have w := excess_budget nr nn
      change (∑ s ∈ insert (t+d) E, F s) + ((R ×ˢ R).image fun z => z.2-z.1).card ≤ 21 at w
      rw [sum_insert out] at w
      have k : 2 ≤ F (t+d) := by dsimp [F]; omega
      omega
    have v : t+d ∈ H := mem_filter.mpr ⟨em,by omega⟩
    rw [eq] at v
    simp only [mem_insert,mem_singleton] at v
    rcases v with h|h|h
    · exact tn (add_right_cancel (h.trans (zero_add _).symm))
    · exact dn (add_left_cancel (h.trans (add_zero _).symm))
    exact not_quarter nr ds d0 dn ts tn td h
  have six : 6 ≤ E.card := by
    by_contra! bad
    obtain ⟨v,kv,f⟩ := fixed_three (S := K) (f := fun z => -z) (by omega) neg_neg revK
    exact thin (by omega) v kv f
  refine ⟨exactH,?_⟩
  intro t ht
  have mt := rev t ht
  obtain ⟨u,hu,d⟩ := exists_mem_notMem_of_card_lt_card
    (show ({t} : Finset G).card < H.card by rw [card_singleton]; omega)
  have ut : u ≠ t := fun e => d (mem_singleton.mpr e)
  have hpair : H = {t,u} := (eq_of_subset_of_card_le
    (insert_subset ht (singleton_subset_iff.mpr hu))
    (by rw [card_pair ut.symm,exactH])).symm
  have p : F t + F u ≤ 5 := by
    have eq : F t + F u = ∑ z ∈ H, F z := by
      rw [hpair,sum_insert (show t ∉ ({u} : Finset G) from fun e => ut (mem_singleton.mp e).symm),
        sum_singleton]
    omega
  have nt : -t ≠ t := by
    intro e
    have mu := rev u hu
    rw [hpair] at mu
    rcases mem_insert.mp mu with b|b
    · exact ut (neg_inj.mp (b.trans e.symm))
    exact ut (fixed u (sub hu) t (sub ht) (mem_singleton.mp b) e)
  refine ⟨mt,nt,?_⟩
  rw [hpair] at mt
  have tu : -t = u := mem_singleton.mp ((mem_insert.mp mt).resolve_left nt)
  have r : F u = F t := by dsimp [F]; rw [← tu,reverse_links]
  have w := hi t ht
  have f : F t = 2 := by omega
  dsimp [F] at f
  omega
end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem opposite {x y z : ℝ} (y0 : 0 < y) (yx : y < x) (z0 : 0 < z) (zx : z < x)
    (e : res x z = -res x y) : y+z=x := by
  let _ : Fact (0 < x) := ⟨by linarith⟩
  have eq : res x (y+z) = res x x := by
    change res x y + res x z = (x : AddCircle x)
    rw [e,add_neg_cancel,AddCircle.coe_period]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := x) (a := y)
    (x := y+z) (y := x) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩).mp eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem neg_steps (U : Finset ℝ) (x : ℝ) : (steps U (-x)).card = (steps U x).card := by
  have le (v : ℝ) : (steps U v).card ≤ (steps U (-v)).card := by
    apply card_le_card_of_injOn (fun z => z+v)
    · intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨b,by change z+v+ -v ∈ U; rw [add_neg_cancel_right]; exact a⟩
    intro _ _ _ _ e
    exact add_right_cancel e
  exact le_antisymm (by simpa only [neg_neg] using le (-x)) (le x)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem foot {U : Finset ℝ} {x : ℝ}
    (nu : U.card = 8) (xp : 0 < x)
    (nr : (U.image (res x)).card = 5)
    (nl : (steps U x).card = 3)
    {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (eq : res x a = res x b) (lt : b < a) :
    a ∈ steps U (-x) := by
  let L := steps U (-x)
  let K := U \ L
  have sub : L ⊆ U := filter_subset _ _
  have nk : K.card = 5 := by
    have n : L.card = 3 := (neg_steps U x).trans nl
    rw [show K = U \ L from rfl,card_sdiff_of_subset sub,nu,n]
  have bottom (u : ℝ) (hu : u ∈ U) : ∃ w ∈ K, res x w = res x u ∧ w ≤ u := by
    let S := U.filter fun z => res x z = res x u
    have us : u ∈ S := mem_filter.mpr ⟨hu,rfl⟩
    have ne : S.Nonempty := ⟨u,us⟩
    let w := S.min' ne
    have hw : w ∈ S := min'_mem S ne
    obtain ⟨wu,we⟩ := mem_filter.mp hw
    refine ⟨w,mem_sdiff.mpr ⟨wu,?_⟩,we,min'_le S _ us⟩
    intro h
    have h' : w+(-x) ∈ S := mem_filter.mpr ⟨(mem_filter.mp h).2,by
      change res x w + -(x : AddCircle x) = _
      rw [AddCircle.coe_period,neg_zero,add_zero,we]⟩
    have m : w ≤ w+(-x) := min'_le S _ h'
    linarith
  have all : U.image (res x) ⊆ K.image (res x) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw,we,_⟩ := bottom u hu
    exact mem_image.mpr ⟨w,hw,we⟩
  have inj : Set.InjOn (res x) ↑K := card_image_iff.mp
    (le_antisymm card_image_le (by rw [nk,← nr]; exact card_le_card all))
  obtain ⟨w,hw,we,m⟩ := bottom b hb
  by_contra h
  have e := inj (show a ∈ K from mem_sdiff.mpr ⟨ha,h⟩) hw (eq.trans we.symm)
  exact (m.trans_lt lt).ne e.symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem extreme {A B : Finset ℝ} {x a b : ℝ}
    (nu : (A ∪ B).card = 8) (xp : 0 < x)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : (steps (A ∪ B) x).card = 3)
    (rich : 3 ≤ (A.filter fun w => w+x ∈ B).card)
    (ha : a ∈ A \ B) (hb : b ∈ B \ A) :
    (∀ p ∈ A ∪ B, res x p = res x a → a ≤ p) ∧
    (∀ p ∈ A ∪ B, res x p = res x b → p ≤ b) := by
  have eq : (A.filter fun w => w+x ∈ B) = steps (A ∪ B) x := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨m,n⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_union_left _ m,mem_union_right _ n⟩
    omega
  obtain ⟨am,ab⟩ := mem_sdiff.mp ha
  obtain ⟨bm,ba⟩ := mem_sdiff.mp hb
  constructor
  · intro p hp e
    by_contra! lt
    have m := foot nu xp nr nl (mem_union_left _ am) hp e.symm lt
    have h : a+ -x ∈ steps (A ∪ B) x := mem_filter.mpr ⟨(mem_filter.mp m).2,by
      rw [add_assoc,neg_add_cancel,add_zero]; exact mem_union_left _ am⟩
    rw [← eq] at h
    have v := (mem_filter.mp h).2
    rw [add_assoc,neg_add_cancel,add_zero] at v
    exact ab v
  intro p hp e
  by_contra! lt
  have m := peak nu xp nr nl (mem_union_right _ bm) hp e.symm lt
  rw [← eq] at m
  exact ba (mem_filter.mp m).1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem unique_self {M : Finset ℝ} {x : ℝ}
    (bound : ∀ y ∈ M, 0 < y ∧ y < x) :
    let E := M.image (res x) ∪ M.image (fun y => -res x y)
    ∀ t ∈ E, ∀ u ∈ E, -t=t → -u=u → t=u := by
  intro E
  have aux (t : AddCircle x) (ht : t ∈ E) (nt : -t=t) : t=res x (x/2) := by
    have p : t ∈ M.image (res x) := by
      rcases mem_union.mp ht with q|q
      · exact q
      obtain ⟨y,hy,ey⟩ := mem_image.mp q
      exact mem_image.mpr ⟨y,hy,neg_inj.mp (ey.trans nt.symm)⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp p
    obtain ⟨y0,yx⟩ := bound _ hy
    have e := opposite y0 yx y0 yx nt.symm
    exact congrArg (res x) (by linarith : y=x/2)
  intro t ht u hu e f
  exact (aux _ ht e).trans (aux _ hu f).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem half_rich {A B M : Finset ℝ} {x a b : ℝ}
    (low : ∀ p ∈ A ∪ B, res x p = res x a → a ≤ p)
    (high : ∀ p ∈ A ∪ B, res x p = res x b → p ≤ b)
    (ha : a ∈ A \ B) (hb : b ∈ B \ A)
    (n : M.card = 5) (sum : x - (∑ y ∈ M, y) = b-a)
    (bound : ∀ y ∈ M, 0 < y ∧ y < x)
    (rich : ∀ y ∈ M, 3 ≤ (A.filter fun p => p+(-y) ∈ B).card) :
    let E := M.image (res x) ∪ M.image (fun y => -res x y)
    E.card = 5 → ∀ t ∈ E, -t=t → 3 ≤ (links ((A ∪ B).image (res x)) t).card := by
  intro E ne t ht nt
  obtain ⟨inj,nz⟩ := res_strict bound
  have eq : M.image (res x) = E := eq_of_subset_of_card_le subset_union_left
    (by rw [ne,card_image_iff.mpr inj,n])
  have injsub : Function.Injective (fun y : ℝ => x-y) := fun z w (e : x-z=x-w) => by linarith
  have flip : M.image (fun y => x-y) = M := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have m : -res x y ∈ E := mem_union_right _ (mem_image_of_mem _ hy)
      rw [← eq] at m
      obtain ⟨w,hw,ew⟩ := mem_image.mp m
      obtain ⟨y0,yx⟩ := bound _ hy
      obtain ⟨w0,wx⟩ := bound _ hw
      have q := opposite y0 yx w0 wx ew
      rw [show x-y=w by linarith]
      exact hw
    rw [card_image_of_injective M injsub]
  have sx : (∑ y ∈ M, y) = ∑ y ∈ M, (x-y) := by
    calc
      _ = ∑ y ∈ M.image (fun y => x-y), y := by rw [flip]
      _ = _ := sum_image injsub.injOn
  rw [sum_sub_distrib,sum_const,n,show (5:ℕ) • x = 5*x by simp] at sx
  rw [← eq] at ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  obtain ⟨y0,yx⟩ := bound _ hy
  have q := opposite y0 yx y0 yx nt.symm
  have ab : a=b+x+y := by linarith
  have ea : res x a = res x b + res x y := by
    rw [ab]
    change res x b + (x : AddCircle x) + res x y = _
    rw [AddCircle.coe_period,add_zero]
  have eb : res x b = res x a + res x y := by
    have yy : res x y + res x y = 0 := eq_neg_iff_add_eq_zero.mp nt.symm
    rw [ea,add_assoc,yy,add_zero]
  have diff : res x a ≠ res x b := by
    intro e
    exact nz _ hy (add_left_cancel ((ea.symm.trans e).trans (add_zero _).symm))
  let R := (A ∪ B).image (res x)
  let F := links R (res x y)
  have ra : res x a ∈ R := mem_image_of_mem _ (mem_union_left _ (mem_sdiff.mp ha).1)
  have rb : res x b ∈ R := mem_image_of_mem _ (mem_union_right _ (mem_sdiff.mp hb).1)
  have fa : res x a ∈ F := mem_filter.mpr ⟨ra,by rw [← eb]; exact rb⟩
  have fb : res x b ∈ F := mem_filter.mpr ⟨rb,by rw [← ea]; exact ra⟩
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (rich _ hy))
  obtain ⟨pa,pb⟩ := mem_filter.mp hp
  have ep : res x (p+ -y) = res x p + res x y := congrArg (res x p + ·) nt
  have fp : res x p ∈ F := mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_union_left _ pa),mem_image.mpr ⟨p+ -y,mem_union_right _ pb,ep⟩⟩
  have ap : res x a ≠ res x p := by
    intro e
    have i := low p (mem_union_left _ pa) e.symm
    have j := high _ (mem_union_right _ pb) (ep.trans ((congrArg (· + res x y) e.symm).trans eb.symm))
    linarith
  have bp : res x b ≠ res x p := by
    intro e
    have i := high p (mem_union_left _ pa) e.symm
    have j := low _ (mem_union_right _ pb) (ep.trans ((congrArg (· + res x y) e.symm).trans ea.symm))
    linarith
  have c : ({res x a,res x b,res x p} : Finset (AddCircle x)).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,diff,ap,bp,rfl⟩
  rw [← c]
  exact card_le_card (insert_subset fa (insert_subset fb (singleton_subset_iff.mpr fp)))
end
end OMA.S_g_gasca_maeztu_7.Many
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem good_onto {A B : Finset ℝ} {x y : ℝ}
    (nu : (A ∪ B).card = 8) (xp : 0 < x)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : (steps (A ∪ B) x).card = 3) (ny : 3 ≤ (A.filter fun a => a+(-y) ∈ B).card)
    (out : y ∉ dif (steps (A ∪ B) x)) (yp : 0 < y)
    (count : (links ((A ∪ B).image (res x)) (-res x y)).card = 3) :
    ∀ r ∈ links ((A ∪ B).image (res x)) (-res x y),
      r ∈ A.image (res x) ∧ r+ -res x y ∈ B.image (res x) := by
  let Y := A.filter fun a => a+(-y) ∈ B
  have aux (a b : ℝ) (ha : a ∈ Y) (hb : b ∈ Y) (eq : res x a = res x b) (lt : a < b) :
      False := by
    obtain ⟨p,q⟩ := mem_filter.mp ha
    obtain ⟨r,s⟩ := mem_filter.mp hb
    have h₁ := peak nu xp nr nl (mem_union_left _ p) (mem_union_left _ r) eq lt
    have h₂ := peak nu xp nr nl (mem_union_right _ q) (mem_union_right _ s)
      (show res x a - res x y = res x b - res x y by rw [eq]) (add_lt_add_left lt (-y))
    exact out (mem_erase.mpr ⟨yp.ne',mem_image.mpr
      ⟨(a,a+(-y)),mem_product.mpr ⟨h₁,h₂⟩,by
        change |a+ -y-a| = y
        rw [add_sub_cancel_left,abs_neg,abs_of_pos yp]⟩⟩)
  have inj : Set.InjOn (res x) ↑Y := by
    intro a ha b hb e
    rcases lt_trichotomy a b with t|t|t
    · exact (aux _ _ ha hb e t).elim
    · exact t
    exact (aux _ _ hb ha e.symm t).elim
  have eq : Y.image (res x) = links ((A ∪ B).image (res x)) (-res x y) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨p,q⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_union_left _ p),mem_image.mpr
        ⟨a+ -y,mem_union_right _ q,rfl⟩⟩
    rw [count,card_image_iff.mpr inj]
    exact ny
  intro r hr
  rw [← eq] at hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  obtain ⟨p,q⟩ := mem_filter.mp ha
  exact ⟨mem_image_of_mem _ p,mem_image.mpr ⟨a+ -y,q,rfl⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem lifted_three {L : Finset ℝ} {x : ℝ}
    (nl : L.card = 3) (bd : ∀ y ∈ dif L, 0 < y ∧ y < x) :
    (L.image (res x)).card = 3 := by
  obtain ⟨_,nz⟩ := res_strict bd
  have inj : Set.InjOn (res x) ↑L := by
    intro a ha b hb eq
    by_contra ne
    have h : |a-b| ∈ dif L := mem_erase.mpr ⟨abs_ne_zero.mpr (sub_ne_zero.mpr ne),
      mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩⟩
    apply nz _ h
    rcases le_total a b with l|l
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
      exact sub_eq_zero.mpr eq.symm
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact sub_eq_zero.mpr eq
  exact (card_image_iff.mpr inj).trans nl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem exceptions {A B : Finset ℝ} {x a b : ℝ}
    (nu : (A ∪ B).card = 8) (xp : 0 < x)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : (steps (A ∪ B) x).card = 3)
    (ha : a ∈ A \ B) (hb : b ∈ B \ A)
    (low : ∀ p ∈ A ∪ B, res x p = res x a → a ≤ p)
    (high : ∀ p ∈ A ∪ B, res x p = res x b → p ≤ b)
    (bd : ∀ y ∈ dif (steps (A ∪ B) x), 0 < y ∧ y < x)
    (cover : ∀ p ∈ (A ∪ B).image (res x), p ∉ (steps (A ∪ B) x).image (res x) →
       p ∈ A.image (res x) ∧ p ∈ B.image (res x)) : a < b := by
  let T := (steps (A ∪ B) x).image (res x)
  have ma := mem_union_left B (mem_sdiff.mp ha).1
  have mb := mem_union_right A (mem_sdiff.mp hb).1
  have ta : res x a ∈ T := by
    by_contra d
    obtain ⟨p,hp,e⟩ := mem_image.mp (cover _ (mem_image_of_mem _ ma) d).2
    have neq : a ≠ p := fun q => (mem_sdiff.mp ha).2 (q.symm ▸ hp)
    exact d (repeat_lifts nu xp nr nl ma (mem_union_right _ hp) e.symm neq)
  have tb : res x b ∈ T := by
    by_contra d
    obtain ⟨p,hp,e⟩ := mem_image.mp (cover _ (mem_image_of_mem _ mb) d).1
    have neq : b ≠ p := fun q => (mem_sdiff.mp hb).2 (q.symm ▸ hp)
    exact d (repeat_lifts nu xp nr nl mb (mem_union_left _ hp) e.symm neq)
  obtain ⟨p,hp,ep⟩ := mem_image.mp ta
  obtain ⟨q,hq,eq⟩ := mem_image.mp tb
  have p0 := low _ (mem_filter.mp hp).1 ep
  have q0 := high _ (mem_filter.mp hq).2 (by
    change res x q + (x : AddCircle x) = _
    rw [AddCircle.coe_period,add_zero,eq])
  by_cases pq : p=q
  · linarith
  have d : |p-q| ∈ dif (steps (A ∪ B) x) := mem_erase.mpr
    ⟨abs_ne_zero.mpr (sub_ne_zero.mpr pq),mem_image.mpr ⟨(q,p),mem_product.mpr ⟨hq,hp⟩,rfl⟩⟩
  have t := (abs_lt.mp (bd _ d).2).2
  linarith

end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem all_negative {A B M : Finset ℝ} {x a b : ℝ}
    (nu : (A ∪ B).card = 8) (xp : 0 < x)
    (mass : let R := (A ∪ B).image (res x)
            12 ≤ ((R ×ˢ R).image fun z => z.2 - z.1).card)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : (steps (A ∪ B) x).card = 3)
    (ha : a ∈ A \ B) (hb : b ∈ B \ A)
    (nm : M.card = 5) (sum : x - (∑ y ∈ M, y) = b-a)
    (bound : ∀ y ∈ M, 0 < y ∧ y < x)
    (large : 3 ≤ (A.filter fun w => w+x ∈ B).card)
    (good : ∀ y ∈ M, 3 ≤ (A.filter fun p => p+(-y) ∈ B).card) :
    False := by
  let U := A ∪ B
  let R := U.image (res x)
  let T := (steps U x).image (res x)
  obtain ⟨low,high⟩ := extreme nu xp nr nl large ha hb
  have rich (y : ℝ) (hy : y ∈ M) :
      0 < y ∧ y < x ∧ 3 ≤ (steps U y).card ∧ 3 ≤ (steps U (-y)).card := by
    have r : 3 ≤ (steps U (-y)).card := by
      apply (good _ hy).trans
      apply card_le_card
      intro z hz
      obtain ⟨p,q⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_union_left _ p,mem_union_right _ q⟩
    exact ⟨(bound _ hy).1,(bound _ hy).2,by rw [neg_steps] at r; exact r,r⟩
  let L := steps U x
  let E := M.image (res x) ∪ M.image (fun y => -res x y)
  let H := heavy R E
  let N := M.filter fun y => res x y ∉ H
  let J := M \ N
  have bd (y : ℝ) (hy : y ∈ M) := And.intro (rich y hy).1 (rich y hy).2.1
  obtain ⟨inj,nz⟩ := res_strict bd
  have nzE : 0 ∉ E := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact nz y hy e
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact nz y hy (neg_eq_zero.mp e)
  have nE : 5 ≤ E.card := by
    have q := card_le_card (show M.image (res x) ⊆ E from subset_union_left)
    rw [card_image_iff.mpr inj] at q
    exact nm.ge.trans q
  have symm (t : AddCircle x) (ht : t ∈ E) : -t ∈ E := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem _ hy)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [neg_neg]
    exact mem_union_left _ (mem_image_of_mem _ hy)
  have two (t : AddCircle x) (ht : t ∈ E) : 2 ≤ (links R t).card := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact two_links nu nr (nz y hy) (rich y hy).2.2.1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [reverse_links]
    exact two_links nu nr (nz y hy) (rich y hy).2.2.1
  have small : N ⊆ dif L := by
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact (project_or nu xp nr nl (bd y m).1 (rich y m).2.2.1).resolve_left
      (fun r => e (mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ m),r⟩))
  have nN := card_le_card small
  have nD : (dif L).card ≤ 3 := dif_three nl
  have ns : N ⊆ M := filter_subset _ _
  have js : J ⊆ M := sdiff_subset
  have nj : J.card = M.card - N.card := card_sdiff_of_subset ns
  have jh : J.image (res x) ⊆ H := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨m,d⟩ := mem_sdiff.mp hy
    by_contra h
    exact d (mem_filter.mpr ⟨m,h⟩)
  have nji : (J.image (res x)).card = J.card :=
    card_image_iff.mpr (fun _ ha _ hb eq => inj (js ha) (js hb) eq)
  have hh := card_le_card jh
  have nh : 2 ≤ H.card := by omega
  obtain ⟨he,rev⟩ := weak_budget nr mass nE nzE symm two (unique_self bound)
    (half_rich low high ha hb nm sum bound good) nh
  change H.card = 2 at he
  have jfull : J.image (res x) = H := eq_of_subset_of_card_le jh (by omega)
  have eq : N = dif L := eq_of_subset_of_card_le small (by omega)
  have q : (dif L).card = 3 := by omega
  have dn : dif L ⊆ M := by rw [← eq]; exact ns
  have hs : H ⊆ E := filter_subset _ _
  have sign : (dif L).image (res x) ∪ (dif L).image (fun y => -res x y) ⊆ E \ H := by
    rw [← eq]
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ (ns hy)),(mem_filter.mp hy).2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ (ns hy)),?_⟩
    intro h
    have k := (rev _ h).1
    rw [neg_neg] at k
    exact (mem_filter.mp hy).2 k
  have nT : T.card = 3 := lifted_three nl (fun _ h => bd _ (dn h))
  have sub : T ⊆ R := image_mono (res x) (show steps U x ⊆ U from filter_subset _ _)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨mt,nt,sz⟩ := rev _ ht
  have tn : t ≠ 0 := fun e => nzE (e ▸ hs ht)
  have st : t ∈ J.image (res x) := by rw [jfull]; exact ht
  have sn : -t ∈ J.image (res x) := by rw [jfull]; exact mt
  obtain ⟨y,hy,ey⟩ := mem_image.mp st
  obtain ⟨z,hz,ez⟩ := mem_image.mp sn
  have y0 := (bd _ (js hy)).1
  have z0 := (bd _ (js hz)).1
  have outY : |y| ∉ dif L := by rw [abs_of_pos y0,← eq]; exact (mem_sdiff.mp hy).2
  have outZ : |-z| ∉ dif L := by rw [abs_neg,abs_of_pos z0,← eq]; exact (mem_sdiff.mp hz).2
  have eyz : res x y = res x (-z) := by
    change res x y = -res x z
    rw [ey,ez,neg_neg]
  have cross (a : AddCircle x) (ha : a ∈ links R t) : (a ∈ T ↔ a+t ∉ T) := by
    have endpoint : a ∈ T ∨ a+t ∈ T := by
      rw [← ey] at ha ⊢
      exact hits nu xp nr nl (rich _ (js hy)).2.2.1 (rich _ (js hz)).2.2.2 outY outZ
        y0.ne' (by linarith) (by linarith) eyz (by rw [ey]; exact sz) ha
    constructor
    · intro p r
      obtain ⟨b,hb,eb⟩ := mem_image.mp p
      obtain ⟨c,hc,ec⟩ := mem_image.mp r
      have d : b ≠ c := by
        intro e
        rw [← e,eb] at ec
        exact tn (add_left_cancel (ec.symm.trans (add_zero _).symm))
      have m := sign (signed_mem (x := x) (M := dif L) hb hc d (fun _ k => k))
      rw [eb,ec,add_sub_cancel_left] at m
      exact (mem_sdiff.mp m).2 ht
    exact fun h => endpoint.resolve_right h
  
  have right := good_onto nu xp nr nl (good _ (js hz))
    (show z ∉ dif L by rw [← eq]; exact (mem_sdiff.mp hz).2) z0
    (by rw [ez,neg_neg]; exact sz)
  have left := good_onto nu xp nr nl (good _ (js hy))
    (show y ∉ dif L by rw [← eq]; exact (mem_sdiff.mp hy).2) y0
    (by rw [ey,reverse_links]; exact sz)
  rw [ez,neg_neg] at right
  rw [ey] at left
  let Common (w : AddCircle x) := w ∈ A.image (res x) ∧ w ∈ B.image (res x)
  have both (w : AddCircle x) (hw : w ∈ links R t) : Common w ∧ Common (w+t) := by
    obtain ⟨r₁,r₂⟩ := right _ hw
    have m : w+t ∈ links R (-t) :=
      mem_filter.mpr ⟨(mem_filter.mp hw).2,by rw [add_neg_cancel_right]; exact (mem_filter.mp hw).1⟩
    obtain ⟨l₁,l₂⟩ := left _ m
    rw [add_neg_cancel_right] at l₂
    exact ⟨⟨r₁,l₂⟩,l₁,r₂⟩
  have ab : a < b := by
    apply exceptions nu xp nr nl ha hb low high (fun y h => bd _ (dn h))
    change ∀ u ∈ R, u ∉ T → Common u
    obtain ⟨r,s,m,_,⟨p,hp,e⟩,fs⟩ := centre (R := R) (T := T) nr sub nT sz cross
    intro u hu out
    have h := mem_sdiff.mpr ⟨hu,out⟩
    have rs : s ∈ R \ T := by rw [fs]; simp
    have rr : r ∈ R \ T := by rw [fs]; simp
    rw [fs] at h
    rcases mem_insert.mp h with h|h
    · subst u
      have k : r-t ∈ links R t := mem_filter.mpr ⟨sub m,by rw [sub_add_cancel]; exact (mem_sdiff.mp rr).1⟩
      have k' := (both _ k).2
      rw [sub_add_cancel] at k'
      exact k'
    rw [mem_singleton.mp h]
    rcases e with e|e
    · have k : p ∈ links R t := mem_filter.mpr ⟨sub hp,by rw [← e]; exact (mem_sdiff.mp rs).1⟩
      rw [e]
      exact (both _ k).2
    have k : s ∈ links R t := mem_filter.mpr ⟨(mem_sdiff.mp rs).1,
      by rw [e,sub_add_cancel]; exact sub hp⟩
    exact (both _ k).1
  have yz : y+z=x := opposite y0 (bd _ (js hy)).2 z0 (bd _ (js hz)).2
    (by rw [ey,ez])
  have ne : y ≠ z := by
    intro qq
    exact nt (ez.symm.trans (by rw [← qq,ey]))
  have pair : ({y,z} : Finset ℝ) ⊆ M := insert_subset (js hy) (singleton_subset_iff.mpr (js hz))
  have sm := sum_sdiff pair (f := fun r => r)
  have pos : 0 ≤ ∑ r ∈ M \ {y,z}, r := sum_nonneg (fun r hr => (bd r (mem_sdiff.mp hr).1).1.le)
  rw [sum_insert (show y ∉ ({z} : Finset ℝ) from fun e => ne (mem_singleton.mp e)),sum_singleton] at sm
  linarith
end
end OMA.S_g_gasca_maeztu_7.Many
namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem only_one {A B C : Finset ℝ} {x : ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ B).card)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (many : 6 ≤ (small A B).card)
    (xl : 4 ≤ x) (top : ∀ y ∈ C, |y| ≤ x)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : ((A ∪ B).filter fun a => a+x ∈ A ∪ B).card = 3)
    (xm : x ∈ C) (only : ∀ c ∈ C, 0 < c → c=x)
    (six : (C.image fun y => |y|).card = 6) : False := by
  have ni := card_union_add_card_inter A B
  have l := card_sdiff_add_card_inter A B
  have r := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at r
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have sa := sum_sdiff (show A ∩ B ⊆ A from inter_subset_left) (f := fun z => z)
  have sb := sum_sdiff (show A ∩ B ⊆ B from inter_subset_right) (f := fun z => z)
  have ea : A \ (A ∩ B) = A \ B := by ext; simp
  have eb : B \ (A ∩ B) = B \ A := by ext; simp
  rw [ea,ha,sum_singleton] at sa
  rw [eb,hb,sum_singleton] at sb
  have am : a ∈ A \ B := by rw [ha]; simp
  have bm : b ∈ B \ A := by rw [hb]; simp
  let M := (C.erase x).image Neg.neg
  have xp : 0 < x := by linarith
  have inj : Set.InjOn (fun y : ℝ => |y|) ↑C := card_image_iff.mp (six.trans nc.symm)
  have mass := directed_mass xl (all_signs nz top rich many).1
  refine all_negative (M := M) nu xp mass nr nl am bm ?_ ?_ ?_ (rich x xm) ?_
  · dsimp [M]
    rw [card_image_of_injective _ neg_injective,card_erase_of_mem xm,nc]
  · have q : (∑ y ∈ M, y) = -(∑ c ∈ C.erase x,c) := by
      dsimp [M]
      rw [sum_image neg_injective.injOn,sum_neg_distrib]
    have k := sum_erase_add C (fun y => y) xm
    linarith
  swap
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    rw [neg_neg]
    exact rich c (mem_erase.mp hc).2
  intro y hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  obtain ⟨ne,cm⟩ := mem_erase.mp hc
  have cp : c < 0 := by
    rcases lt_trichotomy c 0 with u|u|u
    · exact u
    · exact (nz (u ▸ cm)).elim
    exact (ne (only _ cm u)).elim
  have sw : |c| ≠ |x| := fun e => ne (inj cm xm e)
  have up := top c cm
  rw [abs_of_neg cp,abs_of_pos xp] at sw
  rw [abs_of_neg cp] at up
  exact ⟨neg_pos.mpr cp,lt_of_le_of_ne up sw⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem all_sign_limit {A B C : Finset ℝ} {x : ℝ}
    (nu : (A ∪ B).card = 8) (na : A.card = 7) (nb : B.card = 7)
    (nc : C.card = 6) (nz : 0 ∉ C)
    (rich : ∀ y ∈ C, 3 ≤ (A.filter fun a => a+y ∈ B).card)
    (pos : ∃ y ∈ C, 0 < y)
    (sum : (∑ y ∈ C, y) = (∑ b ∈ B, b) - (∑ a ∈ A, a))
    (large : ∀ y ∈ C, 0 < y → 4 ≤ y)
    (many : 6 ≤ (small A B).card)
    (xl : 4 ≤ x) (top : ∀ y ∈ C, |y| ≤ x)
    (nr : ((A ∪ B).image (res x)).card = 5)
    (nl : ((A ∪ B).filter fun a => a+x ∈ A ∪ B).card = 3) :
    (C.image fun y => |y|).card ≤ 5 := by
  rcases eq_or_lt_of_le xl with e|e
  · have only (c : ℝ) (hc : c ∈ C) (p : 0 < c) : c = x := by
      have q := top c hc
      rw [abs_of_pos p] at q
      linarith [large c hc p]
    obtain ⟨c,hc,p⟩ := pos
    have xm : x ∈ C := (only c hc p) ▸ hc
    have hi : (C.image fun y => |y|).card ≤ C.card := card_image_le
    by_contra! bad
    exact only_one nu na nb nc nz rich sum many xl top nr nl xm only (by omega)
  exact five_magnitudes nu nz rich many e top nr nl
end
end OMA.S_g_gasca_maeztu_7.Many

namespace OMA.S_g_gasca_maeztu_7.Many
open Finset Audit
open scoped Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem H1_of_chains (terminal : Audit.Few.ThreeChains) :
  ∀ A B S C : Finset ℝ, (A ∪ B).card = 8 → A.card = 7 → B.card = 7 → S.card = 6 → S ⊆ A ∩ B →
    C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, 3 ≤ (A.filter fun a => a + x ∈ B).card) →
    (C.filter fun x => 0 < x).card ≤ 2 →
    (∃ x ∈ C, 0 < x) →
    (∑ x ∈ C, x) = (∑ b ∈ B, b) - (∑ a ∈ A, a) →
    (∀ x ∈ C, 0 < x → 4 ≤ x) →
    6 ≤ (((B ×ˢ A).image fun t => t.1 - t.2).filter fun d => 0 < d ∧ d ≤ 2).card →
    (∃ c ∈ C, (∀ y ∈ C, |y| ≤ |c|) ∧ 4 ≤ |c| ∧
      ((A ∪ B).image fun z : ℝ => (z : AddCircle |c|)).card = 5 ∧
      ((A ∪ B).filter fun a => a + |c| ∈ A ∪ B).card = 3) → False := by
  intro A B S C nu na nb _ _ nc nz rich _ pos sum large many upper
  obtain ⟨c,cm,top,xl,nr,nl⟩ := upper
  have six := Audit.Few.six_or_chains terminal nu na nb nc nz rich sum large many cm top nr
  have le := all_sign_limit nu na nb nc nz rich pos sum large many xl top nr nl
  omega

end OMA.S_g_gasca_maeztu_7.Many
end

section
namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def slots (S : Finset ℝ) (p : ℝ) :=
    let T := S \ steps S p
    ((S ×ˢ T).filter (fun q => res p q.1 ≠ res p q.2)).image (fun q => |q.1-q.2|)

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def ShapeCode (i j k : ℕ) :=
  (i = 2 ∧ j = 2 ∧ k = 2) ∨
  (i = 3 ∧ j = 2 ∧ k = 1) ∨
  (i = 4 ∧ j = 1 ∧ k = 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem sorted_heights {G : Type} [DecidableEq G] {R : Finset G} {h : G → ℕ}
    (nr : R.card = 3) (pos : ∀ x ∈ R, 0 < h x)
    (sum : ∑ x ∈ R, h x = 6) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, R = {a,b,c} ∧ ShapeCode (h a) (h b) (h c) := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp nr
  have nx : x ∉ ({y,z} : Finset G) := by simp only [mem_insert,mem_singleton]; grind
  have ny : y ∉ ({z} : Finset G) := by rw [mem_singleton]; grind
  rw [sum_insert nx,sum_insert ny,sum_singleton] at sum
  have hx := pos x (by simp)
  have hy := pos y (by simp)
  have hz := pos z (by simp)
  have sort (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
      (s : i+j+k = 6) (ij : j ≤ i) (jk : k ≤ j) : ShapeCode i j k := by
    unfold ShapeCode
    omega
  rcases le_total (h x) (h y) with a|a
  · rcases le_total (h y) (h z) with b|b
    · exact ⟨z,by simp,y,by simp,x,by simp,by ext; simp only [mem_insert,mem_singleton]; grind,
        sort _ _ _ hz hy hx (by omega) b a⟩
    rcases le_total (h x) (h z) with c|c
    · exact ⟨y,by simp,z,by simp,x,by simp,by ext; simp only [mem_insert,mem_singleton]; grind,
        sort _ _ _ hy hz hx (by omega) b c⟩
    exact ⟨y,by simp,x,by simp,z,by simp,by ext; simp only [mem_insert,mem_singleton]; grind,
      sort _ _ _ hy hx hz (by omega) a c⟩
  rcases le_total (h x) (h z) with b|b
  · exact ⟨z,by simp,x,by simp,y,by simp,by ext; simp only [mem_insert,mem_singleton]; grind,
      sort _ _ _ hz hx hy (by omega) b a⟩
  rcases le_total (h y) (h z) with c|c
  · exact ⟨x,by simp,z,by simp,y,by simp,by ext; simp only [mem_insert,mem_singleton]; grind,
      sort _ _ _ hx hz hy (by omega) b c⟩
  exact ⟨x,by simp,y,by simp,z,by simp,rfl,sort _ _ _ hx hy hz (by omega) a c⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem three_profiles {S : Finset ℝ} {p : ℝ}
    (ns : S.card = 6) (pp : 0 < p) (nr : (S.image (res p)).card = 3)
    (nk : (steps S p).card = 3) :
    ∃ (a b c : ℝ) (i j k : ℕ), ShapeCode i j k ∧
      S = chain a p i ∪ (chain b p j ∪ chain c p k) := by
  let R := S.image (res p)
  let F := fibre S (res p)
  let h := fun t => (F t).card
  have pos : ∀ t ∈ R, 0 < h t := by
    intro t ht
    obtain ⟨u,hu,e⟩ := mem_image.mp ht
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
  have total : S.card = ∑ t ∈ R, h t := card_eq_sum_card_fiberwise
    (show Set.MapsTo (res p) ↑S ↑R from fun _ m => mem_image_of_mem _ m)
  obtain ⟨x,hx,y,hy,z,hz,cover,kind⟩ := sorted_heights nr pos (total.symm.trans ns)
  have data := exact_chain pp (S := S) (by omega)
  obtain ⟨a,_,ia⟩ := data x hx
  obtain ⟨b,_,ib⟩ := data y hy
  obtain ⟨c,_,ic⟩ := data z hz
  refine ⟨a,b,c,h x,h y,h z,kind,?_⟩
  dsimp [h,F]
  rw [← ia,← ib,← ic]
  ext w
  have m : w ∈ S → res p w ∈ ({x,y,z} : Finset (AddCircle p)) := by
    intro hw
    rw [← cover]
    exact mem_image_of_mem _ hw
  simp only [fibre,mem_union,mem_filter]
  simp only [mem_insert,mem_singleton] at m
  grind

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem terminal_index {p z x : ℝ} {n : ℕ}
    (hx : x ∈ chain z p n) (stop : x+p ∉ chain z p n) :
    x = z + ((n-1 : ℕ) : ℝ)*p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have low := mem_range.mp hi
  have top : ¬ i+1 < n := by
    intro h
    exact stop (mem_image.mpr ⟨i+1,mem_range.mpr h,by push_cast; ring⟩)
  rw [show n-1 = i by omega]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem full_chains {p : ℝ} {S : Finset ℝ} (pp : 0 < p)
    (ns : S.card = 6) (nr : (S.image (res p)).card = 3)
    (data : ∀ t ∈ S.image (res p), ∃ z : ℝ, res p z = t ∧
      fibre S (res p) t = chain z p (fibre S (res p) t).card) :
    (steps S p).card = 3 := by
  let T := S \ steps S p
  have inj : Set.InjOn (res p) ↑T := by
    intro x hx y hy e
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    obtain ⟨k,l⟩ := mem_sdiff.mp hy
    obtain ⟨z,_,f⟩ := data _ (mem_image_of_mem _ i)
    have last (a : ℝ) (m : a ∈ S) (r : res p a = res p x) (n : a ∉ steps S p) :
        a = z + (((fibre S (res p) (res p x)).card - 1 : ℕ) : ℝ)*p := by
      apply terminal_index
      · rw [← f]
        exact mem_filter.mpr ⟨m,r⟩
      rw [← f]
      exact fun h => n (mem_filter.mpr ⟨m,(mem_filter.mp h).1⟩)
    exact (last _ i rfl j).trans (last _ k e.symm l).symm
  have sub : T.image (res p) ⊆ S.image (res p) :=
    image_mono (res p) (show T ⊆ S from sdiff_subset)
  have b := card_le_card sub
  rw [card_image_iff.mpr inj] at b
  have t : T.card + (steps S p).card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have u := top (U := S) pp
  omega

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem pack {G : Type} [DecidableEq G] {Y : Finset ℝ} {R H : Finset G}
    (K : ℝ → Finset G) (h : H.card ≤ 2)
    (many : ∀ y ∈ Y, 3 ≤ (K y).card)
    (sub : ∀ y ∈ Y, K y ⊆ R)
    (inter : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → K y ∩ K z ⊆ H)
    (ne : Y.Nonempty) : Y.card + 2 ≤ R.card := by
  have cost (T : Finset ℝ) (t : T ⊆ Y) (tn : T.Nonempty) :
      T.card + 2 ≤ (T.biUnion K).card := by
    induction T using Finset.induction_on with
    | empty => obtain ⟨x,hx⟩ := tn; exact (notMem_empty x hx).elim
    | @insert y U hy ih =>
      have i := t (mem_insert_self _ _)
      have u : U ⊆ Y := (subset_insert _ _).trans t
      have m := many y i
      rw [card_insert_of_notMem hy,biUnion_insert]
      by_cases v : U.Nonempty
      · have ov : K y ∩ U.biUnion K ⊆ H := by
          intro p hp
          obtain ⟨k,d⟩ := mem_inter.mp hp
          obtain ⟨z,hz,f⟩ := mem_biUnion.mp d
          exact inter _ i _ (u hz) (fun e => hy (e.symm ▸ hz)) (mem_inter.mpr ⟨k,f⟩)
        have e := card_union_add_card_inter (K y) (U.biUnion K)
        have b := card_le_card ov
        have := ih u v
        omega
      have n : U.card = 0 := by
        by_contra! e
        exact v (card_pos.mp (by omega))
      have q := card_le_card (show K y ⊆ K y ∪ U.biUnion K from subset_union_left)
      omega
  refine (cost Y (Subset.refl _) ne).trans (card_le_card ?_)
  intro x hx
  obtain ⟨y,hy,z⟩ := mem_biUnion.mp hx
  exact sub _ hy z

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem many_lifts {G : Type} [AddCommGroup G] [DecidableEq G]
    {U M : Finset ℝ} {u : ℝ → G} {b v : G}
    (one : ∀ a ∈ U, ∀ c ∈ U, u a = u c → a ≠ c → u a = b)
    (vn : v ≠ 0) (ne : M.Nonempty)
    (step : ∀ y ∈ M, ∀ a, u (a+y) = u a + v)
    (rich : ∀ y ∈ M, 3 ≤ (steps U y).card) :
    M.card + 2 ≤ ((U.image u).filter fun p => p+v ∈ U.image u).card := by
  let K (t : ℝ) := (steps U t).image u
  refine pack (H := {b,b-v}) K card_le_two ?_ ?_ ?_ ne
  · exact fun y hy => (rich y hy).trans (project_rich one vn (step y hy)).ge
  · intro y hy p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨aa,ay⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ aa,mem_image.mpr ⟨a+y,ay,step y hy a⟩⟩
  intro y hy z hz yz p hp
  obtain ⟨py,pz⟩ := mem_inter.mp hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp py
  obtain ⟨c,hc,e⟩ := mem_image.mp pz
  obtain ⟨aa,ay⟩ := mem_filter.mp ha
  obtain ⟨ca,cz⟩ := mem_filter.mp hc
  by_cases ac : a = c
  · subst c
    have eq : u (a+y) = b := one _ ay _ cz (by rw [step y hy,step z hz])
      (fun t => yz (add_left_cancel t))
    rw [step y hy] at eq
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_sub_iff_add_eq.mpr eq)))
  exact mem_insert.mpr (Or.inl (one _ aa _ ca e.symm ac))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem no_single_tall {U E : Finset ℝ} {p : ℝ} {b : AddCircle p}
    (pl : 4 ≤ p) (nr : (U.image (res p)).card = 5)
    (one : ∀ a ∈ U, ∀ c ∈ U, res p a = res p c → a ≠ c → res p a = b)
    (many : 6 ≤ (small U U).card) (n : 8 ≤ E.card)
    (data : ∀ y ∈ E, res p y ≠ 0 ∧ 3 ≤ (steps U y).card) : False := by
  let R := U.image (res p)
  let T := E.image (res p)
  let F := fun t => E.filter fun y => res p y = t
  let C := fun t => (R.filter fun z => z+t ∈ R).card - 1
  have nz : 0 ∉ T := by
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact (data y hy).1 e
  have low (t : AddCircle p) (ht : t ∈ T) : (F t).card + 1 ≤ C t := by
    obtain ⟨z,hz,ze⟩ := mem_image.mp ht
    have step (y : ℝ) (hy : y ∈ F t) (a : ℝ) : res p (a+y) = res p a + t :=
      congrArg (fun v => res p a + v) (mem_filter.mp hy).2
    have e := many_lifts one (show t ≠ 0 from fun k => nz (k ▸ ht))
      (show (F t).Nonempty from ⟨z,mem_filter.mpr ⟨hz,ze⟩⟩) step
      (fun y hy => (data y (mem_filter.mp hy).1).2)
    change (F t).card + 2 ≤ (R.filter fun a => a+t ∈ R).card at e
    dsimp [C]
    omega
  have total : E.card = ∑ t ∈ T, (F t).card := card_eq_sum_card_fiberwise
    (show Set.MapsTo (res p) ↑E ↑T from fun _ h => mem_image_of_mem _ h)
  have cost : (∑ t ∈ T, ((F t).card+1)) ≤ ∑ t ∈ T, C t := sum_le_sum low
  rw [sum_add_distrib,← total,sum_const,smul_eq_mul,mul_one] at cost
  have budget := excess_budget nr nz
  have mass := directed_mass pl many
  change 12 ≤ ((R ×ˢ R).image fun q => q.2 - q.1).card at mass
  change (∑ t ∈ T, C t) + ((R ×ˢ R).image fun q => q.2 - q.1).card ≤ 21 at budget
  have tiny : T.card ≤ 1 := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < E.card by omega)
  have yt : res p y ∈ T := mem_image_of_mem _ hy
  have sub : E ⊆ F (res p y) := fun z hz => mem_filter.mpr ⟨hz,
    card_le_one.mp tiny _ (mem_image_of_mem _ hz) _ yt⟩
  have l := card_le_card sub
  have m := low _ yt
  have hi : C (res p y) ≤ R.card :=
    (Nat.sub_le _ _).trans (card_le_card (filter_subset _ _))
  change R.card = 5 at nr
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem four_nonzero_exclude {U D : Finset ℝ} {p : ℝ}
    (pl : 4 ≤ p) (nu : U.card = 8) (nr : (U.image (res p)).card = 5)
    (many : 6 ≤ (small U U).card) (nd : D.card = 4)
    (inj : Set.InjOn (fun y : ℝ => |y|) ↑D)
    (data : ∀ y ∈ D, res p y ≠ 0 ∧ 3 ≤ (steps U y).card) :
    ∀ b, (fibre U (res p) b).card ≤ 3 := by
  intro b
  by_contra! big
  have one := unique_tall nu nr big
  let E := D ∪ D.image Neg.neg
  have dis : Disjoint D (D.image Neg.neg) := by
    apply disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have e : -x = x := inj hy hx (abs_neg x)
    have z : x = 0 := by linarith
    exact (data x hx).1 (by rw [z]; rfl)
  have n : E.card = 8 := by
    dsimp [E]
    rw [card_union_of_disjoint dis,card_image_of_injective _ neg_injective,nd]
  refine no_single_tall pl nr one many n.ge ?_
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact data y h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  change -res p x ≠ 0 ∧ 3 ≤ (steps U (-x)).card
  rw [reverse_count]
  exact ⟨neg_ne_zero.mpr (data x hx).1,(data x hx).2⟩

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem extra_points {p a b : ℝ} {S : Finset ℝ} (ns : S.card = 6)
    (nr : (S.image (res p)).card = 3)
    (nu : ((insert a (insert b S)).image (res p)).card = 5) :
    (insert a (insert b S)).card = 8 := by
  have first : a ∉ insert b S := by
    intro h
    rw [insert_eq_of_mem h,image_insert] at nu
    have q := card_insert_le (res p b) (S.image (res p))
    omega
  have second : b ∉ S := by
    intro h
    rw [insert_eq_of_mem h,image_insert] at nu
    have q := card_insert_le (res p a) (S.image (res p))
    omega
  rw [card_insert_of_notMem first,card_insert_of_notMem second,ns]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem three_chain_bound {S D : Finset ℝ} {p a b : ℝ}
    (pl : 4 ≤ p) (ns : S.card = 6) (nd : D.card = 4)
    (inj : Set.InjOn (fun x : ℝ => |x|) ↑D)
    (nr : (S.image (res p)).card = 3)
    (nu : ((insert a (insert b S)).image (res p)).card = 5)
    (hit : ∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y)
    (short : 6 ≤ (small (insert a S) (insert b S)).card) :
    ∀ t, (fibre S (res p) t).card ≤ 3 := by
  let U := insert a (insert b S)
  have su : S ⊆ U := (subset_insert _ _).trans (subset_insert _ _)
  have l : insert a S ⊆ U := insert_subset (mem_insert_self _ _) su
  have r : insert b S ⊆ U := subset_insert _ _
  have m : 6 ≤ (small U U).card := by
    apply short.trans
    apply card_le_card
    intro d hd
    obtain ⟨h,k⟩ := mem_filter.mp hd
    obtain ⟨⟨c,e⟩,ce,rfl⟩ := mem_image.mp h
    obtain ⟨hc,he⟩ := mem_product.mp ce
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(c,e),mem_product.mpr ⟨r hc,l he⟩,rfl⟩,k⟩
  have data : ∀ y ∈ D, res p y ≠ 0 ∧ 3 ≤ (steps U y).card := by
    intro y hy
    obtain ⟨i,_,g⟩ := hit y hy
    refine ⟨i,le_trans g (card_le_card ?_)⟩
    intro z hz
    obtain ⟨za,zb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨l za,r zb⟩
  intro t
  refine le_trans (card_le_card ?_) (four_nonzero_exclude pl (extra_points ns nr nu)
    nu m nd inj data t)
  intro y hy
  exact mem_filter.mpr ⟨su (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

end
end Few

end OMA.S_g_gasca_maeztu_7.Audit
end

section
namespace ManyTest
open Finset OMA.S_g_gasca_maeztu_7.Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private structure M where
  triple : Bool
  v : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  p : ℝ
  t : ℝ

namespace M
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def core (m : M) : List ℝ :=
  if m.triple then [0,m.p,m.p+m.p,m.v,m.v+m.p,m.w]
  else [0,m.p,m.v,m.v+m.p,m.w,m.w+m.p]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def low (m : M) : List ℝ :=
  if m.triple then [0,m.p,m.v] else [0,m.v,m.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def gaps (s t : List ℝ) : List ℝ := s.flatMap fun a => t.map fun b => b-a
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def arrows (m : M) : List ℝ := gaps (m.a :: m.core) (m.b :: m.core)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def nine (m : M) : List ℝ :=
  [m.v,m.w,m.w-m.v,m.a,m.a-m.v,m.a-m.w,m.b,m.b-m.v,m.b-m.w]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def ten (m : M) : List ℝ := (m.b-m.a) :: m.nine

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def equivalent (p x y : ℝ) : Prop := res p x = res p y ∨ res p x = -res p y

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private structure Valid (m : M) : Prop where
  period : 4 ≤ m.p
  different : ∀ x ∈ m.ten, res m.p x ≠ 0
  outside : m.t ∉ gaps m.low m.low
  shorts : ∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧
    (x = m.b-m.a ∨ ∃ y ∈ m.nine, equivalent m.p x y)
  labels : ∃ x y z : ℝ, let L := [m.t,x,y,z]
    (L.map (fun r => |r|)).Nodup ∧
    m.t+x+y+z=m.b-m.a ∧
    ∀ d ∈ L, res m.p d ≠ 0 ∧ d ∈ gaps m.core m.core ∧
      3 ≤ m.arrows.count d ∧ (0 < d → 4 ≤ d)
end M
end
end ManyTest
end

namespace OMA.S_g_gasca_maeztu_7.Audit
open Finset
open scoped Classical

namespace Few
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem base_size {S : Finset ℝ} {p a : ℝ} {i : ℕ} (pp : 0 < p)
    (sub : chain a p i ⊆ S) (bound : ∀ t, (fibre S (res p) t).card ≤ 3) : i ≤ 3 := by
  let f : ℕ → ℝ := fun n => a + (n : ℝ)*p
  have inj : Function.Injective f := by
    intro u v e
    have g := mul_right_cancel₀ pp.ne' (add_left_cancel e : (u:ℝ)*p = (v:ℝ)*p)
    exact_mod_cast g
  have per (n : ℕ) : res p (f n) = res p a := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [show f (n+1) = f n + p by dsimp [f]; push_cast; ring]
      exact (show res p (f n + p) = res p (f n) from AddCircle.coe_add_period _ _).trans ih
  have incl : (range i).image f ⊆ fibre S (res p) (res p a) := by
    intro y hy
    refine mem_filter.mpr ⟨sub hy,?_⟩
    obtain ⟨n,_,rfl⟩ := mem_image.mp hy
    exact per _
  have b := (card_le_card incl).trans (bound _)
  rwa [card_image_of_injective _ inj,card_range] at b

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def Explicit222 : Prop :=
  ∀ (p a b u v w : ℝ) (D : Finset ℝ),
    let S := ({u,u+p,v,v+p,w,w+p} : Finset ℝ)
    4 ≤ p → S.card = 6 → (S.image (res p)).card = 3 →
    ((insert a (insert b S)).image (res p)).card = 5 →
    List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p)) →
    D.card = 4 → Set.InjOn (fun x : ℝ => |x|) ↑D →
    (∑ y ∈ D, y) = b-a →
    (∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y) →
    (∀ y ∈ D, 0 < y → 4 ≤ y) →
    6 ≤ (small (insert a S) (insert b S)).card → False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def Explicit321 : Prop :=
  ∀ (p a b u v w : ℝ) (D : Finset ℝ),
    let S := ({u,u+p,u+p+p,v,v+p,w} : Finset ℝ)
    4 ≤ p → S.card = 6 → (S.image (res p)).card = 3 →
    ((insert a (insert b S)).image (res p)).card = 5 →
    List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p)) →
    D.card = 4 → Set.InjOn (fun x : ℝ => |x|) ↑D →
    (∑ y ∈ D, y) = b-a →
    (∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y) →
    (∀ y ∈ D, 0 < y → 4 ≤ y) →
    6 ≤ (small (insert a S) (insert b S)).card → False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem profile_res {p u y : ℝ} {i : ℕ} (m : y ∈ chain u p i) :
    res p y = res p u := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp m
  suffices h : ∀ n : ℕ, res p (u + (n:ℝ)*p) = res p u from h k
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u + ((n+1:ℕ):ℝ)*p = (u + (n:ℝ)*p) + p by push_cast; ring]
    exact (show res p (u + (n:ℝ)*p + p) = res p (u + (n:ℝ)*p) from
      AddCircle.coe_add_period _ _).trans ih

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem distinct_five {p a b u v w : ℝ} {i j k : ℕ} {S : Finset ℝ}
    (ns : ((insert a (insert b S)).image (res p)).card = 5)
    (e : S = chain u p i ∪ (chain v p j ∪ chain w p k)) :
    List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p)) := by
  let L := [u,v,w,a,b].map (res p)
  have inc : (insert a (insert b S)).image (res p) ⊆ L.toFinset := by
    intro r mr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp mr
    rw [e] at hy
    simp only [mem_insert,mem_union] at hy
    rw [List.mem_toFinset]
    rcases hy with rfl|rfl|h|h|h
    · simp [L]
    · simp [L]
    · rw [profile_res h]; simp [L]
    · rw [profile_res h]; simp [L]
    · rw [profile_res h]; simp [L]
  have bound := card_le_card inc
  rw [ns] at bound
  have card : L.toFinset.card = L.length := Nat.le_antisymm
    (List.toFinset_card_le L) (show 5 ≤ L.toFinset.card from bound)
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (L : Multiset (AddCircle p)))).mp card

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem profile_one (u p : ℝ) : chain u p 1 = {u} := by
  simp [chain]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem profile_succ (u p : ℝ) (n : ℕ) :
    chain u p (n+1) = insert (u + (n:ℝ)*p) (chain u p n) := by
  rw [chain,chain,range_add_one,image_insert]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem profile_two (u p : ℝ) : chain u p 2 = {u,u+p} := by
  rw [profile_succ u p 1,profile_one,Nat.cast_one,one_mul]
  exact pair_comm _ _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem profile_three (u p : ℝ) : chain u p 3 = {u,u+p,u+p+p} := by
  rw [profile_succ u p 2,profile_two,show u+(2:ℕ)*p = u+p+p by push_cast; ring]
  ext x
  simp only [mem_insert,mem_singleton]
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reduce_explicit (test222 : Explicit222) (test321 : Explicit321) : ThreeChains := by
  intro S D p a b pl ns nd inj nr nu data sum hit large many
  have pp : 0 < p := by linarith
  have k := full_chains pp ns nr data
  obtain ⟨u,v,w,i,j,l,kind,e⟩ := three_profiles ns pp nr k
  have cap := three_chain_bound pl ns nd inj nr nu hit many
  have lim := base_size pp (show chain u p i ⊆ S by rw [e]; exact subset_union_left) cap
  have shape : (i = 2 ∧ j = 2 ∧ l = 2) ∨ (i = 3 ∧ j = 2 ∧ l = 1) := by
    unfold ShapeCode at kind
    omega
  have distinct := distinct_five nu e
  rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have eq : S = {u,u+p,v,v+p,w,w+p} := by
      rw [e,profile_two,profile_two,profile_two]
      ext x
      simp only [mem_insert,mem_union,mem_singleton]
      grind
    clear e
    subst S
    exact test222 p a b u v w D pl ns nr nu distinct nd inj sum hit large many
  have eq : S = {u,u+p,u+p+p,v,v+p,w} := by
    rw [e,profile_three,profile_two,profile_one]
    ext x
    simp only [mem_insert,mem_union,mem_singleton]
    grind
  clear e
  subst S
  exact test321 p a b u v w D pl ns nr nu distinct nd inj sum hit large many

end
end Few
end OMA.S_g_gasca_maeztu_7.Audit

namespace OMA.S_g_gasca_maeztu_7.Audit.Few
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def Weak222 : Prop :=
  ∀ (p a b u v w : ℝ) (D : Finset ℝ),
    let S := ({u,u+p,v,v+p,w,w+p} : Finset ℝ)
    4 ≤ p → S.card = 6 → (S.image (res p)).card = 3 →
    ((insert a (insert b S)).image (res p)).card = 5 →
    List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p)) →
    D.card = 4 → Set.InjOn (fun x : ℝ => |x|) ↑D →
    (∑ y ∈ D, y) = b-a →
    (∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y) →
    (∀ y ∈ D, 0 < y → 4 ≤ y) →
    6 ≤ (small (insert a S) (insert b S)).card →
    ∀ d ∈ D, (∀ x ∈ ({u,v,w} : Finset ℝ), ∀ y ∈ ({u,v,w} : Finset ℝ), d ≠ y-x) →
    (d = v+p-u ∨ d = v-(u+p)) → False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def Weak321 : Prop :=
  ∀ (p a b u v w : ℝ) (D : Finset ℝ),
    let S := ({u,u+p,u+p+p,v,v+p,w} : Finset ℝ)
    4 ≤ p → S.card = 6 → (S.image (res p)).card = 3 →
    ((insert a (insert b S)).image (res p)).card = 5 →
    List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p)) →
    D.card = 4 → Set.InjOn (fun x : ℝ => |x|) ↑D →
    (∑ y ∈ D, y) = b-a →
    (∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y) →
    (∀ y ∈ D, 0 < y → 4 ≤ y) →
    6 ≤ (small (insert a S) (insert b S)).card →
    ∀ d ∈ D, (∀ x ∈ ({u,u+p,v} : Finset ℝ), ∀ y ∈ ({u,u+p,v} : Finset ℝ), d ≠ y-x) →
    False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem weak_exists {D : Finset ℝ} {p : ℝ}
    (u v w : ℝ) (nd : D.card = 4) (inj : Set.InjOn (fun x : ℝ => |x|) ↑D)
    (nz : ∀ d ∈ D, res p d ≠ 0) :
    ∃ d ∈ D, ∀ x ∈ ({u,v,w} : Finset ℝ), ∀ y ∈ ({u,v,w} : Finset ℝ), d ≠ y-x := by
  let L : Finset ℝ := {|u-v|,|u-w|,|v-w|}
  have cap : L.card ≤ 3 := by
    have z := card_insert_le |u-v| ({|u-w|,|v-w|} : Finset ℝ)
    have y := card_insert_le |u-w| ({|v-w|} : Finset ℝ)
    rw [card_singleton] at y
    exact z.trans (Nat.succ_le_succ y)
  obtain ⟨q,hq,out⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (D.image fun d => |d|).card by rw [card_image_iff.mpr inj,nd]; omega)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
  have ne : d ≠ 0 := by
    intro e
    exact nz d hd (by rw [e]; rfl)
  refine ⟨d,hd,?_⟩
  intro x hx y hy eq
  rw [eq] at out ne
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact ne (sub_self _)
  · exact out (by rw [abs_sub_comm]; simp [L])
  · exact out (by rw [abs_sub_comm]; simp [L])
  · exact out (by simp [L])
  · exact ne (sub_self _)
  · exact out (by rw [abs_sub_comm]; simp [L])
  · exact out (by simp [L])
  · exact out (by simp [L])
  · exact ne (sub_self _)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem pair_base (p u v w : ℝ) :
    ({u,u+p,v,v+p,w,w+p} : Finset ℝ) =
    ({u,v,w} : Finset ℝ) ∪ ({u,v,w} : Finset ℝ).image (· + p) := by
  rw [image_insert,image_insert,image_singleton]
  ext x
  simp only [mem_union,mem_insert,mem_singleton]
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem orient {p u v w d : ℝ} {S : Finset ℝ}
    (e : S = {u,u+p,v,v+p,w,w+p})
    (nz : res p d ≠ 0) (hit : live S d)
    (low : ∀ x ∈ ({u,v,w} : Finset ℝ), ∀ y ∈ ({u,v,w} : Finset ℝ), d ≠ y-x) :
    ∃ i j k : ℝ, ({i,j,k} : Finset ℝ) = {u,v,w} ∧ (d = j+p-i ∨ d = j-(i+p)) := by
  let T : Finset ℝ := {u,v,w}
  obtain ⟨x,hx,hy⟩ := hit
  rw [e,pair_base] at hx hy
  have indices : ∃ i ∈ T, ∃ j ∈ T, d = j+p-i ∨ d = j-(i+p) := by
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g
    · exact (low x h (x+d) g (by abel)).elim
    · obtain ⟨j,hj,hje⟩ := mem_image.mp g
      exact ⟨x,h,j,hj,Or.inl (by linarith)⟩
    · obtain ⟨i,hi,hie⟩ := mem_image.mp h
      exact ⟨i,hi,x+d,g,Or.inr (by linarith)⟩
    obtain ⟨i,hi,hie⟩ := mem_image.mp h
    obtain ⟨j,hj,hje⟩ := mem_image.mp g
    exact (low i hi j hj (by linarith)).elim
  obtain ⟨i,hi,j,hj,q⟩ := indices
  have ne : i ≠ j := by
    intro eq
    have per : res p (j+p) = res p j := AddCircle.coe_add_period _ _
    apply nz
    rcases q with h|h
    · rw [h,eq]
      exact sub_eq_zero.mpr per
    rw [h,eq]
    exact sub_eq_zero.mpr per.symm
  refine ⟨i,j,?_⟩
  simp only [T,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨w,rfl,q⟩
  · exact ⟨v,by ext; simp only [mem_insert,mem_singleton]; grind,q⟩
  · exact ⟨w,by ext; simp only [mem_insert,mem_singleton]; grind,q⟩
  · exact (ne rfl).elim
  · exact ⟨u,by ext; simp only [mem_insert,mem_singleton]; grind,q⟩
  · exact ⟨v,by ext; simp only [mem_insert,mem_singleton]; grind,q⟩
  · exact ⟨u,by ext; simp only [mem_insert,mem_singleton]; grind,q⟩
  · exact (ne rfl).elim

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reduce_222 (test : Weak222) : Explicit222 := by
  intro p a b u v w D S pl ns nr nu _ nd inj sum hit large many
  obtain ⟨d,hd,low⟩ := weak_exists (p := p) u v w nd inj (fun y hy => (hit y hy).1)
  obtain ⟨i,j,k,perm,dir⟩ :=
    orient (u := u) (v := v) (w := w) rfl (hit d hd).1 (hit d hd).2.1 low
  have e : S = {i,i+p,j,j+p,k,k+p} := by
    dsimp [S]
    rw [pair_base,pair_base,perm]
  have ch : S = chain i p 2 ∪ (chain j p 2 ∪ chain k p 2) := by
    rw [e,profile_two,profile_two,profile_two]
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    grind
  have dist := distinct_five nu ch
  have av : ∀ x ∈ ({i,j,k} : Finset ℝ), ∀ y ∈ ({i,j,k} : Finset ℝ), d ≠ y-x := by
    rw [perm]
    exact low
  rw [e] at ns nr nu hit many
  exact test p a b i j k D pl ns nr nu dist nd inj sum hit large many d hd av dir

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reduce_321 (test : Weak321) : Explicit321 := by
  intro p a b u v w D S pl ns nr nu dist nd inj sum hit large many
  obtain ⟨d,hd,low⟩ := weak_exists (p := p) u (u+p) v nd inj (fun y hy => (hit y hy).1)
  exact test p a b u v w D pl ns nr nu dist nd inj sum hit large many d hd low

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem reduce_weak (test222 : Weak222) (test321 : Weak321) : ThreeChains :=
  reduce_explicit (reduce_222 test222) (reduce_321 test321)

end
end OMA.S_g_gasca_maeztu_7.Audit.Few

namespace ManyTest
open Finset OMA.S_g_gasca_maeztu_7.Audit OMA.S_g_gasca_maeztu_7.Audit.Few
open scoped Classical
noncomputable section

namespace Lift

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def norm (k : Bool) (p a b u v w d : ℝ) : M :=
  ⟨k,v-u,w-u,a-u,b-u,p,d⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem norm_sub (x y z : ℝ) : (x-z)-(y-z)=x-y := by abel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem nine_norm (k : Bool) (p a b u v w d : ℝ) :
    (norm k p a b u v w d).nine =
      [v-u,w-u,w-v,a-u,a-v,a-w,b-u,b-v,b-w] := by
  simp only [M.nine,norm,norm_sub]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem ten_norm (k : Bool) (p a b u v w d : ℝ) :
    (norm k p a b u v w d).ten =
      [b-a,v-u,w-u,w-v,a-u,a-v,a-w,b-u,b-v,b-w] := by
  rw [M.ten,nine_norm]
  simp only [norm,norm_sub]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem res_diff {p x y : ℝ} : res p (x-y) = res p x - res p y := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem different_norm {p a b u v w d : ℝ} {k : Bool}
    (dist : List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p))) :
    ∀ x ∈ (norm k p a b u v w d).ten, res p x ≠ 0 := by
  rw [ten_norm]
  simp at dist
  simp [res_diff,sub_eq_zero]
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem arrows_count_aux (s t : List ℝ) (d : ℝ) :
    (s.toFinset.filter fun x => x+d ∈ t).card ≤ (M.gaps s t).count d := by
  induction s with
  | nil => simp [M.gaps]
  | cons x s ih =>
    have gap : M.gaps (x::s) t = t.map (fun y => y-x) ++ M.gaps s t := rfl
    rw [List.toFinset_cons,filter_insert,gap,List.count_append]
    split
    · rename_i hx
      have pos : 0 < (t.map (fun y => y-x)).count d :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨x+d,hx,add_sub_cancel_left x d⟩)
      exact (card_insert_le x _).trans (by omega)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem norm_arrow {A B : Finset ℝ} {u d : ℝ} {s t : List ℝ}
    (hs : ∀ x ∈ A, x-u ∈ s) (ht : ∀ x ∈ B, x-u ∈ t)
    (rich : good A B d) : 3 ≤ (M.gaps s t).count d := by
  apply le_trans rich
  apply le_trans _ (arrows_count_aux s t d)
  apply card_le_card_of_injOn (fun x => x-u)
  · intro x hx
    obtain ⟨m,n⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (hs x m),?_⟩
    rw [show x-u+d = x+d-u by abel]
    exact ht _ n
  intro x _ y _ eq
  linarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem norm_live {S : Finset ℝ} {u d : ℝ} {s : List ℝ}
    (hs : ∀ x ∈ S, x-u ∈ s) (hd : live S d) :
    d ∈ M.gaps s s := by
  obtain ⟨x,hx,hy⟩ := hd
  exact List.mem_flatMap.mpr ⟨x-u,hs _ hx,List.mem_map.mpr ⟨x+d-u,hs _ hy,by abel⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem norm_low {T : Finset ℝ} {u d : ℝ} {s : List ℝ}
    (hs : ∀ r ∈ s, ∃ x ∈ T, r = x-u)
    (out : ∀ x ∈ T, ∀ y ∈ T, d ≠ y-x) :
    d ∉ M.gaps s s := by
  intro h
  obtain ⟨x,hx,eq⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,hye⟩ := List.mem_map.mp eq
  obtain ⟨i,hi,rfl⟩ := hs _ hx
  obtain ⟨j,hj,rfl⟩ := hs _ hy
  exact out i hi j hj (by linarith)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem label_list {D : Finset ℝ} {d a b : ℝ}
    (nd : D.card = 4) (inj : Set.InjOn (fun x : ℝ => |x|) ↑D)
    (hd : d ∈ D) (sum : (∑ y ∈ D, y) = b-a) :
    ∃ x y z, ([d,x,y,z].map (fun t => |t|)).Nodup ∧
      d+x+y+z = b-a ∧ ∀ r ∈ [d,x,y,z], r ∈ D := by
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp
    (show (D.erase d).card = 3 by rw [card_erase_of_mem hd,nd])
  have eq : D = {d,x,y,z} := by rw [← e,insert_erase hd]
  have out : d ∉ ({x,y,z} : Finset ℝ) := by rw [← e]; exact notMem_erase _ _
  refine ⟨x,y,z,?_,?_,?_⟩
  · have sub : (D.image fun t => |t|) =
        ([d,x,y,z].map fun t => |t|).toFinset := by
      rw [eq]
      simp
    have n := card_image_iff.mpr inj
    rw [nd,sub] at n
    exact (Multiset.toFinset_card_eq_card_iff_nodup
      (m := (([d,x,y,z].map fun t => |t|) : Multiset ℝ))).mp n
  · rw [eq,sum_insert out,sum_insert (show x ∉ ({y,z} : Finset ℝ) by simp [xy,xz]),
      sum_insert (show y ∉ ({z} : Finset ℝ) by simp [yz]),sum_singleton] at sum
    linarith
  rw [eq]
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem labels_norm {D S : Finset ℝ} {p a b u v w d : ℝ} {k : Bool}
    (nd : D.card = 4) (inj : Set.InjOn (fun x : ℝ => |x|) ↑D)
    (sum : (∑ y ∈ D, y) = b-a)
    (hit : ∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y)
    (large : ∀ y ∈ D, 0 < y → 4 ≤ y) (hd : d ∈ D)
    (core : ∀ x ∈ S, x-u ∈ (norm k p a b u v w d).core) :
    let m := norm k p a b u v w d
    ∃ x y z : ℝ, let L := [m.t,x,y,z]
      (L.map (fun r => |r|)).Nodup ∧
      m.t+x+y+z = m.b-m.a ∧
      ∀ r ∈ L, res m.p r ≠ 0 ∧ r ∈ M.gaps m.core m.core ∧
        3 ≤ m.arrows.count r ∧ (0 < r → 4 ≤ r) := by
  intro m
  obtain ⟨x,y,z,n,e,inside⟩ := label_list nd inj hd sum
  refine ⟨x,y,z,n,?_,?_⟩
  · change d+x+y+z = (b-u)-(a-u)
    linarith
  intro r hr
  have rD := inside r hr
  obtain ⟨nz,alive,rich⟩ := hit r rD
  refine ⟨nz,norm_live core alive,?_,large r rD⟩
  apply norm_arrow (u := u) _ _ rich
  · intro c hc
    rcases mem_insert.mp hc with rfl|h
    · exact List.mem_cons_self
    exact List.mem_cons.mpr (Or.inr (core _ h))
  intro c hc
  rcases mem_insert.mp hc with rfl|h
  · exact List.mem_cons_self
  exact List.mem_cons.mpr (Or.inr (core _ h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem nine_cover {u v w a b p x y : ℝ}
    (hx : x = a ∨ res p x = res p u ∨ res p x = res p v ∨ res p x = res p w)
    (hy : y = b ∨ res p y = res p u ∨ res p y = res p v ∨ res p y = res p w)
    (ne : res p (y-x) ≠ 0) :
    y-x = b-a ∨ ∃ z ∈ [v-u,w-u,w-v,a-u,a-v,a-w,b-u,b-v,b-w], M.equivalent p (y-x) z := by
  have xy : res p x ≠ res p y := fun e => ne (sub_eq_zero.mpr e.symm)
  rcases hx with ha|ha|ha|ha <;> rcases hy with hb|hb|hb|hb
  · left; rw [ha,hb]
  · exact Or.inr ⟨a-u,by simp, Or.inr (by rw [ha,res_diff,res_diff,hb,neg_sub])⟩
  · exact Or.inr ⟨a-v,by simp, Or.inr (by rw [ha,res_diff,res_diff,hb,neg_sub])⟩
  · exact Or.inr ⟨a-w,by simp, Or.inr (by rw [ha,res_diff,res_diff,hb,neg_sub])⟩
  · exact Or.inr ⟨b-u,by simp, Or.inl (by rw [hb,res_diff,res_diff,ha])⟩
  · exact (xy (ha.trans hb.symm)).elim
  · exact Or.inr ⟨v-u,by simp, Or.inl (by rw [res_diff,res_diff,ha,hb])⟩
  · exact Or.inr ⟨w-u,by simp, Or.inl (by rw [res_diff,res_diff,ha,hb])⟩
  · exact Or.inr ⟨b-v,by simp, Or.inl (by rw [hb,res_diff,res_diff,ha])⟩
  · exact Or.inr ⟨v-u,by simp, Or.inr (by rw [res_diff,res_diff,ha,hb,neg_sub])⟩
  · exact (xy (ha.trans hb.symm)).elim
  · exact Or.inr ⟨w-v,by simp, Or.inl (by rw [res_diff,res_diff,ha,hb])⟩
  · exact Or.inr ⟨b-w,by simp, Or.inl (by rw [hb,res_diff,res_diff,ha])⟩
  · exact Or.inr ⟨w-u,by simp, Or.inr (by rw [res_diff,res_diff,ha,hb,neg_sub])⟩
  · exact Or.inr ⟨w-v,by simp, Or.inr (by rw [res_diff,res_diff,ha,hb,neg_sub])⟩
  · exact (xy (ha.trans hb.symm)).elim

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem norm_short {p a b u v w d : ℝ} {k : Bool} {S : Finset ℝ} (pl : 4 ≤ p)
    (cover : ∀ x ∈ S, res p x = res p u ∨ res p x = res p v ∨ res p x = res p w)
    (many : 6 ≤ (small (insert a S) (insert b S)).card) :
    let m := norm k p a b u v w d
    ∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧
      (x = m.b-m.a ∨ ∃ y ∈ m.nine, M.equivalent m.p x y) := by
  intro m
  let s := small (insert a S) (insert b S)
  refine ⟨s,many,?_⟩
  intro r hr
  obtain ⟨h,pos,le⟩ := mem_filter.mp hr
  refine ⟨pos,le,?_⟩
  have nz := (res_strict (M := s) (x := p) (by
    intro y hy
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
    exact ⟨h1,by linarith⟩)).2 r hr
  obtain ⟨⟨y,x⟩,hxy,h⟩ := mem_image.mp h
  change y-x = r at h
  obtain ⟨hy,hx⟩ := mem_product.mp hxy
  have left : x = a ∨ res p x = res p u ∨ res p x = res p v ∨ res p x = res p w :=
    (mem_insert.mp hx).imp_right (cover x)
  have right : y = b ∨ res p y = res p u ∨ res p y = res p v ∨ res p y = res p w :=
    (mem_insert.mp hy).imp_right (cover y)
  rw [← h] at nz ⊢
  rcases nine_cover left right nz with eq|eq
  · left
    change y-x = (b-u)-(a-u)
    linarith
  right
  change ∃ z ∈ (norm k p a b u v w d).nine, M.equivalent p (y-x) z
  rwa [nine_norm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem normalise {S D T : Finset ℝ} {p a b u v w d : ℝ} {k : Bool}
    (pl : 4 ≤ p)
    (dist : List.Pairwise (· ≠ ·) ([u,v,w,a,b].map (res p)))
    (nd : D.card = 4) (inj : Set.InjOn (fun x : ℝ => |x|) ↑D)
    (sum : (∑ y ∈ D, y) = b-a)
    (hit : ∀ y ∈ D, res p y ≠ 0 ∧ live S y ∧ good (insert a S) (insert b S) y)
    (large : ∀ y ∈ D, 0 < y → 4 ≤ y)
    (many : 6 ≤ (small (insert a S) (insert b S)).card)
    (hd : d ∈ D) (out : ∀ x ∈ T, ∀ y ∈ T, d ≠ y-x)
    (cover : ∀ x ∈ S, res p x = res p u ∨ res p x = res p v ∨ res p x = res p w)
    (core : ∀ x ∈ S, x-u ∈ (norm k p a b u v w d).core)
    (low : ∀ r ∈ (norm k p a b u v w d).low, ∃ x ∈ T, r = x-u) :
    (norm k p a b u v w d).Valid := by
  exact ⟨pl,different_norm (k := k) (d := d) dist,norm_low low out,
    norm_short (k := k) (d := d) pl cover many,
    labels_norm nd inj sum hit large hd core⟩

end Lift
open Lift

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem bridge (h : ∀ m : M, m.Valid →
    (m.triple = false → m.t = m.v + m.p ∨ m.t = m.v - m.p) → False) :
    OMA.S_g_gasca_maeztu_7.Audit.Few.ThreeChains := by
  apply reduce_weak
  · intro p a b u v w D S pl _ _ _ dist nd inj sum hit large many d hd out dir
    apply h (Lift.norm false p a b u v w d)
    · apply normalise pl dist nd inj sum hit large many hd out
      · intro x hx
        have per (t : ℝ) : res p (t+p) = res p t := AddCircle.coe_add_period _ _
        simp only [S,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inl (per u)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (per v))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr (per w))
      · intro x hx
        simp only [S,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · simp [M.core,Lift.norm]
        · rw [show u+p-u = p by abel]; simp [M.core,Lift.norm]
        · simp [M.core,Lift.norm]
        · rw [show v+p-u = v-u+p by abel]; simp [M.core,Lift.norm]
        · simp [M.core,Lift.norm]
        · rw [show w+p-u = w-u+p by abel]; simp [M.core,Lift.norm]
      intro r hr
      simp [M.low,Lift.norm] at hr
      rcases hr with rfl|rfl|rfl
      · exact ⟨u,by simp,(sub_self _).symm⟩
      · exact ⟨v,by simp,rfl⟩
      · exact ⟨w,by simp,rfl⟩
    intro _
    change d = v-u+p ∨ d = v-u-p
    rcases dir with e|e
    · left; linarith
    · right; linarith
  intro p a b u v w D S pl _ _ _ dist nd inj sum hit large many d hd out
  apply h (Lift.norm true p a b u v w d)
  · apply normalise pl dist nd inj sum hit large many hd out
    · intro x hx
      have per (t : ℝ) : res p (t+p) = res p t := AddCircle.coe_add_period _ _
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inl (per u)
      · exact Or.inl ((per _).trans (per u))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl (per v))
      · exact Or.inr (Or.inr rfl)
    · intro x hx
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · simp [M.core,Lift.norm]
      · rw [show u+p-u = p by abel]; simp [M.core,Lift.norm]
      · rw [show u+p+p-u = p+p by abel]; simp [M.core,Lift.norm]
      · simp [M.core,Lift.norm]
      · rw [show v+p-u = v-u+p by abel]; simp [M.core,Lift.norm]
      · simp [M.core,Lift.norm]
    intro r hr
    simp [M.low,Lift.norm] at hr
    rcases hr with zz|zz|zz <;> rw [zz]
    · exact ⟨u,by simp,(sub_self _).symm⟩
    · exact ⟨u+p,by simp,by abel⟩
    · exact ⟨v,by simp,rfl⟩
  intro q
  exact False.elim ((by decide : true ≠ false) q)

end
end ManyTest

namespace ManyTest.Centred
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

end ManyTest.Centred

namespace ManyTest
open Finset OMA.S_g_gasca_maeztu_7.Audit
open scoped Classical
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def mirror (m : M) : M :=
  ⟨m.triple,m.p-m.v,m.p+m.p-m.w,m.p+m.p-m.b,m.p+m.p-m.a,m.p,m.t⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem mirror_twice (m : M) : mirror (mirror m) = m := by
  cases m
  simp [mirror]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem delta_mirror (m : M) : (mirror m).b - (mirror m).a = m.b-m.a := by
  dsimp [mirror]
  abel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem flip_blocks (x y z a b c : ℝ) :
    List.Perm [x,y,z,a,b,c] [z,y,x,b,a,c] := by
  exact (List.Perm.swap y x [z,a,b,c]).trans
    ((List.Perm.cons y (List.Perm.swap z x [a,b,c])).trans
      ((List.Perm.swap z y [x,a,b,c]).trans
        (List.Perm.cons z (List.Perm.cons y (List.Perm.cons x (List.Perm.swap b a [c]))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem perm_core {m : M} (h : m.triple = true) :
    List.Perm (mirror m).core (m.core.map fun x => m.p+m.p-x) := by
  simp only [M.core,mirror,h,if_true,List.map_cons,List.map_nil]
  rw [sub_zero,show m.p+m.p-m.p=m.p by abel,sub_self,
    show m.p-m.v+m.p = m.p+m.p-m.v by abel,
    show m.p+m.p-(m.v+m.p) = m.p-m.v by abel]
  exact flip_blocks _ _ _ _ _ _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem count_perm {s s' t t' : List ℝ} (p : List.Perm s s') (q : List.Perm t t') (d : ℝ) :
    (M.gaps s t).count d = (M.gaps s' t').count d := by
  unfold M.gaps
  rw [(p.flatMap_right (fun a => t.map fun b => b-a)).count_eq d]
  clear p
  induction s' with
  | nil => simp
  | cons x xs ih =>
    have eq := (q.map (fun y => y-x)).count_eq d
    simp only [List.flatMap_cons,List.count_append] at ih ⊢
    rw [eq,ih]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem count_column (s t : List ℝ) (z d : ℝ) :
    (M.gaps s (z::t)).count d =
      (s.map (fun x => z-x)).count d + (M.gaps s t).count d := by
  induction s with
  | nil => simp [M.gaps]
  | cons x xs ih =>
    simp only [M.gaps,List.flatMap_cons,List.map_cons,List.count_append,List.count_cons] at ih ⊢
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem count_transpose (s t : List ℝ) (c d : ℝ) :
    (M.gaps (t.map fun y => c-y) (s.map fun x => c-x)).count d = (M.gaps s t).count d := by
  induction s with
  | nil => induction t with
    | nil => rfl
    | cons y ys ih => exact ih
  | cons x xs ih =>
    rw [List.map_cons,count_column,ih]
    have eq : (t.map fun y => c-y).map (fun z => c-x-z) = t.map fun y => y-x := by
      rw [List.map_map]
      exact List.map_congr_left (fun y _ => show c-x-(c-y) = y-x by abel)
    rw [eq]
    simp only [M.gaps,List.flatMap_cons,List.count_append]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem mirror_arrows {m : M} (h : m.triple = true) (d : ℝ) :
    (mirror m).arrows.count d = m.arrows.count d := by
  have p := perm_core h
  exact (count_perm (List.Perm.cons (mirror m).a p) (List.Perm.cons (mirror m).b p) d).trans
    (count_transpose (m.a::m.core) (m.b::m.core) (m.p+m.p) d)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem mirror_gaps {m : M} (h : m.triple = true) {d : ℝ}
    (mem : d ∈ M.gaps m.core m.core) : d ∈ M.gaps (mirror m).core (mirror m).core := by
  have p := perm_core h
  apply List.count_pos_iff.mp
  rw [count_perm p p d,count_transpose]
  exact List.count_pos_iff.mpr mem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem mirror_nine (m : M) {y : ℝ} (mem : y ∈ m.nine) :
    ∃ z ∈ (mirror m).nine, res m.p z = -res m.p y := by
  let p := m.p
  have per (x : ℝ) : res p (p-x) = -res p x := by
    rw [Lift.res_diff,show res p p = 0 from AddCircle.coe_period _,zero_sub]
  have two (x : ℝ) : res p (p+p-x) = -res p x := by
    rw [show p+p-x = p-x+p by abel]
    exact (show res p (p-x+p) = res p (p-x) from AddCircle.coe_add_period _ _).trans (per x)
  simp [M.nine] at mem
  rcases mem with e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact ⟨p-m.v,by simp [M.nine,mirror,p],per _⟩
  · exact ⟨p+p-m.w,by simp [M.nine,mirror,p],two _⟩
  · exact ⟨p+p-m.w-(p-m.v),by simp [M.nine,mirror,p],
      by rw [show p+p-m.w-(p-m.v) = p-(m.w-m.v) by abel]; exact per _⟩
  · exact ⟨p+p-m.a,by simp [M.nine,mirror,p],two _⟩
  · exact ⟨p+p-m.a-(p-m.v),by simp [M.nine,mirror,p],
      by rw [show p+p-m.a-(p-m.v) = p-(m.a-m.v) by abel]; exact per _⟩
  · exact ⟨p+p-m.a-(p+p-m.w),by simp [M.nine,mirror,p],
      congrArg (res m.p) (show p+p-m.a-(p+p-m.w) = -(m.a-m.w) by abel)⟩
  · exact ⟨p+p-m.b,by simp [M.nine,mirror,p],two _⟩
  · exact ⟨p+p-m.b-(p-m.v),by simp [M.nine,mirror,p],
      by rw [show p+p-m.b-(p-m.v) = p-(m.b-m.v) by abel]; exact per _⟩
  · exact ⟨p+p-m.b-(p+p-m.w),by simp [M.nine,mirror,p],
      congrArg (res m.p) (show p+p-m.b-(p+p-m.w) = -(m.b-m.w) by abel)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem mirror_valid {m : M} (h : m.triple = true) (ok : m.Valid) : (mirror m).Valid := by
  refine ⟨ok.period,?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with e|e
    · rw [e,delta_mirror]
      exact ok.different _ List.mem_cons_self
    obtain ⟨z,hz,q⟩ := mirror_nine (mirror m) e
    rw [mirror_twice] at hz
    intro zero
    exact ok.different z (List.mem_cons.mpr (Or.inr hz)) (q.trans (by exact (congrArg Neg.neg zero).trans neg_zero))
  · intro ht
    have low {x : ℝ} (hx : x ∈ (mirror m).low) : m.p-x ∈ m.low := by
      simp [M.low,mirror,h] at hx ⊢
      rcases hx with e|e|e <;> rw [e] <;> simp
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    apply ok.outside
    refine List.mem_flatMap.mpr ⟨m.p-y,low hy,List.mem_map.mpr ⟨m.p-x,low hx,?_⟩⟩
    exact (show m.p-x-(m.p-y) = y-x by abel).trans eq
  · obtain ⟨S,ns,k⟩ := ok.shorts
    refine ⟨S,ns,?_⟩
    intro x hx
    obtain ⟨a,b,q⟩ := k x hx
    refine ⟨a,b,?_⟩
    rcases q with e|⟨y,hy,e⟩
    · exact Or.inl (e.trans (delta_mirror m).symm)
    obtain ⟨z,hz,eq⟩ := mirror_nine m hy
    right
    refine ⟨z,hz,?_⟩
    change res m.p x = res m.p z ∨ res m.p x = -res m.p z
    rw [eq,neg_neg]
    exact Or.symm e
  obtain ⟨x,y,z,n,s,k⟩ := ok.labels
  refine ⟨x,y,z,n,s.trans (delta_mirror m).symm,?_⟩
  intro d hd
  obtain ⟨nz,a,c,l⟩ := k d hd
  exact ⟨nz,mirror_gaps h a,by rw [mirror_arrows h]; exact c,l⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private def forward (m : M) : Prop :=
  m.t = m.v+m.p ∨ m.t = m.v-(m.p+m.p) ∨ m.t = m.w ∨ m.t = m.w-m.p ∨
    m.t = m.w-(m.p+m.p) ∨ m.t = m.w-m.v ∨ m.t = m.w-(m.v+m.p)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem triple_orientation {m : M} (h : m.triple = true) (ok : m.Valid) :
    forward m ∨ forward (mirror m) := by
  obtain ⟨r,s,t,_,_,labels⟩ := ok.labels
  obtain ⟨ne,live,_,_⟩ := labels m.t List.mem_cons_self
  obtain ⟨x,hx,g⟩ := List.mem_flatMap.mp live
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp g
  change y-x = m.t at eq
  have per (z : ℝ) : res m.p (z+m.p) = res m.p z := AddCircle.coe_add_period _ _
  have p0 : res m.p m.p = res m.p 0 := AddCircle.coe_period _
  have bad {z w : ℝ} (e : z-w = m.t) (q : res m.p z = res m.p w) : False :=
    ne (e ▸ (show res m.p (z-w) = 0 from sub_eq_zero.mpr q))
  have low (i j : ℝ) (hi : i ∈ m.low) (hj : j ∈ m.low) (e : j-i = m.t) : False :=
    ok.outside (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,e⟩⟩)
  have l0 : (0 : ℝ) ∈ m.low := by simp [M.low,h]
  have lp : m.p ∈ m.low := by simp [M.low,h]
  have lv : m.v ∈ m.low := by simp [M.low,h]
  simp [M.core,h] at hx hy
  rcases hx with i|i|i|i|i|i <;> rcases hy with j|j|j|j|j|j <;> rw [i,j] at eq
  · exact (bad eq (rfl)).elim
  · exact (bad eq (p0)).elim
  · exact (bad eq ((per _).trans p0)).elim
  · exact (low _ _ l0 lv (Eq.trans (by abel) eq)).elim
  · refine Or.inl ?_
    unfold forward
    left; exact eq.symm.trans (by abel)
  · refine Or.inl ?_
    unfold forward
    right; right; left; exact eq.symm.trans (by abel)
  · exact (bad eq (p0.symm)).elim
  · exact (bad eq (rfl)).elim
  · exact (bad eq (per _)).elim
  · exact (low _ _ lp lv (Eq.trans (by abel) eq)).elim
  · exact (low _ _ l0 lv (Eq.trans (by abel) eq)).elim
  · refine Or.inl ?_
    unfold forward
    right; right; right; left; exact eq.symm.trans (by abel)
  · exact (bad eq (((per _).trans p0).symm)).elim
  · exact (bad eq ((per _).symm)).elim
  · exact (bad eq (rfl)).elim
  · refine Or.inl ?_
    unfold forward
    right; left; exact eq.symm.trans (by abel)
  · exact (low _ _ lp lv (Eq.trans (by abel) eq)).elim
  · refine Or.inl ?_
    unfold forward
    right; right; right; right; left; exact eq.symm.trans (by abel)
  · exact (low _ _ lv l0 (Eq.trans (by abel) eq)).elim
  · exact (low _ _ lv lp (Eq.trans (by abel) eq)).elim
  · refine Or.inr ?_
    unfold forward
    left; exact eq.symm.trans (by dsimp [mirror]; abel)
  · exact (bad eq (rfl)).elim
  · exact (bad eq (per _)).elim
  · refine Or.inl ?_
    unfold forward
    right; right; right; right; right; left; exact eq.symm.trans (by abel)
  · refine Or.inr ?_
    unfold forward
    right; left; exact eq.symm.trans (by dsimp [mirror]; abel)
  · exact (low _ _ lv l0 (Eq.trans (by abel) eq)).elim
  · exact (low _ _ lv lp (Eq.trans (by abel) eq)).elim
  · exact (bad eq ((per _).symm)).elim
  · exact (bad eq (rfl)).elim
  · refine Or.inl ?_
    unfold forward
    right; right; right; right; right; right; exact eq.symm.trans (by abel)
  · refine Or.inr ?_
    unfold forward
    right; right; right; right; left; exact eq.symm.trans (by dsimp [mirror]; abel)
  · refine Or.inr ?_
    unfold forward
    right; right; right; left; exact eq.symm.trans (by dsimp [mirror]; abel)
  · refine Or.inr ?_
    unfold forward
    right; right; left; exact eq.symm.trans (by dsimp [mirror])
  · refine Or.inr ?_
    unfold forward
    right; right; right; right; right; right; exact eq.symm.trans (by dsimp [mirror]; abel)
  · refine Or.inr ?_
    unfold forward
    right; right; right; right; right; left; exact eq.symm.trans (by dsimp [mirror]; abel)
  · exact (bad eq (rfl)).elim

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem bridge_oriented (test : ∀ m : M, m.Valid →
    (m.triple = false → m.t = m.v+m.p ∨ m.t = m.v-m.p) →
    (m.triple = true → forward m) → False) :
    OMA.S_g_gasca_maeztu_7.Audit.Few.ThreeChains := by
  apply bridge
  intro m ok pair
  by_cases h : m.triple = true
  · rcases triple_orientation h ok with f|f
    · exact test m ok pair (fun _ => f)
    exact test (mirror m) (mirror_valid h ok)
      (fun q => ((by decide : true ≠ false) (h.symm.trans q)).elim) (fun _ => f)
  exact test m ok pair (fun h' => (h h').elim)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem bridge_half (test : ∀ m : M, m.Valid →
    (m.triple = false → m.t = m.v+m.p ∨ m.t = m.v-m.p) →
    (m.triple = true → m.t = m.v+m.p ∨ m.t = m.v-(m.p+m.p) ∨ m.t = m.w ∨
      m.t = m.w-m.p ∨ m.t = m.w-(m.p+m.p) ∨ m.t = m.w-m.v ∨
      m.t = m.w-(m.v+m.p)) → False) :
    OMA.S_g_gasca_maeztu_7.Audit.Few.ThreeChains :=
  bridge_oriented test

end
end ManyTest

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-- Cases `3q0`, `3q5` excluding `{chart345, chart347}`, and exact subspace `chart390`. -/
def H1 : Prop :=
  ∀ (triple : Bool) (v w a b p t : ℝ),
  let core : List ℝ := if triple then [0,p,p+p,v,v+p,w] else [0,p,v,v+p,w,w+p]
  let low : List ℝ := if triple then [0,p,v] else [0,v,w]
  let gaps (s r : List ℝ) : List ℝ := s.flatMap fun x => r.map fun y => y-x
  let arrows : List ℝ := gaps (a :: core) (b :: core)
  let nine : List ℝ := [v,w,w-v,a,a-v,a-w,b,b-v,b-w]
  let ten : List ℝ := (b-a) :: nine
  let equiv (x y : ℝ) : Prop := (x : AddCircle p) = (y : AddCircle p) ∨ (x : AddCircle p) = -(y : AddCircle p)
  4 ≤ p →
  (∀ x ∈ ten, (x : AddCircle p) ≠ 0) →
  t ∉ gaps low low →
  (∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧ (x = b-a ∨ ∃ y ∈ nine, equiv x y)) →
  (∃ x y z : ℝ, let L := [t,x,y,z]
    (L.map fun r => |r|).Nodup ∧ t+x+y+z=b-a ∧
    ∀ d ∈ L, (d : AddCircle p) ≠ 0 ∧ d ∈ gaps core core ∧ 3 ≤ arrows.count d ∧ (0 < d → 4 ≤ d)) →
  ((triple = true ∧ t = v+p) ∨ (triple = true ∧ t = w-v ∧ ¬(3*v = 2*a+b-2*p ∧ 3*w = a+2*b-p) ∧ ¬(3*v = 2*a+b ∧ 3*w = a+2*b)) ∨ (triple = true ∧ t = w-(v+p) ∧ 3*v = 2*a+b-3*p ∧ 3*w = a+2*b)) → False

/-- Cases `3q1`, `3q6` excluding `{chart390}` (covering `chart392` and the rest of `3q6`). -/
def H2 : Prop :=
  ∀ (triple : Bool) (v w a b p t : ℝ),
  let core : List ℝ := if triple then [0,p,p+p,v,v+p,w] else [0,p,v,v+p,w,w+p]
  let low : List ℝ := if triple then [0,p,v] else [0,v,w]
  let gaps (s r : List ℝ) : List ℝ := s.flatMap fun x => r.map fun y => y-x
  let arrows : List ℝ := gaps (a :: core) (b :: core)
  let nine : List ℝ := [v,w,w-v,a,a-v,a-w,b,b-v,b-w]
  let ten : List ℝ := (b-a) :: nine
  let equiv (x y : ℝ) : Prop := (x : AddCircle p) = (y : AddCircle p) ∨ (x : AddCircle p) = -(y : AddCircle p)
  4 ≤ p →
  (∀ x ∈ ten, (x : AddCircle p) ≠ 0) →
  t ∉ gaps low low →
  (∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧ (x = b-a ∨ ∃ y ∈ nine, equiv x y)) →
  (∃ x y z : ℝ, let L := [t,x,y,z]
    (L.map fun r => |r|).Nodup ∧ t+x+y+z=b-a ∧
    ∀ d ∈ L, (d : AddCircle p) ≠ 0 ∧ d ∈ gaps core core ∧ 3 ≤ arrows.count d ∧ (0 < d → 4 ≤ d)) →
  ((triple = true ∧ t = v-(p+p)) ∨ (triple = true ∧ t = w-(v+p) ∧ ¬(3*v = 2*a+b-3*p ∧ 3*w = a+2*b))) → False

/-- Cases `2q0`, `2q1`, `3q4`, and exact subspace `chart345`. -/
def H3 : Prop :=
  ∀ (triple : Bool) (v w a b p t : ℝ),
  let core : List ℝ := if triple then [0,p,p+p,v,v+p,w] else [0,p,v,v+p,w,w+p]
  let low : List ℝ := if triple then [0,p,v] else [0,v,w]
  let gaps (s r : List ℝ) : List ℝ := s.flatMap fun x => r.map fun y => y-x
  let arrows : List ℝ := gaps (a :: core) (b :: core)
  let nine : List ℝ := [v,w,w-v,a,a-v,a-w,b,b-v,b-w]
  let ten : List ℝ := (b-a) :: nine
  let equiv (x y : ℝ) : Prop := (x : AddCircle p) = (y : AddCircle p) ∨ (x : AddCircle p) = -(y : AddCircle p)
  4 ≤ p →
  (∀ x ∈ ten, (x : AddCircle p) ≠ 0) →
  t ∉ gaps low low →
  (∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧ (x = b-a ∨ ∃ y ∈ nine, equiv x y)) →
  (∃ x y z : ℝ, let L := [t,x,y,z]
    (L.map fun r => |r|).Nodup ∧ t+x+y+z=b-a ∧
    ∀ d ∈ L, (d : AddCircle p) ≠ 0 ∧ d ∈ gaps core core ∧ 3 ≤ arrows.count d ∧ (0 < d → 4 ≤ d)) →
  ((triple = false ∧ (t = v+p ∨ t = v-p)) ∨ (triple = true ∧ t = w-(p+p)) ∨ (triple = true ∧ t = w-v ∧ 3*v = 2*a+b-2*p ∧ 3*w = a+2*b-p)) → False

/-- Cases `3q2`, `3q3`, and exact subspace `chart347`. -/
def H4 : Prop :=
  ∀ (triple : Bool) (v w a b p t : ℝ),
  let core : List ℝ := if triple then [0,p,p+p,v,v+p,w] else [0,p,v,v+p,w,w+p]
  let low : List ℝ := if triple then [0,p,v] else [0,v,w]
  let gaps (s r : List ℝ) : List ℝ := s.flatMap fun x => r.map fun y => y-x
  let arrows : List ℝ := gaps (a :: core) (b :: core)
  let nine : List ℝ := [v,w,w-v,a,a-v,a-w,b,b-v,b-w]
  let ten : List ℝ := (b-a) :: nine
  let equiv (x y : ℝ) : Prop := (x : AddCircle p) = (y : AddCircle p) ∨ (x : AddCircle p) = -(y : AddCircle p)
  4 ≤ p →
  (∀ x ∈ ten, (x : AddCircle p) ≠ 0) →
  t ∉ gaps low low →
  (∃ s : Finset ℝ, 6 ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 2 ∧ (x = b-a ∨ ∃ y ∈ nine, equiv x y)) →
  (∃ x y z : ℝ, let L := [t,x,y,z]
    (L.map fun r => |r|).Nodup ∧ t+x+y+z=b-a ∧
    ∀ d ∈ L, (d : AddCircle p) ≠ 0 ∧ d ∈ gaps core core ∧ 3 ≤ arrows.count d ∧ (0 < d → 4 ≤ d)) →
  ((triple = true ∧ (t = w ∨ t = w-p)) ∨ (triple = true ∧ t = w-v ∧ 3*v = 2*a+b ∧ 3*w = a+2*b)) → False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply _root_.OMA.S_g_gasca_maeztu_7.Many.H1_of_chains
  apply _root_.ManyTest.bridge_half
  intro m hm pair tri
  rcases hm with ⟨hper, hdiff, hout, hshorts, hlabels⟩
  cases hk : m.triple with
  | false =>
    exact h3 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
      (Or.inl ⟨hk, pair hk⟩)
  | true =>
    rcases tri hk with ht | ht | ht | ht | ht | ht | ht
    · exact h1 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
        (Or.inl ⟨hk, ht⟩)
    · exact h2 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
        (Or.inl ⟨hk, ht⟩)
    · exact h4 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
        (Or.inl ⟨hk, Or.inl ht⟩)
    · exact h4 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
        (Or.inl ⟨hk, Or.inr ht⟩)
    · exact h3 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
        (Or.inr (Or.inl ⟨hk, ht⟩))
    · by_cases h345 : 3 * m.v = 2 * m.a + m.b - 2 * m.p ∧ 3 * m.w = m.a + 2 * m.b - m.p
      · exact h3 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
          (Or.inr (Or.inr ⟨hk, ht, h345.1, h345.2⟩))
      · by_cases h347 : 3 * m.v = 2 * m.a + m.b ∧ 3 * m.w = m.a + 2 * m.b
        · exact h4 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
            (Or.inr ⟨hk, ht, h347.1, h347.2⟩)
        · exact h1 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
            (Or.inr (Or.inl ⟨hk, ht, h345, h347⟩))
    · by_cases h390 : 3 * m.v = 2 * m.a + m.b - 3 * m.p ∧ 3 * m.w = m.a + 2 * m.b
      · exact h1 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
          (Or.inr (Or.inr ⟨hk, ht, h390.1, h390.2⟩))
      · exact h2 m.triple m.v m.w m.a m.b m.p m.t hper hdiff hout hshorts hlabels
          (Or.inr ⟨hk, ht, h390⟩)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
