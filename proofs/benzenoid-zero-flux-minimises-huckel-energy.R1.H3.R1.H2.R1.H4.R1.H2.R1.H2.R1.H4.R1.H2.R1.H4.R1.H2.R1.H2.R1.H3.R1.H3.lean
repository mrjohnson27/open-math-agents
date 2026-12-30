import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
Weighted no-four-path base: every full star is closed if there is no four-path; smaller sectors and inherited star comparison give the weighted join.
Credit: @nlhoahiep (problem and source lattice), @damred and prior merged reduction authors (weighted framework and exact reduction), the credited catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee and Lieb–Loss for public geometric/spectral helpers.
-/

-- HuckelPublicCyclePrefix194
section

section
namespace Astra2.Zz000
open scoped SimpleGraph
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem three_clique_one_bridge_side {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H L R T : Finset V) (hunion : L∪R=H)
    (hdisj : Disjoint L R) (hT : T⊆H) (hcard : T.card=3)
    (hadj : ∀ c∈T,∀ d∈T,c≠d→G.Adj c d)
    (x y : V) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,G.Adj c d→c=x∧d=y) :
    T⊆L∨T⊆R := by
  classical
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  obtain ⟨c,hcT,hcn⟩ := Finset.not_subset.mp hr
  obtain ⟨d,hdT,hdn⟩ := Finset.not_subset.mp hl
  have HC := hT hcT
  have HD := hT hdT
  rw [←hunion] at HC HD
  have hc : c∈L := (Finset.mem_union.mp HC).resolve_right hcn
  have hd : d∈R := (Finset.mem_union.mp HD).resolve_left hdn
  have hsub : T⊆({x,y}:Finset V) := by
    intro z hz
    have HZ := hT hz
    rw [←hunion] at HZ
    rcases Finset.mem_union.mp HZ with HZ|HZ
    · have hzd : z≠d := fun e=>Finset.disjoint_left.mp hdisj HZ (e.symm ▸ hd)
      have hz0 := (hcross z HZ d hd (hadj z hz d hdT hzd)).1
      simp [hz0]
    · have hcz : c≠z := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ HZ)
      have hz0 := (hcross c hc z HZ (hadj c hcT z hz hcz)).2
      simp [hz0]
  have hle := Finset.card_le_card hsub
  have hxy : x≠y := fun e=>Finset.disjoint_left.mp hdisj hx (e.symm ▸ hy)
  rw [hcard,Finset.card_pair hxy] at hle
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem Zz056 {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem complement_connected_of_external_neighbor {V : Type*}
    (G : SimpleGraph V) (H S : Set V) (hs : S⊆H)
    (hc : (G.induce Hᶜ).Connected)
    (hout : ∀ c∈H, ∃ d, d∉H ∧ G.Adj c d) :
    (G.induce Sᶜ).Connected := by
  classical
  let L := G.induce Sᶜ
  let K := G.induce Hᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑Sᶜ) : ∃ v : ↑Hᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨d,hd,had⟩ := hout u.val hu
      let v : ↑Hᶜ := ⟨d,hd⟩
      have h : L.Adj u (f v) := had
      exact ⟨v,h.reachable⟩
    · let v : ↑Hᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hc.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hc x y).map f).trans hy.symm)
end Astra2.Zz000
end
section
namespace Astra2.Zz001.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
section
open Finset
open scoped BigOperators
namespace FluxParity
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev F₂ := ZMod 2
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤ a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤ A, ∀ b, p a b=0) ∧
      (∀ a b, p (a+1) b + p a b = h a b) ∧
      (∀ a b, p a (b+1) + p a b = v a b) ∧
      (∀ a b, p (a+1) b + p a (b+1)=d a b) := by
  have solve (x y z : F₂) (H : x+y+z=0) : x+y=z := by
    calc x+y = (x+y+z)+z := by rw [add_assoc,add_self_zero,add_zero]
         _ = z := by rw [H,zero_add]
  have sq (x y : ℤ) : h x y+h x (y+1)=v x y+v (x+1) y := by
    have H := solve _ _ _ (up x y)
    have V := solve _ _ _ (down x y)
    calc
      _ = ((h x y+v x y)+(h x (y+1)+v (x+1) y)) + (v x y+v (x+1) y) := by
        calc
          _ = h x y+h x (y+1)+(v x y+v x y)+(v (x+1) y+v (x+1) y) := by
            rw [add_self_zero,add_self_zero,add_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,add_self_zero,zero_add]
  let p (a b:ℤ) := pref A (fun x=>h x b) a
  refine ⟨p, fun a ha b => pref_left A _ a ha, ?_, ?_, ?_⟩
  · exact shift_horizontal A h hzero
  · intro a b
    rw [add_comm]
    exact shift_vertical A h v hzero vzero sq a b
  · intro a b
    have H := shift_horizontal A h hzero a b
    have V := shift_vertical A h v hzero vzero sq a b
    change p (a+1) b + p a (b+1)=d a b
    change p (a+1) b + p a b = h a b at H
    change p a b + p a (b+1) = v a b at V
    calc
      _ = (p (a+1) b+p a b)+(p a b+p a (b+1)) := by
        calc
          _ = p (a+1) b + p a (b+1) + (p a b+p a b) := by rw [add_self_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,solve _ _ _ (up a b)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤ B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩
end FluxParity
open Finset
open scoped BigOperators
namespace Zz007
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Cell := ℤ × ℤ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Vertex := ℤ × ℤ × Bool
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))
end Zz007
namespace Zz007
open FluxParity
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  obtain ⟨B,hB⟩ := (H.image Prod.snd).bddBelow
  obtain ⟨A,hA⟩ := (H.image Prod.fst).bddAbove
  refine ⟨B,A,?_,?_⟩
  · intro a b hb h
    exact (not_le_of_gt hb) (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd h)))
  · intro a b ha h
    exact (not_le_of_gt ha) (hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst h)))
end Zz007
end
end Astra2.Zz001.Geometry
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def edgeDisjointCores (H : Finset Cell) : Prop :=
  ∀ u v : Vertex, cellsOf u⊆H → cellsOf v⊆H → u≠v →
    (cellsOf u∩cellsOf v).card≤1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma edgeDisjointCores_restrict {S H : Finset Cell} (hs : S⊆H)
    (h : edgeDisjointCores H) : edgeDisjointCores S := by
  intro u v hu hv hne
  exact h u v (hu.trans hs) (hv.trans hs) hne
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem edgeDisjoint_cell_outside_neighbor (H : Finset Cell)
    (hp : edgeDisjointCores H) (c : Cell) (hc : c∈H) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj c d := by
  rcases c with ⟨a,b⟩
  let x : Cell := (a+1,b)
  let y : Cell := (a,b+1)
  let z : Cell := (a+1,b-1)
  have hxadj : cellGraph.Adj (a,b) x := (grid_neighbors ..).mpr (Or.inl rfl)
  have hyadj : cellGraph.Adj (a,b) y := (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzadj : cellGraph.Adj (a,b) z := (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  by_cases hx : x∈H
  · by_cases hy : y∈H
    · by_cases hz : z∈H
      · have hu : cellsOf (a,b,true)⊆H := by
          simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hc,x,y,hx,hy]
        have hv : cellsOf (a,b-1,false)⊆H := by
          simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hc,x,z,hx,hz]
        have hn : (a,b,true)≠(a,b-1,false) := by simp
        have hs : ({(a,b),x} : Finset Cell)⊆cellsOf (a,b,true)∩cellsOf (a,b-1,false) := by
          simp [x,cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff]
        have hc2 : ({(a,b),x} : Finset Cell).card=2 := by
          apply Finset.card_pair
          simp [x,Prod.mk.injEq]
        have hle := Finset.card_le_card hs
        have Hle := hp (a,b,true) (a,b-1,false) hu hv hn
        omega
      · exact ⟨z,hz,hzadj⟩
    · exact ⟨y,hy,hyadj⟩
  · exact ⟨x,hx,hxadj⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem edgeDisjoint_connected_subset_benzenoid (H S : Finset Cell)
    (hB : IsBenzenoid H) (hp : edgeDisjointCores H) (hs : S⊆H)
    (hn : S.Nonempty) (hconn : (cellGraph.induce (S:Set Cell)).Connected) : IsBenzenoid S := by
  refine ⟨hn,hconn,?_⟩
  exact Astra2.Zz000.complement_connected_of_external_neighbor
    cellGraph (H:Set Cell) (S:Set Cell) (fun _ h=>hs h) hB.2.2
    (fun c hc=>edgeDisjoint_cell_outside_neighbor H hp c hc)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace Zz007
open FluxParity
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem one_triangle_cut_no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w = (a₀,b₀,s))
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (hcut : d a₀ b₀ = 0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  have bot : U a₀ b₀=0 ∧ D a₀ b₀=0 := by
    cases s
    · have hU : U a₀ b₀=0 := by
        apply Uout
        intro h
        have e := huniq (a₀,b₀,true) h
        simp at e
      have e := eD a₀ b₀
      rw [hU,zero_add,hcut] at e
      exact ⟨hU,e⟩
    · have hD : D a₀ b₀=0 := by
        apply Dout
        intro h
        have e := huniq (a₀,b₀,false) h
        simp at e
      have e := eD a₀ b₀
      rw [hD,add_zero,hcut] at e
      exact ⟨e,hD⟩
  have AU (a b : ℤ) : U a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.1
    · apply Uout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,true) hsub))
  have AD (a b : ℤ) : D a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.2
    · apply Dout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,false) hsub))
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩
end Zz007
end Astra2.Zz001.Geometry
end
section
namespace Astra2.Zz001.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators
namespace FluxCycle
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev F₂ := ZMod 2
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Zz068 {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc
end FluxCycle
namespace Zz007
open FluxCycle
open scoped BigOperators
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem every_dual_cycle_contains_unique_diagonal (H : Finset Cell)
    (hB : IsBenzenoid H) (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a₀,b₀,s))
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    (c.map (⟨Subtype.val, fun {_ _} h => h⟩ :
      cellGraph.induce (H : Set Cell) →g cellGraph)).toSubgraph.Adj
      (a₀+1,b₀) (a₀,b₀+1) := by
  classical
  by_contra hnc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := Zz068 p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have hcut : d a₀ b₀=0 := by
    by_contra hn
    exact hnc ((flag_nonzero p _ _).mp hn)
  have allzero := one_triangle_cut_no_even_flags H hB a₀ b₀ s huniq h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) hcut heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)
end Zz007
end Astra2.Zz001.Geometry
end
section
namespace Astra2.Zz001.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace Zz007
open FluxParity
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem Zz079 (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩
end Zz007
end Astra2.Zz001.Geometry
end
end


-- HuckelPublicLattice423
section
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
namespace TripleLattice
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.edge_iff (e : Auto) (H : Finset Cell) (u v : Vertex) :
    IsEdge (H.image e.cell) (e.vert u) (e.vert v) ↔ IsEdge H u v := by
  unfold IsEdge
  rw [e.inter_card,e.vert.injective.ne_iff,e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective]
  constructor
  · rintro ⟨hne,hcard,c,hc,hH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨hne,hcard,d,hd,(e.mem_image_iff H d).mp hH⟩
  · rintro ⟨hne,hcard,c,hc,hH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hH⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Auto.verts_iff (e : Auto) (H : Finset Cell) (u : Vertex) :
    e.vert u∈verts (H.image e.cell) ↔ u∈verts H := by
  rw [vert_iff,vert_iff,e.cells]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨d,hd,(e.mem_image_iff (cellsOf u) d).mp hu⟩
  · rintro ⟨c,hc,hu⟩
    exact ⟨e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hu⟩
end TripleLattice
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem Auto.connected (e : Auto) (S T : Set Cell)
    (hST : ∀ c,e.cell c∈T ↔ c∈S) (hS : (cellGraph.induce S).Connected) :
    (cellGraph.induce T).Connected := by
  let E : S≃T :=
    { toFun := fun x=>⟨e.cell x.val,(hST x.val).mpr x.property⟩
      invFun := fun y=>⟨e.cell.symm y.val,(hST _).mp (by simpa using y.property)⟩
      left_inv := fun x=>Subtype.ext (by simp)
      right_inv := fun y=>Subtype.ext (by simp) }
  let g : cellGraph.induce S ≃g cellGraph.induce T :=
    { toEquiv := E
      map_rel_iff' := by
        intro x y
        change cellGraph.Adj (e.cell x.val) (e.cell y.val) ↔ cellGraph.Adj x.val y.val
        simp only [cellGraph,SimpleGraph.fromRel_adj,e.cell.injective.ne_iff,e.adjacent] }
  exact hS.map g.toHom g.surjective
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem Auto.benzenoid (e : Auto) {H : Finset Cell} (hB : IsBenzenoid H) :
    IsBenzenoid (H.image e.cell) := by
  refine ⟨hB.1.image _,?_,?_⟩
  · exact e.connected _ _ (by intro c; exact e.mem_image_iff H c) hB.2.1
  · exact e.connected _ _ (by intro c; simp only [Set.mem_compl_iff,Finset.mem_coe,e.mem_image_iff]) hB.2.2
end Astra2.Zz001.Geometry.Zz007.TripleLattice
end
section
namespace Astra2.Zz001.Geometry.Zz007.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Auto.diag (e : Auto) (r : Vertex→ℝ) : Vertex→ℝ :=
  fun u=>r (e.vert.symm u)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def Auto.vertexEquiv (e : Auto) (H : Finset Cell) : (verts H)≃(verts (H.image e.cell)) where
  toFun u:=⟨e.vert u.val,(e.verts_iff H u.val).mpr u.property⟩
  invFun v:=⟨e.vert.symm v.val,(e.verts_iff H _).mp (by simpa using v.property)⟩
  left_inv u:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)
end Astra2.Zz001.Geometry.Zz007.TripleLattice
end
end


-- HuckelRootGeometry194
section
open scoped BigOperators
namespace HuckelRootGeometry194
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Cell := ℤ × ℤ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Vertex := ℤ × ℤ × Bool
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def cells (v : Vertex) : Finset Cell :=
  match v with
  | (a,b,true) => {(a,b),(a+1,b),(a,b+1)}
  | (a,b,false) => {(a+1,b),(a,b+1),(a+1,b+1)}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def corners (c : Cell) : Finset Vertex :=
  let (a,b) := c
  {(a,b,true),(a-1,b,true),(a,b-1,true),(a-1,b-1,false),(a-1,b,false),(a,b-1,false)}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def adj (c d : Cell) : Prop :=
  (d.1-c.1,d.2-c.2) ∈ ({(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)} : Finset Cell)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
instance (c d : Cell) : Decidable (adj c d) := by unfold adj; infer_instance
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def root (s : Fin 3) : Fin 6 → Cell :=
  (![![(0, 0), (0, 1), (0, 2), (1, (-1)), (1, 0), (1, 1)], ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], ![(0, 0), (0, 1), (1, (-1)), (1, 0), (1, 1), (2, (-1))]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def core (s : Fin 3) : Fin 4 → Vertex :=
  (![![(0, (-1), false), (0, 0, false), (0, 0, true), (0, 1, true)], ![(0, 0, false), (0, 0, true), (0, 1, true), (1, 0, true)], ![(0, (-1), false), (0, 0, false), (0, 0, true), (1, (-1), true)]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def port (s : Fin 3) : Fin 6 → Vertex :=
  (![![((-1), 0, false), ((-1), 1, false), (0, 1, false), (1, 0, true), (1, (-1), true), (0, (-1), true)], ![((-1), 0, false), ((-1), 1, false), (0, 1, false), (1, 0, false), (1, (-1), false), (0, (-1), false)], ![((-1), 0, false), (0, 1, true), (1, 0, true), (1, (-1), false), (1, (-2), false), (0, (-1), true)]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def edge (s : Fin 3) : Fin 9 → Fin 6 × Fin 6 :=
  (![![(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 5), (3, 4), (4, 5)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (3, 5)]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def deleted (s : Fin 3) : Finset (Fin 9) :=
  (![{0, 1, 3, 8}, {0, 2, 3, 7}, {0, 1, 4, 6}]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coreInc (s : Fin 3) : Fin 9 → Finset (Fin 4) :=
  (![![{2}, {0}, {0, 2}, {3}, {1, 2}, {1, 3}, {3}, {0}, {1}], ![{1}, {1}, {2}, {0, 1}, {0, 2}, {2}, {0, 3}, {3}, {3}], ![{2}, {0}, {0, 2}, {1, 2}, {1}, {0, 3}, {3}, {1}, {3}]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def portInc (s : Fin 3) : Fin 9 → Finset (Fin 6) :=
  (![![{0}, {5}, ∅, {1}, ∅, ∅, {2}, {4}, {3}], ![{0}, {5}, {1}, ∅, ∅, {2}, ∅, {4}, {3}], ![{0}, {5}, ∅, ∅, {1}, ∅, {4}, {2}, {3}]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def outside (s : Fin 3) : Fin 6 → Cell :=
  (![![((-1), 1), ((-1), 1), ((-1), 2), (2, (-1)), (2, 0), (1, 2)], ![((-1), 1), ((-1), 1), ((-1), 2), (2, (-1)), (1, 2), (2, 1)], ![((-1), 1), ((-1), 1), (2, (-2)), (2, 0), (0, 2), (2, 0)]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def parent (s : Fin 3) : Fin 6 → Fin 6 :=
  (![![0, 4, 5, 4, 0, 1], ![0, 4, 4, 0, 3, 4], ![0, 3, 3, 0, 3, 3]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def level (s : Fin 3) : Fin 6 → ℕ :=
  (![![0, 2, 4, 2, 1, 3], ![0, 3, 3, 1, 2, 3], ![0, 2, 2, 1, 2, 2]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rootSet (s : Fin 3) : Finset Cell := Finset.univ.image (root s)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coreSet (s : Fin 3) : Finset Vertex := Finset.univ.image (core s)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def portSet (s : Fin 3) : Finset Vertex := Finset.univ.image (port s)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def edgeMatch (s : Fin 3) (e : Fin 9) (i j : Fin 6) : Prop :=
  edge s e = (i,j) ∨ edge s e = (j,i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
instance (s : Fin 3) (e : Fin 9) (i j : Fin 6) :
    Decidable (edgeMatch s e i j) := by unfold edgeMatch; infer_instance
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_inj : ∀ (s : Fin 3) (i j : Fin 6), root s i = root s j → i = j := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem exact_adj : ∀ (s : Fin 3) (i j : Fin 6),
    adj (root s i) (root s j) ↔ ∃ e : Fin 9, edgeMatch s e i j := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem exact_faces : ∀ (s : Fin 3) (e : Fin 9),
    corners (root s (edge s e).1) ∩ corners (root s (edge s e).2) =
      (coreInc s e).image (core s) ∪ (portInc s e).image (port s) := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_full : ∀ (s : Fin 3) (i : Fin 4), cells (core s i) ⊆ rootSet s := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_missing : ∀ (s : Fin 3) (j : Fin 6),
    (cells (port s j) \ rootSet s).card = 1 ∧
      ∃ i : Fin 4, (cells (port s j) ∩ cells (core s i)).card = 2 := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_absent_neighbor : ∀ (s : Fin 3) (i : Fin 6),
    adj (root s i) (outside s i) ∧ outside s i ∉ rootSet s ∧
      ∃ j : Fin 6, cells (port s j) \ rootSet s = {outside s i} := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem parent_tree : ∀ (s : Fin 3) (i : Fin 6), i ≠ 0 →
    level s (parent s i) < level s i ∧
      ∃ e : Fin 9, e ∉ deleted s ∧ edgeMatch s e i (parent s i) := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def evalFace (s : Fin 3) (e : Fin 9) (f : Fin 4 → ZMod 2) : ZMod 2 :=
  ∑ i ∈ coreInc s e, f i
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem deleted_rank : ∀ (s : Fin 3) (f : Fin 4 → ZMod 2),
    (∀ e : Fin 9, e ∈ deleted s → evalFace s e f = 0) →
      ∀ i : Fin 4, f i = 0 := by
  decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem cycle_cut (s : Fin 3) (f : Fin 4 → ZMod 2) (g : Fin 9 → ZMod 2)
    (h : ∀ e, g e = evalFace s e f)
    (hz : ∀ e ∈ deleted s, g e = 0) : ∀ e, g e = 0 := by
  have hzero : ∀ i, f i = 0 := deleted_rank s f (fun e he => (h e).symm.trans (hz e he))
  intro e
  rw [h]
  simp [evalFace,hzero]
end HuckelRootGeometry194
end


-- HuckelCoreOrientation195
section
namespace HuckelCoreOrientation195
open HuckelRootGeometry194 (Cell Vertex coreSet cells)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def nbr (v : Vertex) (i : Fin 3) : Vertex :=
  let (a,b,z) := v
  if z then ![(a,b,false),(a,b-1,false),(a-1,b,false)] i
  else ![(a,b,true),(a,b+1,true),(a+1,b,true)] i
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rotC (c : Cell) : Cell := (-c.2,c.1+c.2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def refC (c : Cell) : Cell := (c.2,c.1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def transC (c : Cell) (a b : ℤ) : Cell := (c.1+a,c.2+b)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rotV (v : Vertex) : Vertex :=
  let (a,b,z) := v
  if z then (-b-1,a+b,false) else (-b-1,a+b+1,true)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def refV (v : Vertex) : Vertex := (v.2.1,v.1,v.2.2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def transV (v : Vertex) (a b : ℤ) : Vertex := (v.1+a,v.2.1+b,v.2.2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def symV (n : Fin 6) (f : Bool) (v : Vertex) : Vertex :=
  (rotV^[n.val]) (if f then refV v else v)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def isoV (n : Fin 6) (f : Bool) (a b : ℤ) (v : Vertex) : Vertex :=
  transV (symV n f v) a b
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pathSet (z : Bool) (i j k : Fin 3) : Finset Vertex :=
  let v : Vertex := (0,0,z)
  let u := nbr v i
  let w := nbr u j
  let x := nbr w k
  {v,u,w,x}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def starSet (z : Bool) : Finset Vertex :=
  let v : Vertex := (0,0,z)
  insert v (Finset.univ.image (nbr v))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Cert := Fin 3 × Fin 6 × Bool × ℤ × ℤ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pathCert (z : Bool) (i j k : Fin 3) : Cert :=
  let n := (if z then 27 else 0)+i.val*9+j.val*3+k.val
  (![(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,1,true,1,0),(0,0,false,0,0),(2,0,false,0,0),(0,1,false,1,0),(2,0,true,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,-1),(2,1,false,2,-2),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(2,2,false,2,0),(0,2,true,2,-1),(0,0,false,0,0),(0,0,false,0,0),(2,1,true,2,-2),(0,0,true,0,-1),(2,2,true,2,0),(0,0,false,0,0),(0,2,false,2,-1),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,1,true,1,-1),(0,0,false,0,0),(2,2,true,2,-1),(0,1,false,1,-1),(2,2,false,2,-1),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,1),(2,1,true,1,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(2,0,true,1,-1),(0,2,true,1,1),(0,0,false,0,0),(0,0,false,0,0),(2,1,false,1,0),(0,0,true,0,1),(2,0,false,1,-1),(0,0,false,0,0),(0,2,false,1,1),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0)]:Fin 54→Cert) ⟨n,by dsimp [n]; cases z <;> simp <;> omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def starCert (z : Bool) : Cert :=
  if z then (1,1,false,1,0) else (1,0,false,0,0)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def applyCert (c : Cert) (S : Finset Vertex) : Finset Vertex :=
  S.image (isoV c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path_cert : ∀ (z : Bool) (i j k : Fin 3),
    (pathSet z i j k).card=4 →
      applyCert (pathCert z i j k) (pathSet z i j k) = coreSet (pathCert z i j k).1 := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem star_cert : ∀ z : Bool,
    applyCert (starCert z) (starSet z) = coreSet (starCert z).1 := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rot_cells (v : Vertex) : cells (rotV v) = (cells v).image rotC := by
  rcases v with ⟨a,b,z⟩
  cases z <;> ext c <;> rcases c with ⟨i,j⟩ <;> simp [cells,rotV,rotC,Finset.mem_image,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem ref_cells (v : Vertex) : cells (refV v) = (cells v).image refC := by
  rcases v with ⟨a,b,z⟩
  cases z <;> ext c <;> rcases c with ⟨i,j⟩ <;> simp [cells,refV,refC,Finset.mem_image,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem trans_cells (v : Vertex) (a b : ℤ) :
    cells (transV v a b) = (cells v).image (fun c => transC c a b) := by
  rcases v with ⟨x,y,z⟩
  cases z <;> ext c <;> rcases c with ⟨i,j⟩ <;> simp [cells,transV,transC,Finset.mem_image,Prod.mk.injEq] <;> omega
end HuckelCoreOrientation195
end


-- HuckelCoreOrientationBridge195
section
namespace HuckelCoreOrientationBridge195
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001.Geometry.Zz007
open HuckelCoreOrientation195
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nbr_complete (u v : ℤ×ℤ×Bool) :
    lace u v ↔ ∃ i : Fin 3, v=nbr u i := by
  rcases u with ⟨a,b,z⟩
  cases z
  · rw [lace_down]; simp [Fin.exists_fin_succ,nbr]
  · rw [lace_up]; simp [Fin.exists_fin_succ,nbr]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nbr_translate (u : ℤ×ℤ×Bool) (i : Fin 3) (a b : ℤ) :
    nbr (transV u a b) i = transV (nbr u i) a b := by
  rcases u with ⟨x,y,z⟩
  cases z <;> fin_cases i <;> simp [nbr,transV,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem translate_inj (a b : ℤ) : Function.Injective (fun v => transV v a b) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simp [transV,Prod.mk.injEq] at h ⊢
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem translate_back (v : ℤ×ℤ×Bool) (a b : ℤ) :
    transV (transV v a b) (-a) (-b)=v := by
  rcases v with ⟨x,y,z⟩
  simp [transV,Prod.mk.injEq]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_orientation {u v w x : ℤ×ℤ×Bool}
    (huv : lace u v) (hvw : lace v w) (hwx : lace w x)
    (hc : ({u,v,w,x}:Finset (ℤ×ℤ×Bool)).card=4) :
    ∃ (a b : ℤ) (shape : Fin 3) (n : Fin 6) (f : Bool) (dx dy : ℤ),
      ({u,v,w,x}:Finset (ℤ×ℤ×Bool)).image
        (fun y => isoV n f dx dy (transV y a b)) = HuckelRootGeometry194.coreSet shape := by
  obtain ⟨i,rfl⟩ := (nbr_complete u v).mp huv
  obtain ⟨j,rfl⟩ := (nbr_complete _ w).mp hvw
  obtain ⟨k,rfl⟩ := (nbr_complete _ x).mp hwx
  rcases u with ⟨a,b,z⟩
  let S := pathSet z i j k
  have he : ({(a,b,z),nbr (a,b,z) i,
      nbr (nbr (a,b,z) i) j,nbr (nbr (nbr (a,b,z) i) j) k}:Finset _) =
      S.image (fun y => transV y a b) := by
    simp only [S,pathSet,Finset.image_insert,Finset.image_singleton,←nbr_translate]
    simp [transV]
  have hcard : S.card=4 := by
    rw [←Finset.card_image_of_injective S (translate_inj a b),←he]
    exact hc
  let c := pathCert z i j k
  have hcert := path_cert z i j k hcard
  refine ⟨-a,-b,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,?_⟩
  rw [he,Finset.image_image]
  have hf : (fun y => isoV c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
      (transV y (-a) (-b))) ∘ (fun y => transV y a b) =
      (isoV c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) := by
    funext y; simp [Function.comp_def,translate_back]
  rw [hf]
  exact hcert
end HuckelCoreOrientationBridge195
end


-- HuckelLatticeOrientation424
section
open scoped SimpleGraph BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelRootGeometry194 (Cell Vertex coreSet)
open HuckelCoreOrientation195 HuckelCoreOrientationBridge195
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelLatticeOrientation424
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rotateCell : Equiv.Perm Cell where
  toFun := rotC
  invFun := fun c=>(c.1+c.2,-c.1)
  left_inv := by rintro ⟨a,b⟩;simp [rotC]
  right_inv := by rintro ⟨a,b⟩;simp [rotC]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rotateVert : Equiv.Perm Vertex where
  toFun := rotV
  invFun := fun v=>if v.2.2 then (v.1+v.2.1,-v.1-1,false) else (v.1+v.2.1+1,-v.1-1,true)
  left_inv := by rintro ⟨a,b,z⟩;cases z <;>simp [rotV] <;> omega
  right_inv := by rintro ⟨a,b,z⟩;cases z <;>simp [rotV] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rotateAuto : Auto where
  cell := rotateCell
  vert := rotateVert
  cells v := rot_cells v
  adjacent := by
    rintro ⟨a,b⟩ ⟨x,y⟩
    simp only [cellAdj,rotateCell,Equiv.coe_fn_mk,rotC, Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq]
    omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def translateCell (a b:ℤ) : Equiv.Perm Cell where
  toFun := fun c=>transC c a b
  invFun := fun c=>transC c (-a) (-b)
  left_inv := by rintro ⟨x,y⟩;simp [transC]
  right_inv := by rintro ⟨x,y⟩;simp [transC]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def translateVert (a b:ℤ) : Equiv.Perm Vertex where
  toFun := fun v=>transV v a b
  invFun := fun v=>transV v (-a) (-b)
  left_inv := by intro v;exact translate_back v a b
  right_inv := by intro v;simpa using translate_back v (-a) (-b)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def translateAuto (a b:ℤ) : Auto where
  cell := translateCell a b
  vert := translateVert a b
  cells v := trans_cells v a b
  adjacent := by
    rintro ⟨x,y⟩ ⟨p,q⟩
    simp only [cellAdj,translateCell,Equiv.coe_fn_mk,transC,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq]
    omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rotIter : ℕ→Auto
  | 0=>ident
  | n+1=>(rotIter n).trans rotateAuto
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotIter_vert (n:ℕ) (v:Vertex):(rotIter n).vert v=(rotV^[n]) v:=by
  induction n generalizing v with
  | zero=>rfl
  | succ n ih=>
    change rotV ((rotIter n).vert v)=(rotV^[n+1]) v
    rw [ih,Function.iterate_succ_apply']
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def certAuto (a b:ℤ) (n:Fin 6) (f:Bool) (dx dy:ℤ):Auto:=
  (((translateAuto a b).trans (if f then swap else ident)).trans (rotIter n.val)).trans (translateAuto dx dy)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem certAuto_vert (a b:ℤ) (n:Fin 6) (f:Bool) (dx dy:ℤ) (v:Vertex):
    (certAuto a b n f dx dy).vert v=isoV n f dx dy (transV v a b):=by
  cases f <;>
  simp only [certAuto,Auto.trans,Equiv.trans_apply, Bool.false_eq_true,if_false,if_true,
    translateAuto,translateVert,Equiv.coe_fn_mk,isoV,symV,swap,swapVert,ident,Equiv.refl_apply,refV,rotIter_vert]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_auto {u v w x:Vertex} (huv:Astra2.Zz001.Geometry.Zz007.lace u v)
    (hvw:Astra2.Zz001.Geometry.Zz007.lace v w) (hwx:Astra2.Zz001.Geometry.Zz007.lace w x)
    (hc:({u,v,w,x}:Finset Vertex).card=4):
    ∃ e:Auto,∃ s:Fin 3,({u,v,w,x}:Finset Vertex).image e.vert=coreSet s:=by
  obtain ⟨a,b,s,n,f,dx,dy,h⟩:=path_orientation huv hvw hwx hc
  refine ⟨certAuto a b n f dx dy,s,?_⟩
  have he:((certAuto a b n f dx dy).vert:Vertex→Vertex)=(fun y=>isoV n f dx dy (transV y a b)):=funext (certAuto_vert a b n f dx dy)
  rw [he]
  exact h
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem star_auto (v:Vertex):
    ∃ e:Auto,∃ s:Fin 3,(insert v (Finset.univ.image (nbr v))).image e.vert=coreSet s:=by
  obtain ⟨a,b,z⟩:=v
  let c:=starCert z
  have hset:(insert (a,b,z) (Finset.univ.image (nbr (a,b,z))))=
      (starSet z).image (fun y=>transV y a b):=by
    simp only [starSet,Finset.image_insert,Finset.image_image,Function.comp_def,←nbr_translate]
    simp [transV]
  have hc:=star_cert z
  refine ⟨certAuto (-a) (-b) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2,c.1,?_⟩
  rw [hset,Finset.image_image]
  have hf:((certAuto (-a) (-b) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2).vert:Vertex→Vertex) ∘ (fun y=>transV y a b)=
      isoV c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2:=by
    funext y;simp [Function.comp_def,certAuto_vert,translate_back]
  rw [hf]
  exact hc
end HuckelLatticeOrientation424
end


-- HuckelPublicTriangle427
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Zz016 (a b : ℤ) (s : Bool) {z : Cell}
    (hz : z∈cellsOf (a,b,s)) : a≤ z.1 ∧ b≤ z.2 := by
  cases s <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hz
  all_goals rcases hz with rfl|rfl|rfl <;> simp <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma actual_cellsOf_injective : Function.Injective cellsOf := by
  intro u v e
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨c,d,t⟩
  have ha : (a,b+1)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hb : (a+1,b)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hc : (c,d+1)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hd : (c+1,d)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hca := (Zz016 c d t (e ▸ ha)).1
  have hdb := (Zz016 c d t (e ▸ hb)).2
  have hac := (Zz016 a b s (e.symm ▸ hc)).1
  have hbd := (Zz016 a b s (e.symm ▸ hd)).2
  have E1 : c=a := by omega
  have E2 : d=b := by omega
  subst c d
  cases s <;> cases t
  · rfl
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [←e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma Zz017 (u v : Vertex) (hne : u≠v) :
    (cellsOf u∩cellsOf v).card≤2 := by
  have hle := Finset.card_le_card (Finset.inter_subset_left :
    cellsOf u∩cellsOf v⊆cellsOf u)
  rw [cells_card] at hle
  by_contra hn
  have he : (cellsOf u∩cellsOf v).card=3 := by omega
  have hu : cellsOf u∩cellsOf v=cellsOf u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [he,cells_card])
  have hv : cellsOf u∩cellsOf v=cellsOf v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [he,cells_card])
  exact hne (actual_cellsOf_injective (hu.symm.trans hv))
end Astra2.Zz001.Geometry.Zz007
end


-- HuckelFourScope428
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid)
open HuckelRootGeometry194 (Cell Vertex)
open HuckelCoreOrientation195 HuckelCoreOrientationBridge195
open Astra2.Zz001.Geometry.Zz007 (lace lace_symm Zz017)
namespace HuckelFourScope428
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Full (H:Finset Cell) (u:Vertex):Prop:=cellsOf u⊆H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Closed (H:Finset Cell) (C:Finset Vertex):Prop:=
  (∀ a∈C,Full H a)∧∀ a∈C,∀ p,Full H p→p∉C→(cellsOf a∩cellsOf p).card≤1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def ThreeScope (H:Finset Cell):Prop:=
  ∀ u v w:Vertex,Full H u→Full H v→Full H w→u≠w→lace u v→lace v w→Closed H {u,v,w}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def FourScope (H:Finset Cell):Prop:=
  ∀ u v w z:Vertex,Full H u→Full H v→Full H w→Full H z→u≠w→v≠z→u≠z→lace u v→lace v w→lace w z→Closed H {u,v,w,z}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def FourPath (H:Finset Cell):Prop:=
  ∃ u v w z:Vertex,Full H u∧Full H v∧Full H w∧Full H z∧u≠w∧v≠z∧u≠z∧lace u v∧lace v w∧lace w z
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def star (v:Vertex):Finset Vertex:=insert v (Finset.univ.image (nbr v))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def FullStar (H:Finset Cell):Prop:=∃ v:Vertex,∀ w∈star v,Full H w
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem closed_restrict {S H:Finset Cell} {C:Finset Vertex} (hs:S⊆H)
    (h:Closed H C) (hf:∀ v∈C,Full S v):Closed S C:=
  ⟨hf,fun a ha p hp hnot=>h.2 a ha p (hp.trans hs) hnot⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem four_restrict {S H:Finset Cell} (hs:S⊆H) (h:FourScope H):FourScope S:=by
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  apply closed_restrict hs (h u v w z (hu.trans hs) (hv.trans hs) (hw.trans hs) (hz.trans hs) huw hvz huz huv hvw hwz)
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>assumption
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nbr_inj (v:Vertex):Function.Injective (nbr v):=by
  rintro i j
  rcases v with ⟨a,b,z⟩
  cases z <;>fin_cases i <;>fin_cases j <;>simp [nbr,Prod.mk.injEq] <;>omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nbr_lace (v:Vertex) (i:Fin 3):lace v (nbr v i):=
  (nbr_complete v _).mpr ⟨i,rfl⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem center_mem (v:Vertex):v∈star v:=Finset.mem_insert_self _ _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nbr_mem (v:Vertex) (i:Fin 3):nbr v i∈star v:=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem star_of_three (H:Finset Cell) {u v w z:Vertex}
    (hu:Full H u) (hv:Full H v) (hw:Full H w) (hz:Full H z)
    (huw:u≠w) (huz:u≠z) (hwz:w≠z) (hvu:lace v u) (hvw:lace v w) (hvz:lace v z):FullStar H:=by
  obtain ⟨i,hi⟩:=(nbr_complete v u).mp hvu
  obtain ⟨j,hj⟩:=(nbr_complete v w).mp hvw
  obtain ⟨k,hk⟩:=(nbr_complete v z).mp hvz
  have hij:i≠j:=by intro e;exact huw (hi.trans (by rw [e,←hj]))
  have hik:i≠k:=by intro e;exact huz (hi.trans (by rw [e,←hk]))
  have hjk:j≠k:=by intro e;exact hwz (hj.trans (by rw [e,←hk]))
  refine ⟨v,?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact hv
  · obtain ⟨l,_,rfl⟩:=Finset.mem_image.mp hx
    have h:l=i∨l=j∨l=k:=by omega
    rcases h with rfl|rfl|rfl
    · rwa [←hi]
    · rwa [←hj]
    · rwa [←hk]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem star_closed_of_no_path {H:Finset Cell} (npath:¬FourPath H) (v:Vertex)
    (hf:∀ w∈star v,Full H w):Closed H (star v):=by
  refine ⟨hf,?_⟩
  intro a ha p hp hn
  have hpa:p≠a:=fun e=>hn (e ▸ ha)
  have hle:=Zz017 a p hpa.symm
  by_contra hnle
  have hap:lace a p:=⟨hpa.symm,by omega⟩
  rcases Finset.mem_insert.mp ha with he|ha
  · subst a
    obtain ⟨i,rfl⟩:=(nbr_complete v p).mp hap
    exact hn (nbr_mem v i)
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    let j:Fin 3:=i+1
    have hij:i≠j:=by unfold j;omega
    have hjmem:=nbr_mem v j
    have himem:=nbr_mem v i
    have hvc:=center_mem v
    have hji:nbr v j≠nbr v i:=fun e=>hij (nbr_inj v e).symm
    have hvp:v≠p:=fun e=>hn (e ▸ hvc)
    have hjp:nbr v j≠p:=fun e=>hn (e ▸ hjmem)
    exact npath ⟨nbr v j,v,nbr v i,p,hf _ hjmem,hf _ hvc,hf _ himem,hp,hji,hvp,hjp,
      lace_symm (nbr_lace v j),nbr_lace v i,hap⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem three_of_no_four {H:Finset Cell} (npath:¬FourPath H) (nstar:¬FullStar H):ThreeScope H:=by
  intro u v w hu hv hw huw huv hvw
  refine ⟨?_,?_⟩
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;>assumption
  · intro a ha p hp hn
    have hpu:p≠u:=fun e=>hn (by simp [e])
    have hpv:p≠v:=fun e=>hn (by simp [e])
    have hpw:p≠w:=fun e=>hn (by simp [e])
    have hpa:p≠a:=fun e=>hn (e ▸ ha)
    have hle:=Zz017 a p hpa.symm
    by_contra hnle
    have hap:lace a p:=⟨hpa.symm,by omega⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with he|he|he
    · subst a
      exact npath ⟨p,u,v,w,hp,hu,hv,hw,hpv,huw,hpw,lace_symm hap,huv,hvw⟩
    · subst a
      exact nstar (star_of_three H hu hv hw hp huw hpu.symm hpw.symm (lace_symm huv) hvw hap)
    · subst a
      exact npath ⟨u,v,w,p,hu,hv,hw,hp,huw,hpv.symm,hpu.symm,huv,hvw,hap⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_card {u v w z:Vertex} (huw:u≠w) (hvz:v≠z) (huz:u≠z)
    (huv:lace u v) (hvw:lace v w) (hwz:lace w z):({u,v,w,z}:Finset Vertex).card=4:=by
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  · simpa using hwz.1
  · simp [hvw.1,hvz]
  · simp [huv.1,huw,huz]
end HuckelFourScope428
end


-- HuckelRootFlag195
section
namespace HuckelRootFlag195
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001.Geometry
open Astra2.Zz001.Geometry.FluxCycle
open Astra2.Zz001.Geometry.Zz007
open scoped SimpleGraph BigOperators
open HuckelRootGeometry194 (root rootSet core port edge deleted coreInc evalFace)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Cell := ℤ × ℤ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Vertex := ℤ × ℤ × Bool
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def potential (U D : ℤ → ℤ → ZMod 2) (w : Vertex) : ZMod 2 :=
  if w.2.2 then U w.1 w.2.1 else D w.1 w.2.1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem physical_fill (H : Finset Cell) (hB : IsBenzenoid H)
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H) :
    ∃ U D : ℤ → ℤ → ZMod 2,
      (∀ a b, U a b + D a (b-1) = flag p (a,b) (a+1,b)) ∧
      (∀ a b, U a b + D (a-1) b = flag p (a,b) (a,b+1)) ∧
      (∀ a b, U a b + D a b = flag p (a+1,b) (a,b+1)) ∧
      (∀ w : Vertex, ¬ cellsOf w ⊆ H → potential U D w=0) := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := Zz068 p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ := Zz079 H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  refine ⟨U,D,eH,eV,eD,?_⟩
  rintro ⟨a,b,z⟩ hn
  cases z
  · exact Dout a b hn
  · exact Uout a b hn
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem physical_root_cut (s : Fin 3) (H : Finset Cell) (hB : IsBenzenoid H)
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H)
    (hports : ∀ i : Fin 6, ¬ cellsOf (port s i) ⊆ H)
    (hz : ∀ e ∈ deleted s,
       flag p (root s (edge s e).1) (root s (edge s e).2)=0) :
    ∀ e : Fin 9, flag p (root s (edge s e).1) (root s (edge s e).2)=0 := by
  obtain ⟨U,D,eH,eV,eD,out⟩ := physical_fill H hB p hp hsup
  let f : Fin 4 → ZMod 2 := fun i => potential U D (core s i)
  have hzero (i : Fin 6) : potential U D (port s i)=0 := out _ (hports i)
  apply HuckelRootGeometry194.cycle_cut s f
    (fun e => flag p (root s (edge s e).1) (root s (edge s e).2)) _ hz
  intro e
  fin_cases s <;> fin_cases e
  · have he := (eV 0 0).symm
    have he' : flag p (0,0) (0,1) = U 0 0 + D (-1) 0 := by
      simpa [add_comm] using he
    have hpz : D (-1) 0=0 := by simpa [potential,port] using hzero 0
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eD 0 (-1)).symm
    rw [flag_symm p] at he
    have he' : flag p (0,0) (1,(-1)) = D 0 (-1) + U 0 (-1) := by
      simpa [add_comm] using he
    have hpz : U 0 (-1)=0 := by simpa [potential,port] using hzero 5
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eH 0 0).symm
    have he' : flag p (0,0) (1,0) = D 0 (-1) + U 0 0 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eV 0 1).symm
    have he' : flag p (0,1) (0,2) = U 0 1 + D (-1) 1 := by
      simpa [add_comm] using he
    have hpz : D (-1) 1=0 := by simpa [potential,port] using hzero 1
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eD 0 0).symm
    rw [flag_symm p] at he
    have he' : flag p (0,1) (1,0) = D 0 0 + U 0 0 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eH 0 1).symm
    have he' : flag p (0,1) (1,1) = D 0 0 + U 0 1 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eD 0 1).symm
    rw [flag_symm p] at he
    have he' : flag p (0,2) (1,1) = U 0 1 + D 0 1 := by
      simpa [add_comm] using he
    have hpz : D 0 1=0 := by simpa [potential,port] using hzero 2
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 1 (-1)).symm
    have he' : flag p (1,(-1)) (1,0) = D 0 (-1) + U 1 (-1) := by
      simpa [add_comm] using he
    have hpz : U 1 (-1)=0 := by simpa [potential,port] using hzero 4
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 1 0).symm
    have he' : flag p (1,0) (1,1) = D 0 0 + U 1 0 := by
      simpa [add_comm] using he
    have hpz : U 1 0=0 := by simpa [potential,port] using hzero 3
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 0 0).symm
    have he' : flag p (0,0) (0,1) = U 0 0 + D (-1) 0 := by
      simpa [add_comm] using he
    have hpz : D (-1) 0=0 := by simpa [potential,port] using hzero 0
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eH 0 0).symm
    have he' : flag p (0,0) (1,0) = U 0 0 + D 0 (-1) := by
      simpa [add_comm] using he
    have hpz : D 0 (-1)=0 := by simpa [potential,port] using hzero 5
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 0 1).symm
    have he' : flag p (0,1) (0,2) = U 0 1 + D (-1) 1 := by
      simpa [add_comm] using he
    have hpz : D (-1) 1=0 := by simpa [potential,port] using hzero 1
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eD 0 0).symm
    rw [flag_symm p] at he
    have he' : flag p (0,1) (1,0) = D 0 0 + U 0 0 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eH 0 1).symm
    have he' : flag p (0,1) (1,1) = D 0 0 + U 0 1 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eD 0 1).symm
    rw [flag_symm p] at he
    have he' : flag p (0,2) (1,1) = U 0 1 + D 0 1 := by
      simpa [add_comm] using he
    have hpz : D 0 1=0 := by simpa [potential,port] using hzero 2
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 1 0).symm
    have he' : flag p (1,0) (1,1) = D 0 0 + U 1 0 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eH 1 0).symm
    have he' : flag p (1,0) (2,0) = U 1 0 + D 1 (-1) := by
      simpa [add_comm] using he
    have hpz : D 1 (-1)=0 := by simpa [potential,port] using hzero 4
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eD 1 0).symm
    rw [flag_symm p] at he
    have he' : flag p (1,1) (2,0) = U 1 0 + D 1 0 := by
      simpa [add_comm] using he
    have hpz : D 1 0=0 := by simpa [potential,port] using hzero 3
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 0 0).symm
    have he' : flag p (0,0) (0,1) = U 0 0 + D (-1) 0 := by
      simpa [add_comm] using he
    have hpz : D (-1) 0=0 := by simpa [potential,port] using hzero 0
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eD 0 (-1)).symm
    rw [flag_symm p] at he
    have he' : flag p (0,0) (1,(-1)) = D 0 (-1) + U 0 (-1) := by
      simpa [add_comm] using he
    have hpz : U 0 (-1)=0 := by simpa [potential,port] using hzero 5
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eH 0 0).symm
    have he' : flag p (0,0) (1,0) = D 0 (-1) + U 0 0 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eD 0 0).symm
    rw [flag_symm p] at he
    have he' : flag p (0,1) (1,0) = D 0 0 + U 0 0 := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eH 0 1).symm
    have he' : flag p (0,1) (1,1) = D 0 0 + U 0 1 := by
      simpa [add_comm] using he
    have hpz : U 0 1=0 := by simpa [potential,port] using hzero 1
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 1 (-1)).symm
    have he' : flag p (1,(-1)) (1,0) = D 0 (-1) + U 1 (-1) := by
      simpa [add_comm] using he
    simp [root,edge,evalFace,coreInc,f,core,potential,he',add_comm]
  · have he := (eH 1 (-1)).symm
    have he' : flag p (1,(-1)) (2,(-1)) = U 1 (-1) + D 1 (-2) := by
      simpa [add_comm] using he
    have hpz : D 1 (-2)=0 := by simpa [potential,port] using hzero 4
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eV 1 0).symm
    have he' : flag p (1,0) (1,1) = D 0 0 + U 1 0 := by
      simpa [add_comm] using he
    have hpz : U 1 0=0 := by simpa [potential,port] using hzero 2
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
  · have he := (eD 1 (-1)).symm
    rw [flag_symm p] at he
    have he' : flag p (1,0) (2,(-1)) = U 1 (-1) + D 1 (-1) := by
      simpa [add_comm] using he
    have hpz : D 1 (-1)=0 := by simpa [potential,port] using hzero 3
    simp [root,edge,evalFace,coreInc,f,core,potential,he',hpz,add_comm]
end HuckelRootFlag195
end


-- HuckelRootBridge194
section
namespace HuckelRootBridge194
open SimpleGraph
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem bridge_walk_separate {V : Type*} (T : SimpleGraph V)
    (E : Set (Sym2 V)) (hBridge : ∀ e ∈ E, T.IsBridge e)
    {u v : V} (hne : u ≠ v) (p : T.Walk u v) (hp : p.IsPath)
    (he : ∀ e ∈ p.edges, e ∈ E) :
    ¬ (T.deleteEdges E).Reachable u v := by
  classical
  intro h
  obtain ⟨q⟩ := h
  let q' : T.Walk u v := q.mapLe (T.deleteEdges_le E)
  have hq : ∀ e ∈ q'.edges, e ∉ E := by
    intro e hmem
    have hh : e ∈ q.edges := by simpa [q'] using hmem
    have hm := q.edges_subset_edgeSet hh
    rw [SimpleGraph.edgeSet_deleteEdges] at hm
    exact hm.2
  cases p with
  | nil => exact hne rfl
  | @cons _ u0 _ had tail =>
    have hb : T.IsBridge s(u,u0) := hBridge _ (he _ (by simp))
    have hn : s(u,u0) ∉ tail.edges := by
      have hnodup := hp.isTrail.edges_nodup
      change (s(u,u0)::tail.edges).Nodup at hnodup
      exact (List.nodup_cons.mp hnodup).1
    have hh := (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp hb)
      (q'.append tail.reverse)
    rw [SimpleGraph.Walk.edges_append, List.mem_append,
      SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hh
    exact hh.elim (fun hmem => hq _ hmem (he _ (by simp))) hn
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_cover {V : Type*} (G : SimpleGraph V)
    (R : Set V) (E : Set (Sym2 V))
    (hE : ∀ u v, s(u,v) ∈ E → u ∈ R ∧ v ∈ R)
    (hG : G.Connected) (hR : R.Nonempty) :
    ∀ u, ∃ r ∈ R, (G.deleteEdges E).Reachable u r := by
  classical
  obtain ⟨r,hr⟩ := hR
  intro u
  obtain ⟨p⟩ := hG.preconnected u r
  induction p with
  | nil => exact ⟨_,hr,SimpleGraph.Reachable.rfl⟩
  | @cons u v w h p ih =>
    by_cases he : s(u,v) ∈ E
    · exact ⟨u,(hE u v he).1,SimpleGraph.Reachable.rfl⟩
    · obtain ⟨a,ha,hreach⟩ := ih hr
      exact ⟨a,ha,(SimpleGraph.deleteEdges_adj.mpr ⟨h,he⟩).reachable.trans hreach⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_cycle_partition {V : Type*} (G : SimpleGraph V)
    (R : Set V) (E D : Set (Sym2 V)) (hD : D ⊆ E)
    (hE : ∀ u v, s(u,v) ∈ E → u ∈ R ∧ v ∈ R)
    (hG : G.Connected) (hR : R.Nonempty)
    (hCycle : ∀ u (p : (G.deleteEdges D).Walk u u), p.IsCycle →
      ∀ e ∈ p.edges, e ∉ E)
    (hRootPath : ∀ u ∈ R, ∀ v ∈ R,
      ∃ p : (G.deleteEdges D).Walk u v, p.IsPath ∧ ∀ e ∈ p.edges, e ∈ E) :
    (∀ u, ∃! r, r ∈ R ∧ (G.deleteEdges E).Reachable u r) := by
  classical
  let T := G.deleteEdges D
  let F := G.deleteEdges E
  have hFT : F ≤ T.deleteEdges E := by
    intro u v hv
    rw [show F = G.deleteEdges E by rfl, SimpleGraph.deleteEdges_adj] at hv
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hv.1,fun h => hv.2 (hD h)⟩,hv.2⟩
  intro u
  obtain ⟨r,hr,hreach⟩ := root_cover G R E hE hG hR u
  refine ⟨r,⟨hr,hreach⟩,?_⟩
  intro s hs
  by_contra hne
  obtain ⟨p,hp,hpe⟩ := hRootPath s hs.1 r hr
  let E' : Set (Sym2 V) := E ∩ T.edgeSet
  have hB : ∀ e ∈ E', T.IsBridge e := by
    intro e he
    apply (SimpleGraph.isBridge_iff_forall_cycle_notMem he.2).mpr
    intro x c hc hm
    exact hCycle x c hc e hm he.1
  have hPE : ∀ e ∈ p.edges,e ∈ E' := fun e he =>
    ⟨hpe e he,p.edges_subset_edgeSet he⟩
  have hFE : T.deleteEdges E ≤ T.deleteEdges E' := by
    intro a b hab
    obtain ⟨hh,hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hh, fun he => hn he.1⟩
  apply bridge_walk_separate T E' hB hne p hp hPE
  exact (hs.2.symm.trans hreach).mono (hFT.trans hFE)
end HuckelRootBridge194
end


-- HuckelRootPhysicalPartition195
section
namespace HuckelRootPhysicalPartition195
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz001.Geometry.FluxCycle
open Astra2.Zz001.Geometry.Zz007
open scoped SimpleGraph BigOperators
open HuckelRootGeometry194 (root rootSet core port edge deleted edgeMatch parent level)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem edge_match_symm (s : Fin 3) (e : Fin 9) (i j : Fin 6) :
    edgeMatch s e i j → edgeMatch s e j i := by
  exact Or.symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem edge_match_loopless : ∀ (s : Fin 3) (e : Fin 9) (i : Fin 6),
    ¬ edgeMatch s e i i := by decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem edge_match_unique : ∀ (s : Fin 3) (e f : Fin 9) (i j : Fin 6),
    edgeMatch s e i j → edgeMatch s f i j → e=f := by decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rootTree (s : Fin 3) : SimpleGraph (Fin 6) where
  Adj i j := ∃ e : Fin 9, e∉deleted s ∧ edgeMatch s e i j
  symm := by
    constructor
    intro i j ⟨e,he,hm⟩
    exact ⟨e,he,edge_match_symm s e i j hm⟩
  loopless := by
    constructor
    intro i ⟨e,_,hm⟩
    exact edge_match_loopless s e i hm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rootTree_connected (s : Fin 3) : (rootTree s).Connected := by
  classical
  have reach : ∀ i : Fin 6, (rootTree s).Reachable i 0 := by
    intro i
    induction h : level s i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      by_cases hi : i=0
      · subst i; exact SimpleGraph.Reachable.rfl
      obtain ⟨hlt,he⟩ := HuckelRootGeometry194.parent_tree s i hi
      have hadj : (rootTree s).Adj i (parent s i) := he
      apply hadj.reachable.trans
      exact ih _ (h ▸ hlt) (parent s i) rfl
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨0,fun w => (reach w).symm⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem literal_root_adj (s : Fin 3) (e : Fin 9) (i j : Fin 6)
    (h : edgeMatch s e i j) : cellGraph.Adj (root s i) (root s j) := by
  have had := (HuckelRootGeometry194.exact_adj s i j).mpr ⟨e,h⟩
  rcases hi : root s i with ⟨a,b⟩
  rcases hj : root s j with ⟨c,d⟩
  rw [hj] at had
  rw [grid_neighbors]
  simp [HuckelRootGeometry194.adj,hi,hj,Prod.mk.injEq] at had ⊢
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem physical_partition (s : Fin 3) (H : Finset (ℤ×ℤ))
    (hB : IsBenzenoid H) (hroot : rootSet s ⊆ H)
    (hports : ∀ i : Fin 6, ¬ cellsOf (port s i) ⊆ H) :
    let r : Fin 6 → ↑H := fun i => ⟨root s i,hroot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
    let E : Set (Sym2 ↑H) := Set.range (fun e : Fin 9 => s(r (edge s e).1,r (edge s e).2))
    ∀ u : ↑H, ∃! v : ↑H, v∈Set.range r ∧
      ((cellGraph.induce (H:Set (ℤ×ℤ))).deleteEdges E).Reachable u v := by
  classical
  dsimp only
  let r : Fin 6 → ↑H := fun i => ⟨root s i,hroot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let G := cellGraph.induce (H:Set (ℤ×ℤ))
  let R : Set ↑H := Set.range r
  let E : Set (Sym2 ↑H) := Set.range (fun e : Fin 9 => s(r (edge s e).1,r (edge s e).2))
  let D : Set (Sym2 ↑H) := {z | ∃ e∈deleted s,z=s(r (edge s e).1,r (edge s e).2)}
  let T := G.deleteEdges D
  have ri : Function.Injective r := by
    intro i j h
    exact HuckelRootGeometry194.root_inj s i j (congrArg Subtype.val h)
  have hD : D ⊆ E := by
    intro z hz
    obtain ⟨e,he,heq⟩ := hz
    exact ⟨e,heq.symm⟩
  have hE : ∀ u v, s(u,v) ∈ E → u∈R ∧ v∈R := by
    intro u v hv
    obtain ⟨e,he⟩ := hv
    rcases Sym2.eq_iff.mp he with h|h
    · exact ⟨⟨(edge s e).1,h.1⟩,⟨(edge s e).2,h.2⟩⟩
    · exact ⟨⟨(edge s e).2,h.2⟩,⟨(edge s e).1,h.1⟩⟩
  have edge_eq_code (e : Fin 9) (i j : Fin 6) :
      s(r (edge s e).1,r (edge s e).2)=s(r i,r j) ↔ edgeMatch s e i j := by
    rw [Sym2.eq_iff]
    rcases h : edge s e with ⟨a,b⟩
    simp only [edgeMatch,h,Prod.mk.injEq,ri.eq_iff]
  let K := rootTree s
  let ι : K →g T :=
    ⟨r, by
      intro i j had
      obtain ⟨e,he,hm⟩ := had
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨literal_root_adj s e i j hm,?_⟩
      rintro ⟨f,hf,heq⟩
      have hfmatch := (edge_eq_code f i j).mp heq.symm
      have hcode := edge_match_unique s e f i j hm hfmatch
      exact he (hcode.symm ▸ hf)⟩
  have rootpath : ∀ u∈R,∀ v∈R,
      ∃ p : T.Walk u v, p.IsPath ∧ ∀ e∈p.edges,e∈E := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨p,hp⟩ := (rootTree_connected s).exists_isPath i j
    refine ⟨p.map ι,?_,?_⟩
    · exact (SimpleGraph.Walk.isPath_map_iff_of_injective (f:=ι) ri).mpr hp
    · intro z hz
      rw [SimpleGraph.Walk.edges_map] at hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      induction a using Sym2.ind with
      | h x y =>
        have hadj := K.mem_edgeSet.mp (p.edges_subset_edgeSet ha)
        obtain ⟨e,he,hm⟩ := hadj
        exact ⟨e,(edge_eq_code e x y).mpr hm⟩
  have cyclecut : ∀ u (p : T.Walk u u),p.IsCycle → ∀ z∈p.edges,z∉E := by
    intro u p hp z hz hze
    let φ : T →g cellGraph := ⟨Subtype.val,fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
    let q := p.map φ
    have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f:=φ) (fun x y h => Subtype.ext h)).mpr hp
    have hsup (w : ℤ×ℤ) (hw : w∈q.support) : w∈H := by
      change w∈(p.map φ).support at hw
      rw [SimpleGraph.Walk.support_map] at hw
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
      exact x.property
    have hzero : ∀ e∈deleted s,
        flag q (root s (edge s e).1) (root s (edge s e).2)=0 := by
      intro e he
      by_contra hnz
      have ha := (flag_nonzero q _ _).mp hnz
      have hm := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp ha
      change s(root s (edge s e).1,root s (edge s e).2)∈(p.map φ).edges at hm
      rw [SimpleGraph.Walk.edges_map] at hm
      obtain ⟨w,hw,hwmap⟩ := List.mem_map.mp hm
      have hw' : w=s(r (edge s e).1,r (edge s e).2) := by
        apply Sym2.map.injective (f:=fun x : ↑H => φ x) (fun x y h=>Subtype.ext h)
        change Sym2.map (fun x : ↑H => φ x) w = s(root s (edge s e).1,root s (edge s e).2)
        exact hwmap
      have hmem := p.edges_subset_edgeSet hw
      rw [hw'] at hmem
      have hnot := (SimpleGraph.deleteEdges_adj.mp (T.mem_edgeSet.mp hmem)).2
      exact hnot ⟨e,he,rfl⟩
    have hcut := HuckelRootFlag195.physical_root_cut s H hB q hq hsup hports hzero
    obtain ⟨e,he⟩ := hze
    have hm : s(root s (edge s e).1,root s (edge s e).2)∈q.edges := by
      rw [SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨z,hz,by rw [←he]; rfl⟩
    have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hm
    exact ((flag_nonzero q _ _).mpr ha) (hcut e)
  exact HuckelRootBridge194.root_cycle_partition G R E D hD hE hB.2.1
    ⟨r 0,⟨0,rfl⟩⟩ cyclecut rootpath
end HuckelRootPhysicalPartition195
end


-- HuckelRootPortAttach211
section
open scoped BigOperators
open HuckelRootGeometry194
namespace HuckelRootPortAttach211
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcRoot (s:Fin 3):Fin 6→Fin 6:=(![![1,2,5,4,3,0],![1,2,4,5,3,0],![1,4,3,5,2,0]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcLen (s:Fin 3):Fin 6→Nat:=(![![2,4,3,2,4,3],![2,4,2,4,2,4],![3,4,1,4,3,3]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def leftAttach (s:Fin 3):Fin 6→Vertex:=(![![((-1),1,true),((-1),2,true),(1,1,true),(1,(-1),false),(1,(-2),false),((-1),(-1),false)],![((-1),1,true),((-1),2,true),(1,1,true),(2,0,true),(1,(-1),true),(0,(-1),true)],![((-1),1,true),(0,1,false),(1,(-1),false),(2,(-1),true),(1,(-2),true),((-1),(-1),false)]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rightAttach (s:Fin 3):Fin 6→Vertex:=(![![((-1),1,true),(0,2,true),(1,0,false),(1,(-1),false),(0,(-2),false),((-1),0,true)],![((-1),1,true),(0,2,true),(1,1,true),(2,(-1),true),(1,(-1),true),((-1),0,true)],![((-1),1,false),(1,0,false),(1,0,true),(2,(-2),true),(0,(-2),false),((-1),0,true)]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coreOf (s:Fin 3):Fin 6→Fin 4:=(![![2,3,3,1,0,0],![1,2,2,3,3,1],![2,1,1,3,3,0]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rootVerts (s:Fin 3):Finset Vertex:=(rootSet s).biUnion corners
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def vertexAdjacent (v w:Vertex):Prop:=(cells v∩cells w).card=2
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
instance (v w:Vertex):Decidable (vertexAdjacent v w):=by unfold vertexAdjacent;infer_instance
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcRoot_inj : ∀ (s:Fin 3) (i j:Fin 6),arcRoot s i=arcRoot s j→i=j:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_roots : ∀ (s:Fin 3) (j:Fin 6),
    cells (port s j)∩rootSet s={root s (arcRoot s j),root s (arcRoot s (j-1))}:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_attach_adj : ∀ (s:Fin 3) (j:Fin 6),
    vertexAdjacent (port s j) (leftAttach s j) ∧
    vertexAdjacent (port s (j+1)) (rightAttach s j):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_attach_same : ∀ (s:Fin 3) (j:Fin 6),
    leftAttach s j=rightAttach s j ↔ arcLen s j=2:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_attach_interior : ∀ (s:Fin 3) (j:Fin 6),1<arcLen s j→
    leftAttach s j∉coreSet s ∧ leftAttach s j∉portSet s ∧
    rightAttach s j∉coreSet s ∧ rightAttach s j∉portSet s ∧
    cells (leftAttach s j)∩rootSet s={root s (arcRoot s j)} ∧
    cells (rightAttach s j)∩rootSet s={root s (arcRoot s j)}:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_neighbors_finite : ∀ (s:Fin 3) (j:Fin 6),
    ((rootVerts s).filter (fun w=>vertexAdjacent (port s j) w))=
      {core s (coreOf s j),leftAttach s j,rightAttach s (j-1)}:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcLen_pos : ∀ (s:Fin 3) (j:Fin 6),0<arcLen s j:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcLen_one : ∀ (s:Fin 3) (j:Fin 6),arcLen s j=1→
    leftAttach s j=port s (j+1) ∧ rightAttach s j=port s j:=by decide +kernel
end HuckelRootPortAttach211
end


-- HuckelRootPortPhysical211
section
open scoped BigOperators
open HuckelRootGeometry194 HuckelRootPortAttach211
namespace HuckelRootPortPhysical211
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem corner_cells_iff (v:Vertex) (c:Cell):v∈corners c ↔ c∈cells v:=by
  rcases v with ⟨a,b,z⟩
  rcases c with ⟨x,y⟩
  cases z <;> simp [corners,cells,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem same_vertex_cells_adj (v:Vertex) {c d:Cell} (hc:c∈cells v)
    (hd:d∈cells v) (hne:c≠d):adj c d:=by
  rcases v with ⟨a,b,z⟩
  cases z <;> simp only [cells,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    simp_all [adj,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_shared_root (s:Fin 3) (j:Fin 6) (w:Vertex)
    (hw:vertexAdjacent (port s j) w):∃ c∈rootSet s,c∈cells (port s j) ∧ c∈cells w:=by
  by_contra hn
  have hs:(cells (port s j)∩cells w)⊆cells (port s j)\rootSet s:=by
    intro c hc
    obtain ⟨h1,h2⟩:=Finset.mem_inter.mp hc
    refine Finset.mem_sdiff.mpr ⟨h1,?_⟩
    intro hR
    exact hn ⟨c,hR,h1,h2⟩
  have ha:=Finset.card_le_card hs
  have hb: (cells (port s j)\rootSet s).card=1:=(port_missing s j).1
  unfold vertexAdjacent at hw
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_neighbor_root (s:Fin 3) (j:Fin 6) (w:Vertex)
    (hw:vertexAdjacent (port s j) w):w∈rootVerts s:=by
  obtain ⟨c,hc,_,hwc⟩:=port_shared_root s j w hw
  exact Finset.mem_biUnion.mpr ⟨c,hc,(corner_cells_iff w c).mpr hwc⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_neighbors (s:Fin 3) (j:Fin 6) (w:Vertex)
    (hw:vertexAdjacent (port s j) w):
    w=core s (coreOf s j) ∨ w=leftAttach s j ∨ w=rightAttach s (j-1):=by
  have hm:=Finset.mem_filter.mpr ⟨port_neighbor_root s j w hw,hw⟩
  rw [port_neighbors_finite s j] at hm
  simpa using hm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def sectorVerts (part:Fin 6→Finset Cell) (i:Fin 6):Finset Vertex:=
  (part i).biUnion corners
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_vertex_sector (s:Fin 3) (part:Fin 6→Finset Cell)
    (hroot:∀ i,root s i∈part i)
    (hdisj:∀ i j,i≠j→Disjoint (part i) (part j))
    (hcross:∀ i j,i≠j→∀ u∈part i,∀ v∈part j,adj u v→u=root s i∧v=root s j)
    (w:Vertex) (i:Fin 6)
    (hu:cells w∩rootSet s={root s i}):
    w∈sectorVerts part i ∧ ∀ j:Fin 6,j≠i→w∉sectorVerts part j:=by
  have hr:root s i∈cells w:=by
    have h:root s i∈cells w∩rootSet s:=by rw [hu];simp
    exact (Finset.mem_inter.mp h).1
  refine ⟨Finset.mem_biUnion.mpr ⟨root s i,hroot i,(corner_cells_iff _ _).mpr hr⟩,?_⟩
  intro j hji hwj
  obtain ⟨d,hd,hwc⟩:=Finset.mem_biUnion.mp hwj
  have hdw:d∈cells w:=(corner_cells_iff _ _).mp hwc
  have hn:root s i≠d:=by
    intro he
    exact Finset.disjoint_left.mp (hdisj i j (Ne.symm hji)) (hroot i) (he.symm ▸ hd)
  have hD:d=root s j:=(hcross i j (Ne.symm hji) _ (hroot i) _ hd
      (same_vertex_cells_adj w hr hdw hn)).2
  have hR:root s j∈rootSet s:=Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hM:root s j∈cells w∩rootSet s:=Finset.mem_inter.mpr ⟨hD ▸ hdw,hR⟩
  rw [hu,Finset.mem_singleton] at hM
  exact hji (root_inj s j i hM)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_attachments_owned (s:Fin 3) (part:Fin 6→Finset Cell)
    (hroot:∀ i,root s i∈part i)
    (hdisj:∀ i j,i≠j→Disjoint (part i) (part j))
    (hcross:∀ i j,i≠j→∀ u∈part i,∀ v∈part j,adj u v→u=root s i∧v=root s j)
    (j:Fin 6) (hl:1<arcLen s j):
    (leftAttach s j∈sectorVerts part (arcRoot s j) ∧
      ∀ i:Fin 6,i≠arcRoot s j→ leftAttach s j∉sectorVerts part i) ∧
    (rightAttach s j∈sectorVerts part (arcRoot s j) ∧
      ∀ i:Fin 6,i≠arcRoot s j→ rightAttach s j∉sectorVerts part i):=by
  have h:=arc_attach_interior s j hl
  exact ⟨root_vertex_sector s part hroot hdisj hcross _ _ h.2.2.2.2.1,
    root_vertex_sector s part hroot hdisj hcross _ _ h.2.2.2.2.2⟩
end HuckelRootPortPhysical211
end


-- HuckelRootPortSupport212
section
open scoped BigOperators
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211
namespace HuckelRootPortSupport212
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cells_agree (v:Vertex):cellsOf v=cells v:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma cell_card (v:Vertex):(cells v).card=3:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> simp [cells,Finset.card_insert_of_notMem,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_isEdge_iff (s:Fin 3) (H:Finset Cell) (hH:rootSet s⊆H)
    (j:Fin 6) (w:Vertex):IsEdge H (port s j) w↔vertexAdjacent (port s j) w:=by
  unfold IsEdge vertexAdjacent
  simp only [cells_agree]
  constructor
  · exact fun h=>h.2.1
  · intro h
    have hn:port s j≠w:=by
      intro he
      rw [←he,Finset.inter_self,cell_card] at h
      omega
    obtain ⟨c,hc,h1,h2⟩:=port_shared_root s j w h
    exact ⟨hn,h,⟨c,Finset.mem_inter.mpr ⟨h1,h2⟩,hH hc⟩⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def sectorInterior (s:Fin 3) (part:Fin 6→Finset Cell) (i:Fin 6):Finset Vertex:=
  sectorVerts part i\(coreSet s∪portSet s)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_sector_support (s:Fin 3) (H:Finset Cell) (hH:rootSet s⊆H)
    (part:Fin 6→Finset Cell)
    (hroot:∀ i,root s i∈part i)
    (hdisj:∀ i j,i≠j→Disjoint (part i) (part j))
    (hcross:∀ i j,i≠j→∀ u∈part i,∀ v∈part j,adj u v→u=root s i∧v=root s j)
    (i j:Fin 6) (w:Vertex) (hw:w∈sectorInterior s part i):
    IsEdge H (port s j) w ↔
      (i=arcRoot s j ∧ 1<arcLen s j ∧ w=leftAttach s j) ∨
      (i=arcRoot s (j-1) ∧ 1<arcLen s (j-1) ∧ w=rightAttach s (j-1)):=by
  have hwi := Finset.mem_sdiff.mp hw
  have hwc:w∉coreSet s:=fun h=>hwi.2 (Finset.mem_union_left _ h)
  have hwp:w∉portSet s:=fun h=>hwi.2 (Finset.mem_union_right _ h)
  rw [port_isEdge_iff s H hH]
  constructor
  · intro h
    rcases port_neighbors s j w h with he|he|he
    · exact False.elim (hwc (Finset.mem_image.mpr ⟨coreOf s j,Finset.mem_univ _,he.symm⟩))
    · have hp:1<arcLen s j:=by
        by_contra hn
        have h1:arcLen s j=1:=by have := arcLen_pos s j;omega
        exact hwp (Finset.mem_image.mpr ⟨j+1,Finset.mem_univ _,(arcLen_one s j h1).1.symm.trans he.symm⟩)
      have ho: i=arcRoot s j:=by
        by_contra hn
        exact (arc_attachments_owned s part hroot hdisj hcross j hp).1.2 i hn (he ▸ hwi.1)
      exact Or.inl ⟨ho,hp,he⟩
    · have hp:1<arcLen s (j-1):=by
        by_contra hn
        have h1:arcLen s (j-1)=1:=by have := arcLen_pos s (j-1);omega
        exact hwp (Finset.mem_image.mpr ⟨j-1,Finset.mem_univ _,(arcLen_one s (j-1) h1).2.symm.trans he.symm⟩)
      have ho:i=arcRoot s (j-1):=by
        by_contra hn
        exact (arc_attachments_owned s part hroot hdisj hcross (j-1) hp).2.2 i hn (he ▸ hwi.1)
      exact Or.inr ⟨ho,hp,he⟩
  · rintro (⟨_,_,rfl⟩|⟨_,_,rfl⟩)
    · exact (arc_attach_adj s j).1
    · simpa using (arc_attach_adj s (j-1)).2
end HuckelRootPortSupport212
end


-- HuckelFourRootParts216
section
open scoped SimpleGraph BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open Astra2.Zz001.Geometry.Zz007 (grid_neighbors)
namespace HuckelFourRootParts216
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def componentPart (H:Finset Cell) (G:SimpleGraph ↑(H:Set Cell))
    (r:↑(H:Set Cell)):Finset Cell:=by
  classical
  exact H.filter (fun c=>∃ hc:c∈H,G.Reachable r ⟨c,hc⟩)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma mem_componentPart {H:Finset Cell} {G:SimpleGraph ↑(H:Set Cell)}
    {r:↑(H:Set Cell)} {c:Cell}:
    c∈componentPart H G r↔∃ hc:c∈H,G.Reachable r ⟨c,hc⟩:=by
  classical
  simp only [componentPart,Finset.mem_filter]
  exact ⟨And.right,fun h=>⟨h.choose,h⟩⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem componentPart_connected {H:Finset Cell} {G:SimpleGraph ↑(H:Set Cell)}
    (hG:G≤ cellGraph.induce (H:Set Cell)) (r:↑(H:Set Cell)):
    (cellGraph.induce (componentPart H G r:Set Cell)).Connected:=by
  classical
  let C:=G.connectedComponentMk r
  let f:C.toSimpleGraph→g cellGraph.induce (componentPart H G r:Set Cell):=
    ⟨fun z=>⟨z.val.val,mem_componentPart.mpr ⟨z.val.property,
      (SimpleGraph.ConnectedComponent.exact z.property).symm⟩⟩,fun {_ _} h=>hG h⟩
  have hf:Function.Surjective f:=by
    intro z
    obtain ⟨h,hh⟩:=mem_componentPart.mp z.property
    let a:C:=⟨⟨z.val,h⟩,SimpleGraph.ConnectedComponent.sound hh.symm⟩
    exact ⟨a,Subtype.ext rfl⟩
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem local_cell_adj (c d:Cell):adj c d↔cellGraph.Adj c d:=by
  rcases c with ⟨a,b⟩
  rcases d with ⟨x,y⟩
  rw [grid_neighbors]
  simp [adj,Prod.mk.injEq] <;> omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_outside (s:Fin 3) (H:Finset Cell) (hroot:rootSet s⊆H)
    (hports:∀ j:Fin 6,¬cellsOf (port s j)⊆H) (i:Fin 6):
    ∃ d:Cell,d∉H∧cellGraph.Adj (root s i) d:=by
  obtain ⟨ha,_,j,hj⟩:=root_absent_neighbor s i
  refine ⟨outside s i,?_,(local_cell_adj _ _).mp ha⟩
  intro hD
  apply hports j
  rw [cells_agree]
  intro c hc
  by_cases h:c∈rootSet s
  · exact hroot h
  · have he:c∈cells (port s j)\rootSet s:=Finset.mem_sdiff.mpr ⟨hc,h⟩
    rw [hj,Finset.mem_singleton] at he
    rwa [he]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rooted_parts_hole_free {ι:Type*} (H:Finset Cell) (hB:IsBenzenoid H)
    (part:ι→Finset Cell) (r:ι→Cell)
    (hroot:∀ i,r i∈part i)
    (hcover:∀ c:Cell,c∈H↔∃ i,c∈part i)
    (hdis:∀ i j,i≠j→Disjoint (part i) (part j))
    (hconn:∀ i,(cellGraph.induce (part i:Set Cell)).Connected)
    (hout:∀ i,∃ d:Cell,d∉H∧cellGraph.Adj (r i) d) (i:ι):
    IsBenzenoid (part i):=by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S:=part i
  have hs:S⊆H:=fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L:=cellGraph.induce (S:Set Cell)ᶜ
  let K:=cellGraph.induce (H:Set Cell)ᶜ
  let f:K→g L:=⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u:↑(S:Set Cell)ᶜ):∃ v:↑(H:Set Cell)ᶜ,L.Reachable u (f v):=by
    by_cases hu:u.val∈H
    · obtain ⟨j,hj⟩:=(hcover _).mp hu
      have hji:j≠i:=by
        intro e
        have hmem:u.val∈part i:=by simpa only [e] using hj
        exact u.property (show u.val∈S from hmem)
      let g:(cellGraph.induce (part j:Set Cell))→g L:=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x:↑(part j:Set Cell):=⟨u.val,hj⟩
      let y:↑(part j:Set Cell):=⟨r j,hroot j⟩
      have e:g x=u:=Subtype.ext rfl
      have hx:L.Reachable u (g y):=by
        have h:=(hconn j x y).map g
        rwa [e] at h
      obtain ⟨d,hd,had⟩:=hout j
      let v:↑(H:Set Cell)ᶜ:=⟨d,hd⟩
      have h:L.Adj (g y) (f v):=had
      exact ⟨v,hx.trans h.reachable⟩
    · let v:↑(H:Set Cell)ᶜ:=⟨u.val,hu⟩
      have e:f v=u:=Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI:=hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩:=hreach u
  obtain ⟨y,hy⟩:=hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
structure FourRootParts (s:Fin 3) (H:Finset Cell) where
  part:Fin 6→Finset Cell
  root_mem:∀ i,root s i∈part i
  cover:∀ c:Cell,c∈H↔∃ i,c∈part i
  disj:∀ i j,i≠j→Disjoint (part i) (part j)
  cross:∀ i j,i≠j→∀ u∈part i,∀ v∈part j,adj u v→u=root s i∧v=root s j
  benzenoid:∀ i,IsBenzenoid (part i)
  smaller:∀ i,(part i).card<H.card
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_four_root_parts (s:Fin 3) (H:Finset Cell) (hB:IsBenzenoid H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cellsOf (port s j)⊆H):
    Nonempty (FourRootParts s H):=by
  classical
  let r:Fin 6→↑(H:Set Cell):=fun i=>⟨root s i,hroot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let E:Set (Sym2 ↑(H:Set Cell)):=Set.range (fun e:Fin 9=>s(r (edge s e).1,r (edge s e).2))
  let G:=(cellGraph.induce (H:Set Cell)).deleteEdges E
  let part:Fin 6→Finset Cell:=fun i=>componentPart H G (r i)
  have hu:∀ x:↑(H:Set Cell),∃! y:↑(H:Set Cell),y∈Set.range r∧G.Reachable x y:=
    HuckelRootPhysicalPartition195.physical_partition s H hB hroot hports
  have hmem:∀ i c,c∈part i↔∃ hc:c∈H,G.Reachable (r i) ⟨c,hc⟩:=
    fun i c=>mem_componentPart
  have hR:∀ i,root s i∈part i:=fun i=>(hmem i _).mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hC:∀ c:Cell,c∈H↔∃ i,c∈part i:=by
    intro c
    constructor
    · intro hc
      obtain ⟨y,hy,_⟩:=hu ⟨c,hc⟩
      obtain ⟨i,hi⟩:=hy.1
      exact ⟨i,(hmem i c).mpr ⟨hc,(hi.symm ▸ hy.2).symm⟩⟩
    · rintro ⟨i,hi⟩
      exact ((hmem i c).mp hi).choose
  have sep (u:↑(H:Set Cell)) (i j:Fin 6) (hi:G.Reachable (r i) u)
      (hj:G.Reachable (r j) u):i=j:=by
    obtain ⟨y,_,hy⟩:=hu u
    have h1:=hy (r i) ⟨⟨i,rfl⟩,hi.symm⟩
    have h2:=hy (r j) ⟨⟨j,rfl⟩,hj.symm⟩
    exact root_inj s i j (congrArg Subtype.val (h1.trans h2.symm))
  have hD:∀ i j,i≠j→Disjoint (part i) (part j):=by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,h1⟩:=(hmem i c).mp hi
    obtain ⟨_,h2⟩:=(hmem j c).mp hj
    exact hij (sep ⟨c,hc⟩ i j h1 h2)
  have rootUnique (i j:Fin 6) (h:root s j∈part i):j=i:=by
    by_contra hn
    exact Finset.disjoint_left.mp (hD j i hn) (hR j) h
  have hcros:∀ i j,i≠j→∀ u∈part i,∀ v∈part j,adj u v→u=root s i∧v=root s j:=by
    intro i j hij u hui v hvj had
    obtain ⟨huH,huR⟩:=(hmem i u).mp hui
    obtain ⟨hvH,hvR⟩:=(hmem j v).mp hvj
    let x:↑(H:Set Cell):=⟨u,huH⟩
    let y:↑(H:Set Cell):=⟨v,hvH⟩
    have he:s(x,y)∈E:=by
      by_contra hn
      have e:G.Adj x y:=SimpleGraph.deleteEdges_adj.mpr ⟨(local_cell_adj _ _).mp had,hn⟩
      exact hij (sep y i j (huR.trans e.reachable) hvR)
    obtain ⟨e,heq⟩:=he
    have hends: (∃ a:Fin 6,root s a=u)∧(∃ b:Fin 6,root s b=v):=by
      rcases Sym2.eq_iff.mp heq with h|h
      · exact ⟨⟨(edge s e).1,congrArg Subtype.val h.1⟩,⟨(edge s e).2,congrArg Subtype.val h.2⟩⟩
      · exact ⟨⟨(edge s e).2,congrArg Subtype.val h.2⟩,⟨(edge s e).1,congrArg Subtype.val h.1⟩⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=hends
    have hia:a=i:=rootUnique i a (ha.symm ▸ hui)
    have hjb:b=j:=rootUnique j b (hb.symm ▸ hvj)
    exact ⟨ha.symm.trans (congrArg (root s) hia),hb.symm.trans (congrArg (root s) hjb)⟩
  have hconn:∀ i,(cellGraph.induce (part i:Set Cell)).Connected:=
    fun i=>componentPart_connected (G:=G) (SimpleGraph.deleteEdges_le E) (r i)
  have hben:∀ i,IsBenzenoid (part i):=
    rooted_parts_hole_free H hB part (root s) hR hC hD hconn (root_outside s H hroot hports)
  have hsmall:∀ i,(part i).card<H.card:=by
    intro i
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun c hc=>(hC c).mpr ⟨i,hc⟩,?_⟩
    intro he
    let j:Fin 6:=i+1
    have hn:j≠i:=by
      intro h
      have he: (1:Fin 6)=0:=by have := add_left_cancel (show i+1=i+0 by simpa [j] using h);exact this
      exact (by decide : (1:Fin 6)≠0) he
    have hjH:root s j∈H:=(r j).property
    exact hn (rootUnique i j (he.symm ▸ hjH))
  exact ⟨⟨part,hR,hC,hD,hcros,hben,hsmall⟩⟩
end HuckelFourRootParts216
end


-- HuckelRootCentral217
section
open scoped BigOperators
open HuckelRootGeometry194 HuckelRootPortAttach211
namespace HuckelRootCentral217
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def central (s:Fin 3):Fin 4⊕Fin 6→Vertex
  | .inl i=>core s i
  | .inr j=>port s j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coreEdges (s:Fin 3):Finset (Fin 4×Fin 4):=
  ( ![{(0,2),(1,2),(1,3)},{(0,1),(0,2),(0,3)},{(0,2),(0,3),(1,2)}]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coreAdj (s:Fin 3) (i j:Fin 4):Prop:=(i,j)∈coreEdges s∨(j,i)∈coreEdges s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
instance (s:Fin 3) (i j:Fin 4):Decidable (coreAdj s i j):=by unfold coreAdj;infer_instance
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def modelAdj (s:Fin 3): (Fin 4⊕Fin 6)→(Fin 4⊕Fin 6)→Prop
  | .inl i,.inl j=>coreAdj s i j
  | .inl i,.inr j=>i=coreOf s j
  | .inr i,.inl j=>j=coreOf s i
  | .inr i,.inr j=>(j=i+1∧arcLen s i=1)∨(i=j+1∧arcLen s j=1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
instance (s:Fin 3) (i j:Fin 4⊕Fin 6):Decidable (modelAdj s i j):=by
  cases i <;> cases j <;> unfold modelAdj <;> infer_instance
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_inj : ∀ (s:Fin 3) (i j:Fin 4⊕Fin 6),central s i=central s j→i=j:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_adj : ∀ (s:Fin 3) (i j:Fin 4⊕Fin 6),
    vertexAdjacent (central s i) (central s j)↔modelAdj s i j:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_rootVerts : ∀ (s:Fin 3) (i:Fin 4⊕Fin 6),central s i∈rootVerts s:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_partition : ∀ s:Fin 3,
    (Finset.univ.image (central s))=coreSet s∪portSet s:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_neighbors_finite : ∀ (s:Fin 3) (i:Fin 4),
    (rootVerts s).filter (fun w=>vertexAdjacent (core s i) w)⊆coreSet s∪portSet s:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def parentCore (s:Fin 3):Fin 4→Fin 4:=(![![0,2,0,1],![0,0,0,0],![0,2,0,0]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem coreTree_edges : ∀ (s:Fin 3) (i j:Fin 4),
    coreAdj s i j↔(i≠0∧parentCore s i=j)∨(j≠0∧parentCore s j=i):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def corePotential (s:Fin 3) (θ:Vertex→Vertex→ℝ) : Fin 4→ℝ :=
  ( ![![0,(θ (core s 0) (core s 2)+θ (core s 2) (core s 1)),(θ (core s 0) (core s 2)),(θ (core s 0) (core s 2)+θ (core s 2) (core s 1)+θ (core s 1) (core s 3))],![0,(θ (core s 0) (core s 1)),(θ (core s 0) (core s 2)),(θ (core s 0) (core s 3))],![0,(θ (core s 0) (core s 2)+θ (core s 2) (core s 1)),(θ (core s 0) (core s 2)),(θ (core s 0) (core s 3))]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def centralPotential (s:Fin 3) (θ:Vertex→Vertex→ℝ):Fin 4⊕Fin 6→ℝ
  | .inl i=>corePotential s θ i
  | .inr j=>corePotential s θ (coreOf s j)+θ (core s (coreOf s j)) (port s j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem corePotential_parent (s:Fin 3) (θ:Vertex→Vertex→ℝ) (i:Fin 4) (hi:i≠0):
    corePotential s θ i = corePotential s θ (parentCore s i)+θ (core s (parentCore s i)) (core s i):=by
  fin_cases s <;> fin_cases i <;> simp_all [corePotential,parentCore] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_gauge (s:Fin 3) (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v)
    (i j:Fin 4) (h:coreAdj s i j):
    θ (core s i) (core s j)+corePotential s θ i-corePotential s θ j=0:=by
  rcases (coreTree_edges s i j).mp h with ⟨hi,he⟩|⟨hj,he⟩
  · have H:=corePotential_parent s θ i hi
    rw [he] at H
    rw [hθ (core s i) (core s j)] at H
    linarith
  · have H:=corePotential_parent s θ j hj
    rw [he] at H
    linarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem spoke_gauge (s:Fin 3) (θ:Vertex→Vertex→ℝ) (j:Fin 6):
    θ (core s (coreOf s j)) (port s j)+
      centralPotential s θ (.inl (coreOf s j))-centralPotential s θ (.inr j)=0:=by
  simp [centralPotential]
  (first | ac_rfl | ring)
end HuckelRootCentral217
end


-- HuckelFourSectorGeometry218
section
open scoped BigOperators
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelRootCentral217
namespace HuckelFourSectorGeometry218
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge cellsOf)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma corners_agree (c:Cell):OMA.S_benzenoid_zero_flux_minimises_huckel_energy.corners c=HuckelRootGeometry194.corners c:=by
  rcases c with ⟨x,y⟩
  rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem mem_verts_cells (H:Finset Cell) (w:Vertex):
    w∈verts H↔∃ c∈H,c∈cells w:=by
  unfold verts
  simp only [Finset.mem_biUnion,corners_agree,corner_cells_iff]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem mem_sector_cells (part:Fin 6→Finset Cell) (i:Fin 6) (w:Vertex):
    w∈sectorVerts part i↔∃ c∈part i,c∈cells w:=by
  unfold sectorVerts
  simp only [Finset.mem_biUnion,corner_cells_iff]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_corner_overlap : ∀ (s:Fin 3) (i j:Fin 6),i≠j→
    corners (root s i)∩corners (root s j)⊆coreSet s∪portSet s:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sector_overlap_central {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (i j:Fin 6) (hij:i≠j) (w:Vertex)
    (hi:w∈sectorVerts p.part i) (hj:w∈sectorVerts p.part j):w∈coreSet s∪portSet s:=by
  obtain ⟨u,hu,hwu⟩:=(mem_sector_cells p.part i w).mp hi
  obtain ⟨v,hv,hwv⟩:=(mem_sector_cells p.part j w).mp hj
  have hn:u≠v:=by
    intro he
    exact Finset.disjoint_left.mp (p.disj i j hij) hu (he.symm ▸ hv)
  obtain ⟨he1,he2⟩:=p.cross i j hij u hu v hv (same_vertex_cells_adj w hwu hwv hn)
  exact root_corner_overlap s i j hij (Finset.mem_inter.mpr
    ⟨(corner_cells_iff _ _).mpr (he1 ▸ hwu),(corner_cells_iff _ _).mpr (he2 ▸ hwv)⟩)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem interior_unique {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (i j:Fin 6) (w:Vertex) (hi:w∈sectorInterior s p.part i)
    (hj:w∈sectorVerts p.part j):i=j:=by
  by_contra hn
  obtain ⟨hi,hc⟩:=Finset.mem_sdiff.mp hi
  exact hc (sector_overlap_central p i j hn w hi hj)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sectorVerts_subset {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (i:Fin 6):sectorVerts p.part i⊆verts H:=by
  intro w hw
  obtain ⟨c,hc,hcw⟩:=(mem_sector_cells p.part i w).mp hw
  exact (mem_verts_cells H w).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hcw⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem exterior_covered {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (w:Vertex) (hw:w∈verts H) (hn:w∉coreSet s∪portSet s):
    ∃! i:Fin 6,w∈sectorInterior s p.part i:=by
  obtain ⟨c,hH,hcw⟩:=(mem_verts_cells H w).mp hw
  obtain ⟨i,hi⟩:=(p.cover c).mp hH
  have hV:w∈sectorVerts p.part i:=(mem_sector_cells p.part i w).mpr ⟨c,hi,hcw⟩
  have hI:w∈sectorInterior s p.part i:=Finset.mem_sdiff.mpr ⟨hV,hn⟩
  exact ⟨i,hI,fun j hj=>(interior_unique p i j w hI (Finset.mem_sdiff.mp hj).1).symm⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_in_verts (s:Fin 3) (H:Finset Cell) (hroot:rootSet s⊆H)
    (i:Fin 4⊕Fin 6):central s i∈verts H:=by
  obtain ⟨c,hc,hw⟩:=Finset.mem_biUnion.mp (central_rootVerts s i)
  exact (mem_verts_cells H _).mpr ⟨c,hroot hc,(corner_cells_iff _ _).mp hw⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_no_exterior {s:Fin 3} {H:Finset Cell} (i:Fin 4) (w:Vertex)
    (hn:w∉coreSet s∪portSet s):¬IsEdge H (core s i) w:=by
  intro he
  obtain ⟨_,hc,c,hcI,_⟩:=he
  have ha:vertexAdjacent (core s i) w:=by
    unfold vertexAdjacent
    simpa only [cells_agree] using hc
  have hm:c∈cells (core s i)∩cells w:=by simpa only [cells_agree] using hcI
  have hr:c∈rootSet s:=core_full s i (Finset.mem_inter.mp hm).1
  have hv:w∈rootVerts s:=Finset.mem_biUnion.mpr
    ⟨c,hr,(corner_cells_iff _ _).mpr (Finset.mem_inter.mp hm).2⟩
  exact hn (core_neighbors_finite s i (Finset.mem_filter.mpr ⟨hv,ha⟩))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_cross_interior_edges {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (i j:Fin 6) (hij:i≠j) (u v:Vertex)
    (hu:u∈sectorInterior s p.part i) (hv:v∈sectorInterior s p.part j):¬IsEdge H u v:=by
  intro he
  obtain ⟨_,_,c,hc,hH⟩:=he
  have hcs:c∈cells u∩cells v:=by simpa only [cells_agree] using hc
  obtain ⟨k,hk⟩:=(p.cover c).mp hH
  have huK:u∈sectorVerts p.part k:=(mem_sector_cells _ _ _).mpr ⟨c,hk,(Finset.mem_inter.mp hcs).1⟩
  have hvK:v∈sectorVerts p.part k:=(mem_sector_cells _ _ _).mpr ⟨c,hk,(Finset.mem_inter.mp hcs).2⟩
  exact hij ((interior_unique p i k u hu huK).trans (interior_unique p j k v hv hvK).symm)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem interior_edges_match_sector {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (i:Fin 6) (u v:Vertex) (hu:u∈sectorInterior s p.part i)
    (hv:v∈sectorInterior s p.part i):IsEdge H u v↔IsEdge (p.part i) u v:=by
  constructor
  · rintro ⟨hn,hcard,c,hc,hH⟩
    have hcs:c∈cells u∩cells v:=by simpa only [cells_agree] using hc
    obtain ⟨k,hk⟩:=(p.cover c).mp hH
    have huK:u∈sectorVerts p.part k:=(mem_sector_cells _ _ _).mpr ⟨c,hk,(Finset.mem_inter.mp hcs).1⟩
    have hik:=interior_unique p i k u hu huK
    exact ⟨hn,hcard,c,hc,hik.symm ▸ hk⟩
  · rintro ⟨hn,hcard,c,hc,hp⟩
    exact ⟨hn,hcard,c,hc,(p.cover c).mpr ⟨i,hp⟩⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_isEdge_iff (s:Fin 3) (H:Finset Cell) (hroot:rootSet s⊆H)
    (i:Fin 4) (w:Vertex):IsEdge H (core s i) w↔vertexAdjacent (core s i) w:=by
  unfold IsEdge vertexAdjacent
  simp only [cells_agree]
  constructor
  · exact fun h=>h.2.1
  · intro h
    have hn:core s i≠w:=by
      intro he
      rw [←he,Finset.inter_self,cell_card] at h
      omega
    obtain ⟨c,hc⟩:=Finset.card_pos.mp (show 0<(cells (core s i)∩cells w).card by omega)
    exact ⟨hn,h,c,hc,hroot (core_full s i (Finset.mem_inter.mp hc).1)⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_isEdge (s:Fin 3) (H:Finset Cell) (hroot:rootSet s⊆H)
    (i j:Fin 4⊕Fin 6):IsEdge H (central s i) (central s j)↔modelAdj s i j:=by
  rw [←central_adj]
  cases i with
  | inl i=>exact core_isEdge_iff s H hroot i _
  | inr i=>exact port_isEdge_iff s H hroot i _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev BodyIndex (s:Fin 3) (part:Fin 6→Finset Cell):Type:=
  (Σ i:Fin 6,↥(sectorInterior s part i))⊕(Fin 4⊕Fin 6)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def physicalIndex {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H):
    BodyIndex s p.part→↥(verts H)
  | .inl ⟨i,u⟩=>⟨u.val,sectorVerts_subset p i (Finset.mem_sdiff.mp u.property).1⟩
  | .inr v=>⟨central s v,central_in_verts s H hroot v⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem physicalIndex_bijective {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H):Function.Bijective (physicalIndex p hroot):=by
  constructor
  · intro a b h
    have hv:=congrArg Subtype.val h
    rcases a with ⟨i,u⟩|a <;> rcases b with ⟨j,v⟩|b
    · change u.val=v.val at hv
      have hj:i=j:=interior_unique p i j u.val u.property
        (hv.symm ▸ (Finset.mem_sdiff.mp v.property).1)
      subst j
      have he:u=v:=Subtype.ext hv
      subst v
      rfl
    · change u.val=central s b at hv
      have hm:central s b∈coreSet s∪portSet s:=by
        rw [←central_partition]
        exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp u.property).2 (hv.symm ▸ hm))
    · change central s a=v.val at hv
      have hm:central s a∈coreSet s∪portSet s:=by
        rw [←central_partition]
        exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
      exact False.elim ((Finset.mem_sdiff.mp v.property).2 (hv ▸ hm))
    · change central s a=central s b at hv
      rw [central_inj s a b hv]
  · intro w
    by_cases h:w.val∈coreSet s∪portSet s
    · rw [←central_partition] at h
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
      exact ⟨.inr a,Subtype.ext ha⟩
    · obtain ⟨i,hi,_⟩:=exterior_covered p w.val w.property h
      exact ⟨.inl ⟨i,⟨w.val,hi⟩⟩,Subtype.ext rfl⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def physicalEquiv {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H):BodyIndex s p.part≃↥(verts H):=
  Equiv.ofBijective (physicalIndex p hroot) (physicalIndex_bijective p hroot)
end HuckelFourSectorGeometry218
end


-- HuckelResolventPort206
section
open scoped BigOperators Matrix ComplexConjugate
namespace HuckelResolventPort206
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem resolvent_identity (B R:Matrix n n ℂ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•(1:Matrix n n ℂ)):
    (2:ℂ)•(Rᴴ*R)=Rᴴ+R:=by
  have hR:Rᴴ*Bᴴ=1:=by
    rw [←Matrix.conjTranspose_mul,hBR]
    simp
  calc
    _ = Rᴴ*((2:ℂ)•(1:Matrix n n ℂ))*R:=by
      simp [mul_smul_comm,smul_mul_assoc]
    _ = Rᴴ*(B+Bᴴ)*R:=by rw [hB]
    _ = Rᴴ*(B*R)+(Rᴴ*Bᴴ)*R:=by
      rw [mul_add,add_mul,mul_assoc Rᴴ B R]
    _ = _:=by rw [hBR,hR];simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem column_normSq (B R:Matrix n n ℂ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•(1:Matrix n n ℂ)) (i:n):
    (∑ k:n,Complex.normSq (R k i))=(R i i).re:=by
  have hid:=resolvent_identity B R hBR hB
  have hd:(Rᴴ*R) i i=((∑ k:n,Complex.normSq (R k i)):ℂ):=by
    rw [Matrix.mul_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_eq_conj_mul_self]
  have h:=congrArg (fun M:Matrix n n ℂ=>(M i i).re) hid
  simp [Matrix.smul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,Complex.star_def,hd] at h
  linarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem distinct_port_bound (B R:Matrix n n ℂ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•(1:Matrix n n ℂ)) (i j:n) (hne:i≠j):
    Complex.normSq (R j i)≤(R i i).re*(1-(R i i).re):=by
  have hsum:=column_normSq B R hBR hB i
  have hp:Complex.normSq (R i i)+Complex.normSq (R j i)≤
      ∑ k:n,Complex.normSq (R k i):=by
    calc
      _=∑ k∈({i,j}:Finset n),Complex.normSq (R k i):=by simp [hne]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _=>Complex.normSq_nonneg _)
  rw [hsum,Complex.normSq_apply (R i i)] at hp
  nlinarith [sq_nonneg (R i i).im]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem distinct_port_half (B R:Matrix n n ℂ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•(1:Matrix n n ℂ)) (i j:n) (hne:i≠j):
    Complex.normSq (R j i)≤1/4:=by
  have h:=distinct_port_bound B R hBR hB i j hne
  nlinarith [sq_nonneg ((R i i).re-1/2)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem hermitian_resolvent_sum (A:Matrix n n ℂ) (t:ℝ) (hA:Aᴴ=A):
    (1+(Complex.I*(t:ℂ))•A)+(1+(Complex.I*(t:ℂ))•A)ᴴ=(2:ℂ)•(1:Matrix n n ℂ):=by
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hA]
  have hc:star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)):=by
    simp [Complex.star_def,map_mul] <;> (first | ac_rfl | ring)
  rw [hc,neg_smul]
  apply Matrix.ext
  intro i j
  simp [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem hermitian_distinct_port_half (A R:Matrix n n ℂ) (t:ℝ) (hA:Aᴴ=A)
    (hR:(1+(Complex.I*(t:ℂ))•A)*R=1) (i j:n) (hne:i≠j):
    Complex.normSq (R j i)≤1/4:=
  distinct_port_half _ R hR (hermitian_resolvent_sum A t hA) i j hne
end HuckelResolventPort206
end


-- HuckelLoadedResolvent213
section
open scoped BigOperators Matrix ComplexConjugate
namespace HuckelLoadedResolvent213
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def realDiagonal (d:n→ℝ):Matrix n n ℂ:=Matrix.diagonal (fun i=>(d i:ℂ))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_resolvent_identity (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d):
    (2:ℂ)•(Rᴴ*realDiagonal d*R)=Rᴴ+R:=by
  have hR:Rᴴ*Bᴴ=1:=by rw [←Matrix.conjTranspose_mul,hBR];simp
  calc
    _=Rᴴ*((2:ℂ)•realDiagonal d)*R:=by simp [mul_smul_comm,smul_mul_assoc]
    _=Rᴴ*(B+Bᴴ)*R:=by rw [hB]
    _=Rᴴ*(B*R)+(Rᴴ*Bᴴ)*R:=by rw [mul_add,add_mul,mul_assoc Rᴴ B R]
    _=_:=by rw [hBR,hR];simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_column_normSq (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (i:n):
    (∑ k:n,d k*Complex.normSq (R k i))=(R i i).re:=by
  have hid:=loaded_resolvent_identity B R d hBR hB
  have hdiag:(Rᴴ*realDiagonal d*R) i i=((∑ k:n,d k*Complex.normSq (R k i)):ℂ):=by
    rw [Matrix.mul_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [realDiagonal,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_eq_conj_mul_self]
    (first | ac_rfl | ring)
  have h:=congrArg (fun M:Matrix n n ℂ=>(M i i).re) hid
  simp [Matrix.smul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,Complex.star_def,hdiag] at h
  linarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem column_normSq_le (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (hd:∀ k,1≤ d k) (i:n):
    (∑ k:n,Complex.normSq (R k i))≤(R i i).re:=by
  calc
    _≤∑ k:n,d k*Complex.normSq (R k i):=by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hd k) (Complex.normSq_nonneg (R k i))
    _=_:=loaded_column_normSq B R d hBR hB i
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_distinct_port_bound (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (hd:∀ k,1≤ d k) (i j:n) (hne:i≠j):
    Complex.normSq (R j i)≤(R i i).re*(1-(R i i).re):=by
  have hsum:=column_normSq_le B R d hBR hB hd i
  have hp:Complex.normSq (R i i)+Complex.normSq (R j i)≤∑ k:n,Complex.normSq (R k i):=by
    calc
      _=∑ k∈({i,j}:Finset n),Complex.normSq (R k i):=by simp [hne]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _=>Complex.normSq_nonneg _)
  have he:=hp.trans hsum
  rw [Complex.normSq_apply (R i i)] at he
  nlinarith [sq_nonneg (R i i).im]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_distinct_port_half (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (hd:∀ k,1≤ d k) (i j:n) (hne:i≠j):
    Complex.normSq (R j i)≤1/4:=by
  have h:=loaded_distinct_port_bound B R d hBR hB hd i j hne
  nlinarith [sq_nonneg ((R i i).re-1/2)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_diag_nonneg (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (hd:∀ k,1≤ d k) (i:n):
    0≤(R i i).re:=
  (Finset.sum_nonneg (fun k _=>Complex.normSq_nonneg (R k i))).trans (column_normSq_le B R d hBR hB hd i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_same_attachment (B R:Matrix n n ℂ) (d:n→ℝ) (hBR:B*R=1)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (hd:∀ k,1≤ d k) (i:n)
    (hi:(R i i).im=0) (a b q:ℝ) (ha:a=(R i i).re) (hb:b=(R i i).re)
    (hq:0≤ q) (hq2:q^2=Complex.normSq (R i i)):a=q∧b=q:=by
  have hr:=loaded_diag_nonneg B R d hBR hB hd i
  have hsq:((R i i).re)^2=q^2:=by
    rw [Complex.normSq_apply,hi] at hq2
    nlinarith
  have he:=(sq_eq_sq₀ hr hq).mp hsq
  exact ⟨ha.trans he,hb.trans he⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem hermitian_loaded_sum (A:Matrix n n ℂ) (d:n→ℝ) (t:ℝ) (hA:Aᴴ=A):
    (realDiagonal d+(Complex.I*(t:ℂ))•A)+(realDiagonal d+(Complex.I*(t:ℂ))•A)ᴴ=
      (2:ℂ)•realDiagonal d:=by
  have hD:(realDiagonal d)ᴴ=realDiagonal d:=by
    unfold realDiagonal
    simp [Matrix.diagonal_conjTranspose,Complex.star_def]
  rw [Matrix.conjTranspose_add,hD,Matrix.conjTranspose_smul,hA]
  have hc:star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)):=by
    simp [Complex.star_def,map_mul] <;> (first | ac_rfl | ring)
  rw [hc,neg_smul]
  apply Matrix.ext
  intro i j
  simp [Matrix.add_apply,Matrix.smul_apply] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem hermitian_loaded_distinct_half (A R:Matrix n n ℂ) (d:n→ℝ) (t:ℝ)
    (hA:Aᴴ=A) (hR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1)
    (hd:∀ k,1≤ d k) (i j:n) (hne:i≠j):
    Complex.normSq (R j i)≤1/4:=
  loaded_distinct_port_half _ R d hR (hermitian_loaded_sum A d t hA) hd i j hne
end HuckelLoadedResolvent213
end


-- HuckelResolventParity210
section
open scoped BigOperators Matrix ComplexConjugate
namespace HuckelResolventParity210
open HuckelResolventPort206
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem parity_inverse (B R J:Matrix n n ℂ) (hBR:B*R=1)
    (hJ:J*J=1) (hB:J*B*J=Bᴴ):J*R*J=Rᴴ:=by
  have hc:Rᴴ*Bᴴ=1:=by rw [←Matrix.conjTranspose_mul,hBR];simp
  have hp:Bᴴ*(J*R*J)=1:=by
    calc
      _=(J*B*J)*(J*R*J):=by rw [hB]
      _=J*(B*(J*J)*R)*J:=by simp only [mul_assoc]
      _=1:=by rw [hJ,mul_one,hBR,mul_one,hJ]
  calc
    _=(Rᴴ*Bᴴ)*(J*R*J):=by rw [hc,one_mul]
    _=Rᴴ*(Bᴴ*(J*R*J)):=by rw [mul_assoc]
    _=_:=by rw [hp,mul_one]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem diagonal_square (s:n→ℂ) (hs:∀ i,s i*s i=1):
    Matrix.diagonal s*Matrix.diagonal s=(1:Matrix n n ℂ):=by
  rw [Matrix.diagonal_mul_diagonal]
  apply Matrix.ext
  intro i j
  by_cases h:i=j
  · subst j;simp [Matrix.diagonal_apply_eq,hs]
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem parity_resolvent (A R:Matrix n n ℂ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hBR:(1+(Complex.I*(t:ℂ))•A)*R=1):
    Matrix.diagonal s*R*Matrix.diagonal s=Rᴴ:=by
  let J:=Matrix.diagonal s
  have hJ:J*J=1:=diagonal_square s hs
  have hB:J*(1+(Complex.I*(t:ℂ))•A)*J=(1+(Complex.I*(t:ℂ))•A)ᴴ:=by
    calc
      _=J*J+(Complex.I*(t:ℂ))•(J*A*J):=by
        rw [mul_add,add_mul,mul_one,mul_smul_comm,smul_mul_assoc]
      _=1+(-(Complex.I*(t:ℂ)))•A:=by rw [hJ,show J*A*J=-A from hJA,smul_neg,neg_smul]
      _=_:=by
        rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hA]
        have hc:star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)):=by
          simp [Complex.star_def,map_mul] <;> (first | ac_rfl | ring)
        rw [hc]
  exact parity_inverse _ R J hBR hJ hB
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem resolvent_diagonal_im_zero (A R:Matrix n n ℂ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hBR:(1+(Complex.I*(t:ℂ))•A)*R=1) (i:n):
    (R i i).im=0:=by
  have h:=congrArg (fun M:Matrix n n ℂ=>M i i) (parity_resolvent A R s t hA hs hJA hBR)
  have he:(Matrix.diagonal s*R*Matrix.diagonal s) i i=R i i:=by
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    calc
      _=(s i*s i)*R i i:=by (first | ac_rfl | ring)
      _=_:=by rw [hs,one_mul]
  rw [he,Matrix.conjTranspose_apply,Complex.star_def] at h
  have hi:=congrArg Complex.im h
  simp at hi
  linarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem same_attachment_parameters (A R:Matrix n n ℂ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hBR:(1+(Complex.I*(t:ℂ))•A)*R=1) (i:n)
    (a d q:ℝ) (ha:a=(R i i).re) (hd:d=(R i i).re)
    (hq:0≤ q) (hq2:q^2=Complex.normSq (R i i)):
    a=q ∧ d=q:=by
  have hi:=resolvent_diagonal_im_zero A R s t hA hs hJA hBR i
  have hr:0≤(R i i).re:=by
    rw [←column_normSq _ R hBR (hermitian_resolvent_sum A t hA) i]
    exact Finset.sum_nonneg fun j _=>Complex.normSq_nonneg _
  have hsq:((R i i).re)^2=q^2:=by
    rw [Complex.normSq_apply,hi] at hq2
    nlinarith
  have he:= (sq_eq_sq₀ hr hq).mp hsq
  exact ⟨ha.trans he,hd.trans he⟩
end HuckelResolventParity210
end


-- HuckelLoadedParity213
section
open scoped BigOperators Matrix ComplexConjugate
namespace HuckelLoadedParity213
open HuckelLoadedResolvent213 HuckelResolventParity210
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_parity (A R:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hBR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1):
    Matrix.diagonal s*R*Matrix.diagonal s=Rᴴ:=by
  let J:=Matrix.diagonal s
  have hJ:J*J=1:=diagonal_square s hs
  have hJD:J*realDiagonal d*J=realDiagonal d:=by
    unfold J realDiagonal
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change s i*(d i:ℂ)*s i=(d i:ℂ)
    calc
      _=(s i*s i)*(d i:ℂ):=by (first | ac_rfl | ring)
      _=_:=by rw [hs,one_mul]
  have hB:J*(realDiagonal d+(Complex.I*(t:ℂ))•A)*J=
      (realDiagonal d+(Complex.I*(t:ℂ))•A)ᴴ:=by
    calc
      _=J*realDiagonal d*J+(Complex.I*(t:ℂ))•(J*A*J):=by
        rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
      _=realDiagonal d+(-(Complex.I*(t:ℂ)))•A:=by rw [hJD,show J*A*J=-A from hJA,smul_neg,neg_smul]
      _=_:=by
        have hD:(realDiagonal d)ᴴ=realDiagonal d:=by
          unfold realDiagonal
          simp [Matrix.diagonal_conjTranspose,Complex.star_def]
        rw [Matrix.conjTranspose_add,hD,Matrix.conjTranspose_smul,hA]
        have hc:star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)):=by
          simp [Complex.star_def,map_mul] <;> (first | ac_rfl | ring)
        rw [hc]
  exact parity_inverse _ R J hBR hJ hB
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_resolvent_im_zero (A R:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hBR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1) (i:n):
    (R i i).im=0:=by
  have h:=congrArg (fun M:Matrix n n ℂ=>M i i) (loaded_parity A R d s t hA hs hJA hBR)
  have he:(Matrix.diagonal s*R*Matrix.diagonal s) i i=R i i:=by
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    calc
      _=(s i*s i)*R i i:=by (first | ac_rfl | ring)
      _=_:=by rw [hs,one_mul]
  rw [he,Matrix.conjTranspose_apply,Complex.star_def] at h
  have hi:=congrArg Complex.im h
  simp at hi
  linarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem hermitian_loaded_same_attachment (A R:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hBR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1) (hd:∀ k,1≤ d k)
    (i:n) (a b q:ℝ) (ha:a=(R i i).re) (hb:b=(R i i).re) (hq:0≤ q)
    (hq2:q^2=Complex.normSq (R i i)):a=q∧b=q:=
  loaded_same_attachment _ R d hBR (hermitian_loaded_sum A d t hA) hd i
    (loaded_resolvent_im_zero A R d s t hA hs hJA hBR i) a b q ha hb hq hq2
end HuckelLoadedParity213
end


-- HuckelFourLoaded219
section
open scoped Matrix BigOperators ComplexConjugate Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelRootCentral217 HuckelFourSectorGeometry218
namespace HuckelFourLoaded219
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsEdge verts)
open Astra2.Zz001.Geometry.Zz007 (lace_up lace_down)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma edge_symm {H:Finset Cell} {u v:Vertex} (h:IsEdge H u v):IsEdge H v u:=by
  obtain ⟨h1,h2,h3⟩:=h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma ownEdge_color {H:Finset Cell} {u v:Vertex} (h:IsEdge H u v):u.2.2≠v.2.2:=by
  rcases u with ⟨a,b,t⟩
  have hl:Astra2.Zz001.Geometry.Zz007.lace (a,b,t) v:=⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def phaseZ (θ:Vertex→Vertex→ℝ) (u v:Vertex):ℂ:=Complex.exp (Complex.I*(θ u v:ℂ))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma phaseZ_star (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v) (u v:Vertex):
    star (phaseZ θ u v)=phaseZ θ v u:=by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def weightedAdj {ι:Type*} (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex):Matrix ι ι ℂ:=by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then (W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def loadedShift {ι:Type*} [DecidableEq ι] (H:Finset Cell) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (f:ι→Vertex) (t:ℝ):Matrix ι ι ℂ:=by
  classical
  exact fun i j=>if i=j then ((r (f i))^2:ℝ) else
    if IsEdge H (f i) (f j) then Complex.I*(t:ℂ)*(W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma loadedShift_apply {ι:Type*} [DecidableEq ι] (H:Finset Cell) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (f:ι→Vertex) (t:ℝ) (i j:ι):
    loadedShift H θ W r f t i j=if i=j then (((r (f i))^2:ℝ):ℂ) else
      if IsEdge H (f i) (f j) then Complex.I*(t:ℂ)*(W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0:=by
  classical
  rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma weightedAdj_apply {ι:Type*} (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex) (i j:ι):
    weightedAdj H θ W f i j=if IsEdge H (f i) (f j) then (W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0:=by
  classical
  rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loadedShift_sum {ι:Type*} [DecidableEq ι] (H:Finset Cell) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (f:ι→Vertex) (t:ℝ):
    loadedShift H θ W r f t=HuckelLoadedResolvent213.realDiagonal (fun i=>(r (f i))^2)
      +(Complex.I*(t:ℂ))•weightedAdj H θ W f:=by
  classical
  apply Matrix.ext
  intro i j
  rw [loadedShift_apply,Matrix.add_apply,Matrix.smul_apply]
  by_cases hij:i=j
  · subst j
    simp [HuckelLoadedResolvent213.realDiagonal,weightedAdj_apply,IsEdge]
  · by_cases h:IsEdge H (f i) (f j) <;>
      simp [HuckelLoadedResolvent213.realDiagonal,hij,weightedAdj_apply,h,smul_eq_mul,mul_assoc]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem adj_hermitian {ι:Type*} (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex)
    (hθ:∀ u v,θ v u= -θ u v)(hW:∀ u v,W v u=W u v):
    (weightedAdj H θ W f)ᴴ=weightedAdj H θ W f:=by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,weightedAdj_apply,weightedAdj_apply]
  by_cases h:IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (edge_symm h),star_mul,phaseZ_star θ hθ,hW]
    simp <;> (first | ac_rfl | ring)
  · have h':¬IsEdge H (f j) (f i):=fun H=>h (edge_symm H)
    simp [h,h']
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def signColour (v:Vertex):ℂ:=if v.2.2 then 1 else -1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma signColour_sq (v:Vertex):signColour v*signColour v=1:=by
  unfold signColour;split <;> norm_num
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma signColour_opp (u v:Vertex) (h:u.2.2≠v.2.2):signColour u*signColour v= -1:=by
  unfold signColour
  cases hu:u.2.2 <;> cases hv:v.2.2 <;> simp_all
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem adj_parity {ι:Type*} [Fintype ι] [DecidableEq ι] (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex):
    Matrix.diagonal (signColour∘f)*weightedAdj H θ W f*Matrix.diagonal (signColour∘f)=
      -weightedAdj H θ W f:=by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,weightedAdj_apply]
  simp only [Function.comp_apply]
  by_cases h:IsEdge H (f i) (f j)
  · rw [if_pos h]
    calc
      _=(signColour (f i)*signColour (f j))*((W (f i) (f j):ℂ)*phaseZ θ (f i) (f j)):=by (first | ac_rfl | ring)
      _=_:=by rw [signColour_opp _ _ (ownEdge_color h),neg_one_mul]
  · simp [h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev ExteriorIndex (s:Fin 3) (part:Fin 6→Finset Cell):Type:=Σ i:Fin 6,↥(sectorInterior s part i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev CentralIndex:=Fin 4⊕Fin 6
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def sectorD {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (i:Fin 6):
    Matrix ↥(sectorInterior s p.part i) ↥(sectorInterior s p.part i) ℂ:=
  loadedShift (p.part i) θ W r Subtype.val t
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def crossB {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ:Vertex→Vertex→ℝ) (t:ℝ):Matrix (ExteriorIndex s p.part) CentralIndex ℂ:=by
  classical
  exact fun u v=>if IsEdge H u.2.val (central s v) then Complex.I*(t:ℂ)*phaseZ θ u.2.val (central s v) else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def crossC {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ:Vertex→Vertex→ℝ) (t:ℝ):Matrix CentralIndex (ExteriorIndex s p.part) ℂ:=by
  classical
  exact fun u v=>if IsEdge H (central s u) v.2.val then Complex.I*(t:ℂ)*phaseZ θ (central s u) v.2.val else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def centralMat (s:Fin 3) (θ:Vertex→Vertex→ℝ) (t:ℝ):Matrix CentralIndex CentralIndex ℂ:=by
  classical
  exact fun i j=>if i=j then 1 else if modelAdj s i j then Complex.I*(t:ℂ)*phaseZ θ (central s i) (central s j) else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem physical_loaded_blocks {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hr:∀ k:CentralIndex,r (central s k)=1)
    (hW:∀ (k:CentralIndex) (v:Vertex),W (central s k) v=1 ∧ W v (central s k)=1):
    loadedShift H θ W r (fun i:BodyIndex s p.part=>(physicalIndex p hroot i).val) t=
      Matrix.fromBlocks (Matrix.blockDiagonal' (sectorD p θ W r t))
        (crossB p θ t) (crossC p θ t) (centralMat s θ t):=by
  classical
  apply Matrix.ext
  intro a b
  rcases a with ⟨i,u⟩|a <;> rcases b with ⟨j,v⟩|b
  · by_cases h:i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,sectorD,loadedShift_apply,loadedShift_apply]
      by_cases he:u=v
      · subst v;simp [physicalIndex]
      · have hn:(Sum.inl (⟨i,u⟩:ExteriorIndex s p.part):BodyIndex s p.part)≠.inl ⟨i,v⟩:=by
          intro h;apply he;exact (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2.eq
        simp only [if_neg hn,if_neg he,physicalIndex]
        by_cases hE:IsEdge H u.val v.val
        · have hE':IsEdge (p.part i) u.val v.val:=(interior_edges_match_sector p i _ _ u.property v.property).mp hE
          simp [hE,hE']
        · have hE':¬IsEdge (p.part i) u.val v.val:=fun h=>
            hE ((interior_edges_match_sector p i _ _ u.property v.property).mpr h)
          simp [hE,hE']
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne _ _ _ h,loadedShift_apply]
      have hn:(Sum.inl (⟨i,u⟩:ExteriorIndex s p.part):BodyIndex s p.part)≠.inl ⟨j,v⟩:=by
        intro he;exact h (congrArg Sigma.fst (Sum.inl.inj he))
      simp [hn,physicalIndex,no_cross_interior_edges p i j h _ _ u.property v.property]
  · rw [Matrix.fromBlocks_apply₁₂,loadedShift_apply]
    simp [physicalIndex,crossB,(hW b u.val).2]
  · rw [Matrix.fromBlocks_apply₂₁,loadedShift_apply]
    simp [physicalIndex,crossC,(hW a v.val).1]
  · rw [Matrix.fromBlocks_apply₂₂,loadedShift_apply]
    by_cases h:a=b
    · subst b;simp [physicalIndex,centralMat,hr]
    · simp [physicalIndex,centralMat,h,(hW a (central s b)).1,central_isEdge s H hroot]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem cross_neg_conj {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v) (t:ℝ):
    crossC p θ t= -(crossB p θ t)ᴴ:=by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.neg_apply,Matrix.conjTranspose_apply]
  unfold crossC crossB
  by_cases h:IsEdge H (central s i) j.2.val
  · rw [if_pos h,if_pos (edge_symm h),star_mul,star_mul,phaseZ_star θ hθ]
    simp [Complex.star_def,Complex.conj_I]
    (first | ac_rfl | ring)
  · have h':¬IsEdge H j.2.val (central s i):=fun H=>h (edge_symm H)
    simp [h,h']
end HuckelFourLoaded219
end


-- HuckelDependentSchur220
section
open Matrix Finset
open scoped Matrix BigOperators
namespace HuckelDependentSchur220
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
variable {S:ι→Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def sigmaFiberEquiv (i:ι):{v:Σ j,S j // v.1=i}≃S i where
  toFun v:=cast (congrArg S v.property) v.val.2
  invFun v:=⟨⟨i,v⟩,rfl⟩
  left_inv:=by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv:=fun _=>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_dep_block (D:∀ i,Matrix (S i) (S i) ℂ):
    (Matrix.blockDiagonal' D).det=∏ i,(D i).det:=by
  classical
  have ht:(Matrix.blockDiagonal' D).BlockTriangular (fun v=>v.1):=by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma dep_block_unit (D:∀ i,Matrix (S i) (S i) ℂ) (hD:∀ i,IsUnit (D i)):
    IsUnit (Matrix.blockDiagonal' D):=by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dep_block]
  exact IsUnit.prod_univ_iff.mpr fun i=>(Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem inv_dep_block (D:∀ i,Matrix (S i) (S i) ℂ) (hD:∀ i,IsUnit (D i)):
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹):=by
  classical
  let M:=Matrix.blockDiagonal' D
  let N:=Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he:M*N=1:=by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h:(fun i=>D i*(D i)⁻¹)=(1:∀ i,Matrix (S i) (S i) ℂ):=by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM:IsUnit M.det:=(Matrix.isUnit_iff_isUnit_det M).mp (dep_block_unit D hD)
  calc
    M⁻¹=M⁻¹*1:=by simp
    _=M⁻¹*(M*N):=by rw [he]
    _=N:=Matrix.nonsing_inv_mul_cancel_left _ _ hM
variable {γ:Type*} [Fintype γ] [DecidableEq γ]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def rowBlock (B:Matrix (Σ i,S i) γ ℂ) (i:ι):Matrix (S i) γ ℂ:=fun u k=>B ⟨i,u⟩ k
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def colBlock (C:Matrix γ (Σ i,S i) ℂ) (i:ι):Matrix γ (S i) ℂ:=fun j u=>C j ⟨i,u⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma col_mul_dep_block (C:Matrix γ (Σ i,S i) ℂ) (D:∀ i,Matrix (S i) (S i) ℂ)
    (j:γ) (i:ι) (v:S i):
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v:=by
  classical
  simp only [Matrix.mul_apply,←Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem schur_dep_sum (D:∀ i,Matrix (S i) (S i) ℂ) (C:Matrix γ (Σ i,S i) ℂ)
    (B:Matrix (Σ i,S i) γ ℂ) (hD:∀ i,IsUnit (D i)):
    C*(Matrix.blockDiagonal' D)⁻¹*B=∑ i,colBlock C i*(D i)⁻¹*rowBlock B i:=by
  classical
  rw [inv_dep_block D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,←Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh:=col_mul_dep_block C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,←Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_schur_dep (D:∀ i,Matrix (S i) (S i) ℂ) (C:Matrix γ (Σ i,S i) ℂ)
    (B:Matrix (Σ i,S i) γ ℂ) (A:Matrix γ γ ℂ) (hD:∀ i,IsUnit (D i)):
    (Matrix.fromBlocks (Matrix.blockDiagonal' D) B C A).det=
      (∏ i,(D i).det)*(A-∑ i,colBlock C i*(D i)⁻¹*rowBlock B i).det:=by
  classical
  letI:=Matrix.invertibleOfIsUnitDet (Matrix.blockDiagonal' D)
    ((Matrix.isUnit_iff_isUnit_det _).mp (dep_block_unit D hD))
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,det_dep_block,schur_dep_sum _ _ _ hD]
end HuckelDependentSchur220
end


-- HuckelAccretive221
section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open Matrix HuckelLoadedResolvent213 HuckelResolventParity210
namespace HuckelAccretive221
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem unit_of_pos_part (B:Matrix n n ℂ) (h:(B+Bᴴ).PosDef):IsUnit B:=by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  let z:=x-y
  have hz:B*ᵥz=0:=by unfold z;rw [Matrix.mulVec_sub,he,sub_self]
  have hzero:z=0:=by
    by_contra hn
    have hzstar:star z ᵥ* Bᴴ=0:=by rw [←Matrix.star_mulVec,hz];simp
    have hq:star z ⬝ᵥ ((B+Bᴴ)*ᵥz)=0:=by
      rw [Matrix.add_mulVec,hz,zero_add,Matrix.dotProduct_mulVec,hzstar]
      simp
    have hp:=h.dotProduct_mulVec_pos hn
    rw [hq] at hp
    exact (lt_irrefl 0) hp
  exact sub_eq_zero.mp hzero
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem unit_of_loaded_part (B:Matrix n n ℂ) (d:n→ℝ)
    (hB:B+Bᴴ=(2:ℂ)•realDiagonal d) (hd:∀ i,0<d i):IsUnit B:=by
  apply unit_of_pos_part
  rw [hB,realDiagonal,←Matrix.diagonal_smul]
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  change (0:ℂ)<(2:ℂ)*(d i:ℂ)
  have h:0<(2:ℝ)*d i:=mul_pos (by norm_num) (hd i)
  exact_mod_cast h
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_isUnit (A:Matrix n n ℂ) (d:n→ℝ) (t:ℝ) (hA:Aᴴ=A) (hd:∀ i,0<d i):
    IsUnit (realDiagonal d+(Complex.I*(t:ℂ))•A):=
  unit_of_loaded_part _ d (hermitian_loaded_sum A d t hA) hd
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_parity_matrix (A:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A):
    Matrix.diagonal s*(realDiagonal d+(Complex.I*(t:ℂ))•A)*Matrix.diagonal s=
      (realDiagonal d+(Complex.I*(t:ℂ))•A)ᴴ:=by
  let J:=Matrix.diagonal s
  have hJD:J*realDiagonal d*J=realDiagonal d:=by
    unfold J realDiagonal
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change s i*(d i:ℂ)*s i=(d i:ℂ)
    calc
      _=(s i*s i)*(d i:ℂ):=by (first | ac_rfl | ring)
      _=_:=by rw [hs,one_mul]
  calc
    _=J*realDiagonal d*J+(Complex.I*(t:ℂ))•(J*A*J):=by
      rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
    _=realDiagonal d+(-(Complex.I*(t:ℂ)))•A:=by rw [hJD,show J*A*J=-A from hJA,smul_neg,neg_smul]
    _=_:=by
      have hD:(realDiagonal d)ᴴ=realDiagonal d:=by
        unfold realDiagonal
        simp [Matrix.diagonal_conjTranspose,Complex.star_def]
      rw [Matrix.conjTranspose_add,hD,Matrix.conjTranspose_smul,hA]
      have hc:star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)):=by
        simp [Complex.star_def,map_mul] <;> (first | ac_rfl | ring)
      rw [hc]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_det_im_zero (A:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A):
    ((realDiagonal d+(Complex.I*(t:ℂ))•A).det).im=0:=by
  let B:=realDiagonal d+(Complex.I*(t:ℂ))•A
  let J:=Matrix.diagonal s
  have hJ:J*J=1:=diagonal_square s hs
  have hdetJ:J.det*J.det=1:=by rw [←Matrix.det_mul,hJ,Matrix.det_one]
  have hB:J*B*J=Bᴴ:=loaded_parity_matrix A d s t hA hs hJA
  have hd:star B.det=B.det:=by
    rw [←Matrix.det_conjTranspose,←hB,Matrix.det_mul,Matrix.det_mul]
    calc
      _=(J.det*J.det)*B.det:=by ac_rfl
      _=_:=by rw [hdetJ,one_mul]
  have hi:=congrArg Complex.im hd
  change (star B.det).im=B.det.im at hi
  rw [Complex.star_def,Complex.conj_im] at hi
  exact CharZero.eq_neg_self_iff.mp hi.symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_det_re_pos (A:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1) (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hd:∀ i,0<d i) (t:ℝ):
    0<((realDiagonal d+(Complex.I*(t:ℂ))•A).det).re:=by
  let B:ℝ→Matrix n n ℂ:=fun u=>realDiagonal d+(Complex.I*(u:ℂ))•A
  let f:ℝ→ℝ:=fun u=>(B u).det.re
  have hcont:Continuous f:=by
    have hc : Continuous (fun u : ℝ => Complex.I * (u : ℂ)) :=
      (continuous_const : Continuous (fun _ : ℝ => Complex.I)).mul Complex.continuous_ofReal
    have hB : Continuous B := by
      unfold B
      exact continuous_const.add (hc.smul continuous_const)
    exact Complex.continuous_re.comp hB.matrix_det
  have h0:0<f 0:=by
    simp only [f,B,Complex.ofReal_zero,mul_zero,zero_smul,add_zero,realDiagonal,Matrix.det_diagonal,←Complex.ofReal_prod,Complex.ofReal_re]
    exact Finset.prod_pos fun i _=>hd i
  by_contra hn
  obtain ⟨u,hu⟩:=intermediate_value_univ₂ (f:=f) (g:=fun _=>0) hcont continuous_const
      (show f t≤0 by exact le_of_not_gt hn) (show 0≤ f 0 from h0.le)
  have him:(B u).det.im=0:=loaded_det_im_zero A d s u hA hs hJA
  have hzero:(B u).det=0:=Complex.ext (by exact hu) (by simpa using him)
  have hunit:=loaded_isUnit A d u hA hd
  have hdet: IsUnit (B u).det:=(Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact hdet.ne_zero hzero
end HuckelAccretive221
end


-- HuckelFourSchur222
section
open scoped Matrix BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelRootCentral217 HuckelFourSectorGeometry218 HuckelFourLoaded219
open HuckelDependentSchur220 HuckelAccretive221 HuckelLoadedResolvent213
namespace HuckelFourSchur222
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_reindex {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
    (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (f:ι→Vertex) (t:ℝ) (e:κ≃ι):
    (loadedShift H θ W r f t).submatrix e e=loadedShift H θ W r (f∘e) t:=by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.submatrix_apply,loadedShift_apply,loadedShift_apply]
  simp [e.injective.eq_iff,Function.comp_apply]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sector_loaded_unit {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (t:ℝ) (i:Fin 6) (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    IsUnit (sectorD p θ W r t i):=by
  unfold sectorD
  rw [loadedShift_sum]
  apply loaded_isUnit
  · exact adj_hermitian _ _ _ _ hθ hW
  · intro k
    exact pow_pos (lt_of_lt_of_le (by norm_num) (hr k.val)) _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sector_det_bounds {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (t:ℝ) (i:Fin 6) (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    0<(sectorD p θ W r t i).det.re∧(sectorD p θ W r t i).det.im=0:=by
  unfold sectorD
  rw [loadedShift_sum]
  let A:=weightedAdj (p.part i) θ W (Subtype.val : ↥(sectorInterior s p.part i)→Vertex)
  let d:↥(sectorInterior s p.part i)→ℝ:=fun k=>(r k.val)^2
  let signs:↥(sectorInterior s p.part i)→ℂ:=signColour∘Subtype.val
  have hA:Aᴴ=A:=adj_hermitian _ _ _ _ hθ hW
  have hs:∀ k,signs k*signs k=1:=fun k=>signColour_sq _
  have hJA:Matrix.diagonal signs*A*Matrix.diagonal signs=-A:=adj_parity _ _ _ _
  have hd:∀ k,0<d k:=fun k=>pow_pos (lt_of_lt_of_le (by norm_num) (hr k.val)) _
  exact ⟨loaded_det_re_pos A d signs hA hs hJA hd t,loaded_det_im_zero A d signs t hA hs hJA⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def sectorLoad {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (i:Fin 6):Matrix CentralIndex CentralIndex ℂ:=
  -(colBlock (crossC p θ t) i*(sectorD p θ W r t i)⁻¹*rowBlock (crossB p θ t) i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_loaded_det_factor {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u)
    (hrC:∀ k:CentralIndex,r (central s k)=1)
    (hWC:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1):
    (loadedShift H θ W r (Subtype.val:↥(verts H)→Vertex) t).det=
      (∏ i,(sectorD p θ W r t i).det)*
      (centralMat s θ t+∑ i,sectorLoad p θ W r t i).det:=by
  classical
  let e:=physicalEquiv p hroot
  have he:∀ a:BodyIndex s p.part,e a=physicalIndex p hroot a:=fun _=>rfl
  calc
    _=((loadedShift H θ W r (Subtype.val:↥(verts H)→Vertex) t).submatrix e e).det:=
      (Matrix.det_submatrix_equiv_self e _).symm
    _=(Matrix.fromBlocks (Matrix.blockDiagonal' (sectorD p θ W r t))
        (crossB p θ t) (crossC p θ t) (centralMat s θ t)).det:=by
      rw [loaded_reindex]
      change (loadedShift H θ W r (fun i:BodyIndex s p.part=>(physicalIndex p hroot i).val) t).det=_
      rw [physical_loaded_blocks p hroot θ W r t hrC hWC]
    _=_:=by
      rw [det_schur_dep _ _ _ _ (fun i=>sector_loaded_unit p θ W r t i hθ hW hr)]
      simp [sectorLoad,Finset.sum_neg_distrib,sub_eq_add_neg]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma sectorLoad_gram {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (i:Fin 6)
    (hθ:∀ u v,θ v u= -θ u v):
    sectorLoad p θ W r t i=
      (rowBlock (crossB p θ t) i)ᴴ*(sectorD p θ W r t i)⁻¹*rowBlock (crossB p θ t) i:=by
  unfold sectorLoad
  have he:colBlock (crossC p θ t) i= -(rowBlock (crossB p θ t) i)ᴴ:=by
    rw [cross_neg_conj p θ hθ t]
    rfl
  rw [he]
  simp
end HuckelFourSchur222
end


-- HuckelArcLoad223
section
open scoped Matrix BigOperators Classical ComplexConjugate
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelRootCentral217 HuckelFourSectorGeometry218 HuckelFourLoaded219
open HuckelDependentSchur220 HuckelFourSchur222
namespace HuckelArcLoad223
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsEdge)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcPort (j:Fin 6) (a:Fin 2):Fin 6:=if a=0 then j else j+1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcCentral (j:Fin 6) (a:Fin 2):CentralIndex:=.inr (arcPort j a)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcAttach (s:Fin 3) (j:Fin 6) (a:Fin 2):Vertex:=if a=0 then leftAttach s j else rightAttach s j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcCentral_inj : ∀ (j:Fin 6) (a b:Fin 2),arcCentral j a=arcCentral j b→a=b:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcIndex {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6) (hl:1<arcLen s j)
    (a:Fin 2):↥(sectorInterior s p.part (arcRoot s j)):=by
  refine ⟨arcAttach s j a,?_⟩
  have own:=arc_attachments_owned s p.part p.root_mem p.disj p.cross j hl
  have h:=arc_attach_interior s j hl
  fin_cases a
  · change leftAttach s j∈sectorInterior s p.part (arcRoot s j)
    exact Finset.mem_sdiff.mpr ⟨own.1.1,fun hm=>
      (Finset.mem_union.mp hm).elim h.1 h.2.1⟩
  · change rightAttach s j∈sectorInterior s p.part (arcRoot s j)
    exact Finset.mem_sdiff.mpr ⟨own.2.1,fun hm=>
      (Finset.mem_union.mp hm).elim h.2.2.1 h.2.2.2.1⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_edge_iff {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (j:Fin 6) (hl:1<arcLen s j) (u:↥(sectorInterior s p.part (arcRoot s j))) (k:CentralIndex):
    IsEdge H u.val (central s k)↔∃ a:Fin 2,k=arcCentral j a∧u=arcIndex p j hl a:=by
  constructor
  · intro h
    cases k with
    | inl i=>
      exact False.elim (core_no_exterior i u.val (Finset.mem_sdiff.mp u.property).2 (edge_symm h))
    | inr l=>
      have hp:IsEdge H (port s l) u.val:=edge_symm h
      rcases (port_sector_support s H hroot p.part p.root_mem p.disj p.cross
        (arcRoot s j) l u.val u.property).mp hp with ⟨he,_,hu⟩|⟨he,_,hu⟩
      · have hjl:j=l:=arcRoot_inj s j l he
        subst l
        exact ⟨0,rfl,Subtype.ext hu⟩
      · have hjl:j=l-1:=arcRoot_inj s j (l-1) he
        have hlj:l=j+1:=by rw [hjl,sub_add_cancel]
        subst l
        refine ⟨1,rfl,Subtype.ext ?_⟩
        simpa [arcIndex,arcAttach] using hu
  · rintro ⟨a,rfl,rfl⟩
    fin_cases a
    · change IsEdge H (leftAttach s j) (port s j)
      exact edge_symm ((port_isEdge_iff s H hroot j _).mpr (arc_attach_adj s j).1)
    · change IsEdge H (rightAttach s j) (port s (j+1))
      exact edge_symm ((port_isEdge_iff s H hroot (j+1) _).mpr (arc_attach_adj s j).2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rowBlock_column {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ:Vertex→Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (u:↥(sectorInterior s p.part (arcRoot s j))) (a:Fin 2):
    rowBlock (crossB p θ t) (arcRoot s j) u (arcCentral j a)=
      if u=arcIndex p j hl a then Complex.I*(t:ℂ)*phaseZ θ u.val (central s (arcCentral j a)) else 0:=by
  classical
  unfold rowBlock crossB
  by_cases h:u=arcIndex p j hl a
  · have he:IsEdge H u.val (central s (arcCentral j a)):=
      (arc_edge_iff p hroot j hl u _).mpr ⟨a,rfl,h⟩
    subst u
    simp [he]
  · have he:¬IsEdge H u.val (central s (arcCentral j a)):=by
      intro he
      obtain ⟨b,hb,hu⟩:=(arc_edge_iff p hroot j hl u _).mp he
      have hab:=arcCentral_inj j a b hb
      exact h (hab.symm ▸ hu)
    simp [h,he]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rowBlock_off {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ:Vertex→Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (u:↥(sectorInterior s p.part (arcRoot s j))) (k:CentralIndex)
    (hk:∀ a:Fin 2,k≠arcCentral j a):
    rowBlock (crossB p θ t) (arcRoot s j) u k=0:=by
  classical
  unfold rowBlock crossB
  have hn:¬IsEdge H u.val (central s k):=by
    intro h
    obtain ⟨a,ha,_⟩:=(arc_edge_iff p hroot j hl u k).mp h
    exact hk a ha
  simp [hn]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rowBlock_direct_zero {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ:Vertex→Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:arcLen s j=1):
    rowBlock (crossB p θ t) (arcRoot s j)=0:=by
  classical
  apply Matrix.ext
  intro u k
  unfold rowBlock crossB
  have hn:¬IsEdge H u.val (central s k):=by
    intro h
    cases k with
    | inl i=>exact core_no_exterior i u.val (Finset.mem_sdiff.mp u.property).2 (edge_symm h)
    | inr l=>
      have hp:IsEdge H (port s l) u.val:=edge_symm h
      rcases (port_sector_support s H hroot p.part p.root_mem p.disj p.cross
          (arcRoot s j) l u.val u.property).mp hp with ⟨he,hh,_⟩|⟨he,hh,_⟩
      · have hjl:=arcRoot_inj s j l he
        rw [←hjl,hl] at hh
        omega
      · have hjl:=arcRoot_inj s j (l-1) he
        rw [←hjl,hl] at hh
        omega
  simp [hn]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem direct_sectorLoad_zero {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:arcLen s j=1)
    (hθ:∀ u v,θ v u= -θ u v):
    sectorLoad p θ W r t (arcRoot s j)=0:=by
  rw [sectorLoad_gram p θ W r t _ hθ,rowBlock_direct_zero p hroot θ t j hl]
  simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def arcPhase {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ:Vertex→Vertex→ℝ) (j:Fin 6) (hl:1<arcLen s j) (a:Fin 2):ℂ:=
  phaseZ θ (arcIndex p j hl a).val (central s (arcCentral j a))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma arcPhase_norm {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ:Vertex→Vertex→ℝ) (j:Fin 6) (hl:1<arcLen s j) (a:Fin 2):
    ‖arcPhase p θ j hl a‖=1:=by
  simp [arcPhase,phaseZ,Complex.norm_exp,Complex.mul_re]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_load_entry {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (a b:Fin 2):
    sectorLoad p θ W r t (arcRoot s j) (arcCentral j a) (arcCentral j b)=
      (t:ℂ)^2*star (arcPhase p θ j hl a)*
      ((sectorD p θ W r t (arcRoot s j))⁻¹) (arcIndex p j hl a) (arcIndex p j hl b)*
      arcPhase p θ j hl b:=by
  classical
  let B:=rowBlock (crossB p θ t) (arcRoot s j)
  let R:=(sectorD p θ W r t (arcRoot s j))⁻¹
  let va:=arcIndex p j hl a
  let vb:=arcIndex p j hl b
  let za:=arcPhase p θ j hl a
  let zb:=arcPhase p θ j hl b
  have hcol (u) (k:Fin 2):B u (arcCentral j k)=
      if u=arcIndex p j hl k then Complex.I*(t:ℂ)*arcPhase p θ j hl k else 0:=by
    rw [show B=rowBlock (crossB p θ t) (arcRoot s j) from rfl,rowBlock_column p hroot θ t j hl u k]
    split
    · rename_i h
      rw [h]
      rfl
    · rfl
  have hm (v): (Bᴴ*R) (arcCentral j a) v=star (Complex.I*(t:ℂ)*za)*R va v:=by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single va]
    · rw [Matrix.conjTranspose_apply,hcol,if_pos rfl]
    · intro u _ hu
      rw [Matrix.conjTranspose_apply,hcol,if_neg hu,star_zero,zero_mul]
    · simp
  rw [sectorLoad_gram p θ W r t _ hθ]
  change (Bᴴ*R*B) (arcCentral j a) (arcCentral j b)=
    (t:ℂ)^2*star za*R va vb*zb
  rw [Matrix.mul_apply,Finset.sum_eq_single vb]
  · rw [hm,hcol,if_pos rfl]
    change star (Complex.I*(t:ℂ)*za)*R va vb*(Complex.I*(t:ℂ)*zb)=_
    simp only [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    calc
      _= -(Complex.I^2)*(t:ℂ)^2*(starRingEnd ℂ) za*R va vb*zb:=by (first | ac_rfl | ring)
      _=_:=by simp [Complex.I_sq]
  · intro u _ hu
    rw [hcol,if_neg hu,mul_zero]
  · simp
end HuckelArcLoad223
end


-- HuckelSectorParams224
section
open scoped Matrix BigOperators Classical ComplexConjugate ComplexOrder
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212 HuckelFourRootParts216 HuckelFourSectorGeometry218
open HuckelFourLoaded219 HuckelFourSchur222 HuckelArcLoad223 HuckelLoadedResolvent213 HuckelLoadedParity213
namespace HuckelSectorParams224
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem norm_reverse (R:Matrix n n ℂ) (s:n→ℂ)
    (hJ:Matrix.diagonal s*R*Matrix.diagonal s=Rᴴ) (hs:∀ i,‖s i‖=1) (i j:n):
    ‖R i j‖=‖R j i‖:=by
  have h:=congrArg (fun M:Matrix n n ℂ=>M i j) hJ
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply] at h
  have hn:=congrArg norm h
  simpa only [norm_mul,hs,one_mul,mul_one,norm_star] using hn
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem generic_bounds (A R:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1) (hn:∀ i,‖s i‖=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1) (hd:∀ i,1≤ d i) (i j:n):
    let a:=(R i i).re
    let b:=(R j j).re
    let q:=‖R i j‖
    (R i i).im=0 ∧ (R j j).im=0 ∧
    0≤ a ∧ a≤1 ∧ 0≤ b ∧ b≤1 ∧ 0≤ q ∧ q^2≤ a ∧ q^2≤ b ∧
    (i=j→a=q∧b=q) ∧ (i≠j→q≤1/2 ∧ q^2≤ a*(1-a) ∧ q^2≤ b*(1-b)):=by
  let B:=realDiagonal d+(Complex.I*(t:ℂ))•A
  let a:=(R i i).re
  let b:=(R j j).re
  let q:=‖R i j‖
  change (R i i).im=0 ∧ (R j j).im=0 ∧
    0≤ a ∧ a≤1 ∧ 0≤ b ∧ b≤1 ∧ 0≤ q ∧ q^2≤ a ∧ q^2≤ b ∧
    (i=j→a=q∧b=q) ∧ (i≠j→q≤1/2 ∧ q^2≤ a*(1-a) ∧ q^2≤ b*(1-b))
  have hB:B+Bᴴ=(2:ℂ)•realDiagonal d:=hermitian_loaded_sum A d t hA
  have hp:=loaded_parity A R d s t hA hs hJA hR
  have hrev:=norm_reverse R s hp hn i j
  have hq:0≤ q:=norm_nonneg _
  have hqij:q^2=Complex.normSq (R i j):=(Complex.normSq_eq_norm_sq _).symm
  have hqji:q^2=Complex.normSq (R j i):=by
    unfold q
    rw [hrev,Complex.normSq_eq_norm_sq]
  have hi:=loaded_resolvent_im_zero A R d s t hA hs hJA hR i
  have hj:=loaded_resolvent_im_zero A R d s t hA hs hJA hR j
  have ha:0≤ a:=loaded_diag_nonneg B R d hR hB hd i
  have hb:0≤ b:=loaded_diag_nonneg B R d hR hB hd j
  have hc (u v:n):Complex.normSq (R u v)≤(R v v).re:=
    (Finset.single_le_sum (fun k _=>Complex.normSq_nonneg (R k v)) (Finset.mem_univ u)).trans
    (column_normSq_le B R d hR hB hd v)
  have hai:=hc i i
  have hbj:=hc j j
  rw [Complex.normSq_apply,hi] at hai
  rw [Complex.normSq_apply,hj] at hbj
  have ha1:a≤1:=by
    by_contra h
    have hpos:0<a-1:=by linarith
    have hmul:=mul_pos (show 0<a by linarith) hpos
    change (R i i).re*(R i i).re+0*0≤(R i i).re at hai
    change a*a+0*0≤ a at hai
    nlinarith
  have hb1:b≤1:=by
    by_contra h
    have hpos:0<b-1:=by linarith
    have hmul:=mul_pos (show 0<b by linarith) hpos
    change b*b+0*0≤ b at hbj
    nlinarith
  refine ⟨hi,hj,ha,ha1,hb,hb1,hq,hqji ▸ hc j i,hqij ▸ hc i j,?_,?_⟩
  · intro he
    subst j
    exact hermitian_loaded_same_attachment A R d s t hA hs hJA hR hd i a b q rfl rfl hq hqij
  · intro hne
    have h1:=loaded_distinct_port_bound B R d hR hB hd i j hne
    have h2:=loaded_distinct_port_bound B R d hR hB hd j i hne.symm
    rw [←hqji] at h1
    rw [←hqij] at h2
    have hhalf:=loaded_distinct_port_half B R d hR hB hd i j hne
    rw [←hqji] at hhalf
    refine ⟨?_,h1,h2⟩
    by_contra h
    have hp:=mul_pos (show 0<q-1/2 by linarith) (show 0<q+1/2 by linarith)
    nlinarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_colors : ∀ (s:Fin 3) (j:Fin 6),
    (leftAttach s j).2.2=(rightAttach s j).2.2 ↔ arcLen s j=2∨arcLen s j=4:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def arcR {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):=
  (sectorD p θ W r t (arcRoot s j))⁻¹
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_parameters {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    let a:=(R l l).re
    let b:=(R k k).re
    let q:=‖R l k‖
    (R l l).im=0 ∧ (R k k).im=0 ∧
    0≤ a ∧ a≤1 ∧ 0≤ b ∧ b≤1 ∧ 0≤ q ∧ q^2≤ a ∧ q^2≤ b ∧
    (arcLen s j=2→a=q∧b=q) ∧
    (arcLen s j≠2→q≤1/2 ∧ q^2≤ a*(1-a) ∧ q^2≤ b*(1-b)):=by
  let I:=↥(sectorInterior s p.part (arcRoot s j))
  let A:=weightedAdj (p.part (arcRoot s j)) θ W (Subtype.val:I→Vertex)
  let d:I→ℝ:=fun k=>(r k.val)^2
  let signs:I→ℂ:=signColour∘Subtype.val
  let R:=arcR p θ W r t j
  let l:=arcIndex p j hl 0
  let k:=arcIndex p j hl 1
  have hA:Aᴴ=A:=adj_hermitian _ _ _ _ hθ hW
  have hs:∀ k,signs k*signs k=1:=fun k=>signColour_sq _
  have hn:∀ k,‖signs k‖=1:=by
    intro k
    change ‖signColour k.val‖=1
    unfold signColour
    split <;> simp
  have hJA:Matrix.diagonal signs*A*Matrix.diagonal signs=-A:=adj_parity _ _ _ _
  have hd:∀ k,1≤ d k:=by
    intro k
    change 1≤ r k.val^2
    nlinarith [hr k.val]
  have hR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1:=by
    have he:realDiagonal d+(Complex.I*(t:ℂ))•A=sectorD p θ W r t (arcRoot s j):=by
      unfold sectorD
      rw [loadedShift_sum]
    rw [he]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (sector_loaded_unit p θ W r t _ hθ hW hr))
  have h:=generic_bounds A R d signs t hA hs hn hJA hR hd l k
  dsimp only at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,?_,?_⟩
  · intro he
    apply h10
    apply Subtype.ext
    exact (arc_attach_same s j).mpr he
  · intro he
    apply h11
    intro hlk
    apply he
    exact (arc_attach_same s j).mp (congrArg Subtype.val hlk)
end HuckelSectorParams224
end


-- HuckelSectorPSD225
section
open scoped Matrix BigOperators Classical ComplexConjugate ComplexOrder
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222 HuckelArcLoad223
open HuckelLoadedResolvent213 HuckelLoadedParity213 HuckelSectorParams224
namespace HuckelSectorPSD225
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem same_color_product (A R:Matrix n n ℂ) (d:n→ℝ) (s:n→ℂ) (t:ℝ)
    (hA:Aᴴ=A) (hs:∀ i,s i*s i=1)
    (hJA:Matrix.diagonal s*A*Matrix.diagonal s=-A)
    (hR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1) (hd:∀ k,1≤ d k)
    (i j:n) (hc:s i=s j):
    ‖R i j‖^2≤(R i i).re*(R j j).re:=by
  let B:=realDiagonal d+(Complex.I*(t:ℂ))•A
  let P:=Rᴴ*realDiagonal d*R
  let e:Fin 2→n:=![i,j]
  have hB:B+Bᴴ=(2:ℂ)•realDiagonal d:=hermitian_loaded_sum A d t hA
  have hid:(2:ℂ)•P=Rᴴ+R:=loaded_resolvent_identity B R d hR hB
  have hD:(realDiagonal d).PosSemidef:=by
    unfold realDiagonal
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro k
    exact_mod_cast (show 0≤ d k from (by norm_num:(0:ℝ)≤1).trans (hd k))
  have hP:P.PosSemidef:=hD.conjTranspose_mul_mul_same R
  have hp:=loaded_parity A R d s t hA hs hJA hR
  have hPentry (u v:n) (he:s u=s v):P u v=R u v:=by
    have h:=congrArg (fun M:Matrix n n ℂ=>M u v) hp
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at h
    have hsuv:s u*s v=1:=by rw [he,hs]
    have hstar:Rᴴ u v=R u v:=by
      rw [←h]
      calc
        _=(s u*s v)*R u v:=by (first | ac_rfl | ring)
        _=_:=by rw [hsuv,one_mul]
    have hf:=congrArg (fun M:Matrix n n ℂ=>M u v) hid
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply] at hf
    rw [hstar] at hf
    linear_combination (1/2:ℂ)*hf
  have hstar: R j i=star (R i j):=by
    have h:=congrArg (fun M:Matrix n n ℂ=>M j i) hp
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply] at h
    calc
      R j i=(s j*s i)*R j i:=by rw [hc,hs,one_mul]
      _=s j*R j i*s i:=by (first | ac_rfl | ring)
      _=_:=h
  have hdet:0≤(P.submatrix e e).det:=(hP.submatrix e).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  change 0≤ P i i*P j j-P i j*P j i at hdet
  rw [hPentry i i rfl,hPentry j j rfl,hPentry i j hc,
    hPentry j i hc.symm,hstar] at hdet
  have hi:=loaded_resolvent_im_zero A R d s t hA hs hJA hR i
  have hj:=loaded_resolvent_im_zero A R d s t hA hs hJA hR j
  have hr:0≤(R i i*R j j-R i j*star (R i j)).re:=(Complex.le_def.mp hdet).1
  rw [Complex.sub_re,Complex.mul_re,Complex.mul_re,hi,hj,Complex.star_def] at hr
  simp only [Complex.conj_re,Complex.conj_im] at hr
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  nlinarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_same_color {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u)
    (hcol:arcLen s j=2∨arcLen s j=4):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    ‖R l k‖^2≤(R l l).re*(R k k).re:=by
  let I:=↥(sectorInterior s p.part (arcRoot s j))
  let A:=weightedAdj (p.part (arcRoot s j)) θ W (Subtype.val:I→Vertex)
  let d:I→ℝ:=fun k=>(r k.val)^2
  let signs:I→ℂ:=signColour∘Subtype.val
  let R:=arcR p θ W r t j
  let l:=arcIndex p j hl 0
  let k:=arcIndex p j hl 1
  have hA:Aᴴ=A:=adj_hermitian _ _ _ _ hθ hW
  have hs:∀ k,signs k*signs k=1:=fun k=>signColour_sq _
  have hJA:Matrix.diagonal signs*A*Matrix.diagonal signs=-A:=adj_parity _ _ _ _
  have hd:∀ k,1≤ d k:=by
    intro k
    change 1≤ r k.val^2
    nlinarith [hr k.val]
  have hR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1:=by
    have he:realDiagonal d+(Complex.I*(t:ℂ))•A=sectorD p θ W r t (arcRoot s j):=by
      unfold sectorD
      rw [loadedShift_sum]
    rw [he]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (sector_loaded_unit p θ W r t _ hθ hW hr))
  apply same_color_product A R d signs t hA hs hJA hR hd l k
  change signColour (leftAttach s j)=signColour (rightAttach s j)
  unfold signColour
  rw [(arc_colors s j).mpr hcol]
end HuckelSectorPSD225
end


-- HuckelArcNormal226
section
open scoped Matrix BigOperators Classical ComplexConjugate
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222 HuckelArcLoad223
open HuckelDependentSchur220 HuckelLoadedResolvent213 HuckelLoadedParity213 HuckelSectorParams224
namespace HuckelArcNormal226
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def unitPhase (z:ℂ):ℂ:=if z=0 then 1 else z/(‖z‖:ℂ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem unitPhase_norm (z:ℂ):‖unitPhase z‖=1:=by
  unfold unitPhase
  split
  · simp
  · rename_i hz
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem norm_unitPhase (z:ℂ):(‖z‖:ℂ)*unitPhase z=z:=by
  unfold unitPhase
  split
  · simp_all
  · rename_i hz
    field_simp [show (‖z‖:ℂ)≠0 by exact_mod_cast (norm_ne_zero_iff.mpr hz)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem unit_star_mul (z:ℂ) (hz:‖z‖=1):star z*z=1:=by
  have h:=Complex.normSq_eq_conj_mul_self (z:=z)
  rw [Complex.normSq_eq_norm_sq,hz] at h
  simpa [Complex.star_def] using h.symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_load_diag {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u) (a:Fin 2):
    sectorLoad p θ W r t (arcRoot s j) (arcCentral j a) (arcCentral j a)=
    (t:ℂ)^2*((arcR p θ W r t j (arcIndex p j hl a) (arcIndex p j hl a)).re:ℂ):=by
  rw [arc_load_entry p hroot θ W r t j hl hθ]
  let z:=arcPhase p θ j hl a
  let R:=arcR p θ W r t j
  let i:=arcIndex p j hl a
  have h:=actual_arc_parameters p θ W r t j hl hθ hW hr
  dsimp only at h
  have him:(R i i).im=0:=by
    fin_cases a
    · exact h.1
    · exact h.2.1
  have hre:R i i=((R i i).re:ℂ):=Complex.ext (by simp) (by simpa using him)
  change (t:ℂ)^2*star z*R i i*z=(t:ℂ)^2*((R i i).re:ℂ)
  calc
    _=(t:ℂ)^2*(star z*z)*R i i:=by (first | ac_rfl | ring)
    _=_:=by rw [unit_star_mul z (arcPhase_norm p θ j hl a),mul_one,hre,Complex.ofReal_re]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_load_off_zero {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (v w:CentralIndex)
    (ho:(∀ a:Fin 2,v≠arcCentral j a)∨(∀ a:Fin 2,w≠arcCentral j a)):
    sectorLoad p θ W r t (arcRoot s j) v w=0:=by
  rw [sectorLoad_gram p θ W r t _ hθ]
  let B:=rowBlock (crossB p θ t) (arcRoot s j)
  let R:=arcR p θ W r t j
  change (Bᴴ*R*B) v w=0
  rcases ho with hv|hw
  · have hb (u):B u v=0:=rowBlock_off p hroot θ t j hl u v hv
    have hbr (k):(Bᴴ*R) v k=0:=by simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hb]
    simp [Matrix.mul_apply,hbr]
  · have hb (u):B u w=0:=rowBlock_off p hroot θ t j hl u w hw
    simp [Matrix.mul_apply,hb]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_load_forward {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    let z:=star (arcPhase p θ j hl 0)*unitPhase (R l k)*arcPhase p θ j hl 1
    ‖z‖=1 ∧ sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 1)=
      (t:ℂ)^2*(‖R l k‖:ℂ)*z:=by
  dsimp only
  refine ⟨?_,?_⟩
  · simp only [norm_mul,norm_star,arcPhase_norm,unitPhase_norm,mul_one]
  · rw [arc_load_entry p hroot θ W r t j hl hθ]
    change _=(t:ℂ)^2*(‖arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1)‖:ℂ)*_
    let x:=arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1)
    let y:=arcPhase p θ j hl 0
    let z:=arcPhase p θ j hl 1
    change (t:ℂ)^2*star y*x*z=(t:ℂ)^2*(‖x‖:ℂ)*(star y*unitPhase x*z)
    calc
      _=(t:ℂ)^2*star y*((‖x‖:ℂ)*unitPhase x)*z:=by rw [norm_unitPhase x]
      _=_:=by (first | ac_rfl | ring)
end HuckelArcNormal226
end


-- HuckelArcReverse227
section
open scoped Matrix BigOperators Classical ComplexConjugate
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222 HuckelArcLoad223
open HuckelLoadedResolvent213 HuckelLoadedParity213 HuckelSectorParams224 HuckelArcNormal226
namespace HuckelArcReverse227
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcSign (s:Fin 3) (j:Fin 6):ℂ:=if arcLen s j=2∨arcLen s j=4 then 1 else -1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma arcSign_eq (s:Fin 3) (j:Fin 6):
    signColour (leftAttach s j)*signColour (rightAttach s j)=arcSign s j:=by
  by_cases h:arcLen s j=2∨arcLen s j=4
  · have he:=(arc_colors s j).mpr h
    unfold arcSign signColour
    rw [if_pos h,he]
    split <;> norm_num
  · have he:(leftAttach s j).2.2≠(rightAttach s j).2.2:=fun he=>h ((arc_colors s j).mp he)
    rw [signColour_opp _ _ he]
    simp [arcSign,h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_reverse {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    R k l=arcSign s j*star (R l k):=by
  let I:=↥(sectorInterior s p.part (arcRoot s j))
  let A:=weightedAdj (p.part (arcRoot s j)) θ W (Subtype.val:I→Vertex)
  let d:I→ℝ:=fun k=>(r k.val)^2
  let signs:I→ℂ:=signColour∘Subtype.val
  let R:=arcR p θ W r t j
  let l:=arcIndex p j hl 0
  let k:=arcIndex p j hl 1
  have hA:Aᴴ=A:=adj_hermitian _ _ _ _ hθ hW
  have hs:∀ k,signs k*signs k=1:=fun k=>signColour_sq _
  have hJA:Matrix.diagonal signs*A*Matrix.diagonal signs=-A:=adj_parity _ _ _ _
  have hR:(realDiagonal d+(Complex.I*(t:ℂ))•A)*R=1:=by
    have he:realDiagonal d+(Complex.I*(t:ℂ))•A=sectorD p θ W r t (arcRoot s j):=by
      unfold sectorD
      rw [loadedShift_sum]
    rw [he]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (sector_loaded_unit p θ W r t _ hθ hW hr))
  have hp:=loaded_parity A R d signs t hA hs hJA hR
  have he:=congrArg (fun M:Matrix I I ℂ=>M k l) hp
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply] at he
  have hsk:signs k*signs l=arcSign s j:=by
    rw [mul_comm];exact arcSign_eq s j
  have hsq:arcSign s j*arcSign s j=1:=by unfold arcSign;split <;> norm_num
  change R k l=arcSign s j*star (R l k)
  calc
    _=(arcSign s j*arcSign s j)*R k l:=by rw [hsq,one_mul]
    _=arcSign s j*(signs k*R k l*signs l):=by rw [←hsk];(first | ac_rfl | ring)
    _=_:=by rw [he]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_load_normal {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    let z:=star (arcPhase p θ j hl 0)*unitPhase (R l k)*arcPhase p θ j hl 1
    ‖z‖=1 ∧
    sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 0)=(t:ℂ)^2*((R l l).re:ℂ) ∧
    sectorLoad p θ W r t (arcRoot s j) (arcCentral j 1) (arcCentral j 1)=(t:ℂ)^2*((R k k).re:ℂ) ∧
    sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 1)=(t:ℂ)^2*(‖R l k‖:ℂ)*z ∧
    sectorLoad p θ W r t (arcRoot s j) (arcCentral j 1) (arcCentral j 0)=
      (t:ℂ)^2*(‖R l k‖:ℂ)*arcSign s j*star z:=by
  have hf:=arc_load_forward p hroot θ W r t j hl hθ
  dsimp only at hf ⊢
  refine ⟨hf.1,arc_load_diag p hroot θ W r t j hl hθ hW hr 0,
    arc_load_diag p hroot θ W r t j hl hθ hW hr 1,hf.2,?_⟩
  rw [arc_load_entry p hroot θ W r t j hl hθ]
  have he:=actual_arc_reverse p θ W r t j hl hθ hW hr
  dsimp only at he
  let x:=arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1)
  let y:=arcPhase p θ j hl 0
  let z:=arcPhase p θ j hl 1
  change (t:ℂ)^2*star z*arcR p θ W r t j (arcIndex p j hl 1) (arcIndex p j hl 0)*y=
    (t:ℂ)^2*(‖x‖:ℂ)*arcSign s j*star (star y*unitPhase x*z)
  rw [he]
  change (t:ℂ)^2*star z*(arcSign s j*star x)*y=_
  have hx:star x=(‖x‖:ℂ)*star (unitPhase x):=by
    calc
      _=star ((‖x‖:ℂ)*unitPhase x):=by rw [norm_unitPhase]
      _=_:=by simp [star_mul,mul_comm]
  rw [hx]
  simp only [star_mul,star_star]
  (first | ac_rfl | ring)
end HuckelArcReverse227
end


-- HuckelArcMatrix231
section
open scoped Matrix BigOperators Classical ComplexConjugate
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelRootCentral217 HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222
open HuckelArcLoad223 HuckelSectorParams224 HuckelArcNormal226 HuckelArcReverse227
namespace HuckelArcMatrix231
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def arcMat (s:Fin 3) (j:Fin 6) (t a b q:ℝ) (z:ℂ):Matrix CentralIndex CentralIndex ℂ:=
  fun u v=>if u=arcCentral j 0 then
    if v=arcCentral j 0 then (t:ℂ)^2*(a:ℂ)
    else if v=arcCentral j 1 then (t:ℂ)^2*(q:ℂ)*z else 0
  else if u=arcCentral j 1 then
    if v=arcCentral j 1 then (t:ℂ)^2*(b:ℂ)
    else if v=arcCentral j 0 then (t:ℂ)^2*(q:ℂ)*arcSign s j*star z else 0
  else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma arcCentral_ne (j:Fin 6):arcCentral j 0≠arcCentral j 1:=by
  intro h
  have he:=arcCentral_inj j 0 1 h
  exact (by decide:(0:Fin 2)≠1) he
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma not_arcCentral (j:Fin 6) (k:CentralIndex) (h0:k≠arcCentral j 0) (h1:k≠arcCentral j 1):
    ∀ a:Fin 2,k≠arcCentral j a:=by
  intro a
  fin_cases a <;> assumption
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arcMat {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    let z:=star (arcPhase p θ j hl 0)*unitPhase (R l k)*arcPhase p θ j hl 1
    sectorLoad p θ W r t (arcRoot s j)=arcMat s j t (R l l).re (R k k).re ‖R l k‖ z:=by
  have hh:=actual_arc_load_normal p hroot θ W r t j hl hθ hW hr
  dsimp only at hh ⊢
  rcases hh with ⟨_,h00,h11,h01,h10⟩
  apply Matrix.ext
  intro u v
  by_cases hu0:u=arcCentral j 0
  · subst u
    by_cases hv0:v=arcCentral j 0
    · subst v;simpa only [arcMat,if_true] using h00
    · by_cases hv1:v=arcCentral j 1
      · subst v;simpa only [arcMat,if_true,if_neg (arcCentral_ne j).symm] using h01
      · rw [arc_load_off_zero p hroot θ W r t j hl hθ _ _ (Or.inr (not_arcCentral j v hv0 hv1))]
        simp only [arcMat,if_true,if_neg hv0,if_neg hv1]
  · by_cases hu1:u=arcCentral j 1
    · subst u
      by_cases hv1:v=arcCentral j 1
      · subst v;simpa only [arcMat,if_neg (arcCentral_ne j).symm,if_true] using h11
      · by_cases hv0:v=arcCentral j 0
        · subst v;simpa only [arcMat,if_neg (arcCentral_ne j).symm,if_neg (arcCentral_ne j),if_true] using h10
        · rw [arc_load_off_zero p hroot θ W r t j hl hθ _ _ (Or.inr (not_arcCentral j v hv0 hv1))]
          simp only [arcMat,if_neg (arcCentral_ne j).symm,if_true,if_neg hv0,if_neg hv1]
    · rw [arc_load_off_zero p hroot θ W r t j hl hθ _ _ (Or.inl (not_arcCentral j u hu0 hu1))]
      simp only [arcMat,if_neg hu0,if_neg hu1]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def arcContribution {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):Matrix CentralIndex CentralIndex ℂ:=
  if hl:1<arcLen s j then
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    let z:=star (arcPhase p θ j hl 0)*unitPhase (R l k)*arcPhase p θ j hl 1
    arcMat s j t (R l l).re (R k k).re ‖R l k‖ z
  else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_contribution {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    sectorLoad p θ W r t (arcRoot s j)=arcContribution p θ W r t j:=by
  unfold arcContribution
  split
  · rename_i hl
    exact actual_arcMat p hroot θ W r t j hl hθ hW hr
  · rename_i hn
    have hl:arcLen s j=1:=by have hp:=arcLen_pos s j;omega
    exact direct_sectorLoad_zero p hroot θ W r t j hl hθ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcRoot_bij : ∀ s:Fin 3,Function.Bijective (arcRoot s):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def arcEquiv (s:Fin 3):Fin 6≃Fin 6:=Equiv.ofBijective _ (arcRoot_bij s)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_factor {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u)
    (hrC:∀ k:CentralIndex,r (central s k)=1)
    (hWC:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1):
    (loadedShift H θ W r (Subtype.val:↥(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H)→Vertex) t).det=
      (∏ i,(sectorD p θ W r t i).det)*(centralMat s θ t+∑ j,arcContribution p θ W r t j).det:=by
  rw [actual_loaded_det_factor p hroot θ W r t hθ hW hr hrC hWC]
  have he:(∑ i,sectorLoad p θ W r t i)=∑ j,arcContribution p θ W r t j:=by
    calc
      _=∑ j,sectorLoad p θ W r t (arcRoot s j):=(Equiv.sum_comp (arcEquiv s) _).symm
      _=_:=Finset.sum_congr rfl (fun j _=>actual_arc_contribution p hroot θ W r t j hθ hW hr)
  rw [he]
end HuckelArcMatrix231
end


-- HuckelSectorSafe238
section
open scoped BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelRootCentral217 HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219
namespace HuckelSectorSafe238
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem missing_port_left : ∀ s:Fin 3,∀ j:Fin 6,
    cells (port s j)\rootSet s⊆cells (leftAttach s j):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem missing_port_right : ∀ s:Fin 3,∀ j:Fin 6,
    cells (port s j)\rootSet s⊆cells (rightAttach s (j-1)):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_part_single {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (i:Fin 6):
    rootSet s∩p.part i⊆{root s i}:=by
  intro c hc
  obtain ⟨hR,hI⟩:=Finset.mem_inter.mp hc
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hR
  by_cases he:j=i
  · subst j;exact Finset.mem_singleton_self _
  · exact False.elim (Finset.disjoint_left.mp (p.disj j i he) (p.root_mem j) hI)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_not_full_sector {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (i:Fin 6) (k:Fin 4):
    ¬cells (core s k)⊆p.part i:=by
  intro h
  have hs:cells (core s k)⊆{root s i}:=fun c hc=>
    root_part_single p i (Finset.mem_inter.mpr ⟨core_full s k hc,h hc⟩)
  have hh:=Finset.card_le_card hs
  rw [cell_card,Finset.card_singleton] at hh
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_not_full_sector {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (i:Fin 6) (k:CentralIndex):
    ¬cells (central s k)⊆p.part i:=by
  rcases k with k|j
  · exact core_not_full_sector p i k
  · intro h
    exact hports j (fun c hc=>(p.cover c).mpr ⟨i,h hc⟩)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_port_attachment_full {s:Fin 3} {H:Finset Cell} (hroot:rootSet s⊆H)
    (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (j:Fin 6):
    ¬cells (leftAttach s j)⊆H ∧ ¬cells (rightAttach s (j-1))⊆H:=by
  constructor <;> intro h <;> apply hports j
  · intro c hc
    by_cases hR:c∈rootSet s
    · exact hroot hR
    · exact h (missing_port_left s j (Finset.mem_sdiff.mpr ⟨hc,hR⟩))
  · intro c hc
    by_cases hR:c∈rootSet s
    · exact hroot hR
    · exact h (missing_port_right s j (Finset.mem_sdiff.mpr ⟨hc,hR⟩))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_away_from_sector {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (i:Fin 6) (k:CentralIndex) (w:Vertex) (hw:cells w⊆p.part i):
    w≠central s k ∧ ¬vertexAdjacent (central s k) w:=by
  have he:w∉coreSet s∪portSet s:=by
    intro h
    rw [←central_partition s] at h
    obtain ⟨l,_,hl⟩:=Finset.mem_image.mp h
    exact central_not_full_sector p hports i l (hl.symm ▸ hw)
  refine ⟨fun h=>central_not_full_sector p hports i k (h ▸ hw),?_⟩
  intro h
  rcases k with k|j
  · have hne:core s k≠w:=by
      intro ht
      exact he (ht ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
    have hn:IsEdge H (core s k) w:=by
      change vertexAdjacent (core s k) w at h
      have he2:(cells (core s k)∩cells w).card=2:=h
      have hnon:(cells (core s k)∩cells w).Nonempty:=Finset.card_pos.mp (by omega)
      obtain ⟨c,hc⟩:=hnon
      exact ⟨hne,by simpa only [cells_agree] using he2,
        ⟨c,by simpa only [cells_agree] using hc,(p.cover c).mpr ⟨i,hw (Finset.mem_inter.mp hc).2⟩⟩⟩
    exact core_no_exterior k w he hn
  · change vertexAdjacent (port s j) w at h
    rcases port_neighbors s j w h with h|h|h
    · exact he (h.symm ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨coreOf s j,Finset.mem_univ _,rfl⟩))
    · exact (no_port_attachment_full hroot hports j).1 (fun c hc=>(p.cover c).mpr ⟨i,hw (h.symm ▸ hc)⟩)
    · exact (no_port_attachment_full hroot hports j).2 (fun c hc=>(p.cover c).mpr ⟨i,hw (h.symm ▸ hc)⟩)
end HuckelSectorSafe238
end


-- HuckelInnerRootPath309
section
open scoped BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelRootCentral217 HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelSectorSafe238
namespace HuckelInnerRootPath309
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def innerCores (s:Fin 3):Fin 6→List (Fin 4):=
  (![![[2,1,3],[3],[3,1],[1,2,0],[0],[0,2]],
     ![[1,0,2],[2],[2,0,3],[3],[3,0,1],[1]],
     ![[2,1],[1],[1,2,0,3],[3],[3,0],[0,2]]]) s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def path (s:Fin 3) (j:Fin 6):List CentralIndex:=
  [.inr j]++(innerCores s j).map Sum.inl++[.inr (j+1)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_nodup : ∀ s:Fin 3,∀ j:Fin 6,(path s j).Nodup:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_length : ∀ s:Fin 3,∀ j:Fin 6,(path s j).length+arcLen s j=7:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_complete : ∀ s:Fin 3,∀ j:Fin 6,∀ k:CentralIndex,
    k∈path s j↔root s (arcRoot s j)∈cells (central s k):=by
  intro s j k
  rw [←List.mem_toFinset]
  rcases k with i|i <;> fin_cases s <;> fin_cases j <;> fin_cases i <;> decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_edges_check : ∀ s:Fin 3,∀ j:Fin 6,
    ((path s j).zip ((path s j).drop 1)).all (fun e=>decide (
      vertexAdjacent (central s e.1) (central s e.2) ∧
      root s (arcRoot s j)∈cells (central s e.1)∩cells (central s e.2)))=true:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem missing_card : ∀ s:Fin 3,∀ j:Fin 6,(cells (port s j)\rootSet s).card=1:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem port_no_missing_cell {s:Fin 3} {H:Finset Cell} (hroot:rootSet s⊆H)
    (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (j:Fin 6)
    (c:Cell) (hc:c∈cells (port s j)) (hH:c∈H):c∈rootSet s:=by
  by_contra hn
  obtain ⟨a,ha⟩:=Finset.card_eq_one.mp (missing_card s j)
  have hca:c=a:=by
    have hm: c∈cells (port s j)\rootSet s:=Finset.mem_sdiff.mpr ⟨hc,hn⟩
    rwa [ha,Finset.mem_singleton] at hm
  apply hports j
  intro x hx
  by_cases h:x∈rootSet s
  · exact hroot h
  · have hm:x∈cells (port s j)\rootSet s:=Finset.mem_sdiff.mpr ⟨hx,h⟩
    rw [ha,Finset.mem_singleton] at hm
    rw [hm,←hca];exact hH
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem central_sector_iff {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (i:Fin 6) (k:CentralIndex):
    central s k∈sectorVerts p.part i↔root s i∈cells (central s k):=by
  constructor
  · intro h
    obtain ⟨c,hc,hk⟩:=(mem_sector_cells p.part i _).mp h
    have hH:c∈H:=(p.cover c).mpr ⟨i,hc⟩
    have hR:c∈rootSet s:=by
      rcases k with l|j
      · exact core_full s l hk
      · exact port_no_missing_cell hroot hports j c hk hH
    have he:c=root s i:=Finset.mem_singleton.mp (root_part_single p i (Finset.mem_inter.mpr ⟨hR,hc⟩))
    simpa only [he] using hk
  · intro h
    exact (mem_sector_cells p.part i _).mpr ⟨root s i,p.root_mem i,h⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_path_edges {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (u v:CentralIndex) (h:(u,v)∈(path s j).zip ((path s j).drop 1)):
    IsEdge (p.part (arcRoot s j)) (central s u) (central s v):=by
  have hh:=of_decide_eq_true (List.all_eq_true.mp (path_edges_check s j) (u,v) h)
  refine ⟨?_,?_,⟨root s (arcRoot s j),?_,p.root_mem (arcRoot s j)⟩⟩
  · intro he
    have hb: (cells (central s u)∩cells (central s v)).card=2:=hh.1
    rw [he,Finset.inter_self,cell_card] at hb
    omega
  · simpa only [cells_agree,vertexAdjacent] using hh.1
  · simpa only [cells_agree] using hh.2
end HuckelInnerRootPath309
end


-- HuckelSafeSectorUpdate317
section
open scoped Matrix BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelSectorSafe238
namespace HuckelSafeSectorUpdate317
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def protectedAt (H:Finset Cell) (u:Vertex):Prop:=
  ∃ w:Vertex,cells w⊆H ∧ (u=w∨vertexAdjacent w u)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coreProtected (H:Finset Cell) (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ):Prop:=
  ∀ u,protectedAt H u → r u=1 ∧ ∀ v,W u v=1∧W v u=1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Good (H:Finset Cell):Prop:=
  ∀ (θ:Vertex→Vertex→ℝ), (∀ u v,θ v u= -θ u v)→
  ∀ (W W':Vertex→Vertex→ℝ),
    (∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→
    (∀ u v,0  ≤  W u v)→(∀ u v,W u v ≤ W' u v)→
  ∀ (r r':Vertex→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→
    coreProtected H W r → coreProtected H W' r'→
  ∀ t:ℝ,0 < t →
    ‖(loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det‖ ≤
    ‖(loadedShift H (fun _ _ => 0) W' r' (Subtype.val:verts H→Vertex) t).det‖
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def updatePair (U:Finset Vertex) (f g:Vertex→Vertex→ℝ) (u v:Vertex):ℝ:=
  if u∈U∧v∈U then g u v else f u v
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def updateDiag (U:Finset Vertex) (f g:Vertex→ℝ) (u:Vertex):ℝ:=
  if u∈U then g u else f u
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_symm (U:Finset Vertex) (f g:Vertex→Vertex→ℝ)
    (hf:∀ u v,f v u=f u v) (hg:∀ u v,g v u=g u v):
    ∀ u v,updatePair U f g v u=updatePair U f g u v:=by
  intro u v
  by_cases hu:u∈U <;> by_cases hv:v∈U <;> simp only [updatePair,hu,hv,true_and,and_true,false_and,and_false,if_true,if_false]
  · exact hg u v
  · exact hf u v
  · exact hf u v
  · exact hf u v
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_antisymm (U:Finset Vertex) (f g:Vertex→Vertex→ℝ)
    (hf:∀ u v,f v u= -f u v) (hg:∀ u v,g v u= -g u v):
    ∀ u v,updatePair U f g v u= -updatePair U f g u v:=by
  intro u v
  by_cases hu:u∈U <;> by_cases hv:v∈U <;> simp only [updatePair,hu,hv,true_and,and_true,false_and,and_false,if_true,if_false]
  · exact hg u v
  · exact hf u v
  · exact hf u v
  · exact hf u v
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_nonneg (U:Finset Vertex) (f g:Vertex→Vertex→ℝ)
    (hf:∀ u v,0 ≤ f u v) (hg:∀ u v,0 ≤ g u v):
    ∀ u v,0 ≤ updatePair U f g u v:=by
  intro u v
  unfold updatePair
  split
  · exact hg _ _
  · exact hf _ _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_mono (U:Finset Vertex) (f f' g g':Vertex→Vertex→ℝ)
    (hf:∀ u v,f u v ≤ f' u v) (hg:∀ u v,g u v ≤ g' u v):
    ∀ u v,updatePair U f g u v ≤ updatePair U f' g' u v:=by
  intro u v
  by_cases h:u∈U∧v∈U <;> simp [updatePair,h,hf,hg]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem diag_lower (U:Finset Vertex) (f g:Vertex→ℝ)
    (hf:∀ u,1 ≤ f u) (hg:∀ u,1 ≤ g u):
    ∀ u,1 ≤ updateDiag U f g u:=by
  intro u
  unfold updateDiag
  split
  · exact hg _
  · exact hf _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem diag_mono (U:Finset Vertex) (f f' g g':Vertex→ℝ)
    (hf:∀ u,f u ≤ f' u) (hg:∀ u,g u ≤ g' u):
    ∀ u,updateDiag U f g u ≤ updateDiag U f' g' u:=by
  intro u
  by_cases h:u∈U <;> simp [updateDiag,h,hf,hg]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem protected_restrict {K H:Finset Cell} (hK:K⊆H)
    (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (h:coreProtected H W r):coreProtected K W r:=by
  intro u hu
  obtain ⟨w,hw,he⟩:=hu
  exact h u ⟨w,hw.trans hK,he⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem protected_update (H:Finset Cell) (U:Finset Vertex)
    (hU:∀ u∈U,¬protectedAt H u)
    (W X:Vertex→Vertex→ℝ) (r ρ:Vertex→ℝ) (h:coreProtected H W r):
    coreProtected H (updatePair U W X) (updateDiag U r ρ):=by
  intro u hu
  have hn:u∉U:=fun hm=>hU u hm hu
  obtain ⟨hr,hW⟩:=h u hu
  exact ⟨by simpa [updateDiag,hn] using hr,fun v=>by simpa [updatePair,hn] using hW v⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem central_safe {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (i:Fin 6) (k:CentralIndex):¬protectedAt (p.part i) (central s k):=by
  intro hh
  obtain ⟨w,hw,h⟩:=hh
  have hn:=central_away_from_sector p hroot hports i k w hw
  rcases h with he|he
  · exact hn.1 he.symm
  · exact hn.2 (by simpa [vertexAdjacent,Finset.inter_comm] using he)
end HuckelSafeSectorUpdate317
end


-- HuckelLatticeGood425
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge IsBenzenoid cellsOf)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourLoaded219 HuckelSafeSectorUpdate317
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelLatticeGood425
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem protected_map (e:Auto) {H:Finset Cell} (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ)
    (h:coreProtected H W r):coreProtected (H.image e.cell) (e.phase W) (e.diag r):=by
  intro u hu
  obtain ⟨v,rfl⟩:=e.vert.surjective u
  obtain ⟨w,hw,haw⟩:=hu
  obtain ⟨x,rfl⟩:=e.vert.surjective w
  have hx:cells x⊆H:=(e.full_iff H x).mp hw
  have hax:v=x∨vertexAdjacent x v:=by
    rcases haw with he|he
    · exact Or.inl (e.vert.injective he)
    · apply Or.inr
      change (cellsOf (e.vert x)∩cellsOf (e.vert v)).card=2 at he
      rw [e.inter_card] at he
      exact he
  obtain ⟨hr,hW⟩:=h v ⟨x,hx,hax⟩
  exact ⟨by simpa [Auto.diag] using hr,fun w=>by simpa [Auto.phase] using hW (e.vert.symm w)⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_reindex (e:Auto) (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val:verts (H.image e.cell)→Vertex) t).submatrix (e.vertexEquiv H) (e.vertexEquiv H)=
      loadedShift H θ W r (Subtype.val:verts H→Vertex) t:=by
  ext u v
  have he (z:verts H):(e.vertexEquiv H z).val=e.vert z.val:=rfl
  simp only [Matrix.submatrix_apply,loadedShift_apply,he,(e.vertexEquiv H).injective.eq_iff,
    Auto.phase,Auto.diag,phaseZ,Equiv.symm_apply_apply,e.edge_iff]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_loaded (e:Auto) (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val:verts (H.image e.cell)→Vertex) t).det=
    (loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det:=by
  rw [←Matrix.det_submatrix_equiv_self (e.vertexEquiv H),loaded_reindex]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem good_back (e:Auto) (H:Finset Cell) (hg:Good (H.image e.cell)):Good H:=by
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hh:=hg (e.phase θ) (fun u v=>hθ _ _) (e.phase W) (e.phase W') (fun u v=>hW _ _)
    (fun u v=>hW' _ _) (fun u v=>hn _ _) (fun u v=>hle _ _) (e.diag r) (e.diag r')
    (fun u=>hr _) (fun u=>hrle _) (protected_map e W r hp) (protected_map e W' r' hp') t ht
  rw [show (fun _ _:Vertex=>(0:ℝ))=e.phase (fun _ _=>0) from rfl,det_loaded,det_loaded] at hh
  exact hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem full_map (e:Auto) {H:Finset Cell} {C:Finset Vertex} (h:∀ w∈C,cells w⊆H):
    ∀ w∈C.image e.vert,cells w⊆H.image e.cell:=by
  intro w hw
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
  exact (e.full_iff H v).mpr (h v hv)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem closed_map (e:Auto) {H:Finset Cell} {C:Finset Vertex}
    (h:∀ v∈C,∀ w:Vertex,cells w⊆H→vertexAdjacent v w→w∈C):
    ∀ v∈C.image e.vert,∀ w:Vertex,cells w⊆H.image e.cell→vertexAdjacent v w→w∈C.image e.vert:=by
  intro v hv w hw hadj
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨z,rfl⟩:=e.vert.surjective w
  apply Finset.mem_image_of_mem
  apply h u hu z ((e.full_iff H z).mp hw)
  change (cellsOf (e.vert u)∩cellsOf (e.vert z)).card=2 at hadj
  rw [e.inter_card] at hadj
  exact hadj
end HuckelLatticeGood425
end


-- HuckelH3Interface429
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelSafeSectorUpdate317 HuckelFourLoaded219 HuckelFourScope428
open HuckelRootGeometry194 (Cell Vertex)
namespace HuckelH3Interface429
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def H1 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 → let X : ℂ := v 0; let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]; let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]; let e (φ : Fin 6 → ℝ) (i : Fin 6) := X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)); let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X); (M θ).det.re≤(M 0).det.re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def H2 : Prop :=
  let V := ℤ×ℤ×Bool; let G (H : Finset (ℤ×ℤ)) : Prop := (∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ), (∀ u v,θ v u= -θ u v) → (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) → (∀ u,1≤ r u ∧ r u≤ r' u) → (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) → r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t → let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ := fun i j=>(if i=j then (R i:ℂ)^2 else 0)+ Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j; ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖); ∀ H,IsBenzenoid H → (∀ u v w,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (∀ a∈({u,v,w}:Finset V),cellsOf a⊆H) ∧ ∀ a∈({u,v,w}:Finset V),∀ z,cellsOf z⊆H → z∉({u,v,w}:Finset V) → (cellsOf a∩cellsOf z).card≤1) → G H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem literal_matrix (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    (fun (i j:verts H)=>(if i=j then (r i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(W i j:ℂ)*hamiltonian H θ i j : Matrix (verts H) (verts H) ℂ)=
      loadedShift H θ W r (Subtype.val:verts H→Vertex) t:=by
  classical
  ext i j
  by_cases hij:i=j
  · subst j
    have he:¬IsEdge H i.val i.val:=fun h=>h.1 rfl
    simp [loadedShift_apply,hamiltonian,he,Complex.ofReal_pow]
  · by_cases he:IsEdge H i.val j.val <;>simp [loadedShift_apply,hamiltonian,he,hij,phaseZ]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem base (h:H2) (H:Finset Cell) (hB:IsBenzenoid H) (hscope:ThreeScope H):Good H:=by
  intro θ hθ W W' hW hW' hn hwle r r' hr hrle hp hp' t ht
  have hprot:∀ u v,cellsOf u⊆H→(u=v∨(u≠v∧(cellsOf u∩cellsOf v).card=2))→
      r v=1∧r' v=1∧∀ z,W v z=1∧W' v z=1:=by
    intro u v hu huv
    have hh:protectedAt H v:=by
      refine ⟨u,hu,?_⟩
      rcases huv with he|he
      · exact Or.inl he.symm
      · exact Or.inr he.2
    exact ⟨(hp v hh).1,(hp' v hh).1,fun z=>⟨((hp v hh).2 z).1,((hp' v hh).2 z).1⟩⟩
  have hh:=h H hB hscope θ W W' r r' t hθ (fun u v=>⟨hW u v,hW' u v,hn u v,hwle u v⟩)
    (fun u=>⟨hr u,hrle u⟩) hprot ht
  dsimp only at hh
  rw [literal_matrix,literal_matrix] at hh
  exact hh
end HuckelH3Interface429
end


-- HuckelCanonicalRoot426
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsBenzenoid)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourRootParts216
namespace HuckelCanonicalRoot426
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_union (s:Fin 3):((coreSet s).biUnion cells)=rootSet s:=by fin_cases s <;>decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_port (s:Fin 3) (j:Fin 6):∃ i:Fin 4,vertexAdjacent (core s i) (port s j):=by fin_cases s <;>fin_cases j <;>decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_not_core (s:Fin 3) (j:Fin 6):port s j∉coreSet s:=by fin_cases s <;>fin_cases j <;>decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem root_ports {H:Finset Cell} (s:Fin 3)
    (hfull:∀ w∈coreSet s,cells w⊆H)
    (hclosed:∀ v∈coreSet s,∀ w:Vertex,cells w⊆H→vertexAdjacent v w→w∈coreSet s):
    rootSet s⊆H ∧ (∀ j:Fin 6,¬cells (port s j)⊆H):=by
  constructor
  · rw [←core_union]
    intro c hc
    obtain ⟨v,hv,hvc⟩:=Finset.mem_biUnion.mp hc
    exact hfull v hv hvc
  · intro j hj
    obtain ⟨i,hi⟩:=core_port s j
    exact port_not_core s j (hclosed (core s i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) _ hj hi)
end HuckelCanonicalRoot426
end


-- HuckelNewInterface458
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid verts hamiltonian)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourLoaded219 HuckelSafeSectorUpdate317 HuckelFourScope428 HuckelH3Interface429
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelNewInterface458
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def G (H:Finset Cell):Prop:=
    ∀ (θ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem literal_to_good {H:Finset Cell} (h:G H):Good H:=by
  intro θ hθ W W' hW hW' hn hwle r r' hr hrle hp hp' t ht
  have hprot:∀ u v,cellsOf u⊆H→(u=v∨(u≠v∧(cellsOf u∩cellsOf v).card=2))→
      r v=1∧r' v=1∧∀ z,W v z=1∧W' v z=1:=by
    intro u v hu huv
    have hh:protectedAt H v:=by
      refine ⟨u,hu,?_⟩
      rcases huv with he|he
      · exact Or.inl he.symm
      · exact Or.inr he.2
    exact ⟨(hp v hh).1,(hp' v hh).1,fun z=>⟨((hp v hh).2 z).1,((hp' v hh).2 z).1⟩⟩
  have hh:=h θ W W' r r' t hθ (fun u v=>⟨hW u v,hW' u v,hn u v,hwle u v⟩)
    (fun u=>⟨hr u,hrle u⟩) hprot ht
  dsimp only at hh
  rw [literal_matrix,literal_matrix] at hh
  exact hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem good_to_literal {H:Finset Cell} (h:Good H):G H:=by
  intro θ W W' r r' t hθ hW hr hp ht
  have hp0 (v:Vertex) (hv:protectedAt H v):r v=1∧r' v=1∧∀ z,W v z=1∧W' v z=1:=by
    obtain ⟨u,hu,hvu⟩:=hv
    apply hp u v hu
    by_cases huv:u=v
    · exact Or.inl huv
    · refine Or.inr ⟨huv,?_⟩
      rcases hvu with e|ha
      · exact False.elim (huv e.symm)
      · exact ha
  have hprot:coreProtected H W r:=by
    intro v hv
    obtain ⟨hr0,_,hw⟩:=hp0 v hv
    exact ⟨hr0,fun z=>⟨(hw z).1,((hW v z).1).trans (hw z).1⟩⟩
  have hprot':coreProtected H W' r':=by
    intro v hv
    obtain ⟨_,hr0,hw⟩:=hp0 v hv
    exact ⟨hr0,fun z=>⟨(hw z).2,((hW v z).2.1).trans (hw z).2⟩⟩
  dsimp only
  rw [literal_matrix,literal_matrix]
  exact h θ hθ W W' (fun u v=>(hW u v).1) (fun u v=>(hW u v).2.1)
    (fun u v=>(hW u v).2.2.1) (fun u v=>(hW u v).2.2.2) r r' (fun u=>(hr u).1)
    (fun u=>(hr u).2) hprot hprot' t ht
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def Smaller (H:Finset Cell):Prop:=∀ K,K⊆H→K.card<H.card→IsBenzenoid K→G K
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def NoPath (H:Finset Cell):Prop:=¬FourPath H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_path_restrict {H K:Finset Cell} (h:NoPath H) (hsub:K⊆H):NoPath K:=by
  intro hK
  obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩:=hK
  exact h ⟨u,v,w,z,hu.trans hsub,hv.trans hsub,hw.trans hsub,hz.trans hsub,huw,hvz,huz,huv,hvw,hwz⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_path_map (e:Auto) {H:Finset Cell} (hp:NoPath H):NoPath (H.image e.cell):=by
  intro h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hac,hbd,had,hab,hbc,hcd⟩:=h
  obtain ⟨a',rfl⟩:=e.vert.surjective a
  obtain ⟨b',rfl⟩:=e.vert.surjective b
  obtain ⟨c',rfl⟩:=e.vert.surjective c
  obtain ⟨d',rfl⟩:=e.vert.surjective d
  exact hp ⟨a',b',c',d',(e.full_iff H _).mp ha,(e.full_iff H _).mp hb,(e.full_iff H _).mp hc,(e.full_iff H _).mp hd,
    (fun h=>hac (congrArg e.vert h)),(fun h=>hbd (congrArg e.vert h)),(fun h=>had (congrArg e.vert h)),
    (e.lace_iff _ _).mp hab,(e.lace_iff _ _).mp hbc,(e.lace_iff _ _).mp hcd⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem closed_map_exact (e:Auto) {H:Finset Cell} {C:Finset Vertex}
    (h:Closed H C):Closed (H.image e.cell) (C.image e.vert):=by
  refine ⟨HuckelLatticeGood425.full_map e h.1,?_⟩
  intro v hv w hw hnot
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨z,rfl⟩:=e.vert.surjective w
  rw [e.inter_card]
  exact h.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem four_scope_map (e:Auto) {H:Finset Cell} (hs:FourScope H):FourScope (H.image e.cell):=by
  intro a b c d ha hb hc hd hac hbd had hab hbc hcd
  obtain ⟨a',rfl⟩:=e.vert.surjective a
  obtain ⟨b',rfl⟩:=e.vert.surjective b
  obtain ⟨c',rfl⟩:=e.vert.surjective c
  obtain ⟨d',rfl⟩:=e.vert.surjective d
  have hf:=hs a' b' c' d' ((e.full_iff H _).mp ha) ((e.full_iff H _).mp hb)
    ((e.full_iff H _).mp hc) ((e.full_iff H _).mp hd)
    (fun h=>hac (congrArg e.vert h)) (fun h=>hbd (congrArg e.vert h)) (fun h=>had (congrArg e.vert h))
    ((e.lace_iff _ _).mp hab) ((e.lace_iff _ _).mp hbc) ((e.lace_iff _ _).mp hcd)
  simpa only [Finset.image_insert,Finset.image_singleton] using closed_map_exact e hf
end HuckelNewInterface458
end


-- HuckelNewOrientation459
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf cellAdj IsBenzenoid)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourRootParts216 HuckelCoreOrientation195 HuckelLatticeOrientation424 HuckelLatticeGood425 HuckelFourScope428
open Astra2.Zz001.Geometry.Zz007 (lace)
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelNewOrientation459
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def inverseAuto (e:Auto):Auto where
  cell:=e.cell.symm
  vert:=e.vert.symm
  cells v:=by
    have h:=e.cells (e.vert.symm v)
    rw [Equiv.apply_symm_apply] at h
    rw [h,Finset.image_image]
    simp
  adjacent c d:=by
    have h:=e.adjacent (e.cell.symm c) (e.cell.symm d)
    simpa using h.symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem star_auto_one (v:Vertex):
    ∃ e:Auto,(star v).image e.vert=coreSet 1:=by
  obtain ⟨a,b,z⟩:=v
  let c:=starCert z
  have hset:(insert (a,b,z) (Finset.univ.image (nbr (a,b,z))))=
      (starSet z).image (fun y=>transV y a b):=by
    simp only [starSet,Finset.image_insert,Finset.image_image,Function.comp_def,←HuckelCoreOrientationBridge195.nbr_translate]
    simp [transV]
  have hc:=star_cert z
  refine ⟨certAuto (-a) (-b) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2,?_⟩
  have he: c.1=(1:Fin 3):=by cases z <;> rfl
  unfold HuckelFourScope428.star
  rw [hset,Finset.image_image]
  have hf:((certAuto (-a) (-b) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2).vert:Vertex→Vertex) ∘ (fun y=>transV y a b)=
      isoV c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2:=by
    funext y;simp [Function.comp_def,certAuto_vert,HuckelCoreOrientationBridge195.translate_back]
  rw [hf,←he]
  exact hc
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pattern0 (a b:ℤ):Finset Vertex:={(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pattern2 (a b:ℤ):Finset Vertex:={(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def toCore0 (a b:ℤ):Auto:=certAuto (-a) (-b) 1 true 1 (-1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def toCore2 (a b:ℤ):Auto:=certAuto (-a) (-b) 0 false 0 (-1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pattern0_transfer (a b:ℤ):(pattern0 a b).image (toCore0 a b).vert=coreSet 0:=by
  have h:(pattern0 a b).image (fun y=>transV y (-a) (-b))=pattern0 0 0:=by
    simp [pattern0,transV]
  have he:((toCore0 a b).vert:Vertex→Vertex)=(isoV 1 true 1 (-1))∘(fun y=>transV y (-a) (-b)):=by
    funext v;exact certAuto_vert _ _ _ _ _ _ _
  rw [he,←Finset.image_image,h]
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pattern2_transfer (a b:ℤ):(pattern2 a b).image (toCore2 a b).vert=coreSet 2:=by
  have h:(pattern2 a b).image (fun y=>transV y (-a) (-b))=pattern2 0 0:=by
    simp [pattern2,transV]
  have he:((toCore2 a b).vert:Vertex→Vertex)=(isoV 0 false 0 (-1))∘(fun y=>transV y (-a) (-b)):=by
    funext v;exact certAuto_vert _ _ _ _ _ _ _
  rw [he,←Finset.image_image,h]
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_star_path_indices : ∀ i j k l:Fin 4,i≠k→j≠l→i≠l→
    vertexAdjacent (core 1 i) (core 1 j)→vertexAdjacent (core 1 j) (core 1 k)→
    vertexAdjacent (core 1 k) (core 1 l)→False:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_auto_nonstar {u v w x:Vertex} (huv:lace u v) (hvw:lace v w)
    (hwx:lace w x) (huw:u≠w) (hvx:v≠x) (hux:u≠x):
    ∃ e:Auto,∃ s:Fin 3,(s=0∨s=2)∧({u,v,w,x}:Finset Vertex).image e.vert=coreSet s:=by
  obtain ⟨e,s,he⟩:=path_auto huv hvw hwx (path_card huw hvx hux huv hvw hwx)
  refine ⟨e,s,?_,he⟩
  have hn:s≠1:=by
    intro h
    subst s
    have hm (a:Vertex) (ha:a∈({u,v,w,x}:Finset Vertex)):e.vert a∈coreSet 1:=by rw [←he];exact Finset.mem_image_of_mem _ ha
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (hm u (by simp))
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (hm v (by simp))
    obtain ⟨k,_,hk⟩:=Finset.mem_image.mp (hm w (by simp))
    obtain ⟨l,_,hl⟩:=Finset.mem_image.mp (hm x (by simp))
    have h1:vertexAdjacent (core 1 i) (core 1 j):=by rw [hi,hj];exact ((e.lace_iff _ _).mpr huv).2
    have h2:vertexAdjacent (core 1 j) (core 1 k):=by rw [hj,hk];exact ((e.lace_iff _ _).mpr hvw).2
    have h3:vertexAdjacent (core 1 k) (core 1 l):=by rw [hk,hl];exact ((e.lace_iff _ _).mpr hwx).2
    exact no_star_path_indices i j k l
      (fun e' =>huw (e.vert.injective (hi.symm.trans (by rw [e',hk]))))
      (fun e' =>hvx (e.vert.injective (hj.symm.trans (by rw [e',hl]))))
      (fun e' =>hux (e.vert.injective (hi.symm.trans (by rw [e',hl])))) h1 h2 h3
  fin_cases s <;> simp_all
end HuckelNewOrientation459
end


-- HuckelNewParent457
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
namespace HuckelNewParent457
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  ∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}:Finset V) → R H → G H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  ∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}:Finset V) → R H → G H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def H3 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let F (H : Finset (ℤ×ℤ)) (u : V) := cellsOf u⊆H
  let L (u v : V) := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  (
    ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 → let X : ℂ := v 0; let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]; let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]; let e (φ : Fin 6 → ℝ) (i : Fin 6) := X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)); let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X); (M θ).det.re≤(M 0).det.re
  ) →
  (∀ H,IsBenzenoid H → (∀ u v w,F H u → F H v → F H w → u≠w → L u v → L v w → C H ({u,v,w}:Finset V)) → G H) →
  ∀ H,IsBenzenoid H → (∀ u v w z,F H u → F H v → F H w → F H z → u≠w → v≠z → u≠z → L u v → L v w → L w z → False) → G H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def H4 : Prop :=
  let V := ℤ×ℤ×Bool
  let G (H : Finset (ℤ×ℤ)) : Prop :=
    ∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ),
      (∀ u v, θ v u = -θ u v) →
      (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) →
      (∀ u,1≤ r u ∧ r u≤ r' u) →
      (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
        r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t →
      let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ :=
        fun i j=>(if i=j then (R i:ℂ)^2 else 0)+Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
      ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖
  let C (H : Finset (ℤ×ℤ)) (K : Finset V) :=
    (∀ a∈K,cellsOf a⊆H) ∧ ∀ a∈K,∀ z,cellsOf z⊆H → z∉K → (cellsOf a∩cellsOf z).card≤1
  let F (H : Finset (ℤ×ℤ)) (u : V) := cellsOf u⊆H
  let L (u v : V) := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (H : Finset (ℤ×ℤ)) := ∀ K,K⊆H → K.card<H.card → IsBenzenoid K → G K
  (∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}:Finset V) → R H → G H) →
  (∀ H (a b : ℤ), IsBenzenoid H → C H ({(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}:Finset V) → R H → G H) →
  (∀ H,IsBenzenoid H → (∀ u v w z,F H u → F H v → F H w → F H z → u≠w → v≠z → u≠z → L u v → L v w → L w z → False) → G H) →
  ∀ H,IsBenzenoid H → (∀ u v w z,F H u → F H v → F H w → F H z → u≠w → v≠z → u≠z → L u v → L v w → L w z → C H ({u,v,w,z}:Finset V)) → ∀ θ,(∀ u v,θ v u= -θ u v) → traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)
end HuckelNewParent457
end


-- HuckelSectorPathEquiv321
section
open scoped BigOperators Matrix Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212 HuckelRootCentral217
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelInnerRootPath309 HuckelArcLoad223
namespace HuckelSectorPathEquiv321
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sectorVerts_eq_verts (part:Fin 6→Finset Cell) (i:Fin 6):
    sectorVerts part i=verts (part i):=by
  ext w
  rw [mem_sector_cells,mem_verts_cells]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev SectorPathIndex (s:Fin 3) (part:Fin 6→Finset Cell) (j:Fin 6):Type:=
  ↥(sectorInterior s part (arcRoot s j)) ⊕ Fin (path s j).length
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pathIndex {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (j:Fin 6):
    SectorPathIndex s p.part j→↥(verts (p.part (arcRoot s j)))
  | .inl u=>⟨u.val,by rw [←sectorVerts_eq_verts]; exact (Finset.mem_sdiff.mp u.property).1⟩
  | .inr k=>⟨central s ((path s j).get k),by
      rw [←sectorVerts_eq_verts]
      exact (central_sector_iff p hroot hports _ _).mpr ((path_complete s j _).mp (List.get_mem _ _))⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem central_mem (s:Fin 3) (k:CentralIndex):central s k∈coreSet s∪portSet s:=by
  rw [←central_partition]
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pathIndex_bijective {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (j:Fin 6):
    Function.Bijective (pathIndex p hroot hports j):=by
  constructor
  · intro a b h
    have hv:=congrArg Subtype.val h
    rcases a with u|a <;> rcases b with v|b
    · exact congrArg Sum.inl (Subtype.ext hv)
    · change u.val=central s ((path s j).get b) at hv
      exact False.elim ((Finset.mem_sdiff.mp u.property).2 (hv.symm ▸ central_mem s _))
    · change central s ((path s j).get a)=v.val at hv
      exact False.elim ((Finset.mem_sdiff.mp v.property).2 (hv ▸ central_mem s _))
    · change central s ((path s j).get a)=central s ((path s j).get b) at hv
      exact congrArg Sum.inr ((path_nodup s j).injective_get (central_inj s _ _ hv))
  · intro w
    have hw:w.val∈sectorVerts p.part (arcRoot s j):=by rw [sectorVerts_eq_verts];exact w.property
    by_cases h:w.val∈coreSet s∪portSet s
    · rw [←central_partition] at h
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
      have hm:a∈path s j:=(path_complete s j a).mpr ((central_sector_iff p hroot hports _ _).mp (ha.symm ▸ hw))
      obtain ⟨k,hk⟩:=List.mem_iff_get.mp hm
      exact ⟨.inr k,Subtype.ext (by change central s ((path s j).get k)=w.val;rw [hk,ha])⟩
    · exact ⟨.inl ⟨w.val,Finset.mem_sdiff.mpr ⟨hw,h⟩⟩,Subtype.ext rfl⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def pathEquiv {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (j:Fin 6):
    SectorPathIndex s p.part j≃↥(verts (p.part (arcRoot s j))):=
  Equiv.ofBijective _ (pathIndex_bijective p hroot hports j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_adjacency : ∀ (s:Fin 3) (j:Fin 6) (a b:Fin (path s j).length), 1 < arcLen s j →
    (modelAdj s ((path s j).get a) ((path s j).get b)↔a.val+1=b.val∨b.val+1=a.val):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_left : ∀ (s:Fin 3) (j:Fin 6), (path s j).get ⟨0,by simp [path]⟩=arcCentral j 0:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem path_right : ∀ (s:Fin 3) (j:Fin 6),
    (path s j).get ⟨(path s j).length-1, Nat.sub_lt (by simp [path]) (by decide)⟩=arcCentral j 1:=by decide +kernel
end HuckelSectorPathEquiv321
end


-- HuckelPathSectorBlocks323
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212 HuckelRootCentral217
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222 HuckelDependentSchur220
open HuckelInnerRootPath309 HuckelSectorPathEquiv321 HuckelSafeSectorUpdate317
open scoped Matrix BigOperators Classical ComplexConjugate
namespace HuckelPathSectorBlocks323
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev PathN (s:Fin 3) (j:Fin 6):Type:=Fin (path s j).length
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pathVertex (s:Fin 3) (j:Fin 6) (k:PathN s j):Vertex:=central s ((path s j).get k)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pathVertex_inj (s:Fin 3) (j:Fin 6):Function.Injective (pathVertex s j):=by
  intro a b h
  exact (path_nodup s j).injective_get (central_inj s _ _ h)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pathVertex_mem (s:Fin 3) (j:Fin 6) (k:PathN s j):pathVertex s j k∈coreSet s∪portSet s:=central_mem s _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem exterior_edge_match {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (i:Fin 6) (u v:Vertex) (hu:u∈sectorInterior s p.part i):
    IsEdge H u v↔IsEdge (p.part i) u v:=by
  constructor
  · rintro ⟨hn,hcard,c,hc,hH⟩
    have hcs:c∈cells u∩cells v:=by simpa only [cells_agree] using hc
    obtain ⟨k,hk⟩:=(p.cover c).mp hH
    have huK:u∈sectorVerts p.part k:=(mem_sector_cells p.part k u).mpr ⟨c,hk,(Finset.mem_inter.mp hcs).1⟩
    have hik:=interior_unique p i k u hu huK
    exact ⟨hn,hcard,c,hc,hik.symm ▸ hk⟩
  · rintro ⟨hn,hcard,c,hc,hp⟩
    exact ⟨hn,hcard,c,hc,(p.cover c).mpr ⟨i,hp⟩⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pathB {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (θ:Vertex→Vertex→ℝ) (t:ℝ):
    Matrix ↥(sectorInterior s p.part (arcRoot s j)) (PathN s j) ℂ:=
  fun u k=>rowBlock (crossB p θ t) (arcRoot s j) u ((path s j).get k)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pathBlocks {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (θ φ W X:Vertex→Vertex→ℝ) (r ρ:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1):
    loadedShift (p.part (arcRoot s j)) (updatePair (coreSet s∪portSet s) θ φ)
      (updatePair (coreSet s∪portSet s) W X) (updateDiag (coreSet s∪portSet s) r ρ)
      (Subtype.val∘pathEquiv p hroot hports j) t=
    Matrix.fromBlocks (sectorD p θ W r t (arcRoot s j)) (pathB p j θ t) (-(pathB p j θ t)ᴴ)
      (loadedShift (p.part (arcRoot s j)) φ X ρ (pathVertex s j) t):=by
  classical
  ext a b
  rcases a with u|a <;> rcases b with v|b
  · rw [Matrix.fromBlocks_apply₁₁,sectorD,loadedShift_apply,loadedShift_apply]
    have hu: u.val∉coreSet s∪portSet s:=(Finset.mem_sdiff.mp u.property).2
    have hv: v.val∉coreSet s∪portSet s:=(Finset.mem_sdiff.mp v.property).2
    by_cases h:u=v
    · subst v;simp [pathEquiv,pathIndex,Function.comp_apply,updateDiag,hu]
    · have hn:(Sum.inl u:SectorPathIndex s p.part j)≠Sum.inl v:=fun hh=>h (Sum.inl.inj hh)
      simp [pathEquiv,pathIndex,Function.comp_apply,updatePair,hu,hv,h,hn,phaseZ]
  · rw [Matrix.fromBlocks_apply₁₂,loadedShift_apply]
    have hu:u.val∉coreSet s∪portSet s:=(Finset.mem_sdiff.mp u.property).2
    have hn:(Sum.inl u:SectorPathIndex s p.part j)≠Sum.inr b:=by simp
    simp only [if_neg hn,pathEquiv,Equiv.ofBijective_apply,pathIndex,Function.comp_apply]
    rw [←exterior_edge_match p _ _ _ u.property]
    have hw:W u.val (central s ((path s j).get b))=1:=(hW ((path s j).get b) u.val).2
    simp only [pathB,rowBlock,crossB,phaseZ,updatePair,hu,false_and,if_false,hw,Complex.ofReal_one,mul_one]
  · rw [Matrix.fromBlocks_apply₂₁,loadedShift_apply,Matrix.neg_apply,Matrix.conjTranspose_apply]
    have hv:v.val∉coreSet s∪portSet s:=(Finset.mem_sdiff.mp v.property).2
    have hn:(Sum.inr a:SectorPathIndex s p.part j)≠Sum.inl v:=by simp
    simp only [if_neg hn,pathEquiv,Equiv.ofBijective_apply,pathIndex,Function.comp_apply]
    have he:IsEdge (p.part (arcRoot s j)) (central s ((path s j).get a)) v.val↔IsEdge H v.val (central s ((path s j).get a)):=by
      constructor
      · intro h;exact (exterior_edge_match p _ _ _ v.property).mpr (edge_symm h)
      · intro h;exact edge_symm ((exterior_edge_match p _ _ _ v.property).mp h)
    rw [he]
    by_cases h:IsEdge H v.val (central s ((path s j).get a))
    · rw [if_pos h]
      simp only [updatePair,hv,and_false,if_false,(hW ((path s j).get a) v.val).1,Complex.ofReal_one,mul_one,
        pathB,rowBlock,crossB,h,if_true,phaseZ_star θ hθ,star_mul]
      simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal,phaseZ,updatePair,hv,and_false,if_false]
      (first | ac_rfl | ring)
    · simp only [h,pathB,rowBlock,crossB,if_false,star_zero,neg_zero]
  · rw [Matrix.fromBlocks_apply₂₂,loadedShift_apply,loadedShift_apply]
    have ha:=pathVertex_mem s j a
    have hb:=pathVertex_mem s j b
    change (if (Sum.inr a:SectorPathIndex s p.part j)=Sum.inr b then _ else _)=_
    by_cases h:a=b
    · subst b;simp only [pathEquiv,Equiv.ofBijective_apply,pathIndex,Function.comp_apply,if_true,Subtype.coe_mk]
      change (((updateDiag (coreSet s∪portSet s) r ρ (pathVertex s j a))^2:ℝ):ℂ)=(((ρ (pathVertex s j a))^2:ℝ):ℂ)
      rw [updateDiag,if_pos ha]
    · have hn:(Sum.inr a:SectorPathIndex s p.part j)≠Sum.inr b:=fun hh=>h (Sum.inr.inj hh)
      simp only [pathEquiv,Equiv.ofBijective_apply,pathIndex,Function.comp_apply,if_neg hn,if_neg h,Subtype.coe_mk]
      unfold pathVertex at ha hb ⊢
      simp only [phaseZ,updatePair,ha,hb,true_and,if_true]
end HuckelPathSectorBlocks323
end


-- HuckelPathPhaseRealize322
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsEdge)
open HuckelRootGeometry194 HuckelFourLoaded219
open scoped Matrix ComplexConjugate Classical
namespace HuckelPathPhaseRealize322
variable {n:ℕ}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def polarAngle (z:ℂ):ℝ:=Complex.arg (-Complex.I*z)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem polar (z:ℂ):Complex.I*(‖z‖:ℂ)*Complex.exp (Complex.I*(polarAngle z:ℂ))=z:=by
  have h:=Complex.norm_mul_exp_arg_mul_I (-Complex.I*z)
  have hn:‖-Complex.I*z‖=‖z‖:=by simp [norm_mul]
  rw [hn,mul_comm (Complex.arg (-Complex.I*z):ℂ) Complex.I] at h
  calc
    _=Complex.I*((‖z‖:ℂ)*Complex.exp (Complex.I*(polarAngle z:ℂ))):=by (first | ac_rfl | ring)
    _=Complex.I*(-Complex.I*z):=congrArg (fun x:ℂ=>Complex.I*x) h
    _=z:=by rw [←mul_assoc,mul_neg,Complex.I_mul_I];(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def angles (M:Matrix (Fin n) (Fin n) ℂ) (i j:Fin n):ℝ:=
  if i < j then polarAngle (M i j) else if j < i then -polarAngle (M j i) else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem angles_anti (M:Matrix (Fin n) (Fin n) ℂ) (i j:Fin n):angles M j i= -angles M i j:=by
  rcases lt_trichotomy i j with h|h|h
  · simp [angles,h,not_lt_of_ge h.le]
  · subst j;simp [angles]
  · simp [angles,h,not_lt_of_ge h.le]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem exp_neg_phase (a:ℝ):Complex.exp (Complex.I*((-a:ℝ):ℂ))=star (Complex.exp (Complex.I*(a:ℂ))):=by
  rw [Complex.star_def,←Complex.exp_conj]
  congr 1
  simp [Complex.conj_I] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem norm_symm (M:Matrix (Fin n) (Fin n) ℂ)
    (hM:∀ i j,i≠j→M j i= -star (M i j)) (i j:Fin n):‖M j i‖=‖M i j‖:=by
  by_cases h:i=j
  · subst j;rfl
  · rw [hM i j h];simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem angles_repr (M:Matrix (Fin n) (Fin n) ℂ)
    (hM:∀ i j,i≠j→M j i= -star (M i j)) (i j:Fin n) (h:i≠j):
    Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(angles M i j:ℂ))=M i j:=by
  rcases lt_or_gt_of_ne h with hij|hji
  · simpa [angles,hij] using polar (M i j)
  · have hh:=polar (M j i)
    have ha:angles M i j= -polarAngle (M j i):=by simp [angles,hji,not_lt_of_ge hji.le]
    rw [ha,exp_neg_phase,norm_symm M hM j i]
    calc
      _= -star (Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*(polarAngle (M j i):ℂ))):=by
        simp only [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> (first | ac_rfl | ring)
      _=M i j:=by rw [hh,hM j i h.symm]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def phaseFree (M:Matrix (Fin n) (Fin n) ℂ):Matrix (Fin n) (Fin n) ℂ:=
  fun i j=>if i=j then M i i else Complex.I*(‖M i j‖:ℂ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem realize (H:Finset Cell) (f:Fin n→Vertex) (hf:Function.Injective f) [Nonempty (Fin n)]
    (M:Matrix (Fin n) (Fin n) ℂ)
    (hdiag:∀ i,1≤(M i i).re ∧ (M i i).im=0)
    (hskew:∀ i j,i≠j→M j i= -star (M i j))
    (hzero:∀ i j,i≠j→¬IsEdge H (f i) (f j)→M i j=0)
    (t:ℝ) (ht:0<t):
    ∃ φ W r,(∀ u v,φ v u= -φ u v) ∧ (∀ u v,W v u=W u v) ∧ (∀ u v,0≤ W u v) ∧
      (∀ u,1≤ r u) ∧ loadedShift H φ W r f t=M ∧
      loadedShift H (fun _ _=>0) W r f t=phaseFree M:=by
  let g:Vertex→Fin n:=Function.invFun f
  have hg (i:Fin n):g (f i)=i:=Function.leftInverse_invFun hf i
  let φ:Vertex→Vertex→ℝ:=fun u v=>angles M (g u) (g v)
  let W:Vertex→Vertex→ℝ:=fun u v=>‖M (g u) (g v)‖/t
  let r:Vertex→ℝ:=fun u=>Real.sqrt (M (g u) (g u)).re
  have hφ (i j:Fin n):phaseZ φ (f i) (f j)=Complex.exp (Complex.I*(angles M i j:ℂ)):=by simp [φ,phaseZ,hg]
  have hW (i j:Fin n): (t:ℂ)*(W (f i) (f j):ℂ)=(‖M i j‖:ℂ):=by
    dsimp [W];rw [hg,hg,Complex.ofReal_div];field_simp [show (t:ℂ)≠0 by exact_mod_cast ht.ne']
  have hR (i:Fin n): (((r (f i))^2:ℝ):ℂ)=M i i:=by
    simp only [r,hg,Real.sq_sqrt (zero_le_one.trans (hdiag i).1)]
    exact Complex.ext (by simp) (by simpa using (hdiag i).2.symm)
  refine ⟨φ,W,r,fun u v=>angles_anti M (g u) (g v),?_,fun u v=>div_nonneg (norm_nonneg _) ht.le,
    fun u=>Real.one_le_sqrt.mpr (hdiag (g u)).1,?_,?_⟩
  · intro u v; dsimp [W];rw [norm_symm M hskew]
  · ext i j
    rw [loadedShift_apply]
    by_cases h:i=j
    · subst j;rw [if_pos rfl,hR]
    · rw [if_neg h]
      by_cases he:IsEdge H (f i) (f j)
      · rw [if_pos he,mul_assoc Complex.I,hW,hφ]
        simpa only [←mul_assoc] using angles_repr M hskew i j h
      · rw [if_neg he,hzero i j h he]
  · ext i j
    rw [loadedShift_apply]
    by_cases h:i=j
    · subst j;rw [if_pos rfl,hR];simp [phaseFree]
    · rw [if_neg h]
      by_cases he:IsEdge H (f i) (f j)
      · rw [if_pos he,mul_assoc Complex.I,hW]
        simp [phaseFree,h,phaseZ]
      · simp [he,phaseFree,h,hzero i j h he]
end HuckelPathPhaseRealize322
end


-- HuckelPathLoadCompare324
section
open scoped Matrix ComplexConjugate BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortSupport212 HuckelRootCentral217
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222 HuckelAccretive221
open HuckelInnerRootPath309 HuckelSectorPathEquiv321 HuckelSafeSectorUpdate317 HuckelPathSectorBlocks323 HuckelPathPhaseRealize322
namespace HuckelPathLoadCompare324
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_det_pos {κ:Type*} [Fintype κ] [DecidableEq κ] (H:Finset Cell)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (f:κ→Vertex) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    0<(loadedShift H θ W r f t).det.re ∧ (loadedShift H θ W r f t).det.im=0:=by
  rw [loadedShift_sum]
  let A:=weightedAdj H θ W f
  let d:κ→ℝ:=fun k=>(r (f k))^2
  let c:κ→ℂ:=signColour∘f
  have hA:Aᴴ=A:=adj_hermitian _ _ _ _ hθ hW
  have hc:∀ k,c k*c k=1:=fun k=>signColour_sq _
  have hP:Matrix.diagonal c*A*Matrix.diagonal c=-A:=adj_parity _ _ _ _
  have hd:∀ k,0<d k:=fun k=>pow_pos (lt_of_lt_of_le (by norm_num) (hr (f k))) _
  exact ⟨loaded_det_re_pos A d c hA hc hP hd t,loaded_det_im_zero A d c t hA hc hP⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem norm_eq_re (z:ℂ) (h:0≤ z.re) (hi:z.im=0):‖z‖=z.re:=by
  have hz:z=(z.re:ℂ):=Complex.ext (by simp) (by simpa using hi)
  conv_lhs=>rw [hz]
  simp [Real.norm_of_nonneg h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pathLoad {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):Matrix (PathN s j) (PathN s j) ℂ:=
  (pathB p j θ t)ᴴ*(sectorD p θ W r t (arcRoot s j))⁻¹*(pathB p j θ t)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_blocks (D:Matrix (Fin 0) (Fin 0) ℂ):D.det=1:=by simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_factor {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (θ φ W X:Vertex→Vertex→ℝ) (r ρ:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hWsym:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u)
    (hW:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1):
    (loadedShift (p.part (arcRoot s j)) (updatePair (coreSet s∪portSet s) θ φ)
      (updatePair (coreSet s∪portSet s) W X) (updateDiag (coreSet s∪portSet s) r ρ)
      (Subtype.val:verts (p.part (arcRoot s j))→Vertex) t).det=
    (sectorD p θ W r t (arcRoot s j)).det *
      ((loadedShift (p.part (arcRoot s j)) φ X ρ (pathVertex s j) t)+pathLoad p j θ W r t).det:=by
  classical
  let e:=pathEquiv p hroot hports j
  let U:=coreSet s∪portSet s
  let H':=p.part (arcRoot s j)
  let M:=loadedShift H' (updatePair U θ φ) (updatePair U W X) (updateDiag U r ρ) (Subtype.val:verts H'→Vertex) t
  have hM:M.submatrix e e=Matrix.fromBlocks (sectorD p θ W r t (arcRoot s j)) (pathB p j θ t) (-(pathB p j θ t)ᴴ)
      (loadedShift H' φ X ρ (pathVertex s j) t):=by
    rw [show M=loadedShift H' (updatePair U θ φ) (updatePair U W X) (updateDiag U r ρ) (Subtype.val:verts H'→Vertex) t from rfl,loaded_reindex]
    exact pathBlocks p j hroot hports θ φ W X r ρ t hθ hW
  have hd:=sector_loaded_unit p θ W r t (arcRoot s j) hθ hWsym hr
  letI:=Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hd)
  change M.det=_
  rw [←Matrix.det_submatrix_equiv_self e M,hM,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  simp only [Matrix.neg_mul,sub_neg_eq_add,pathLoad]
  rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (hg:Good (p.part (arcRoot s j)))
    (θ W W':Vertex→Vertex→ℝ) (r r':Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hW':∀ u v,W' v u=W' u v)
    (hn:∀ u v,0≤ W u v) (hle:∀ u v,W u v≤ W' u v)
    (hr:∀ u,1≤ r u) (hrle:∀ u,r u≤ r' u)
    (hp:coreProtected (p.part (arcRoot s j)) W r)
    (hp':coreProtected (p.part (arcRoot s j)) W' r')
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1)
    (hc':∀ k:CentralIndex,∀ v:Vertex,W' (central s k) v=1∧W' v (central s k)=1)
    (ht:0<t) (M:Matrix (PathN s j) (PathN s j) ℂ)
    (hd:∀ k,1≤(M k k).re∧(M k k).im=0)
    (hs:∀ k l,k≠l→M l k= -star (M k l))
    (hz:∀ k l,k≠l→¬IsEdge (p.part (arcRoot s j)) (pathVertex s j k) (pathVertex s j l)→M k l=0):
    (sectorD p θ W r t (arcRoot s j)).det.re*(M+pathLoad p j θ W r t).det.re ≤
    (sectorD p (fun _ _=>0) W' r' t (arcRoot s j)).det.re*
      (phaseFree M+pathLoad p j (fun _ _=>0) W' r' t).det.re:=by
  classical
  let H':=p.part (arcRoot s j)
  let U:=coreSet s∪portSet s
  have hsafe:∀ u∈U,¬protectedAt H' u:=by
    intro u hu
    change u∈coreSet s∪portSet s at hu
    rw [←central_partition] at hu
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hu
    exact central_safe p hroot hports (arcRoot s j) k
  haveI:Nonempty (PathN s j):=⟨⟨0,by simp [PathN,path]⟩⟩
  obtain ⟨φ,X,ρ,hφ,hX,hXn,hρ,hM,hM'⟩:=realize H' (pathVertex s j) (pathVertex_inj s j) M hd hs hz t ht
  let F:=updatePair U θ φ
  let A:=updatePair U W X
  let A':=updatePair U W' X
  let R:=updateDiag U r ρ
  let R':=updateDiag U r' ρ
  have hF:=pair_antisymm U θ φ hθ hφ
  have hA:=pair_symm U W X hW hX
  have hA':=pair_symm U W' X hW' hX
  have hAn:=pair_nonneg U W X hn hXn
  have hAle:=pair_mono U W W' X X hle (fun _ _=>le_rfl)
  have hR:=diag_lower U r ρ hr hρ
  have hRle:=diag_mono U r r' ρ ρ hrle (fun _=>le_rfl)
  have hr':∀ u,1≤ r' u:=fun u=>(hr u).trans (hrle u)
  have hR':∀ u,1≤ R' u:=fun u=>(hR u).trans (hRle u)
  have Hc:=hg F hF A A' hA hA' hAn hAle R R' hR hRle
    (protected_update H' U hsafe W X r ρ hp) (protected_update H' U hsafe W' X r' ρ hp') t ht
  let L:=loadedShift H' F A R (Subtype.val:verts H'→Vertex) t
  let Z:=loadedShift H' (fun _ _=>0) A' R' (Subtype.val:verts H'→Vertex) t
  have hL:=loaded_det_pos H' F A R (Subtype.val:verts H'→Vertex) t hF hA hR
  have hZ:=loaded_det_pos H' (fun _ _=>0) A' R' (Subtype.val:verts H'→Vertex) t (by simp) hA' hR'
  change ‖L.det‖≤‖Z.det‖ at Hc
  rw [norm_eq_re _ hL.1.le hL.2,norm_eq_re _ hZ.1.le hZ.2] at Hc
  have hf:=path_factor p j hroot hports θ φ W X r ρ t hθ hW hr hc
  have hf':=path_factor p j hroot hports (fun _ _=>0) (fun _ _=>0) W' X r' ρ t (by simp) hW' hr' hc'
  have hzero:updatePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0):=by funext u v; simp [updatePair]
  rw [hM] at hf
  rw [hM',hzero] at hf'
  change L.det=_ at hf
  change Z.det=_ at hf'
  rw [hf,hf',Complex.mul_re,Complex.mul_re,(sector_det_bounds p θ W r t _ hθ hW hr).2,
    (sector_det_bounds p (fun _ _=>0) W' r' t _ (by simp) hW' hr').2,zero_mul,sub_zero,zero_mul,sub_zero] at Hc
  exact Hc
end HuckelPathLoadCompare324
end


-- HuckelOutsideSchur246
section
open scoped Matrix BigOperators Classical ComplexOrder
open Matrix HuckelAccretive221
namespace HuckelOutsideSchur246
variable {n m:Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem schur_hermitian_psd
    (A:Matrix n n ℂ) (B:Matrix n m ℂ) (C:Matrix m n ℂ) (D:Matrix m m ℂ)
    (hD:IsUnit D) (hN:((Matrix.fromBlocks (A-1) B C D)+
      (Matrix.fromBlocks (A-1) B C D)ᴴ).PosSemidef):
    ((A-1-B*D⁻¹*C)+(A-1-B*D⁻¹*C)ᴴ).PosSemidef:=by
  let N:=Matrix.fromBlocks (A-1) B C D
  let X:Matrix (n⊕m) (n⊕m) ℂ:=Matrix.fromBlocks 1 0 (-D⁻¹*C) 0
  let T:=A-1-B*D⁻¹*C
  have hd:D*D⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hNX:N*X=Matrix.fromBlocks T 0 0 (0:Matrix m m ℂ):=by
    unfold N X T
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_neg,Matrix.neg_mul,sub_eq_add_neg]
    constructor
    · rw [Matrix.mul_assoc]
    · rw [←Matrix.mul_assoc,hd,Matrix.one_mul,add_neg_cancel]
  have hXNX:Xᴴ*N*X=Matrix.fromBlocks T 0 0 (0:Matrix m m ℂ):=by
    rw [mul_assoc,hNX]
    unfold X
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp
  have hGram:Xᴴ*(N+Nᴴ)*X=Matrix.fromBlocks (T+Tᴴ) 0 0 (0:Matrix m m ℂ):=by
    rw [mul_add,add_mul,hXNX]
    have he:Xᴴ*Nᴴ*X=(Xᴴ*N*X)ᴴ:=by simp [Matrix.conjTranspose_mul,mul_assoc]
    rw [he,hXNX,Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_zero]
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [Matrix.add_apply]
  have hG: (Xᴴ*(N+Nᴴ)*X).PosSemidef:=hN.conjTranspose_mul_mul_same X
  rw [hGram] at hG
  have hsub:=hG.submatrix (Sum.inl:n→n⊕m)
  exact hsub
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem outsideN_psd (A:Matrix n n ℂ) (B:Matrix n m ℂ) (C:Matrix m n ℂ) (D:Matrix m m ℂ)
    (hM:((Matrix.fromBlocks A B C D)+(Matrix.fromBlocks A B C D)ᴴ-(1+1)).PosSemidef):
    ((Matrix.fromBlocks (A-1) B C D)+(Matrix.fromBlocks (A-1) B C D)ᴴ).PosSemidef:=by
  let F:Matrix (n⊕m) (n⊕m) ℂ:=Matrix.fromBlocks 0 0 0 1
  have he:F=Matrix.diagonal (Sum.elim (fun _=>0) (fun _=>1)):=by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [F,Matrix.diagonal_apply,Matrix.one_apply]
  have hp:F.PosSemidef:=by rw [he];exact Matrix.PosSemidef.diagonal (fun i=>by cases i <;> simp)
  have hh:=hM.add (hp.add hp)
  have heq:(Matrix.fromBlocks A B C D)+(Matrix.fromBlocks A B C D)ᴴ-(1+1)+(F+F)=
      (Matrix.fromBlocks (A-1) B C D)+(Matrix.fromBlocks (A-1) B C D)ᴴ:=by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp [F,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.conjTranspose_apply,eq_comm] <;> (first | ac_rfl | ring)
  rwa [heq] at hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem outside_schur_psd (A:Matrix n n ℂ) (B:Matrix n m ℂ) (C:Matrix m n ℂ) (D:Matrix m m ℂ)
    (hD:IsUnit D)
    (hM:((Matrix.fromBlocks A B C D)+(Matrix.fromBlocks A B C D)ᴴ-(1+1)).PosSemidef):
    ((A-1-B*D⁻¹*C)+(A-1-B*D⁻¹*C)ᴴ).PosSemidef:=
  schur_hermitian_psd A B C D hD (outsideN_psd A B C D hM)
end HuckelOutsideSchur246
end


-- HuckelOutsideParity264
section
open scoped Matrix BigOperators Classical ComplexOrder
open Matrix HuckelResolventParity210 HuckelAccretive221
namespace HuckelOutsideParity264
variable {n m:Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem schur_parity
    (A:Matrix n n ℂ) (B:Matrix n m ℂ) (C:Matrix m n ℂ) (D:Matrix m m ℂ)
    (J:Matrix n n ℂ) (K:Matrix m m ℂ) (hJ:J*J=1) (hK:K*K=1)
    (ha:J*A*J=Aᴴ) (hb:J*B*K=Cᴴ) (hc:K*C*J=Bᴴ) (hd:K*D*K=Dᴴ)
    (hD:IsUnit D):
    J*(A-1-B*D⁻¹*C)*J=(A-1-B*D⁻¹*C)ᴴ:=by
  have hi:K*D⁻¹*K=(D⁻¹)ᴴ:=parity_inverse D D⁻¹ K
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)) hK hd
  have hbc:J*(B*D⁻¹*C)*J=(B*D⁻¹*C)ᴴ:=by
    calc
      _=(J*B*K)*(K*D⁻¹*K)*(K*C*J):=by
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc K K _,hK,Matrix.one_mul,
          ←Matrix.mul_assoc K K _,hK,Matrix.one_mul]
      _=_:=by rw [hb,hi,hc,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [mul_sub,mul_sub,sub_mul,sub_mul,ha,mul_one,hJ,hbc,Matrix.conjTranspose_sub,Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem parity_diag_nonneg (T:Matrix n n ℂ) (s:n→ℂ) (hs:∀ i,s i*s i=1)
    (hp:Matrix.diagonal s*T*Matrix.diagonal s=Tᴴ)
    (hpsd:(T+Tᴴ).PosSemidef) (i:n):
    0≤ T i i:=by
  have hh:=congrArg (fun M:Matrix n n ℂ=>M i i) hp
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply] at hh
  have he:star (T i i)=T i i:=by
    rw [←hh]
    calc
      _=(s i*s i)*T i i:=by (first | ac_rfl | ring)
      _=_:=by rw [hs,one_mul]
  have hnon:=hpsd.diag_nonneg (i:=i)
  rw [Matrix.add_apply,Matrix.conjTranspose_apply,he] at hnon
  rw [Complex.le_def] at hnon ⊢
  simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im] at hnon ⊢
  constructor <;> linarith [hnon.1,hnon.2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem parity_same_color_psd (T:Matrix n n ℂ) (s:n→ℂ) (hs:∀ i,s i*s i=1)
    (hc:∀ i j,s i=s j)
    (hp:Matrix.diagonal s*T*Matrix.diagonal s=Tᴴ)
    (hpsd:(T+Tᴴ).PosSemidef):T.PosSemidef:=by
  have he:Tᴴ=T:=by
    apply Matrix.ext
    intro i j
    have hh:=congrArg (fun M:Matrix n n ℂ=>M i j) hp
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
    rw [←hh]
    calc
      _=(s i*s j)*T i j:=by (first | ac_rfl | ring)
      _=_:=by rw [hc i j,hs,one_mul]
  have h2:((2:ℝ)•T).PosSemidef:=by
    rw [he,←two_smul ℝ T] at hpsd
    exact hpsd
  have hhalf:=h2.smul (show (0:ℝ)≤1/2 by norm_num)
  simpa [smul_smul] using hhalf
end HuckelOutsideParity264
end


-- HuckelSectorLift306
section
open scoped Matrix ComplexOrder BigOperators ComplexConjugate
open Matrix HuckelResolventParity210
namespace HuckelSectorLift306
variable {n ι:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def selector (e:Fin 2→n):Matrix (Fin 2) n ℂ:=fun i j=>if j=e i then 1 else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def lift (e:Fin 2→n) (S:Matrix (Fin 2) (Fin 2) ℂ):Matrix n n ℂ:=
  (selector e)ᴴ*S*selector e
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def valid (c:Fin 2→ℂ) (S:Matrix (Fin 2) (Fin 2) ℂ):Prop:=
  (S+Sᴴ).PosSemidef ∧ Matrix.diagonal c*S*Matrix.diagonal c=Sᴴ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem valid_zero (c:Fin 2→ℂ):valid c 0:=by
  exact ⟨by simpa using (Matrix.PosSemidef.zero : (0:Matrix (Fin 2) (Fin 2) ℂ).PosSemidef),by simp⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_herm (e:Fin 2→n) (S:Matrix (Fin 2) (Fin 2) ℂ):
    lift e S+(lift e S)ᴴ=lift e (S+Sᴴ):=by
  unfold lift
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_herm_psd (e:Fin 2→n) (S:Matrix (Fin 2) (Fin 2) ℂ) (h:(S+Sᴴ).PosSemidef):
    (lift e S+(lift e S)ᴴ).PosSemidef:=by
  rw [lift_herm]
  exact h.conjTranspose_mul_mul_same (selector e)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem select_diagonal (e:Fin 2→n) (c:n→ℂ):
    selector e*Matrix.diagonal c=Matrix.diagonal (c∘e)*selector e:=by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h:j=e i
  · subst j;simp [selector]
  · simp [selector,h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem diag_select_star (e:Fin 2→n) (c:n→ℂ) (hr:∀ i,star (c i)=c i):
    Matrix.diagonal c*(selector e)ᴴ=(selector e)ᴴ*Matrix.diagonal (c∘e):=by
  have hh:=congrArg Matrix.conjTranspose (select_diagonal e c)
  have hc:star c=c:=funext hr
  have he:star (c∘e)=c∘e:=funext (fun i=>hr (e i))
  simpa only [Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose,hc,he] using hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_parity (e:Fin 2→n) (c:n→ℂ) (hr:∀ i,star (c i)=c i)
    (S:Matrix (Fin 2) (Fin 2) ℂ) (h:Matrix.diagonal (c∘e)*S*Matrix.diagonal (c∘e)=Sᴴ):
    Matrix.diagonal c*lift e S*Matrix.diagonal c=(lift e S)ᴴ:=by
  unfold lift
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _=(Matrix.diagonal c*(selector e)ᴴ)*S*(selector e*Matrix.diagonal c):=by
      simp only [Matrix.mul_assoc]
    _=(selector e)ᴴ*(Matrix.diagonal (c∘e)*S*Matrix.diagonal (c∘e))*selector e:=by
      rw [diag_select_star e c hr,select_diagonal]
      simp only [Matrix.mul_assoc]
    _=_:=by rw [h,Matrix.mul_assoc]
variable [Fintype ι]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def coreLoad (C:Matrix n n ℂ) (e:ι→Fin 2→n) (S:ι→Matrix (Fin 2) (Fin 2) ℂ):Matrix n n ℂ:=
  C+∑ i,lift (e i) (S i)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_acc (C:Matrix n n ℂ) (e:ι→Fin 2→n) (S:ι→Matrix (Fin 2) (Fin 2) ℂ)
    (hC:C+Cᴴ=1+1) (hS:∀ i,(S i+(S i)ᴴ).PosSemidef):
    (coreLoad C e S+(coreLoad C e S)ᴴ-(1+1)).PosSemidef:=by
  have he:coreLoad C e S+(coreLoad C e S)ᴴ-(1+1)=∑ i,(lift (e i) (S i)+(lift (e i) (S i))ᴴ):=by
    unfold coreLoad
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum,Finset.sum_add_distrib,←hC]
    abel
  rw [he]
  classical
  generalize (Finset.univ:Finset ι)=J
  induction J using Finset.induction_on with
  | empty=>rw [Finset.sum_empty];exact Matrix.PosSemidef.zero
  | @insert i J hi ih=>rw [Finset.sum_insert hi];exact (lift_herm_psd _ _ (hS i)).add ih
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_parity (C:Matrix n n ℂ) (e:ι→Fin 2→n) (S:ι→Matrix (Fin 2) (Fin 2) ℂ)
    (c:n→ℂ) (hr:∀ i,star (c i)=c i)
    (hC:Matrix.diagonal c*C*Matrix.diagonal c=Cᴴ)
    (hS:∀ i,Matrix.diagonal (c∘e i)*S i*Matrix.diagonal (c∘e i)=(S i)ᴴ):
    Matrix.diagonal c*coreLoad C e S*Matrix.diagonal c=(coreLoad C e S)ᴴ:=by
  unfold coreLoad
  rw [mul_add,add_mul,hC,Matrix.conjTranspose_add,Matrix.conjTranspose_sum]
  congr 1
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact lift_parity _ _ hr _ (hS i)
end HuckelSectorLift306
end


-- HuckelArcMinor234
section
open scoped Matrix BigOperators Classical ComplexConjugate
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelRootCentral217 HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222
open HuckelDependentSchur220 HuckelArcLoad223 HuckelSectorParams224 HuckelArcNormal226 HuckelArcReverse227 HuckelArcMatrix231
namespace HuckelArcMinor234
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def portPair (x y:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=Matrix.diagonal (![↑x,↑y] : Fin 2→ℂ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcMat_minor (s:Fin 3) (j:Fin 6) (t a b q x y:ℝ) (z:ℂ) (hz:‖z‖=1):
    ((portPair x y)+(arcMat s j t a b q z).submatrix (arcCentral j) (arcCentral j)).det=
    (x:ℂ)*(y:ℂ)+(t:ℂ)^2*((x:ℂ)*(b:ℂ)+(y:ℂ)*(a:ℂ))+
      (t:ℂ)^4*((a:ℂ)*(b:ℂ)-arcSign s j*(q:ℂ)^2):=by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.submatrix_apply,portPair,Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide:(0:Fin 2)≠1),Matrix.diagonal_apply_ne _ (by decide:(1:Fin 2)≠0),
    Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_zero,
    arcMat,if_true,if_neg (arcCentral_ne j),if_neg (arcCentral_ne j).symm,zero_add]
  have hstar:star z*z=1:=unit_star_mul z hz
  calc
    _=(x:ℂ)*(y:ℂ)+(t:ℂ)^2*((x:ℂ)*(b:ℂ)+(y:ℂ)*(a:ℂ))+
      (t:ℂ)^4*((a:ℂ)*(b:ℂ)-arcSign s j*(q:ℂ)^2*(star z*z)):=by (first | ac_rfl | ring)
    _=_:=by rw [hstar,mul_one]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def arcB {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ:Vertex→Vertex→ℝ) (t:ℝ) (j:Fin 6):=
  (rowBlock (crossB p θ t) (arcRoot s j)).submatrix id (arcCentral j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sector_gram_restrict {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6)
    (hθ:∀ u v,θ v u= -θ u v):
    (sectorLoad p θ W r t (arcRoot s j)).submatrix (arcCentral j) (arcCentral j)=
      (arcB p θ t j)ᴴ*arcR p θ W r t j*arcB p θ t j:=by
  rw [sectorLoad_gram p θ W r t _ hθ]
  apply Matrix.ext
  intro a b
  simp [arcB,arcR,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_arc_pair_det {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t x y:ℝ) (j:Fin 6) (hl:1<arcLen s j)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    let R:=arcR p θ W r t j
    let l:=arcIndex p j hl 0
    let k:=arcIndex p j hl 1
    let a:=(R l l).re
    let b:=(R k k).re
    let q:=‖R l k‖
    let B:=arcB p θ t j
    let D:=sectorD p θ W r t (arcRoot s j)
    (Matrix.fromBlocks D B (-Bᴴ) (portPair x y)).det=
      D.det*((x:ℂ)*(y:ℂ)+(t:ℂ)^2*((x:ℂ)*(b:ℂ)+(y:ℂ)*(a:ℂ))+
        (t:ℂ)^4*((a:ℂ)*(b:ℂ)-arcSign s j*(q:ℂ)^2)):=by
  dsimp only
  let D:=sectorD p θ W r t (arcRoot s j)
  let B:=arcB p θ t j
  let R:=arcR p θ W r t j
  let l:=arcIndex p j hl 0
  let k:=arcIndex p j hl 1
  let z:=star (arcPhase p θ j hl 0)*unitPhase (R l k)*arcPhase p θ j hl 1
  change (Matrix.fromBlocks D B (-Bᴴ) (portPair x y)).det=
    D.det*((x:ℂ)*(y:ℂ)+(t:ℂ)^2*((x:ℂ)*((R k k).re:ℂ)+(y:ℂ)*((R l l).re:ℂ))+
      (t:ℂ)^4*(((R l l).re:ℂ)*((R k k).re:ℂ)-arcSign s j*(‖R l k‖:ℂ)^2))
  letI:=Matrix.invertibleOfIsUnitDet D ((Matrix.isUnit_iff_isUnit_det _).mp (sector_loaded_unit p θ W r t _ hθ hW hr))
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.neg_mul,Matrix.neg_mul,sub_neg_eq_add]
  change D.det*(portPair x y+Bᴴ*R*B).det=_
  have hg:=sector_gram_restrict p θ W r t j hθ
  change (sectorLoad p θ W r t (arcRoot s j)).submatrix (arcCentral j) (arcCentral j)=Bᴴ*R*B at hg
  have hm:=actual_arcMat p hroot θ W r t j hl hθ hW hr
  dsimp only at hm
  rw [←hg,hm]
  exact congrArg (fun w:ℂ=>D.det*w) (arcMat_minor s j t (R l l).re (R k k).re ‖R l k‖ x y z
    (arc_load_forward p hroot θ W r t j hl hθ).1)
end HuckelArcMinor234
end


-- HuckelPathLoadSupport325
section
open scoped Matrix ComplexConjugate BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212 HuckelRootCentral217
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222 HuckelDependentSchur220
open HuckelArcLoad223 HuckelArcMinor234 HuckelSectorLift306
open HuckelInnerRootPath309 HuckelSectorPathEquiv321 HuckelPathSectorBlocks323 HuckelPathLoadCompare324
namespace HuckelPathLoadSupport325
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def endIndex (s:Fin 3) (j:Fin 6) (a:Fin 2):PathN s j:=
  if a=0 then ⟨0,by simp [PathN,path]⟩ else ⟨(path s j).length-1,Nat.sub_lt (by simp [path]) (by decide)⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_end (s:Fin 3) (j:Fin 6) (a:Fin 2): (path s j).get (endIndex s j a)=arcCentral j a:=by
  fin_cases a
  · exact path_left s j
  · exact path_right s j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem endIndex_inj (s:Fin 3) (j:Fin 6):Function.Injective (endIndex s j):=by
  intro a b h
  apply arcCentral_inj j
  rw [←path_end s j a,←path_end s j b,h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pathB_selector {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (j:Fin 6) (hl:1<arcLen s j) (θ:Vertex→Vertex→ℝ) (t:ℝ):
    pathB p j θ t=arcB p θ t j*selector (endIndex s j):=by
  classical
  ext u k
  rw [Matrix.mul_apply]
  by_cases h:∃ a:Fin 2,endIndex s j a=k
  · obtain ⟨a,rfl⟩:=h
    rw [Finset.sum_eq_single a]
    · simp only [selector,if_true,mul_one,pathB,arcB,Matrix.submatrix_apply,id_eq]
      rw [path_end]
    · intro b _ hba
      have hn:endIndex s j a≠endIndex s j b:=fun he=>hba ((endIndex_inj s j he).symm)
      simp [selector,hn]
    · simp
  · have hn:∀ a:Fin 2,k≠endIndex s j a:=fun a he=>h ⟨a,he.symm⟩
    have hk:∀ a:Fin 2,(path s j).get k≠arcCentral j a:=by
      intro a he;apply hn a;apply (path_nodup s j).injective_get;rw [he,path_end]
    change rowBlock (crossB p θ t) (arcRoot s j) u ((path s j).get k)=_
    rw [rowBlock_off p hroot θ t j hl u _ hk]
    simp [selector,hn]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pathLoad_lift {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (j:Fin 6) (hl:1<arcLen s j)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v):
    pathLoad p j θ W r t=lift (endIndex s j) ((sectorLoad p θ W r t (arcRoot s j)).submatrix (arcCentral j) (arcCentral j)):=by
  rw [sector_gram_restrict p θ W r t j hθ]
  unfold pathLoad lift
  rw [pathB_selector p hroot j hl,Matrix.conjTranspose_mul]
  simp only [HuckelSectorParams224.arcR,Matrix.mul_assoc]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pathLoad_direct {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (j:Fin 6) (hl:arcLen s j=1)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    pathLoad p j θ W r t=0:=by
  have h:pathB p j θ t=0:=by
    ext u k
    change rowBlock (crossB p θ t) (arcRoot s j) u ((path s j).get k)=0
    rw [rowBlock_direct_zero p hroot θ t j hl,Matrix.zero_apply]
  simp [pathLoad,h]
end HuckelPathLoadSupport325
end


-- HuckelSectorPathEdges335
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212 HuckelRootCentral217
open HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219
open HuckelInnerRootPath309 HuckelSectorPathEquiv321 HuckelPathSectorBlocks323
namespace HuckelSectorPathEdges335
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path_edge_root_check:∀ s:Fin 3,∀ j:Fin 6,∀ a b:PathN s j,
    a.val+1=b.val∨b.val+1=a.val→
    root s (arcRoot s j)∈cells (pathVertex s j a)∩cells (pathVertex s j b)∧
    vertexAdjacent (pathVertex s j a) (pathVertex s j b):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem consecutive_edge {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (j:Fin 6) (a b:PathN s j) (h:a.val+1=b.val∨b.val+1=a.val):
    IsEdge (p.part (arcRoot s j)) (pathVertex s j a) (pathVertex s j b):=by
  have Hc:=path_edge_root_check s j a b h
  refine ⟨?_,?_,⟨root s (arcRoot s j),?_,p.root_mem (arcRoot s j)⟩⟩
  · intro he
    have hb:=pathVertex_inj s j he
    rcases h with h|h <;> rw [hb] at h <;> omega
  · simpa only [cells_agree,vertexAdjacent] using Hc.2
  · simpa only [cells_agree] using Hc.1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem consecutive_iff {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (j:Fin 6) (hl:1<arcLen s j) (a b:PathN s j):
    IsEdge (p.part (arcRoot s j)) (pathVertex s j a) (pathVertex s j b)↔a.val+1=b.val∨b.val+1=a.val:=by
  constructor
  · rintro ⟨h1,h2,c,hc,hh⟩
    have hH:IsEdge H (pathVertex s j a) (pathVertex s j b):=
      ⟨h1,h2,c,hc,(p.cover c).mpr ⟨arcRoot s j,hh⟩⟩
    exact (path_adjacency s j a b hl).mp ((central_isEdge s H hroot _ _).mp hH)
  · exact consecutive_edge p j a b
end HuckelSectorPathEdges335
end


-- HuckelChainInverse312
section
open scoped Matrix BigOperators ComplexConjugate
open Matrix
namespace HuckelChainInverse312
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def D2 (q:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=!![1,Complex.I*q;Complex.I*q,1]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def Q2 (q:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  ((1+((q:ℂ)^2))⁻¹) • !![1,-Complex.I*q;-Complex.I*q,1]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def D3 (q:ℝ):Matrix (Fin 3) (Fin 3) ℂ:=
  !![1,Complex.I*q,0;Complex.I*q,1,Complex.I*q;0,Complex.I*q,1]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def Q3 (q:ℝ):Matrix (Fin 3) (Fin 3) ℂ:=
  ((1+2*(q:ℂ)^2)⁻¹) •
  !![1+(q:ℂ)^2,-Complex.I*q,-(q:ℂ)^2;
     -Complex.I*q,1,-Complex.I*q;
     -(q:ℂ)^2,-Complex.I*q,1+(q:ℂ)^2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem inverse_unique {n:Type*} [Fintype n] [DecidableEq n] (D R:Matrix n n ℂ)
    (h:D*R=1):D⁻¹=R:=by
  have hd:D.det*R.det=1:=by rw [←Matrix.det_mul,h,Matrix.det_one]
  have hD:IsUnit D.det:=isUnit_iff_ne_zero.mpr (by
    intro he
    rw [he,zero_mul] at hd
    norm_num at hd)
  calc
    _=D⁻¹*1:=by simp
    _=D⁻¹*(D*R):=by rw [h]
    _=R:=Matrix.nonsing_inv_mul_cancel_left _ _ hD
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_inv (q:ℝ):(D2 q)⁻¹=Q2 q:=by
  apply inverse_unique
  have hd:(1+(q:ℂ)^2)≠0:=by
    exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D2,Q2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [hd] <;> ring_nf <;> simp [Complex.I_sq] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_inv (q:ℝ):(D3 q)⁻¹=Q3 q:=by
  apply inverse_unique
  have hd:(1+2*(q:ℂ)^2)≠0:=by
    exact_mod_cast (show (1+2*q^2:ℝ)≠0 by positivity)
  have hd':1+(q:ℂ)^2*2≠0:=by simpa only [mul_comm] using hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D3,Q3,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [hd] <;> ring_nf <;> simp [Complex.I_sq] <;> field_simp [hd'] <;> (first | ac_rfl | ring)
variable {k:Type*} [Fintype k] [DecidableEq k]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def coupling (e:Fin 2→k) (a:Fin 2→ℂ):Matrix (Fin 2) k ℂ:=fun i j=>if j=e i then a i else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem coupling_mul (e:Fin 2→k) (a:Fin 2→ℂ) (R:Matrix k k ℂ) (i:Fin 2) (j:k):
    (coupling e a*R) i j=a i*R (e i) j:=by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · simp [coupling]
  · intro k _ h
    simp [coupling,h]
  · simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem correction_entry (e:Fin 2→k) (a:Fin 2→ℂ) (R:Matrix k k ℂ) (i j:Fin 2):
    (coupling e a*R*(coupling e a)ᴴ) i j=a i*R (e i) (e j)*star (a j):=by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [coupling_mul,Matrix.conjTranspose_apply]
    simp [coupling]
  · intro k _ h
    simp [Matrix.conjTranspose_apply,coupling,h]
  · simp
end HuckelChainInverse312
end


-- HuckelPathPhase236
section
namespace HuckelPathPhase236
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem unit_inv_star (z:ℂ) (hz:‖z‖=1):z⁻¹=star z:=by
  have hn:z≠0:=by intro h;rw [h,norm_zero] at hz;norm_num at hz
  have h:star z*z=1:=by
    have hh:=Complex.normSq_eq_conj_mul_self (z:=z)
    rw [Complex.normSq_eq_norm_sq,hz] at hh
    simpa [Complex.star_def] using hh.symm
  apply (mul_right_cancel₀ hn)
  rw [inv_mul_cancel₀ hn,h]
end HuckelPathPhase236
end


-- HuckelLoadRotate308
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Matrix HuckelSectorLift306 HuckelPathPhase236
namespace HuckelLoadRotate308
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Load:=Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def phaseDiag (ζ:ℂ):Load:=Matrix.diagonal (![1,ζ]:Fin 2→ℂ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def rotate (ζ:ℂ) (S:Load):Load:=(phaseDiag ζ)ᴴ*S*phaseDiag ζ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def data (d:ℝ) (S:Load):ℝ×ℝ×ℝ×ℝ:=(d,(S 0 0).re,(S 1 1).re,‖S 0 1‖)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem phase_mul (ζ:ℂ) (h:‖ζ‖=1):star ζ*ζ=1:=by
  rw [←unit_inv_star ζ h,inv_mul_cancel₀]
  intro he
  rw [he,norm_zero] at h
  norm_num at h
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_apply (ζ:ℂ) (S:Load) (i j:Fin 2):
    rotate ζ S i j=star (![1,ζ]:Fin 2→ℂ) i*S i j*(![1,ζ]:Fin 2→ℂ) j:=by
  unfold rotate phaseDiag
  rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_data (ζ:ℂ) (h:‖ζ‖=1) (d:ℝ) (S:Load):data d (rotate ζ S)=data d S:=by
  have hd:star ζ*S 1 1*ζ=S 1 1:=by
    calc
      _=(star ζ*ζ)*S 1 1:=by (first | ac_rfl | ring)
      _=_:=by rw [phase_mul ζ h,one_mul]
  have h00:rotate ζ S 0 0=S 0 0:=by rw [rotate_apply];change star (1:ℂ)*S 0 0*1=S 0 0;simp
  have h11:rotate ζ S 1 1=S 1 1:=by rw [rotate_apply];exact hd
  have h01:rotate ζ S 0 1=S 0 1*ζ:=by rw [rotate_apply];change star (1:ℂ)*S 0 1*ζ=S 0 1*ζ;simp
  unfold data
  rw [h00,h11,h01,norm_mul,h,mul_one]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem phase_unitary (ζ:ℂ) (h:‖ζ‖=1):(phaseDiag ζ)ᴴ*phaseDiag ζ=1:=by
  unfold phaseDiag
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · change star (1:ℂ)*1=1;simp
  · exact phase_mul ζ h
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_det (ζ:ℂ) (h:‖ζ‖=1) (S:Load):(rotate ζ S).det=S.det:=by
  unfold rotate
  rw [Matrix.det_mul,Matrix.det_mul]
  have hd:(phaseDiag ζ)ᴴ.det*(phaseDiag ζ).det=1:=by
    rw [←Matrix.det_mul,phase_unitary ζ h,Matrix.det_one]
  calc
    _=((phaseDiag ζ)ᴴ.det*(phaseDiag ζ).det)*S.det:=by (first | ac_rfl | ring)
    _=_:=by rw [hd,one_mul]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_add (ζ:ℂ) (S T:Load):rotate ζ (S+T)=rotate ζ S+rotate ζ T:=by
  unfold rotate
  rw [mul_add,add_mul]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_one (ζ:ℂ) (h:‖ζ‖=1):rotate ζ 1=1:=by
  unfold rotate
  rw [mul_one,phase_unitary ζ h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_valid (ζ:ℂ) (c:Fin 2→ℂ) (S:Load) (h:valid c S):valid c (rotate ζ S):=by
  obtain ⟨ha,hp⟩:=h
  refine ⟨?_,?_⟩
  · have he:rotate ζ S+(rotate ζ S)ᴴ=rotate ζ (S+Sᴴ):=by
      unfold rotate
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    rw [he]
    exact ha.conjTranspose_mul_mul_same (phaseDiag ζ)
  · have h1:Matrix.diagonal c*(phaseDiag ζ)ᴴ=(phaseDiag ζ)ᴴ*Matrix.diagonal c:=by
      unfold phaseDiag
      rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      congr 1
      funext i;exact mul_comm _ _
    have h2:phaseDiag ζ*Matrix.diagonal c=Matrix.diagonal c*phaseDiag ζ:=by
      unfold phaseDiag
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      congr 1
      funext i;exact mul_comm _ _
    unfold rotate
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _=(Matrix.diagonal c*(phaseDiag ζ)ᴴ)*S*(phaseDiag ζ*Matrix.diagonal c):=by simp only [Matrix.mul_assoc]
      _=(phaseDiag ζ)ᴴ*(Matrix.diagonal c*S*Matrix.diagonal c)*phaseDiag ζ:=by rw [h1,h2];simp only [Matrix.mul_assoc]
      _=_:=by rw [hp,Matrix.mul_assoc]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rotate_inv (ζ:ℂ) (h:‖ζ‖=1) (S:Load):rotate ζ (rotate (star ζ) S)=S:=by
  have hp:=phase_mul ζ h
  ext i j
  fin_cases i <;> fin_cases j <;> rw [rotate_apply,rotate_apply]
  · change star (1:ℂ)*(star (1:ℂ)*S 0 0*1)*1=S 0 0
    simp
  · change star (1:ℂ)*(star (1:ℂ)*S 0 1*star ζ)*ζ=S 0 1
    simp only [star_one,one_mul]
    calc
      _=(star ζ*ζ)*S 0 1:=by (first | ac_rfl | ring)
      _=_:=by rw [hp,one_mul]
  · change star ζ*(star (star ζ)*S 1 0*1)*1=S 1 0
    rw [star_star]
    calc
      _=(star ζ*ζ)*S 1 0:=by (first | ac_rfl | ring)
      _=_:=by rw [hp,one_mul]
  · change star ζ*(star (star ζ)*S 1 1*star ζ)*ζ=S 1 1
    rw [star_star]
    calc
      _=((star ζ*ζ)*(star ζ*ζ))*S 1 1:=by (first | ac_rfl | ring)
      _=_:=by rw [hp];(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem aligned_replacement (ζ:ℂ) (h:‖ζ‖=1) (c:Fin 2→ℂ)
    (d:ℝ) (U T:Load) (hU:valid c U):
    ∃ R:Load,valid c R ∧ data d R=data d U ∧ (1+R+T).det=(1+U+rotate ζ T).det:=by
  let R:=rotate (star ζ) U
  refine ⟨R,rotate_valid _ _ _ hU,rotate_data _ (by simpa using h) _ _,?_⟩
  calc
    _=(rotate ζ (1+R+T)).det:=(rotate_det ζ h _).symm
    _=_:=by rw [rotate_add,rotate_add,rotate_one ζ h,show rotate ζ R=U from rotate_inv ζ h U]
end HuckelLoadRotate308
end


-- HuckelChainCorrection316
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Matrix HuckelChainInverse312 HuckelLoadRotate308
namespace HuckelChainCorrection316
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma star_real (x:ℝ):star (x:ℂ)=(x:ℂ):=by simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def amps (x y:ℝ) (z:ℂ):Fin 2→ℂ:=![Complex.I*x*z,Complex.I*y]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def gram (x y:ℝ) (z:ℂ):Load:=!![(x:ℂ)^2,(x:ℂ)*(y:ℂ)*z;(x:ℂ)*(y:ℂ)*star z,(y:ℂ)^2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem amps_gram (x y:ℝ) (z:ℂ) (hz:‖z‖=1) (i j:Fin 2):
    amps x y z i*star (amps x y z j)=gram x y z i j:=by
  have hI:Complex.I*star Complex.I=1:=by simp [Complex.star_def,Complex.I_mul_I]
  have hZ:z*star z=1:=by rw [mul_comm,phase_mul z hz]
  fin_cases i <;> fin_cases j
  · change (Complex.I*(x:ℂ)*z)*star (Complex.I*(x:ℂ)*z)=(x:ℂ)^2
    rw [star_mul,star_mul,star_real]
    calc
      _=(Complex.I*star Complex.I)*(z*star z)*(x:ℂ)^2:=by (first | ac_rfl | ring)
      _=_:=by rw [hI,hZ];(first | ac_rfl | ring)
  · change (Complex.I*(x:ℂ)*z)*star (Complex.I*(y:ℂ))=(x:ℂ)*(y:ℂ)*z
    rw [star_mul,star_real]
    calc
      _=(Complex.I*star Complex.I)*(x:ℂ)*(y:ℂ)*z:=by (first | ac_rfl | ring)
      _=_:=by rw [hI,one_mul]
  · change (Complex.I*(y:ℂ))*star (Complex.I*(x:ℂ)*z)=(x:ℂ)*(y:ℂ)*star z
    rw [star_mul,star_mul,star_real]
    calc
      _=(Complex.I*star Complex.I)*(x:ℂ)*(y:ℂ)*star z:=by (first | ac_rfl | ring)
      _=_:=by rw [hI,one_mul]
  · change (Complex.I*(y:ℂ))*star (Complex.I*(y:ℂ))=(y:ℂ)^2
    rw [star_mul,star_real]
    calc
      _=(Complex.I*star Complex.I)*(y:ℂ)^2:=by (first | ac_rfl | ring)
      _=_:=by rw [hI,one_mul]
variable {k:Type*} [Fintype k] [DecidableEq k]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def correction (e:Fin 2→k) (R:Matrix k k ℂ) (x y:ℝ) (z:ℂ):Load:=
  coupling e (amps x y z)*R*(coupling e (amps x y z))ᴴ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem correction_gram (e:Fin 2→k) (R:Matrix k k ℂ) (x y:ℝ) (z:ℂ) (hz:‖z‖=1) (i j:Fin 2):
    correction e R x y z i j=R (e i) (e j)*gram x y z i j:=by
  unfold correction
  rw [correction_entry,←amps_gram x y z hz i j]
  (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def e1:Fin 2→Fin 1:=fun _=>0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def e2:Fin 2→Fin 2:=id
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def e3:Fin 2→Fin 3:=![0,2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem length2 (x y:ℝ) (z:ℂ) (hz:‖z‖=1):
    correction e1 1 x y z=gram x y z:=by
  ext i j
  rw [correction_gram _ _ _ _ _ hz]
  simp [e1,Matrix.one_apply]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem length3 (q x y:ℝ) (z:ℂ) (hz:‖z‖=1):
    correction e2 ((D2 q)⁻¹) x y z=
      !![((x:ℂ)^2)/(1+(q:ℂ)^2),-Complex.I*(q:ℂ)*(x:ℂ)*(y:ℂ)*z/(1+(q:ℂ)^2);
         -Complex.I*(q:ℂ)*(x:ℂ)*(y:ℂ)*star z/(1+(q:ℂ)^2),((y:ℂ)^2)/(1+(q:ℂ)^2)]:=by
  rw [D2_inv]
  ext i j
  rw [correction_gram _ _ _ _ _ hz]
  fin_cases i <;> fin_cases j <;> simp [e2,Q2,gram,smul_eq_mul] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem length4 (q x y:ℝ) (z:ℂ) (hz:‖z‖=1):
    correction e3 ((D3 q)⁻¹) x y z=
      !![(1+(q:ℂ)^2)*(x:ℂ)^2/(1+2*(q:ℂ)^2),-(q:ℂ)^2*(x:ℂ)*(y:ℂ)*z/(1+2*(q:ℂ)^2);
         -(q:ℂ)^2*(x:ℂ)*(y:ℂ)*star z/(1+2*(q:ℂ)^2),(1+(q:ℂ)^2)*(y:ℂ)^2/(1+2*(q:ℂ)^2)]:=by
  rw [D3_inv]
  ext i j
  rw [correction_gram _ _ _ _ _ hz]
  fin_cases i <;> fin_cases j <;> simp [e3,Q3,gram,smul_eq_mul] <;> (first | ac_rfl | ring)
end HuckelChainCorrection316
end


-- HuckelPathChainModel329
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelLoadRotate308 HuckelChainCorrection316 HuckelChainInverse312 HuckelSectorLift306 HuckelPathPhaseRealize322
namespace HuckelPathChainModel329
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def ends (k:ℕ) (a:Fin 2):Fin (k+2):=if a=0 then 0 else ⟨k+1,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def splitMap (k:ℕ):Fin 2⊕Fin k→Fin (k+2):=
  Sum.elim (ends k) (fun i=>⟨i.val+1,by omega⟩)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem split_bijective (k:ℕ):Function.Bijective (splitMap k):=by
  constructor
  · intro u v h
    have hh:=congrArg Fin.val h
    rcases u with a|a <;> rcases v with b|b
    · fin_cases a <;> fin_cases b <;> simp [splitMap,ends] at hh ⊢ <;> omega
    · fin_cases a <;> simp [splitMap,ends] at hh <;> omega
    · fin_cases b <;> simp [splitMap,ends] at hh <;> omega
    · have he:a=b:=Fin.ext (by simpa [splitMap] using hh)
      rw [he]
  · intro i
    by_cases h:i.val=0
    · exact ⟨.inl 0,Fin.ext (by simpa [splitMap,ends] using h.symm)⟩
    · by_cases h':i.val=k+1
      · exact ⟨.inl 1,Fin.ext (by simpa [splitMap,ends] using h'.symm)⟩
      · exact ⟨.inr ⟨i.val-1,by omega⟩,Fin.ext (by simp [splitMap];omega)⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def split (k:ℕ):Fin 2⊕Fin k≃Fin (k+2):=Equiv.ofBijective _ (split_bijective k)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem split_inl (k:ℕ) (a:Fin 2):split k (.inl a)=ends k a:=rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem split_inr (k:ℕ) (a:Fin k):split k (.inr a)=⟨a.val+1,by omega⟩:=rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def portDiag (d e:ℝ):Load:=Matrix.diagonal (![1+(d:ℂ),1+(e:ℂ)])
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def blockModel {k:ℕ} (e:Fin 2→Fin k) (D:Matrix (Fin k) (Fin k) ℂ)
    (d f x y:ℝ) (z:ℂ):Matrix (Fin 2⊕Fin k) (Fin 2⊕Fin k) ℂ:=
  let B:=coupling e (amps x y z)
  Matrix.fromBlocks (portDiag d f) B (-Bᴴ) D
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def chainModel {k:ℕ} (e:Fin 2→Fin k) (D:Matrix (Fin k) (Fin k) ℂ)
    (d f x y:ℝ) (z:ℂ):Matrix (Fin (k+2)) (Fin (k+2)) ℂ:=
  (blockModel e D d f x y z).submatrix (split k).symm (split k).symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_reindex (k:ℕ) (S:Load):
    (lift (ends k) S).submatrix (split k) (split k)=
      Matrix.fromBlocks S (0:Matrix (Fin 2) (Fin k) ℂ) 0 0:=by
  ext i j
  rcases i with a|a <;> rcases j with b|b
  · change (lift (ends k) S) (ends k a) (ends k b)=S a b
    have he (a b:Fin 2):ends k a=ends k b↔a=b:=by
      constructor
      · intro h;exact Sum.inl.inj ((split k).injective h)
      · intro h;rw [h]
    simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,he,Fin.sum_univ_two]
  · have hn (b':Fin 2):split k (.inr b)≠ends k b':=by rw [←split_inl];simp
    simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,hn]
  · have hn (a':Fin 2):split k (.inr a)≠ends k a':=by rw [←split_inl];simp
    simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,hn]
  · have hn (a':Fin 2):split k (.inr a)≠ends k a':=by rw [←split_inl];simp
    simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,hn]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chain_det {k:ℕ} (e:Fin 2→Fin k) (D:Matrix (Fin k) (Fin k) ℂ)
    (hD:IsUnit D) (d f x y:ℝ) (z:ℂ) (S:Load):
    (chainModel e D d f x y z+lift (ends k) S).det=
      D.det*(portDiag d f+S+correction e D⁻¹ x y z).det:=by
  let B:=coupling e (amps x y z)
  have he:(chainModel e D d f x y z+lift (ends k) S).submatrix (split k) (split k)=
      Matrix.fromBlocks (portDiag d f+S) B (-Bᴴ) D:=by
    change (chainModel e D d f x y z).submatrix (split k) (split k)+(lift (ends k) S).submatrix (split k) (split k)=_
    rw [lift_reindex]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [chainModel,blockModel,B,Matrix.submatrix_apply,Matrix.add_apply]
  rw [←Matrix.det_submatrix_equiv_self (split k) _,he]
  letI:=Matrix.invertibleOfIsUnitDet D ((Matrix.isUnit_iff_isUnit_det D).mp hD)
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,Matrix.mul_neg,sub_neg_eq_add]
  simp only [correction,B,mul_comm]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem free_apply {k:ℕ} (e:Fin 2→Fin k) (D:Matrix (Fin k) (Fin k) ℂ)
    (hD:phaseFree D=D) (d f x y:ℝ) (hx:0≤ x) (hy:0≤ y) (z:ℂ) (hz:‖z‖=1):
    phaseFree (chainModel e D d f x y z)=chainModel e D d f x y 1:=by
  classical
  ext i j
  obtain ⟨i,rfl⟩:=(split k).surjective i
  obtain ⟨j,rfl⟩:=(split k).surjective j
  simp only [phaseFree,chainModel,Matrix.submatrix_apply,Equiv.symm_apply_apply,(split k).injective.eq_iff]
  rcases i with i|i <;> rcases j with j|j
  · by_cases h:i=j
    · subst j;simp [blockModel]
    · simp [blockModel,portDiag,h]
  · simp only [Sum.inl_ne_inr,if_false,blockModel,Matrix.fromBlocks_apply₁₂]
    by_cases h:j=e i
    · fin_cases i <;> simp [coupling,amps,h,norm_mul,hz,Real.norm_of_nonneg hx,Real.norm_of_nonneg hy]
    · simp [coupling,h]
  · simp only [Sum.inr_ne_inl,if_false,blockModel,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply,Matrix.conjTranspose_apply,norm_neg,norm_star]
    by_cases h:i=e j
    · fin_cases j <;> simp [coupling,amps,h,norm_mul,hz,Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> (first | ac_rfl | ring)
    · simp [coupling,h]
  · have hh:=congrArg (fun A:Matrix (Fin k) (Fin k) ℂ=>A i j) hD
    simpa only [phaseFree,Sum.inr.injEq,blockModel,Matrix.fromBlocks_apply₂₂] using hh
end HuckelPathChainModel329
end


-- HuckelPathChainValid330
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelPathChainModel329 HuckelChainInverse312 HuckelChainCorrection316 HuckelPathPhaseRealize322
namespace HuckelPathChainValid330
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def innerEnds (k:ℕ) (hk:0<k) (a:Fin 2):Fin k:=if a=0 then ⟨0,hk⟩ else ⟨k-1,Nat.sub_lt hk (by decide)⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem innerEnds_1 (hk:0<1):innerEnds 1 hk=e1:=by funext i;fin_cases i <;>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem innerEnds_2 (hk:0<2):innerEnds 2 hk=e2:=by funext i;fin_cases i <;>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem innerEnds_3 (hk:0<3):innerEnds 3 hk=e3:=by funext i;fin_cases i <;>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem valid_diag {k:ℕ} (e:Fin 2→Fin k) (D:Matrix (Fin k) (Fin k) ℂ)
    (hD:∀ i,1≤(D i i).re ∧ (D i i).im=0) (d f x y:ℝ) (hd:0≤ d) (hf:0≤ f) (z:ℂ):
    ∀ i,1≤(chainModel e D d f x y z i i).re∧(chainModel e D d f x y z i i).im=0:=by
  intro i
  obtain ⟨i,rfl⟩:=(split k).surjective i
  simp only [chainModel,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i
  · fin_cases i <;> simp [blockModel,portDiag] <;> linarith
  · simpa [blockModel] using hD i
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem valid_skew {k:ℕ} (e:Fin 2→Fin k) (D:Matrix (Fin k) (Fin k) ℂ)
    (hD:∀ i j,i≠j→D j i= -star (D i j)) (d f x y:ℝ) (z:ℂ):
    ∀ i j,i≠j→chainModel e D d f x y z j i= -star (chainModel e D d f x y z i j):=by
  intro i j h
  obtain ⟨i,rfl⟩:=(split k).surjective i
  obtain ⟨j,rfl⟩:=(split k).surjective j
  simp only [(split k).injective.ne_iff] at h
  simp only [chainModel,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · have hn:i≠j:=fun he=>h (congrArg Sum.inl he)
    simp [blockModel,portDiag,hn,Ne.symm hn]
  · simp [blockModel,Matrix.conjTranspose_apply]
  · simp [blockModel,Matrix.conjTranspose_apply]
  · exact hD i j (fun he=>h (congrArg Sum.inr he))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem support {k:ℕ} (hk:0<k) (D:Matrix (Fin k) (Fin k) ℂ)
    (hD:∀ i j,i≠j→¬(i.val+1=j.val∨j.val+1=i.val)→D i j=0)
    (d f x y:ℝ) (z:ℂ):
    ∀ i j,i≠j→¬(i.val+1=j.val∨j.val+1=i.val)→chainModel (innerEnds k hk) D d f x y z i j=0:=by
  intro i j h hn
  obtain ⟨i,rfl⟩:=(split k).surjective i
  obtain ⟨j,rfl⟩:=(split k).surjective j
  simp only [(split k).injective.ne_iff] at h
  simp only [chainModel,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · have hi:i≠j:=fun he=>h (congrArg Sum.inl he)
    simp [blockModel,portDiag,hi]
  · have hj:j≠innerEnds k hk i:=by
      intro he;subst j;apply hn
      rw [split_inl,split_inr]
      fin_cases i <;> simp [ends,innerEnds] <;> omega
    simp [blockModel,coupling,hj]
  · have hi:i≠innerEnds k hk j:=by
      intro he;subst i;apply hn
      rw [split_inl,split_inr]
      fin_cases j <;> simp [ends,innerEnds] <;> omega
    simp [blockModel,coupling,hi,Matrix.conjTranspose_apply]
  · have hh:i≠j:=fun he=>h (congrArg Sum.inr he)
    have hn':¬(i.val+1=j.val∨j.val+1=i.val):=by
      intro he;apply hn;rw [split_inr,split_inr];simp;omega
    exact hD i j hh hn'
end HuckelPathChainValid330
end


-- HuckelActualChainCompare343
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelInnerRootPath309 HuckelSectorPathEquiv321 HuckelSafeSectorUpdate317 HuckelPathSectorBlocks323 HuckelPathLoadCompare324 HuckelPathLoadSupport325
open HuckelArcLoad223 HuckelFourSchur222 HuckelSectorLift306 HuckelLoadRotate308 HuckelChainInverse312 HuckelChainCorrection316 HuckelPathChainModel329 HuckelPathChainValid330 HuckelPathPhaseRealize322
namespace HuckelActualChainCompare343
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_equiv {n m:Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e:m≃n) (f:Fin 2→n) (S:Load):
    (lift f S).submatrix e e=lift (e.symm∘f) S:=by
  ext a b
  simp [lift,selector,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.conjTranspose_apply,Equiv.apply_eq_iff_eq_symm_apply]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem free_reindex {n m:ℕ} (e:Fin m≃Fin n) (M:Matrix (Fin n) (Fin n) ℂ):
    phaseFree (M.submatrix e e)=(phaseFree M).submatrix e e:=by
  ext i j
  by_cases h:i=j
  · subst j;simp [phaseFree,Matrix.submatrix_apply]
  · have he:e i≠e j:=fun hj=>h (e.injective hj)
    simp [phaseFree,Matrix.submatrix_apply,h,he]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def sectorPairLoad {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):Load:=
  (sectorLoad p θ W r t (arcRoot s j)).submatrix (arcCentral j) (arcCentral j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_chain {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (hg:Good (p.part (arcRoot s j)))
    (θ W W':Vertex→Vertex→ℝ) (r r':Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hW':∀ u v,W' v u=W' u v)
    (hn:∀ u v,0≤ W u v) (hle:∀ u v,W u v≤ W' u v)
    (hr:∀ u,1≤ r u) (hrle:∀ u,r u≤ r' u)
    (hp:coreProtected (p.part (arcRoot s j)) W r)
    (hp':coreProtected (p.part (arcRoot s j)) W' r')
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1)
    (hc':∀ k:CentralIndex,∀ v:Vertex,W' (central s k) v=1∧W' v (central s k)=1)
    (ht:0<t) (hl:1<arcLen s j)
    (k:ℕ) (hk:0<k) (hlen:k+2=(path s j).length)
    (D:Matrix (Fin k) (Fin k) ℂ)
    (hDdiag:∀ i,1≤(D i i).re∧(D i i).im=0)
    (hDskew:∀ i j,i≠j→D j i= -star (D i j))
    (hDsupport:∀ i j,i≠j→¬(i.val+1=j.val∨j.val+1=i.val)→D i j=0)
    (hDfree:phaseFree D=D) (hDunit:IsUnit D) (hDpos:0<D.det.re) (hDim:D.det.im=0)
    (d f x y:ℝ) (hd:0≤ d) (hf:0≤ f) (hx:0≤ x) (hy:0≤ y)
    (z:ℂ) (hz:‖z‖=1):
    (sectorD p θ W r t (arcRoot s j)).det.re*
      (portDiag d f+sectorPairLoad p j θ W r t+correction (innerEnds k hk) D⁻¹ x y z).det.re ≤
    (sectorD p (fun _ _=>0) W' r' t (arcRoot s j)).det.re*
      (portDiag d f+sectorPairLoad p j (fun _ _=>0) W' r' t+correction (innerEnds k hk) D⁻¹ x y 1).det.re:=by
  classical
  let e:Fin (k+2)≃PathN s j:=finCongr hlen
  let C:=chainModel (innerEnds k hk) D d f x y z
  let C0:=chainModel (innerEnds k hk) D d f x y 1
  let M:=C.submatrix e.symm e.symm
  have hdM:∀ i,1≤(M i i).re∧(M i i).im=0:=fun i=>valid_diag _ D hDdiag d f x y hd hf z (e.symm i)
  have hsM:∀ i l,i≠l→M l i= -star (M i l):=fun i l h=>valid_skew _ _ hDskew d f x y z _ _ (fun he=>h (e.symm.injective he))
  have hzM:∀ i l,i≠l→¬OMA.S_benzenoid_zero_flux_minimises_huckel_energy.IsEdge (p.part (arcRoot s j)) (pathVertex s j i) (pathVertex s j l)→M i l=0:=by
    intro i l hi hn'
    apply support hk D hDsupport d f x y z _ _ (fun h=>hi (e.symm.injective h))
    intro h
    apply hn'
    apply (HuckelSectorPathEdges335.consecutive_iff p hroot j hl i l).mpr
    simpa [e] using h
  have hcomp:=compare p j hroot hports hg θ W W' r r' t hθ hW hW' hn hle hr hrle hp hp' hc hc' ht M hdM hsM hzM
  have hend: e.symm∘endIndex s j=ends k:=by
    funext a
    fin_cases a <;> apply Fin.ext <;> simp [e,endIndex,ends,←hlen]
  have hreindex (T:Load):(lift (endIndex s j) T).submatrix e e=lift (ends k) T:=by rw [lift_equiv,hend]
  have hM0:phaseFree M=C0.submatrix e.symm e.symm:=by
    unfold M C C0
    rw [free_reindex,free_apply _ _ hDfree d f x y hx hy z hz]
  have det_eq (B:Matrix (Fin (k+2)) (Fin (k+2)) ℂ) (T:Load):
      ((B.submatrix e.symm e.symm)+lift (endIndex s j) T).det=(B+lift (ends k) T).det:=by
    rw [←Matrix.det_submatrix_equiv_self e]
    have he:((B.submatrix e.symm e.symm)+lift (endIndex s j) T).submatrix e e=B+lift (ends k) T:=by
      change (B.submatrix e.symm e.symm).submatrix e e+(lift (endIndex s j) T).submatrix e e=_
      rw [hreindex]
      congr 1
    rw [he]
  rw [hM0,pathLoad_lift p hroot j hl θ W r t hθ,pathLoad_lift p hroot j hl (fun _ _=>0) W' r' t (by simp)] at hcomp
  change (sectorD p θ W r t _).det.re*(C.submatrix e.symm e.symm+lift (endIndex s j) (sectorPairLoad p j θ W r t)).det.re≤
    (sectorD p (fun _ _=>0) W' r' t _).det.re*(C0.submatrix e.symm e.symm+lift (endIndex s j) (sectorPairLoad p j (fun _ _=>0) W' r' t)).det.re at hcomp
  rw [det_eq,det_eq] at hcomp
  unfold C C0 at hcomp
  rw [chain_det _ _ hDunit,chain_det _ _ hDunit,Complex.mul_re,Complex.mul_re,hDim,zero_mul,sub_zero,zero_mul,sub_zero,←mul_assoc,←mul_assoc] at hcomp
  apply le_of_mul_le_mul_left _ hDpos
  simpa only [mul_comm D.det.re,mul_assoc] using hcomp
end HuckelActualChainCompare343
end


-- HuckelLoadForm314
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators
open Matrix HuckelLoadRotate308 HuckelSectorLift306 HuckelOutsideParity264 HuckelArcNormal226
namespace HuckelLoadForm314
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma star_real (x:ℝ):star (x:ℂ)=(x:ℂ):=by simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def model (a b r:ℝ) (σ ζ:ℂ):Load:=
  !![(a:ℂ),(r:ℂ)*ζ;σ*(r:ℂ)*star ζ,(b:ℂ)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem load_diag (T:Load) (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1)
    (h:valid c T) (i:Fin 2):0≤(T i i).re ∧ (T i i).im=0:=by
  have hh:=Complex.le_def.mp (parity_diag_nonneg T c hc h.2 h.1 i)
  simpa [eq_comm] using hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem load_reverse (T:Load) (c:Fin 2→ℂ) (σ:ℂ)
    (hσ:c 0*c 1=σ) (hr:star σ=σ) (h:valid c T):
    T 1 0=σ*star (T 0 1):=by
  have hh:=congrArg (fun M:Load=>M 0 1) h.2
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply] at hh
  have he:star (T 1 0)=σ*T 0 1:=by
    rw [←hh,←hσ];(first | ac_rfl | ring)
  have hk:=congrArg star he
  simpa only [star_star,star_mul,hr,mul_comm] using hk
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem model_of_valid (T:Load) (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1)
    (σ:ℂ) (hs:c 0*c 1=σ) (hr:star σ=σ) (h:valid c T):
    T=model (T 0 0).re (T 1 1).re ‖T 0 1‖ σ (unitPhase (T 0 1)):=by
  have ha:=load_diag T c hc h 0
  have hb:=load_diag T c hc h 1
  have h00:T 0 0=((T 0 0).re:ℂ):=Complex.ext (by simp) (by simpa using ha.2)
  have h11:T 1 1=((T 1 1).re:ℂ):=Complex.ext (by simp) (by simpa using hb.2)
  have h01:=norm_unitPhase (T 0 1)
  have h10:=load_reverse T c σ hs hr h
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01.symm
  · change T 1 0=σ*(‖T 0 1‖:ℂ)*star (unitPhase (T 0 1))
    calc
      _=σ*star (T 0 1):=h10
      _=σ*star ((‖T 0 1‖:ℂ)*unitPhase (T 0 1)):=congrArg (fun w:ℂ=>σ*star w) h01.symm
      _=_:=by rw [star_mul,star_real];(first | ac_rfl | ring)
  · exact h11
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem psd_product (T:Load) (h:T.PosSemidef):
    ‖T 0 1‖^2≤(T 0 0).re*(T 1 1).re:=by
  have h0:=Complex.le_def.mp (h.diag_nonneg (i:=0))
  have h1:=Complex.le_def.mp (h.diag_nonneg (i:=1))
  have h10:T 1 0=star (T 0 1):=by
    have he:=congrArg (fun M:Load=>M 0 1) h.isHermitian.eq
    simpa [Matrix.conjTranspose_apply,eq_comm] using congrArg star he
  have hd:0≤ T.det:=h.det_nonneg
  rw [Matrix.det_fin_two,h10] at hd
  have hh:0≤(T 0 0*T 1 1-T 0 1*star (T 0 1)).re:=(Complex.le_def.mp hd).1
  rw [Complex.sub_re,Complex.mul_re,Complex.mul_re,←h0.2,←h1.2,Complex.star_def] at hh
  simp only [Complex.zero_im,zero_mul,sub_zero,Complex.conj_re,Complex.conj_im] at hh
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  nlinarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem aligned_model (T:Load) (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1)
    (σ p:ℂ) (hs:c 0*c 1=σ) (hr:star σ=σ) (hp:‖p‖=1) (h:valid c T):
    ∃ η:ℂ,‖η‖=1 ∧ rotate η T=model (T 0 0).re (T 1 1).re ‖T 0 1‖ σ p:=by
  let ζ:=unitPhase (T 0 1)
  let η:=star ζ*p
  have hz:‖ζ‖=1:=unitPhase_norm _
  have hη:‖η‖=1:=by simp [η,norm_mul,hz,hp]
  have he:ζ*η=p:=by unfold η;rw [←mul_assoc,mul_comm ζ (star ζ),phase_mul ζ hz,one_mul]
  have hT:=model_of_valid T c hc σ hs hr h
  refine ⟨η,hη,?_⟩
  have h00:(rotate η T) 0 0=T 0 0:=by rw [rotate_apply];change star (1:ℂ)*T 0 0*1=T 0 0;simp
  have h11:(rotate η T) 1 1=T 1 1:=by
    rw [rotate_apply]
    change star η*T 1 1*η=T 1 1
    calc
      _=(star η*η)*T 1 1:=by (first | ac_rfl | ring)
      _=_:=by rw [phase_mul η hη,one_mul]
  have h01:(rotate η T) 0 1=(‖T 0 1‖:ℂ)*p:=by
    rw [rotate_apply]
    change star (1:ℂ)*T 0 1*η=_
    rw [star_one,one_mul]
    calc
      _=((‖T 0 1‖:ℂ)*ζ)*η:=congrArg (fun w:ℂ=>w*η) (norm_unitPhase (T 0 1)).symm
      _=_:=by rw [mul_assoc,he]
  have hR:=rotate_valid η c T h
  have h10:=load_reverse (rotate η T) c σ hs hr hR
  ext i j
  fin_cases i <;> fin_cases j
  · change rotate η T 0 0=((T 0 0).re:ℂ)
    rw [h00];exact Complex.ext (by simp) (by simpa using (load_diag T c hc h 0).2)
  · exact h01
  · change (rotate η T) 1 0=σ*(‖T 0 1‖:ℂ)*star p
    rw [h10,h01,star_mul,star_real] <;> (first | ac_rfl | ring)
  · change rotate η T 1 1=((T 1 1).re:ℂ)
    rw [h11];exact Complex.ext (by simp) (by simpa using (load_diag T c hc h 1).2)
end HuckelLoadForm314
end


-- HuckelFiniteReplace304
section
open scoped BigOperators
namespace HuckelFiniteReplace304
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem replace_all
    (valid:ι→α→Prop) (data:ℝ→α→β)
    (score:(ι→ℝ)→(ι→α)→ℝ)
    (d e:ι→ℝ) (S U:ι→α)
    (hd:∀ i,0 ≤ d i) (he:∀ i,0 ≤ e i) (hv:∀ i,valid i (S i))
    (replace:∀ (i:ι) (a:ι→ℝ) (T:ι→α),
      (∀ j,0 ≤ a j)→(∀ j,valid j (T j))→a i=d i→T i=S i→
      ∃ R:α,valid i R ∧ data (e i) R=data (e i) (U i) ∧
        score a T ≤ score (Function.update a i (e i)) (Function.update T i R)):
    ∃ R:ι→α,(∀ i,valid i (R i)) ∧
      (∀ i,data (e i) (R i)=data (e i) (U i)) ∧ score d S ≤ score e R:=by
  classical
  have H (J:Finset ι):∃ a:ι→ℝ,∃ T:ι→α,
      (∀ i,0 ≤ a i) ∧ (∀ i,valid i (T i)) ∧
      (∀ i∈J,a i=e i ∧ data (a i) (T i)=data (e i) (U i)) ∧
      (∀ i∉J,a i=d i ∧ T i=S i) ∧ score d S ≤ score a T:=by
    induction J using Finset.induction_on with
    | empty=>exact ⟨d,S,hd,hv,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert i J hi ih=>
      obtain ⟨a,T,ha,hT,hJ,hnot,hs⟩:=ih
      obtain ⟨R,hR,hdata,hscore⟩:=replace i a T ha hT (hnot i hi).1 (hnot i hi).2
      let a':=Function.update a i (e i)
      let T':=Function.update T i R
      refine ⟨a',T',?_,?_,?_,?_,hs.trans hscore⟩
      · intro j
        by_cases h:j=i
        · subst j;simpa [a'] using he i
        · simpa [a',Function.update,h] using ha j
      · intro j
        by_cases h:j=i
        · subst j;simpa [T'] using hR
        · simpa [T',Function.update,h] using hT j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ⟨by simp [a'],by simpa [a',T'] using hdata⟩
        · have h:j≠i:=fun h=>hi (h ▸ hj)
          simpa [a',T',Function.update,h] using hJ j hj
      · intro j hj
        have h:j≠i:=fun h=>hj (Finset.mem_insert.mpr (Or.inl h))
        have hn:j∉J:=fun hm=>hj (Finset.mem_insert_of_mem hm)
        simpa [a',T',Function.update,h] using hnot j hn
  obtain ⟨a,T,ha,hT,hJ,_,hs⟩:=H Finset.univ
  have hae:a=e:=funext (fun i=>(hJ i (Finset.mem_univ i)).1)
  subst a
  exact ⟨T,hT,fun i=>(hJ i (Finset.mem_univ i)).2,hs⟩
end HuckelFiniteReplace304
end


-- HuckelAccParity305
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators
open Matrix HuckelAccretive221
namespace HuckelAccParity305
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_real (M J:Matrix n n ℂ) (hJ:J*J=1) (hP:J*M*J=Mᴴ):
    M.det.im=0:=by
  have hdJ:J.det*J.det=1:=by rw [←Matrix.det_mul,hJ,Matrix.det_one]
  have hh:star M.det=M.det:=by
    rw [←Matrix.det_conjTranspose,←hP,Matrix.det_mul,Matrix.det_mul]
    calc
      _=(J.det*J.det)*M.det:=by (first | ac_rfl | ring)
      _=_:=by rw [hdJ,one_mul]
  have he:=congrArg Complex.im hh
  simp [Complex.star_def] at he
  linarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem acc_unit (M:Matrix n n ℂ) (h:(M+Mᴴ-(1+1)).PosSemidef):IsUnit M:=by
  apply unit_of_pos_part
  have hI:(1+1:Matrix n n ℂ).PosDef:=(Matrix.PosDef.one.add_posSemidef Matrix.PosSemidef.one)
  have hh:=hI.add_posSemidef h
  have he:(1+1)+(M+Mᴴ-(1+1))=M+Mᴴ:=by abel
  rwa [he] at hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem interpolate_part (M:Matrix n n ℂ) (a:ℝ):
    (1+a•(M-1))+(1+a•(M-1))ᴴ-(1+1)=a•(M+Mᴴ-(1+1)):=by
  ext i j
  by_cases h:i=j
  · subst j
    simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.real_smul]
    (first | ac_rfl | ring)
  · simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.real_smul,h,Ne.symm h] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem interpolate_parity (M J:Matrix n n ℂ) (hJ:J*J=1) (hP:J*M*J=Mᴴ) (a:ℝ):
    J*(1+a•(M-1))*J=(1+a•(M-1))ᴴ:=by
  calc
    _=J*J+a•(J*M*J-J*J):=by
      rw [mul_add,add_mul,Matrix.mul_one,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,Matrix.mul_one]
    _=1+a•(Mᴴ-1):=by rw [hJ,hP]
    _=_:=by
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
      simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_real_pos (M J:Matrix n n ℂ) (hJ:J*J=1) (hP:J*M*J=Mᴴ)
    (hAcc:(M+Mᴴ-(1+1)).PosSemidef):0<M.det.re:=by
  let B:ℝ→Matrix n n ℂ:=fun x=>1+(max 0 x)•(M-1)
  let f:ℝ→ℝ:=fun x=>(B x).det.re
  have hc:Continuous f:=by unfold f B;fun_prop
  have h0:f 0=1:=by simp [f,B]
  have h1:f 1=M.det.re:=by simp [f,B]
  by_contra hn
  have hleft:f 1≤0:=by rw [h1];exact le_of_not_gt hn
  obtain ⟨u,hu⟩:=intermediate_value_univ₂ (f:=f) (g:=fun _=>0) hc continuous_const hleft (show 0≤ f 0 by rw [h0];norm_num)
  have hAu:(B u+(B u)ᴴ-(1+1)).PosSemidef:=by
    unfold B
    rw [interpolate_part]
    exact hAcc.smul (le_max_left _ _)
  have hPu:J*B u*J=(B u)ᴴ:=interpolate_parity M J hJ hP _
  have hz:(B u).det=0:=Complex.ext (by exact hu) (det_real _ _ hJ hPu)
  have hunit:IsUnit (B u).det:=(Matrix.isUnit_iff_isUnit_det _).mp (acc_unit _ hAu)
  exact hunit.ne_zero hz
end HuckelAccParity305
end


-- HuckelOutsideLift307
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators
open Matrix HuckelSectorLift306 HuckelAccParity305 HuckelOutsideParity264 HuckelOutsideSchur246 HuckelResolventParity210
namespace HuckelOutsideLift307
variable {n m:Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev ends (E:Fin 2⊕m≃n):Fin 2→n:=E∘Sum.inl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev rest (E:Fin 2⊕m≃n):m→n:=E∘Sum.inr
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def A (O:Matrix n n ℂ) (E:Fin 2⊕m≃n):Matrix (Fin 2) (Fin 2) ℂ:=O.submatrix (ends E) (ends E)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def B (O:Matrix n n ℂ) (E:Fin 2⊕m≃n):Matrix (Fin 2) m ℂ:=O.submatrix (ends E) (rest E)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def C (O:Matrix n n ℂ) (E:Fin 2⊕m≃n):Matrix m (Fin 2) ℂ:=O.submatrix (rest E) (ends E)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def D (O:Matrix n n ℂ) (E:Fin 2⊕m≃n):Matrix m m ℂ:=O.submatrix (rest E) (rest E)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def outside (O:Matrix n n ℂ) (E:Fin 2⊕m≃n):Matrix (Fin 2) (Fin 2) ℂ:=
  A O E-1-B O E*(D O E)⁻¹*C O E
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem block_equiv (O:Matrix n n ℂ) (E:Fin 2⊕m≃n):
    O.submatrix E E=Matrix.fromBlocks (A O E) (B O E) (C O E) (D O E):=by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_submatrix (E:Fin 2⊕m≃n) (S:Matrix (Fin 2) (Fin 2) ℂ):
    (lift (ends E) S).submatrix E E=Matrix.fromBlocks S 0 0 (0:Matrix m m ℂ):=by
  have hF (j:Fin 2) (i:Fin 2⊕m):selector (ends E) j (E i)=if i=Sum.inl j then 1 else 0:=by
    unfold selector ends
    simp only [Function.comp_apply,E.injective.eq_iff]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;>
      simp [lift,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hF]
  · fin_cases i <;> simp [lift,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hF]
  · fin_cases j <;> simp [lift,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hF]
  · simp [lift,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hF]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem factor_lift (O:Matrix n n ℂ) (E:Fin 2⊕m≃n) (S:Matrix (Fin 2) (Fin 2) ℂ)
    (hD:IsUnit (D O E)):
    (O+lift (ends E) S).det=(D O E).det*(1+S+outside O E).det:=by
  rw [←Matrix.det_submatrix_equiv_self E (O+lift (ends E) S)]
  have hh:(O+lift (ends E) S).submatrix E E=Matrix.fromBlocks (A O E+S) (B O E) (C O E) (D O E):=by
    change O.submatrix E E+(lift (ends E) S).submatrix E E=_
    rw [block_equiv,lift_submatrix]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.add_apply]
  rw [hh]
  letI:=Matrix.invertibleOfIsUnitDet (D O E) ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  have he:A O E+S-B O E*(D O E)⁻¹*C O E=1+S+outside O E:=by unfold outside;abel
  rw [he] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sub_acc {k:Type*} [Fintype k] [DecidableEq k] (O:Matrix n n ℂ) (f:k→n)
    (hf:Function.Injective f) (h:(O+Oᴴ-(1+1)).PosSemidef):
    (O.submatrix f f+(O.submatrix f f)ᴴ-(1+1)).PosSemidef:=by
  have hh:=h.submatrix f
  have he:(O+Oᴴ-(1+1)).submatrix f f=O.submatrix f f+(O.submatrix f f)ᴴ-(1+1):=by
    ext i j
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,hf.eq_iff]
  rwa [he] at hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem block_parity {k l:Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (O:Matrix n n ℂ) (c:n→ℂ) (hp:Matrix.diagonal c*O*Matrix.diagonal c=Oᴴ) (f:k→n) (g:l→n):
    Matrix.diagonal (c∘f)*(O.submatrix f g)*Matrix.diagonal (c∘g)=(O.submatrix g f)ᴴ:=by
  ext i j
  have hh:=congrArg (fun X:Matrix n n ℂ=>X (f i) (g j)) hp
  simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix_apply,Matrix.conjTranspose_apply,Function.comp_apply] using hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem outside_valid (O:Matrix n n ℂ) (E:Fin 2⊕m≃n) (c:n→ℂ)
    (hc:∀ i,c i*c i=1)
    (hp:Matrix.diagonal c*O*Matrix.diagonal c=Oᴴ)
    (ha:(O+Oᴴ-(1+1)).PosSemidef):
    valid (c∘ends E) (outside O E) ∧ IsUnit (D O E) ∧
      0<(D O E).det.re ∧ (D O E).det.im=0:=by
  have hDa:(D O E+(D O E)ᴴ-(1+1)).PosSemidef:=
    sub_acc O (rest E) (E.injective.comp Sum.inr_injective) ha
  have hDp:Matrix.diagonal (c∘rest E)*D O E*Matrix.diagonal (c∘rest E)=(D O E)ᴴ:=
    block_parity O c hp _ _
  have hKd:Matrix.diagonal (c∘rest E)*Matrix.diagonal (c∘rest E)=1:=diagonal_square _ (fun i=>hc _)
  have hJe:Matrix.diagonal (c∘ends E)*Matrix.diagonal (c∘ends E)=1:=diagonal_square _ (fun i=>hc _)
  have hd:IsUnit (D O E):=acc_unit _ hDa
  have hM:(Matrix.fromBlocks (A O E) (B O E) (C O E) (D O E)+
      (Matrix.fromBlocks (A O E) (B O E) (C O E) (D O E))ᴴ-(1+1)).PosSemidef:=by
    rw [←block_equiv]
    exact sub_acc O E E.injective ha
  refine ⟨⟨?_,?_⟩,hd,det_real_pos _ _ hKd hDp hDa,det_real _ _ hKd hDp⟩
  · exact outside_schur_psd _ _ _ _ hd hM
  · exact schur_parity _ _ _ _ _ _ hJe hKd
      (block_parity O c hp _ _) (block_parity O c hp _ _) (block_parity O c hp _ _) hDp hd
end HuckelOutsideLift307
end


-- HuckelSectorReplace311
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators
open Matrix HuckelSectorLift306 HuckelOutsideLift307 HuckelLoadRotate308 HuckelFiniteReplace304
namespace HuckelSectorReplace311
variable {n m ι:Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def score (K:Matrix n n ℂ) (E:ι→(Fin 2⊕m≃n)) (a:ι→ℝ) (S:ι→Load):ℝ:=
  (∏ i,a i)*(coreLoad K (fun i=>ends (E i)) S).det.re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem update_core (K:Matrix n n ℂ) (E:ι→(Fin 2⊕m≃n)) (S:ι→Load) (i:ι) (R:Load):
    coreLoad K (fun j=>ends (E j)) (Function.update S i R)=
      coreLoad K (fun j=>ends (E j)) (Function.update S i 0)+lift (ends (E i)) R:=by
  classical
  have hh (Z:Load):∑ j,lift (ends (E j)) (Function.update S i Z j)=
      (∑ j∈Finset.univ.erase i,lift (ends (E j)) (S j))+lift (ends (E i)) Z:=by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  unfold coreLoad
  rw [hh R,hh 0,show lift (ends (E i)) 0=0 by simp [lift]]
  abel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem update_prod (a:ι→ℝ) (i:ι) (b:ℝ):
    ∏ j,Function.update a i b j=(∏ j∈Finset.univ.erase i,a j)*b:=by
  classical
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [Function.update,(Finset.mem_erase.mp hj).1]
  · simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem replace_one (K:Matrix n n ℂ) (E:ι→(Fin 2⊕m≃n)) (c:n→ℂ)
    (hc:∀ j,c j*c j=1) (hr:∀ j,star (c j)=c j)
    (hK:K+Kᴴ=1+1) (hP:Matrix.diagonal c*K*Matrix.diagonal c=Kᴴ)
    (i:ι) (a b:ι→ℝ) (S U:ι→Load)
    (ha:∀ j,0 ≤ a j)
    (hS:∀ j,valid (c∘ends (E j)) (S j))
    (hU:valid (c∘ends (E i)) (U i))
    (hmid:∀ T:Load,valid (c∘ends (E i)) T→∃ ζ:ℂ,‖ζ‖=1 ∧
      a i*(1+S i+T).det.re ≤ b i*(1+U i+rotate ζ T).det.re):
    ∃ R:Load,valid (c∘ends (E i)) R ∧ data (b i) R=data (b i) (U i) ∧
      score K E a S ≤ score K E (Function.update a i (b i)) (Function.update S i R):=by
  classical
  let Z:=Function.update S i 0
  let O:=coreLoad K (fun j=>ends (E j)) Z
  have hz (j:ι):valid (c∘ends (E j)) (Z j):=by
    by_cases h:j=i
    · subst j;simpa [Z] using valid_zero (c∘ends (E i))
    · simpa [Z,Function.update,h] using hS j
  have hoA:(O+Oᴴ-(1+1)).PosSemidef:=core_acc _ _ _ hK (fun j=>(hz j).1)
  have hoP:Matrix.diagonal c*O*Matrix.diagonal c=Oᴴ:=core_parity _ _ _ c hr hP (fun j=>(hz j).2)
  let T:=outside O (E i)
  obtain ⟨hT,hd,hpos,him⟩:=outside_valid O (E i) c hc hoP hoA
  obtain ⟨ζ,hζ,hm⟩:=hmid T hT
  obtain ⟨R,hR,hdata,heq⟩:=aligned_replacement ζ hζ (c∘ends (E i)) (b i) (U i) T hU
  refine ⟨R,hR,hdata,?_⟩
  have hOld:coreLoad K (fun j=>ends (E j)) S=O+lift (ends (E i)) (S i):=by
    simpa only [Function.update_eq_self,Z,O] using update_core K E S i (S i)
  have hNew:coreLoad K (fun j=>ends (E j)) (Function.update S i R)=O+lift (ends (E i)) R:=
    update_core K E S i R
  have hL:(coreLoad K (fun j=>ends (E j)) S).det.re=(D O (E i)).det.re*(1+S i+T).det.re:=by
    rw [hOld,factor_lift O (E i) (S i) hd,Complex.mul_re,him,zero_mul,sub_zero]
  have hR':(coreLoad K (fun j=>ends (E j)) (Function.update S i R)).det.re=
      (D O (E i)).det.re*(1+U i+rotate ζ T).det.re:=by
    rw [hNew,factor_lift O (E i) R hd]
    change ((D O (E i)).det*(1+R+T).det).re=_
    rw [heq,Complex.mul_re,him,zero_mul,sub_zero]
  unfold score
  have hprodA:(∏ j,a j)=(∏ j∈Finset.univ.erase i,a j)*a i:=by rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [hL,hR',update_prod a i (b i),hprodA]
  have hprod:0 ≤ ∏ j∈Finset.univ.erase i,a j:=Finset.prod_nonneg (fun j _=>ha j)
  have hh:=mul_le_mul_of_nonneg_left hm (mul_nonneg hprod hpos.le)
  calc
    _=((∏ j∈Finset.univ.erase i,a j)*(D O (E i)).det.re)*(a i*(1+S i+T).det.re):=by (first | ac_rfl | ring)
    _ ≤ ((∏ j∈Finset.univ.erase i,a j)*(D O (E i)).det.re)*(b i*(1+U i+rotate ζ T).det.re):=hh
    _=_:=by (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem replace_every (K:Matrix n n ℂ) (E:ι→(Fin 2⊕m≃n)) (c:n→ℂ)
    (hc:∀ j,c j*c j=1) (hr:∀ j,star (c j)=c j)
    (hK:K+Kᴴ=1+1) (hP:Matrix.diagonal c*K*Matrix.diagonal c=Kᴴ)
    (a b:ι→ℝ) (S U:ι→Load)
    (ha:∀ j,0 ≤ a j) (hb:∀ j,0 ≤ b j)
    (hS:∀ j,valid (c∘ends (E j)) (S j)) (hU:∀ j,valid (c∘ends (E j)) (U j))
    (hmid:∀ i (T:Load),valid (c∘ends (E i)) T→∃ ζ:ℂ,‖ζ‖=1 ∧
      a i*(1+S i+T).det.re ≤ b i*(1+U i+rotate ζ T).det.re):
    ∃ R:ι→Load,(∀ i,valid (c∘ends (E i)) (R i)) ∧
      (∀ i,data (b i) (R i)=data (b i) (U i)) ∧ score K E a S ≤ score K E b R:=by
  apply replace_all (fun i=>valid (c∘ends (E i))) data (score K E) a b S U ha hb hS
  intro i d T hd hT hdi hTi
  apply replace_one K E c hc hr hK hP i d b T U hd hT (hU i)
  intro X hX
  rw [hdi,hTi]
  exact hmid i X hX
end HuckelSectorReplace311
end


-- HuckelCentralAcc315
section
open scoped Matrix BigOperators ComplexConjugate ComplexOrder
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223
open Matrix
namespace HuckelCentralAcc315
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def colours (s:Fin 3):CentralIndex→ℂ:=signColour∘central s
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem colours_sq (s:Fin 3) (i:CentralIndex):colours s i*colours s i=1:=signColour_sq _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem colours_real (s:Fin 3) (i:CentralIndex):star (colours s i)=colours s i:=by
  unfold colours
  change star (signColour (central s i))=signColour (central s i)
  unfold signColour
  split <;> simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem adj_symm (s:Fin 3) (i j:CentralIndex):modelAdj s i j↔modelAdj s j i:=by
  rw [←central_adj,←central_adj]
  simp only [vertexAdjacent,Finset.inter_comm (cells (central s i)) (cells (central s j))]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem adj_color : ∀ s:Fin 3,∀ i j:CentralIndex,modelAdj s i j→(central s i).2.2≠(central s j).2.2:=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_herm (s:Fin 3) (θ:Vertex→Vertex→ℝ) (t:ℝ) (hθ:∀ u v,θ v u= -θ u v):
    centralMat s θ t+(centralMat s θ t)ᴴ=(1+1:Matrix CentralIndex CentralIndex ℂ):=by
  classical
  ext i j
  by_cases h:i=j
  · subst j
    simp [centralMat,Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
  · by_cases he:modelAdj s i j
    · have he':modelAdj s j i:=(adj_symm s i j).mp he
      simp only [Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.one_apply,centralMat,h,Ne.symm h,he,he',if_false,if_true,add_zero]
      rw [star_mul,star_mul,phaseZ_star θ hθ]
      simp [Complex.star_def] <;> (first | ac_rfl | ring)
    · have he':¬modelAdj s j i:=fun he'=>he ((adj_symm s i j).mpr he')
      simp [centralMat,Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.one_apply,h,Ne.symm h,he,he']
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem core_parity (s:Fin 3) (θ:Vertex→Vertex→ℝ) (t:ℝ) (hθ:∀ u v,θ v u= -θ u v):
    Matrix.diagonal (colours s)*centralMat s θ t*Matrix.diagonal (colours s)=(centralMat s θ t)ᴴ:=by
  classical
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h:i=j
  · subst j
    simp [centralMat,Matrix.conjTranspose_apply,colours_sq]
  · have hh:=congrArg (fun M:Matrix CentralIndex CentralIndex ℂ=>M i j) (core_herm s θ t hθ)
    simp only [Matrix.add_apply,Matrix.one_apply,if_neg h,add_zero] at hh
    have hh':(centralMat s θ t)ᴴ i j= -centralMat s θ t i j:=by
      linear_combination hh
    by_cases he:modelAdj s i j
    · have hc:colours s i*colours s j= -1:=signColour_opp _ _ (adj_color s i j he)
      calc
        _=(colours s i*colours s j)*centralMat s θ t i j:=by (first | ac_rfl | ring)
        _=_:=by rw [hc,hh'];(first | ac_rfl | ring)
    · have hz:centralMat s θ t i j=0:=by simp [centralMat,h,he]
      rw [hh',hz];simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def restOf (j:Fin 6) (i:Fin 8):CentralIndex:=
  if h:i.val<4 then .inl ⟨i.val,h⟩ else .inr (j+⟨i.val-4+2,by omega⟩)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def splitMap (j:Fin 6):Fin 2⊕Fin 8→CentralIndex:=Sum.elim (arcCentral j) (restOf j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem split_bij : ∀ j:Fin 6,Function.Bijective (splitMap j):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def split (j:Fin 6):Fin 2⊕Fin 8≃CentralIndex:=Equiv.ofBijective _ (split_bij j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem split_ends (j:Fin 6):HuckelOutsideLift307.ends (split j)=arcCentral j:=rfl
end HuckelCentralAcc315
end


-- HuckelActualPairValid348
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelArcLoad223 HuckelFourSchur222 HuckelArcMinor234 HuckelSectorParams224 HuckelLoadedResolvent213 HuckelLoadedParity213
open HuckelCentralAcc315 HuckelSectorLift306 HuckelLoadRotate308 HuckelLoadForm314 HuckelArcReverse227 HuckelActualChainCompare343
namespace HuckelActualPairValid348
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pairColors (s:Fin 3) (j:Fin 6):Fin 2→ℂ:=colours s∘arcCentral j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem color_sq (s:Fin 3) (j:Fin 6) (a:Fin 2):pairColors s j a*pairColors s j a=1:=colours_sq s _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem color_bit : ∀ s:Fin 3,∀ j:Fin 6,1<arcLen s j→
    ((central s (arcCentral j 0)).2.2=(central s (arcCentral j 1)).2.2 ↔ arcLen s j=2∨arcLen s j=4):=by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem color_sign (s:Fin 3) (j:Fin 6) (hl:1<arcLen s j):pairColors s j 0*pairColors s j 1=arcSign s j:=by
  by_cases h:arcLen s j=2∨arcLen s j=4
  · have he:pairColors s j 0=pairColors s j 1:=by
      unfold pairColors colours signColour
      simp only [Function.comp_apply]
      rw [(color_bit s j hl).mpr h]
    rw [he,color_sq,arcSign,if_pos h]
  · have hn:(central s (arcCentral j 0)).2.2≠(central s (arcCentral j 1)).2.2:=fun he=>h ((color_bit s j hl).mp he)
    rw [arcSign,if_neg h]
    exact signColour_opp _ _ hn
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sign_real (s:Fin 3) (j:Fin 6):star (arcSign s j)=arcSign s j:=by unfold arcSign;split <;>simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sign_sq (s:Fin 3) (j:Fin 6):arcSign s j*arcSign s j=1:=by unfold arcSign;split <;>simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sectorPair_valid {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (hroot:rootSet s⊆H) (j:Fin 6) (hl:1<arcLen s j)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    valid (pairColors s j) (sectorPairLoad p j θ W r t):=by
  classical
  let I:=↥(sectorInterior s p.part (arcRoot s j))
  let A:=weightedAdj (p.part (arcRoot s j)) θ W (Subtype.val:I→Vertex)
  let d:I→ℝ:=fun k=>(r k.val)^2
  let B:=arcB p θ t j
  let D:=sectorD p θ W r t (arcRoot s j)
  let R:=D⁻¹
  have hA:Aᴴ=A:=adj_hermitian _ _ _ _ hθ hW
  have hD:D=realDiagonal d+(Complex.I*(t:ℂ))•A:=loadedShift_sum _ _ _ _ _ _
  have hR:D*R=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (sector_loaded_unit p θ W r t _ hθ hW hr))
  have hherm:D+Dᴴ=(2:ℂ)•realDiagonal d:=by rw [hD];exact hermitian_loaded_sum A d t hA
  have hpsd:(realDiagonal d).PosSemidef:=by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast (show 0≤ d i from sq_nonneg _)
  have hRP:(R+Rᴴ).PosSemidef:=by
    have hh:=loaded_resolvent_identity D R d hR hherm
    rw [add_comm,←hh,two_smul]
    exact (hpsd.conjTranspose_mul_mul_same R).add (hpsd.conjTranspose_mul_mul_same R)
  have hS:sectorPairLoad p j θ W r t=Bᴴ*R*B:=sector_gram_restrict p θ W r t j hθ
  refine ⟨?_,?_⟩
  · rw [hS,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    have he:Bᴴ*R*B+Bᴴ*(Rᴴ*B)=Bᴴ*(R+Rᴴ)*B:=by rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc Bᴴ Rᴴ B]
    rw [he]
    exact hRP.conjTranspose_mul_mul_same B
  · have hh:=actual_arc_load_normal p hroot θ W r t j hl hθ hW hr
    dsimp only at hh
    obtain ⟨hz,h00,h11,h01,h10⟩:=hh
    ext i l
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
    fin_cases i <;>fin_cases l
    · change pairColors s j 0*(sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 0))*pairColors s j 0=star (sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 0))
      rw [h00]
      simp only [star_mul,star_pow,star_real]
      calc
        _=(pairColors s j 0*pairColors s j 0)*((t:ℂ)^2*((arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 0)).re:ℂ)):=by (first | ac_rfl | ring)
        _=_:=by rw [color_sq,one_mul];(first | ac_rfl | ring)
    · change pairColors s j 0*(sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 1))*pairColors s j 1=star (sectorLoad p θ W r t (arcRoot s j) (arcCentral j 1) (arcCentral j 0))
      rw [h01,h10]
      simp only [star_mul,star_pow,star_real,sign_real,star_star]
      calc
        _=(pairColors s j 0*pairColors s j 1)*((t:ℂ)^2*(‖arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1)‖:ℂ)*(star (arcPhase p θ j hl 0)*HuckelArcNormal226.unitPhase (arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1))*arcPhase p θ j hl 1)):=by (first | ac_rfl | ring)
        _=_:=by rw [color_sign s j hl];(first | ac_rfl | ring)
    · change pairColors s j 1*(sectorLoad p θ W r t (arcRoot s j) (arcCentral j 1) (arcCentral j 0))*pairColors s j 0=star (sectorLoad p θ W r t (arcRoot s j) (arcCentral j 0) (arcCentral j 1))
      rw [h01,h10]
      simp only [star_mul,star_pow,star_real]
      calc
        _=(pairColors s j 0*pairColors s j 1*arcSign s j)*((t:ℂ)^2*(‖arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1)‖:ℂ)*star (star (arcPhase p θ j hl 0)*HuckelArcNormal226.unitPhase (arcR p θ W r t j (arcIndex p j hl 0) (arcIndex p j hl 1))*arcPhase p θ j hl 1)):=by simp only [star_mul];(first | ac_rfl | ring)
        _=_:=by rw [color_sign s j hl,sign_sq,one_mul];simp only [star_mul,star_star];(first | ac_rfl | ring)
    · change pairColors s j 1*(sectorLoad p θ W r t (arcRoot s j) (arcCentral j 1) (arcCentral j 1))*pairColors s j 1=star (sectorLoad p θ W r t (arcRoot s j) (arcCentral j 1) (arcCentral j 1))
      rw [h11]
      simp only [star_mul,star_pow,star_real]
      calc
        _=(pairColors s j 1*pairColors s j 1)*((t:ℂ)^2*((arcR p θ W r t j (arcIndex p j hl 1) (arcIndex p j hl 1)).re:ℂ)):=by (first | ac_rfl | ring)
        _=_:=by rw [color_sq,one_mul];(first | ac_rfl | ring)
end HuckelActualPairValid348
end


-- HuckelPathChainConcrete331
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelPathChainModel329 HuckelPathChainValid330 HuckelChainInverse312 HuckelChainCorrection316 HuckelPathPhaseRealize322
namespace HuckelPathChainConcrete331
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D1_data :
    (∀ i:Fin 1,1≤((1:Matrix (Fin 1) (Fin 1) ℂ) i i).re∧((1:Matrix (Fin 1) (Fin 1) ℂ) i i).im=0) ∧
    (∀ i j:Fin 1,i≠j→(1:Matrix (Fin 1) (Fin 1) ℂ) j i= -star ((1:Matrix (Fin 1) (Fin 1) ℂ) i j)) ∧
    (∀ i j:Fin 1,i≠j→¬(i.val+1=j.val∨j.val+1=i.val)→(1:Matrix (Fin 1) (Fin 1) ℂ) i j=0) ∧
    phaseFree (1:Matrix (Fin 1) (Fin 1) ℂ)=1:=by
  repeat' constructor
  all_goals first | intro i;fin_cases i;simp | intro i j;fin_cases i;fin_cases j;simp | ext i j;fin_cases i;fin_cases j;simp [phaseFree]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_diag (q:ℝ) (i:Fin 2):1≤(D2 q i i).re∧(D2 q i i).im=0:=by fin_cases i <;>simp [D2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_diag (q:ℝ) (i:Fin 3):1≤(D3 q i i).re∧(D3 q i i).im=0:=by fin_cases i <;>simp [D3]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_skew (q:ℝ) (i j:Fin 2) (h:i≠j):D2 q j i= -star (D2 q i j):=by
  fin_cases i <;>fin_cases j <;>simp_all [D2,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_skew (q:ℝ) (i j:Fin 3) (h:i≠j):D3 q j i= -star (D3 q i j):=by
  fin_cases i <;>fin_cases j <;>simp_all [D3,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_support (q:ℝ) (i j:Fin 2) (h:i≠j) (hn:¬(i.val+1=j.val∨j.val+1=i.val)):D2 q i j=0:=by
  fin_cases i <;>fin_cases j <;>simp_all
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_support (q:ℝ) (i j:Fin 3) (h:i≠j) (hn:¬(i.val+1=j.val∨j.val+1=i.val)):D3 q i j=0:=by
  fin_cases i <;>fin_cases j <;>simp_all [D3]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_free (q:ℝ) (hq:0≤ q):phaseFree (D2 q)=D2 q:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [phaseFree,D2,norm_mul,Real.norm_of_nonneg hq]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_free (q:ℝ) (hq:0≤ q):phaseFree (D3 q)=D3 q:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [phaseFree,D3,norm_mul,Real.norm_of_nonneg hq]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_det (q:ℝ):(D2 q).det=(1+q^2:ℝ):=by
  rw [Matrix.det_fin_two]
  simp [D2] <;> ring_nf <;> simp [Complex.I_sq]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_det (q:ℝ):(D3 q).det=(1+2*q^2:ℝ):=by
  rw [Matrix.det_fin_three]
  simp [D3] <;> ring_nf <;> simp [Complex.I_sq] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D2_unit (q:ℝ):IsUnit (D2 q):=by
  rw [Matrix.isUnit_iff_isUnit_det,D2_det]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show 1+q^2≠0 by positivity))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem D3_unit (q:ℝ):IsUnit (D3 q):=by
  rw [Matrix.isUnit_iff_isUnit_det,D3_det]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show 1+2*q^2≠0 by positivity))
end HuckelPathChainConcrete331
end


-- HuckelOutsideRealize310
section
namespace HuckelOutsideRealize310
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem psd_factor (a b c:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) (hc:0 ≤ c)
    (h:c^2≤ a*b):
    ∃ x y:ℝ,0 ≤ x ∧ 0 ≤ y ∧ x^2≤ a ∧ y^2≤ b ∧ x*y=c:=by
  by_cases hz:a=0
  · have hzero:c=0:=by rw [hz,zero_mul] at h;nlinarith
    exact ⟨0,0,by norm_num,by norm_num,by norm_num [hz],by simpa using hb,by simp [hzero]⟩
  · have ha':0<a:=lt_of_le_of_ne ha (Ne.symm hz)
    let x:=Real.sqrt a
    let y:=c/x
    have hx:0<x:=Real.sqrt_pos.2 ha'
    have hx2:x^2=a:=Real.sq_sqrt ha
    have hy:0 ≤ y:=div_nonneg hc hx.le
    have hxy:x*y=c:=by unfold y;field_simp
    have hy2:y^2≤ b:=by
      have hyy:(x*y)^2=c^2:=congrArg (fun z:ℝ=>z^2) hxy
      rw [mul_pow,hx2] at hyy
      exact le_of_mul_le_mul_left (by linarith [h,hyy]) ha'
    exact ⟨x,y,hx.le,hy,hx2.le,hy2,hxy⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem scaled_factor (a b c α β:ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c)
    (hα:0<α) (hβ:0<β) (h:(c/β)^2≤(a/α)*(b/α)):
    ∃ x y:ℝ,0≤ x ∧ 0≤ y ∧ α*x^2≤ a ∧ α*y^2≤ b ∧ β*x*y=c:=by
  obtain ⟨x,y,hx,hy,hx2,hy2,hxy⟩:=psd_factor (a/α) (b/α) (c/β)
    (div_nonneg ha hα.le) (div_nonneg hb hα.le) (div_nonneg hc hβ.le) h
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · simpa only [mul_comm α (x^2)] using (le_div_iff₀ hα).mp hx2
  · simpa only [mul_comm α (y^2)] using (le_div_iff₀ hα).mp hy2
  · rw [mul_assoc,hxy];field_simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path3_approx (c ε:ℝ) (hc:0≤ c) (hε:0<ε):
    ∃ q x:ℝ,0≤ q ∧ 0≤ x ∧ x^2/(1+q^2)=ε ∧ q*x^2/(1+q^2)=c:=by
  let q:=c/ε
  let x:=Real.sqrt (ε*(1+q^2))
  have hq:0≤ q:=div_nonneg hc hε.le
  have hden:0<1+q^2:=by positivity
  have hx2:x^2=ε*(1+q^2):=Real.sq_sqrt (mul_nonneg hε.le hden.le)
  refine ⟨q,x,hq,Real.sqrt_nonneg _,?_,?_⟩
  · rw [hx2]
    field_simp
  · rw [hx2]
    have hqe:q*ε=c:=by unfold q;field_simp
    rw [←mul_assoc,hqe]
    field_simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem path4_approx (a b c ε:ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c)
    (h:c^2≤ a*b) (hε:0<ε):
    ∃ q x y:ℝ,0<q ∧ 0≤ x ∧ 0≤ y ∧
      ((1+q^2)/(1+2*q^2))*x^2≤ a+ε ∧
      ((1+q^2)/(1+2*q^2))*y^2≤ b+ε ∧
      (q^2/(1+2*q^2))*x*y=c:=by
  by_cases hz:c=0
  · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by simp;linarith,by simp;linarith,by simp [hz]⟩
  have hc':0<c:=lt_of_le_of_ne hc (Ne.symm hz)
  let A:=a+ε
  let B:=b+ε
  have hA:0<A:=by dsimp [A];linarith
  have hB:0<B:=by dsimp [B];linarith
  let r:=Real.sqrt (A*B)
  have hr:0≤ r:=Real.sqrt_nonneg _
  have hr2:r^2=A*B:=Real.sq_sqrt (mul_nonneg hA.le hB.le)
  have hAB:a*b<A*B:=by dsimp [A,B];nlinarith [mul_nonneg ha hε.le,mul_nonneg hb hε.le,sq_pos_of_pos hε]
  have hrc:c<r:=by
    by_contra hn
    have hh:=pow_le_pow_left₀ hr (le_of_not_gt hn) 2
    linarith [hAB,hr2,h,hh]
  let q:=Real.sqrt (c/(r-c))
  have hq:0<q:=Real.sqrt_pos.2 (div_pos hc' (sub_pos.mpr hrc))
  have hq2:q^2=c/(r-c):=Real.sq_sqrt (div_nonneg hc (sub_nonneg.mpr hrc.le))
  have hrel:q^2*(r-c)=c:=by rw [hq2];field_simp [sub_ne_zero.mpr (ne_of_gt hrc)]
  let α:ℝ:=(1+q^2)/(1+2*q^2)
  let β:ℝ:=q^2/(1+2*q^2)
  have hα:0<α:=by unfold α;positivity
  have hβ:0<β:=by unfold β;positivity
  have hratio:β*r=α*c:=by
    unfold β α
    field_simp
    nlinarith [hrel]
  have hratio2:c/β=r/α:=by
    apply (div_eq_div_iff hβ.ne' hα.ne').mpr
    nlinarith [hratio]
  have hscaled:(c/β)^2≤(A/α)*(B/α):=by
    rw [hratio2,div_pow,hr2]
    rw [div_mul_div_comm,pow_two]
  obtain ⟨x,y,hx,hy,hx2,hy2,hxy⟩:=scaled_factor A B c α β hA.le hB.le hc hα hβ hscaled
  exact ⟨q,x,y,hq,hx,hy,hx2,hy2,hxy⟩
end HuckelOutsideRealize310
end


-- HuckelPathChainRealization336
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelLoadRotate308 HuckelLoadForm314 HuckelChainInverse312 HuckelChainCorrection316 HuckelPathChainModel329 HuckelOutsideRealize310
namespace HuckelPathChainRealization336
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem realize2 (a b c:ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (h:c^2≤ a*b):
    ∃ d e x y:ℝ,0≤ d∧0≤ e∧0≤ x∧0≤ y∧
    ∀ z:ℂ,‖z‖=1→portDiag d e+correction e1 1 x y z=1+model a b c 1 z:=by
  obtain ⟨x,y,hx,hy,hxa,hyb,hxy⟩:=psd_factor a b c ha hb hc h
  refine ⟨a-x^2,b-y^2,x,y,sub_nonneg.mpr hxa,sub_nonneg.mpr hyb,hx,hy,?_⟩
  intro z hz
  rw [length2 x y z hz]
  have hxyC:(x:ℂ)*(y:ℂ)=(c:ℂ):=by exact_mod_cast hxy
  ext i j
  fin_cases i <;>fin_cases j <;>simp [portDiag,gram,model,Matrix.add_apply,Matrix.one_apply,hxyC] <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem realize3 (a b c ε:ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (hε:0<ε):
    ∃ q x:ℝ,0≤ q∧0≤ x∧∀ z:ℂ,‖z‖=1→
      portDiag a b+correction e2 ((D2 q)⁻¹) x x z=1+model (a+ε) (b+ε) c (-1) (-Complex.I*z):=by
  obtain ⟨q,x,hq,hx,h1,h2⟩:=path3_approx c ε hc hε
  refine ⟨q,x,hq,hx,?_⟩
  intro z hz
  rw [length3 q x x z hz]
  have h1C:(x:ℂ)^2/(1+(q:ℂ)^2)=(ε:ℂ):=by exact_mod_cast h1
  have h2C:(q:ℂ)*(x:ℂ)^2/(1+(q:ℂ)^2)=(c:ℂ):=by exact_mod_cast h2
  ext i j
  fin_cases i <;>fin_cases j
  · simp [portDiag,model,Matrix.one_apply,Matrix.add_apply,h1C];(first | ac_rfl | ring)
  · simp [portDiag,model,Matrix.add_apply]
    calc
      _=(-Complex.I*z)*((q:ℂ)*(x:ℂ)^2/(1+(q:ℂ)^2)):=by (first | ac_rfl | ring)
      _=_:=by rw [h2C];(first | ac_rfl | ring)
  · simp [portDiag,model,Matrix.add_apply]
    calc
      _=(-Complex.I*(starRingEnd ℂ) z)*((q:ℂ)*(x:ℂ)^2/(1+(q:ℂ)^2)):=by (first | ac_rfl | ring)
      _=_:=by rw [h2C];(first | ac_rfl | ring)
  · simp [portDiag,model,Matrix.one_apply,Matrix.add_apply,h1C];(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem realize4 (a b c ε:ℝ) (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (h:c^2≤ a*b) (hε:0<ε):
    ∃ q d e x y:ℝ,0≤ q∧0≤ d∧0≤ e∧0≤ x∧0≤ y∧
      ∀ z:ℂ,‖z‖=1→portDiag d e+correction e3 ((D3 q)⁻¹) x y z=
      1+model (a+ε) (b+ε) c 1 (-z):=by
  obtain ⟨q,x,y,hq,hx,hy,h1,h2,h3⟩:=path4_approx a b c ε ha hb hc h hε
  let α:ℝ:=(1+q^2)/(1+2*q^2)
  let β:ℝ:=q^2/(1+2*q^2)
  let d:=a+ε-α*x^2
  let e:=b+ε-α*y^2
  refine ⟨q,d,e,x,y,hq.le,sub_nonneg.mpr h1,sub_nonneg.mpr h2,hx,hy,?_⟩
  intro z hz
  rw [length4 q x y z hz]
  have h3C:(q:ℂ)^2/(1+2*(q:ℂ)^2)*(x:ℂ)*(y:ℂ)=(c:ℂ):=by exact_mod_cast h3
  ext i j
  fin_cases i <;>fin_cases j
  · simp [portDiag,model,Matrix.add_apply,Matrix.one_apply,d,α,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow];(first | ac_rfl | ring)
  · simp [portDiag,model,Matrix.add_apply]
    calc
      _=(-z)*((q:ℂ)^2/(1+2*(q:ℂ)^2)*(x:ℂ)*(y:ℂ)):=by (first | ac_rfl | ring)
      _=_:=by rw [h3C];(first | ac_rfl | ring)
  · simp [portDiag,model,Matrix.add_apply]
    calc
      _=(-(starRingEnd ℂ) z)*((q:ℂ)^2/(1+2*(q:ℂ)^2)*(x:ℂ)*(y:ℂ)):=by (first | ac_rfl | ring)
      _=_:=by rw [h3C];(first | ac_rfl | ring)
  · simp [portDiag,model,Matrix.add_apply,Matrix.one_apply,e,α,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow];(first | ac_rfl | ring)
end HuckelPathChainRealization336
end


-- HuckelPathAbstractChain344
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelLoadRotate308 HuckelLoadForm314 HuckelChainInverse312 HuckelChainCorrection316 HuckelPathChainModel329 HuckelPathChainValid330 HuckelPathChainConcrete331 HuckelPathPhaseRealize322 HuckelPathChainRealization336
namespace HuckelPathAbstractChain344
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def ChainComparison (k:ℕ) (hk:0<k) (a b:ℝ) (S U:Load):Prop:=
  ∀ (D:Matrix (Fin k) (Fin k) ℂ),
    (∀ i,1≤(D i i).re∧(D i i).im=0) →
    (∀ i j,i≠j→D j i= -star (D i j)) →
    (∀ i j,i≠j→¬(i.val+1=j.val∨j.val+1=i.val)→D i j=0) →
    phaseFree D=D → IsUnit D → 0<D.det.re → D.det.im=0 →
    ∀ (d f x y:ℝ),0≤ d→0≤ f→0≤ x→0≤ y→∀ z:ℂ,‖z‖=1→
      a*(portDiag d f+S+correction (innerEnds k hk) D⁻¹ x y z).det.re≤
      b*(portDiag d f+U+correction (innerEnds k hk) D⁻¹ x y 1).det.re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem add_helper (A S B T:Load) (h:A+B=1+T):A+S+B=1+S+T:=by
  calc
    _=S+(A+B):=by abel
    _=S+(1+T):=by rw [h]
    _=_:=by abel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem limit_zero (F G:ℝ→ℝ) (hF:Continuous F) (hG:Continuous G)
    (h:∀ ε:ℝ,0<ε→F ε≤ G ε):F 0≤ G 0:=by
  have hc:IsClosed {ε:ℝ|F ε≤ G ε}:=isClosed_le hF hG
  have hs:Set.Ioi (0:ℝ)⊆{ε:ℝ|F ε≤ G ε}:=fun ε he=>h ε he
  have hzero:(0:ℝ)∈closure (Set.Ioi (0:ℝ)):=by rw [closure_Ioi (0:ℝ)];exact Set.mem_Ici.mpr (le_refl (0:ℝ))
  exact closure_minimal hs hc hzero
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem model_continuous (a b c:ℝ) (σ z:ℂ):
    Continuous (fun ε:ℝ=>model (a+ε) (b+ε) c σ z):=by
  unfold model
  fun_prop
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem model_det_continuous (W:Load) (d a b c:ℝ) (σ z:ℂ):
    Continuous (fun ε:ℝ=>d*(1+W+model (a+ε) (b+ε) c σ z).det.re):=by
  have hc:=model_continuous a b c σ z
  fun_prop
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_model_1 (a b:ℝ) (S U:Load) (h:ChainComparison 1 (by decide) a b S U)
    (u v c:ℝ) (hu:0≤ u) (hv:0≤ v) (hc:0≤ c) (hp:c^2≤ u*v) (z:ℂ) (hz:‖z‖=1):
    a*(1+S+model u v c 1 z).det.re≤ b*(1+U+model u v c 1 1).det.re:=by
  obtain ⟨d,e,x,y,hd,he,hx,hy,hr⟩:=realize2 u v c hu hv hc hp
  have hh:=h 1 D1_data.1 D1_data.2.1 D1_data.2.2.1 D1_data.2.2.2 isUnit_one (by simp) (by simp) d e x y hd he hx hy z hz
  rw [innerEnds_1,show (1:Matrix (Fin 1) (Fin 1) ℂ)⁻¹=1 from inverse_unique 1 1 (by simp),add_helper _ _ _ _ (hr z hz),add_helper _ _ _ _ (hr 1 (by simp))] at hh
  exact hh
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_model_2 (a b:ℝ) (S U:Load) (h:ChainComparison 2 (by decide) a b S U)
    (u v c:ℝ) (hu:0≤ u) (hv:0≤ v) (hc:0≤ c) (z:ℂ) (hz:‖z‖=1):
    a*(1+S+model u v c (-1) (-Complex.I*z)).det.re≤
      b*(1+U+model u v c (-1) (-Complex.I)).det.re:=by
  have hh:∀ ε:ℝ,0<ε→a*(1+S+model (u+ε) (v+ε) c (-1) (-Complex.I*z)).det.re≤
    b*(1+U+model (u+ε) (v+ε) c (-1) (-Complex.I)).det.re:=by
    intro ε hε
    obtain ⟨q,x,hq,hx,hr⟩:=realize3 u v c ε hu hv hc hε
    have hpos:0<(D2 q).det.re:=by rw [D2_det];simp only [Complex.ofReal_re];positivity
    have him:(D2 q).det.im=0:=by rw [D2_det];simp only [Complex.ofReal_im]
    have ht:=h (D2 q) (D2_diag q) (D2_skew q) (D2_support q) (D2_free q hq) (D2_unit q) hpos him u v x x hu hv hx hx z hz
    rw [innerEnds_2,add_helper _ _ _ _ (hr z hz),add_helper _ _ _ _ (hr 1 (by simp))] at ht
    simpa using ht
  have Hc:=limit_zero _ _ (model_det_continuous S a u v c (-1) (-Complex.I*z))
    (model_det_continuous U b u v c (-1) (-Complex.I)) hh
  simpa using Hc
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_model_3 (a b:ℝ) (S U:Load) (h:ChainComparison 3 (by decide) a b S U)
    (u v c:ℝ) (hu:0≤ u) (hv:0≤ v) (hc:0≤ c) (hp:c^2≤ u*v) (z:ℂ) (hz:‖z‖=1):
    a*(1+S+model u v c 1 (-z)).det.re≤ b*(1+U+model u v c 1 (-1)).det.re:=by
  have hh:∀ ε:ℝ,0<ε→a*(1+S+model (u+ε) (v+ε) c 1 (-z)).det.re≤
    b*(1+U+model (u+ε) (v+ε) c 1 (-1)).det.re:=by
    intro ε hε
    obtain ⟨q,d,e,x,y,hq,hd,he,hx,hy,hr⟩:=realize4 u v c ε hu hv hc hp hε
    have hpos:0<(D3 q).det.re:=by rw [D3_det];simp only [Complex.ofReal_re];positivity
    have him:(D3 q).det.im=0:=by rw [D3_det];simp only [Complex.ofReal_im]
    have ht:=h (D3 q) (D3_diag q) (D3_skew q) (D3_support q) (D3_free q hq) (D3_unit q) hpos him d e x y hd he hx hy z hz
    rw [innerEnds_3,add_helper _ _ _ _ (hr z hz),add_helper _ _ _ _ (hr 1 (by simp))] at ht
    simpa using ht
  have Hc:=limit_zero _ _ (model_det_continuous S a u v c 1 (-z))
    (model_det_continuous U b u v c 1 (-1)) hh
  simpa using Hc
end HuckelPathAbstractChain344
end


-- HuckelPairAlignment328
section
open scoped Matrix ComplexOrder ComplexConjugate
open HuckelLoadForm314 HuckelLoadRotate308 HuckelSectorLift306
namespace HuckelPairAlignment328
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pair (a b:ℝ) (z:ℂ) (σ:ℝ):Load:=!![(a:ℂ),z;(σ:ℂ)*star z,(b:ℂ)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_pair (a b d e:ℝ) (z w:ℂ) (σ:ℝ):
    (1+pair a b z σ+pair d e w σ).det.re=(1+a+d)*(1+b+e)-σ*Complex.normSq (z+w):=by
  rw [Matrix.det_fin_two]
  simp [pair,Matrix.add_apply,Matrix.one_apply,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.star_def] <;> (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem same_sign (a b d e:ℝ) (z:ℂ) (p:ℂ) (hp:‖p‖=1)
    (h:(1+pair a b z 1+pair d e (-z) 1).det.re≤
       (1+pair a b z 1+pair d e ((‖z‖:ℂ)*p) 1).det.re):
    z= -(‖z‖:ℂ)*p:=by
  rw [det_pair,det_pair,add_neg_cancel,Complex.normSq_zero,mul_zero,sub_zero,one_mul] at h
  have h0:Complex.normSq (z+(‖z‖:ℂ)*p)≤0:=by linarith
  have hz: z+(‖z‖:ℂ)*p=0:=Complex.normSq_eq_zero.mp (le_antisymm h0 (Complex.normSq_nonneg _))
  linear_combination hz
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem opposite_sign (a b d e:ℝ) (z:ℂ) (p:ℂ) (hp:‖p‖=1)
    (h:(1+pair a b z (-1)+pair d e z (-1)).det.re≤
       (1+pair a b z (-1)+pair d e ((‖z‖:ℂ)*p) (-1)).det.re):
    z=(‖z‖:ℂ)*p:=by
  let w:ℂ:=(‖z‖:ℂ)*p
  have hw:‖w‖=‖z‖:=by simp [w,norm_mul,Real.norm_of_nonneg (norm_nonneg _),hp]
  have h2:Complex.normSq w=Complex.normSq z:=by rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hw]
  rw [det_pair,det_pair] at h
  change (1+a+d)*(1+b+e)-(-1)*Complex.normSq (z+z)≤(1+a+d)*(1+b+e)-(-1)*Complex.normSq (z+w) at h
  have hh:Complex.normSq (z+z)≤ Complex.normSq (z+w):=by linarith
  have hid:Complex.normSq (z+w)+Complex.normSq (z-w)=4*Complex.normSq z:=by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at h2 ⊢
    nlinarith
  have hzz:Complex.normSq (z+z)=4*Complex.normSq z:=by simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im];(first | ac_rfl | ring)
  have hn:Complex.normSq (z-w)≤0:=by linarith
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm hn (Complex.normSq_nonneg _)))
end HuckelPairAlignment328
end


-- HuckelPathPairCompare349
section
open scoped Matrix ComplexOrder ComplexConjugate Classical
open HuckelLoadForm314 HuckelLoadRotate308 HuckelSectorLift306 HuckelOutsideParity264 HuckelArcNormal226 HuckelPathAbstractChain344 HuckelPairAlignment328
namespace HuckelPathPairCompare349
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def outPhase (ℓ:ℕ):ℂ:=if ℓ=2 then -1 else if ℓ=3 then -Complex.I else 1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def inPhase (ℓ:ℕ):ℂ:=if ℓ=2 then 1 else if ℓ=3 then -Complex.I else -1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def parity (ℓ:ℕ):ℂ:=if ℓ=3 then -1 else 1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem out_norm (ℓ:ℕ):‖outPhase ℓ‖=1:=by by_cases h:ℓ=2 <;> by_cases h':ℓ=3 <;>simp [outPhase,h,h']
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem parity_real (ℓ:ℕ):star (parity ℓ)=parity ℓ:=by unfold parity;split <;>simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem same_color (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1) (h:c 0*c 1=1):∀ i j,c i=c j:=by
  have he:c 0=c 1:=by
    calc
      c 0=c 0*(c 0*c 1):=by rw [h,mul_one]
      _=(c 0*c 0)*c 1:=by (first | ac_rfl | ring)
      _=c 1:=by rw [hc,one_mul]
  intro i j
  fin_cases i <;>fin_cases j <;> try rfl
  · exact he
  · exact he.symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def aligned (ℓ:ℕ) (T:Load):Load:=model (T 0 0).re (T 1 1).re ‖T 0 1‖ (parity ℓ) (outPhase ℓ)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_aligned (ℓ:ℕ) (hℓ:ℓ=2∨ℓ=3∨ℓ=4) (a b:ℝ) (S U:Load)
    (h2:ℓ=2→ChainComparison 3 (by decide) a b S U)
    (h3:ℓ=3→ChainComparison 2 (by decide) a b S U)
    (h4:ℓ=4→ChainComparison 1 (by decide) a b S U)
    (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1) (hσ:c 0*c 1=parity ℓ)
    (T:Load) (hT:valid c T):
    a*(1+S+T).det.re≤ b*(1+U+aligned ℓ T).det.re:=by
  let u:ℝ:=(T 0 0).re
  let v:ℝ:=(T 1 1).re
  let r:ℝ:=‖T 0 1‖
  let z:=unitPhase (T 0 1)
  have hu:0≤ u:=(load_diag T c hc hT 0).1
  have hv:0≤ v:=(load_diag T c hc hT 1).1
  have hr:0≤ r:=norm_nonneg _
  have hz:‖z‖=1:=unitPhase_norm _
  have hTm:T=model u v r (parity ℓ) z:=model_of_valid T c hc _ hσ (parity_real ℓ) hT
  have hpsd (hh:ℓ≠3):r^2≤ u*v:=by
    have hc':c 0*c 1=1:=by simpa [parity,hh] using hσ
    exact psd_product T (parity_same_color_psd T c hc (same_color c hc hc') hT.2 hT.1)
  have he:aligned ℓ T=model u v r (parity ℓ) (outPhase ℓ):=rfl
  rw [he,hTm]
  rcases hℓ with rfl|rfl|rfl
  · have hz':‖-z‖=1:=by simpa using hz
    have H:=compare_model_3 a b S U (h2 rfl) u v r hu hv hr (hpsd (by decide)) (-z) hz'
    simpa [parity,outPhase] using H
  · let w:=Complex.I*z
    have hw:‖w‖=1:=by simp [w,hz]
    have he':-Complex.I*w=z:=by unfold w;rw [←mul_assoc,neg_mul,Complex.I_mul_I];simp
    have H:=compare_model_2 a b S U (h3 rfl) u v r hu hv hr w hw
    rw [he'] at H
    simpa [parity,outPhase] using H
  · have H:=compare_model_1 a b S U (h4 rfl) u v r hu hv hr (hpsd (by decide)) z hz
    simpa [parity,outPhase] using H
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem aligned_rotate (ℓ:ℕ) (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1) (hσ:c 0*c 1=parity ℓ)
    (T:Load) (hT:valid c T):∃ ζ:ℂ,‖ζ‖=1∧rotate ζ T=aligned ℓ T:=
  aligned_model T c hc _ _ hσ (parity_real ℓ) (out_norm ℓ) hT
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rep_pair (T:Load) (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1) (σ:ℝ) (hσ:c 0*c 1=(σ:ℂ))
    (hT:valid c T):T=pair (T 0 0).re (T 1 1).re (T 0 1) σ:=by
  have h00:T 0 0=((T 0 0).re:ℂ):=Complex.ext (by simp) (by simpa using (load_diag T c hc hT 0).2)
  have h11:T 1 1=((T 1 1).re:ℂ):=Complex.ext (by simp) (by simpa using (load_diag T c hc hT 1).2)
  have h10:=load_reverse T c (σ:ℂ) hσ (by simp) hT
  ext i j
  fin_cases i <;>fin_cases j
  · exact h00
  · rfl
  · exact h10
  · exact h11
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem model_pair (a b c:ℝ) (σ:ℝ) (z:ℂ):model a b c (σ:ℂ) z=pair a b ((c:ℂ)*z) σ:=by
  ext i j
  fin_cases i <;>fin_cases j <;> simp [model,pair,star_mul,star_real] <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem aligned_zero (ℓ:ℕ) (hℓ:ℓ=2∨ℓ=3∨ℓ=4) (a:ℝ) (ha:0<a)
    (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1) (hσ:c 0*c 1=parity ℓ)
    (U:Load) (hU:valid c U)
    (hcomp:∀ T:Load,valid c T→a*(1+U+T).det.re≤ a*(1+U+aligned ℓ T).det.re):
    U=model (U 0 0).re (U 1 1).re ‖U 0 1‖ (parity ℓ) (inPhase ℓ):=by
  let u:ℝ:=(U 0 0).re
  let v:ℝ:=(U 1 1).re
  let z:=U 0 1
  let σ:ℝ:=if ℓ=3 then -1 else 1
  have hpar:(σ:ℂ)=parity ℓ:=by unfold σ parity;split <;>simp
  have hUrep:U=pair u v z σ:=rep_pair U c hc σ (hσ.trans hpar.symm) hU
  have hsign:z=(‖z‖:ℂ)*inPhase ℓ:=by
    by_cases hcase:ℓ=3
    · subst ℓ
      have H:=le_of_mul_le_mul_left (hcomp U hU) ha
      have he:aligned 3 U=pair u v ((‖z‖:ℂ)*(-Complex.I)) (-1):=by
        have he':aligned 3 U=model u v ‖z‖ (-1:ℂ) (-Complex.I):=by simp [aligned,parity,outPhase,u,v,z]
        rw [he']
        simpa using model_pair u v ‖z‖ (-1) (-Complex.I)
      rw [he,hUrep] at H
      exact opposite_sign u v u v z (-Complex.I) (by simp) H
    · let T:=rotate (-1) U
      have hT:valid c T:=rotate_valid (-1) c U hU
      have hTrep:T=pair u v (-z) 1:=by
        unfold T
        rw [hUrep]
        have hs:σ=1:=if_neg hcase
        rw [hs]
        ext i j
        fin_cases i <;>fin_cases j <;>simp [rotate_apply,pair] <;>(first | ac_rfl | ring)
      have hTalign:aligned ℓ T=pair u v ((‖z‖:ℂ)*outPhase ℓ) 1:=by
        rw [hTrep]
        have he':aligned ℓ (pair u v (-z) 1)=model u v ‖z‖ 1 (outPhase ℓ):=by simp [aligned,pair,parity,hcase]
        rw [he']
        exact model_pair u v ‖z‖ 1 (outPhase ℓ)
      have H:=le_of_mul_le_mul_left (hcomp T hT) ha
      rw [hTalign,hTrep,hUrep,show σ=1 from if_neg hcase] at H
      have hh:=same_sign u v u v z (outPhase ℓ) (out_norm ℓ) H
      calc
        z= -(‖z‖:ℂ)*outPhase ℓ:=hh
        _=(‖z‖:ℂ)*inPhase ℓ:=by
          rcases hℓ with h|h|h
          · simp [h,outPhase,inPhase]
          · exact False.elim (hcase h)
          · simp [h,outPhase,inPhase]
  change U=model u v ‖z‖ (parity ℓ) (inPhase ℓ)
  calc
    _=pair u v z σ:=hUrep
    _=pair u v ((‖z‖:ℂ)*inPhase ℓ) σ:=congrArg (fun w=>pair u v w σ) hsign
    _=model u v ‖z‖ (σ:ℂ) (inPhase ℓ):=(model_pair u v ‖z‖ σ (inPhase ℓ)).symm
    _=_:=by rw [hpar]
end HuckelPathPairCompare349
end


-- HuckelActualSectorCompare350
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelInnerRootPath309 HuckelSafeSectorUpdate317 HuckelFourSchur222
open HuckelActualChainCompare343 HuckelActualPairValid348 HuckelPathAbstractChain344 HuckelPathPairCompare349 HuckelLoadRotate308 HuckelLoadForm314 HuckelSectorLift306 HuckelArcReverse227
namespace HuckelActualSectorCompare350
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_cases (s:Fin 3) (j:Fin 6) (hl:1<arcLen s j):arcLen s j=2∨arcLen s j=3∨arcLen s j=4:=by
  fin_cases s <;>fin_cases j <;>simp [arcLen] at hl ⊢
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_parity (s:Fin 3) (j:Fin 6) (hl:1<arcLen s j):arcSign s j=parity (arcLen s j):=by
  rcases arc_cases s j hl with h|h|h <;>simp [arcSign,parity,h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_aligned_actual {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (hg:Good (p.part (arcRoot s j)))
    (θ W W':Vertex→Vertex→ℝ) (r r':Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hW':∀ u v,W' v u=W' u v)
    (hn:∀ u v,0≤ W u v) (hle:∀ u v,W u v≤ W' u v)
    (hr:∀ u,1≤ r u) (hrle:∀ u,r u≤ r' u)
    (hp:coreProtected (p.part (arcRoot s j)) W r)
    (hp':coreProtected (p.part (arcRoot s j)) W' r')
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1)
    (hc':∀ k:CentralIndex,∀ v:Vertex,W' (central s k) v=1∧W' v (central s k)=1)
    (ht:0<t) (hl:1<arcLen s j) (T:Load) (hT:valid (pairColors s j) T):
    (sectorD p θ W r t (arcRoot s j)).det.re*(1+sectorPairLoad p j θ W r t+T).det.re≤
    (sectorD p (fun _ _=>0) W' r' t (arcRoot s j)).det.re*(1+sectorPairLoad p j (fun _ _=>0) W' r' t+aligned (arcLen s j) T).det.re:=by
  let a:ℝ:=(sectorD p θ W r t (arcRoot s j)).det.re
  let b:ℝ:=(sectorD p (fun _ _=>0) W' r' t (arcRoot s j)).det.re
  let S:=sectorPairLoad p j θ W r t
  let U:=sectorPairLoad p j (fun _ _=>0) W' r' t
  have hchain (k:ℕ) (hk:0<k) (hlen:k+2=(path s j).length):ChainComparison k hk a b S U:=by
    intro D hd hs hsupp hfree hu hpos him d f x y hd' hf hx hy z hz
    exact compare_chain p j hroot hports hg θ W W' r r' t hθ hW hW' hn hle hr hrle hp hp' hc hc' ht hl k hk hlen D hd hs hsupp hfree hu hpos him d f x y hd' hf hx hy z hz
  have hlen:=path_length s j
  exact compare_aligned (arcLen s j) (arc_cases s j hl) a b S U
    (fun h=>hchain 3 (by decide) (by omega)) (fun h=>hchain 2 (by decide) (by omega)) (fun h=>hchain 1 (by decide) (by omega))
    (pairColors s j) (color_sq s j) ((color_sign s j hl).trans (arc_parity s j hl)) T hT
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem zero_model {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (hg:Good (p.part (arcRoot s j))) (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hW:∀ u v,W v u=W u v) (hn:∀ u v,0≤ W u v) (hr:∀ u,1≤ r u)
    (hp:coreProtected (p.part (arcRoot s j)) W r)
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1)
    (ht:0<t) (hl:1<arcLen s j):
    let U:=sectorPairLoad p j (fun _ _=>0) W r t
    U=model (U 0 0).re (U 1 1).re ‖U 0 1‖ (parity (arcLen s j)) (inPhase (arcLen s j)):=by
  dsimp only
  let U:=sectorPairLoad p j (fun _ _=>0) W r t
  let a:ℝ:=(sectorD p (fun _ _=>0) W r t (arcRoot s j)).det.re
  have ha:0<a:=(sector_det_bounds p (fun _ _=>0) W r t _ (by simp) hW hr).1
  have hU:=sectorPair_valid p hroot j hl (fun _ _=>0) W r t (by simp) hW hr
  have hcmp (T:Load) (hT:valid (pairColors s j) T):
      a*(1+U+T).det.re≤ a*(1+U+aligned (arcLen s j) T).det.re:=
    compare_aligned_actual p j hroot hports hg (fun _ _=>0) W W r r t (by simp) hW hW hn
      (fun _ _=>le_rfl) hr (fun _=>le_rfl) hp hp hc hc ht hl T hT
  exact aligned_zero _ (arc_cases s j hl) a ha (pairColors s j) (color_sq s j)
    ((color_sign s j hl).trans (arc_parity s j hl)) U hU hcmp
end HuckelActualSectorCompare350
end


-- HuckelActualDirectSector356
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelSafeSectorUpdate317 HuckelFourSchur222
open HuckelPathSectorBlocks323 HuckelPathLoadCompare324 HuckelPathLoadSupport325 HuckelPathPhaseRealize322
namespace HuckelActualDirectSector356
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem protected_central {s:Fin 3} {H:Finset Cell} (hroot:rootSet s⊆H) (k:CentralIndex):
    protectedAt H (central s k):=by
  rcases k with k|j
  · exact ⟨core s k,(core_full s k).trans hroot,Or.inl rfl⟩
  · have he:modelAdj s (.inl (coreOf s j)) (.inr j):=rfl
    have hadj:vertexAdjacent (core s (coreOf s j)) (port s j):=(central_adj s _ _).mpr he
    exact ⟨core s (coreOf s j),(core_full s _).trans hroot,Or.inr hadj⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem direct_compare {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (j:Fin 6)
    (hroot:rootSet s⊆H) (hports:∀ j:Fin 6,¬cells (port s j)⊆H)
    (hg:Good (p.part (arcRoot s j)))
    (θ W W':Vertex→Vertex→ℝ) (r r':Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hW':∀ u v,W' v u=W' u v)
    (hn:∀ u v,0≤ W u v) (hle:∀ u v,W u v≤ W' u v)
    (hr:∀ u,1≤ r u) (hrle:∀ u,r u≤ r' u)
    (hp:coreProtected (p.part (arcRoot s j)) W r)
    (hp':coreProtected (p.part (arcRoot s j)) W' r')
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1)
    (hc':∀ k:CentralIndex,∀ v:Vertex,W' (central s k) v=1∧W' v (central s k)=1)
    (ht:0<t) (hl:arcLen s j=1):
    (sectorD p θ W r t (arcRoot s j)).det.re≤
    (sectorD p (fun _ _=>0) W' r' t (arcRoot s j)).det.re:=by
  let M:Matrix (PathN s j) (PathN s j) ℂ:=1
  have hd:∀ k,1≤(M k k).re∧(M k k).im=0:=by intro k;simp [M]
  have hs:∀ k l,k≠l→M l k= -star (M k l):=by intro k l h;simp [M,Matrix.one_apply,h,h.symm]
  have hz:∀ k l,k≠l→¬OMA.S_benzenoid_zero_flux_minimises_huckel_energy.IsEdge (p.part (arcRoot s j)) (pathVertex s j k) (pathVertex s j l)→M k l=0:=by
    intro k l h _;simp [M,Matrix.one_apply,h]
  have hf:phaseFree M=M:=by ext i k;by_cases h:i=k <;>simp [phaseFree,M,h,Matrix.one_apply]
  have Hc:=compare p j hroot hports hg θ W W' r r' t hθ hW hW' hn hle hr hrle hp hp' hc hc' ht M hd hs hz
  rw [hf,pathLoad_direct p hroot j hl θ W r t,pathLoad_direct p hroot j hl (fun _ _=>0) W' r' t] at Hc
  simpa [M] using Hc
end HuckelActualDirectSector356
end


-- HuckelPathValTrace296
section
namespace HuckelPathValTrace296
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev Val:=Fin 25→ℝ
end HuckelPathValTrace296
end


-- HuckelPathType0Trace297
section
open HuckelPathValTrace296
namespace HuckelPathType0Trace297
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
structure Constraints (u:Val):Prop where
  pair0:u 1*u 7=u 13^2+u 19
  pair1:u 2*u 8=u 14^2+u 20
  pair3:u 4*u 10=u 16^2+u 22
  pair4:u 5*u 11=u 17^2+u 23
  zero0:u 19=0
  zero3:u 22=0
  unit0a:u 1=u 13
  unit0d:u 7=u 13
  unit3a:u 4=u 16
  unit3d:u 10=u 16
end HuckelPathType0Trace297
end


-- HuckelPathNormalizePhysical299
section
open HuckelPathValTrace296 HuckelPathType0Trace297
namespace HuckelPathNormalizePhysical299
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
structure Admissible (u:Val):Prop where
  nonneg : ∀ i,0 ≤ u i
  large : 1 ≤ u 0
  q0 : u 13 ≤ 1
  q1 : u 14 ≤ 1/2
  q2 : u 15 ≤ 1/2
  q3 : u 16 ≤ 1
  q4 : u 17 ≤ 1/2
  q5 : u 18 ≤ 1/2
  a1 : u 14^2 ≤ u 2
  d1 : u 14^2 ≤ u 8
  a2 : u 15^2 ≤ u 3
  d2 : u 15^2 ≤ u 9
  a4 : u 17^2 ≤ u 5
  d4 : u 17^2 ≤ u 11
  a5 : u 18^2 ≤ u 6
  d5 : u 18^2 ≤ u 12
  constraints : Constraints u
end HuckelPathNormalizePhysical299
end


-- HuckelPathPhysicalMatrix302
section
open scoped BigOperators Matrix ComplexConjugate Classical
open HuckelRootCentral217 HuckelFourLoaded219 HuckelArcMatrix231 HuckelRootPortAttach211 HuckelArcReverse227
namespace HuckelPathPhysicalMatrix302
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev E:Fin 10≃CentralIndex:=(finSumFinEquiv : Fin 4 ⊕ Fin 6 ≃ Fin (4+6)).symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def ai (j:Fin 6):Fin 25:=⟨1+j.val,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def di (j:Fin 6):Fin 25:=⟨7+j.val,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def qi (j:Fin 6):Fin 25:=⟨13+j.val,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcPhaseFactor (j:Fin 6):ℂ:=(![1,-1,-Complex.I,1,-1,-Complex.I]) j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def physical (v:Fin 25→ℝ) (z:Fin 6→ℂ):Matrix CentralIndex CentralIndex ℂ:=
  centralMat 0 (fun _ _=>0) (v 0)+∑ j:Fin 6,arcMat 0 j (v 0) (v (ai j)) (v (di j)) (v (qi j)) (arcPhaseFactor j*z j)
end HuckelPathPhysicalMatrix302
end


-- HuckelPathPhysicalParams326
section
open scoped Matrix BigOperators
open HuckelPathValTrace296 HuckelPathType0Trace297 HuckelPathNormalizePhysical299 HuckelPathPhysicalMatrix302
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortSupport212 HuckelRootCentral217 HuckelFourRootParts216
open HuckelFourLoaded219 HuckelArcLoad223 HuckelSectorParams224 HuckelSectorPSD225
namespace HuckelPathPhysicalParams326
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def pack (t:ℝ) (a b q:Fin 6→ℝ):Val:=![
  t,a 0,a 1,a 2,a 3,a 4,a 5,b 0,b 1,b 2,b 3,b 4,b 5,
  q 0,q 1,q 2,q 3,q 4,q 5,0,a 1*b 1-q 1^2,0,0,a 4*b 4-q 4^2,0]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pack_t (t:ℝ) (a b q:Fin 6→ℝ):(pack t a b q) 0=t:=rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pack_a (t:ℝ) (a b q:Fin 6→ℝ) (j:Fin 6):(pack t a b q) (ai j)=a j:=by fin_cases j <;>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pack_b (t:ℝ) (a b q:Fin 6→ℝ) (j:Fin 6):(pack t a b q) (di j)=b j:=by fin_cases j <;>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pack_q (t:ℝ) (a b q:Fin 6→ℝ) (j:Fin 6):(pack t a b q) (qi j)=q j:=by fin_cases j <;>rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem admissible (t:ℝ) (a b q:Fin 6→ℝ)
    (ht:1≤ t) (ha:∀ j,0≤ a j) (hb:∀ j,0≤ b j) (hq:∀ j,0≤ q j)
    (hu:∀ j,q j ≤ (if j=0∨j=3 then 1 else 1/2))
    (hqa:∀ j,q j^2≤ a j) (hqb:∀ j,q j^2≤ b j)
    (h0a:a 0=q 0) (h0b:b 0=q 0) (h3a:a 3=q 3) (h3b:b 3=q 3)
    (h1:q 1^2≤ a 1*b 1) (h4:q 4^2≤ a 4*b 4):Admissible (pack t a b q):=by
  have hp:∀ i:Fin 25,0≤ pack t a b q i:=by
    intro i;fin_cases i
    · exact zero_le_one.trans ht
    all_goals first | exact ha _ | exact hb _ | exact hq _ | exact sub_nonneg.mpr h1 | exact sub_nonneg.mpr h4 | exact le_rfl
  refine ⟨hp,ht,?_,?_,?_,?_,?_,?_,hqa 1,hqb 1,hqa 2,hqb 2,hqa 4,hqb 4,hqa 5,hqb 5,?_⟩
  · change q 0≤1; simpa using hu 0
  · change q 1≤1/2; simpa using hu 1
  · change q 2≤1/2; simpa using hu 2
  · change q 3≤1; simpa using hu 3
  · change q 4≤1/2; simpa using hu 4
  · change q 5≤1/2; simpa using hu 5
  constructor
  · change a 0*b 0=q 0^2+0;rw [h0a,h0b];(first | ac_rfl | ring)
  · change a 1*b 1=q 1^2+(a 1*b 1-q 1^2);(first | ac_rfl | ring)
  · change a 3*b 3=q 3^2+0;rw [h3a,h3b];(first | ac_rfl | ring)
  · change a 4*b 4=q 4^2+(a 4*b 4-q 4^2);(first | ac_rfl | ring)
  · rfl
  · rfl
  · exact h0a
  · exact h0b
  · exact h3a
  · exact h3b
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def nontrivial (j:Fin 6):1<arcLen 0 j:=by fin_cases j <;> decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pa {H:Finset Cell} (p:FourRootParts 0 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=
  (arcR p θ W r t j (arcIndex p j (nontrivial j) 0) (arcIndex p j (nontrivial j) 0)).re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pb {H:Finset Cell} (p:FourRootParts 0 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=
  (arcR p θ W r t j (arcIndex p j (nontrivial j) 1) (arcIndex p j (nontrivial j) 1)).re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pq {H:Finset Cell} (p:FourRootParts 0 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=
  ‖arcR p θ W r t j (arcIndex p j (nontrivial j) 0) (arcIndex p j (nontrivial j) 1)‖
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_admissible {H:Finset Cell} (p:FourRootParts 0 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (ht:1≤ t)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    Admissible (pack t (pa p θ W r t) (pb p θ W r t) (pq p θ W r t)):=by
  let a:=pa p θ W r t
  let b:=pb p θ W r t
  let q:=pq p θ W r t
  have h (j:Fin 6):0≤ a j ∧ a j≤1 ∧ 0≤ b j ∧ b j≤1 ∧ 0≤ q j ∧ q j^2≤ a j ∧ q j^2≤ b j ∧
      (arcLen 0 j=2→a j=q j∧b j=q j) ∧
      (arcLen 0 j≠2→q j≤1/2∧q j^2≤ a j*(1-a j)∧q j^2≤ b j*(1-b j)):=by
    have hh:=actual_arc_parameters p θ W r t j (nontrivial j) hθ hW hr
    dsimp only at hh
    exact hh.2.2
  have hsame (j:Fin 6) (hj:arcLen 0 j=2∨arcLen 0 j=4):q j^2≤ a j*b j:=
    actual_arc_same_color p θ W r t j (nontrivial j) hθ hW hr hj
  have hu (j:Fin 6):q j ≤ (if j=0∨j=3 then 1 else 1/2):=by
    by_cases he:j=0∨j=3
    · have hl:arcLen 0 j=2:=by rcases he with rfl|rfl <;> decide
      rw [if_pos he,←((h j).2.2.2.2.2.2.2.1 hl).1]
      exact (h j).2.1
    · have hl:arcLen 0 j≠2:=by fin_cases j <;> simp_all [arcLen]
      rw [if_neg he]
      exact ((h j).2.2.2.2.2.2.2.2 hl).1
  apply admissible t a b q ht (fun j=>(h j).1) (fun j=>(h j).2.2.1) (fun j=>(h j).2.2.2.2.1) hu
    (fun j=>(h j).2.2.2.2.2.1) (fun j=>(h j).2.2.2.2.2.2.1)
  · exact ((h 0).2.2.2.2.2.2.2.1 (by decide)).1
  · exact ((h 0).2.2.2.2.2.2.2.1 (by decide)).2
  · exact ((h 3).2.2.2.2.2.2.2.1 (by decide)).1
  · exact ((h 3).2.2.2.2.2.2.2.1 (by decide)).2
  · exact hsame 1 (by decide)
  · exact hsame 4 (by decide)
end HuckelPathPhysicalParams326
end


-- HuckelPathCoreLift332
section
open scoped Matrix ComplexConjugate BigOperators Classical
open HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelPathPhysicalMatrix302 HuckelSectorLift306
namespace HuckelPathCoreLift332
variable {n:Type*} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem lift_of_supported (e:Fin 2→n) (he:Function.Injective e) (M:Matrix n n ℂ)
    (hM:∀ i j,(∀ a:Fin 2,i≠e a)∨(∀ a:Fin 2,j≠e a)→M i j=0):
    lift e (M.submatrix e e)=M:=by
  classical
  ext i j
  by_cases hi:∃ a:Fin 2,i=e a
  · obtain ⟨a,rfl⟩:=hi
    by_cases hj:∃ b:Fin 2,j=e b
    · obtain ⟨b,rfl⟩:=hj
      simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,he.eq_iff,Fin.sum_univ_two]
    · have hn:∀ b:Fin 2,j≠e b:=fun b h=>hj ⟨b,h⟩
      simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,hn,hM _ _ (Or.inr hn)]
  · have hn:∀ a:Fin 2,i≠e a:=fun a h=>hi ⟨a,h⟩
    simp [lift,selector,Matrix.mul_apply,Matrix.conjTranspose_apply,hn,hM _ _ (Or.inl hn)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_supported (s:Fin 3) (j:Fin 6) (t a b q:ℝ) (z:ℂ) (u v:CentralIndex)
    (h:(∀ i:Fin 2,u≠arcCentral j i)∨(∀ i:Fin 2,v≠arcCentral j i)):
    arcMat s j t a b q z u v=0:=by
  rcases h with h|h
  · simp [arcMat,h]
  · simp [arcMat,h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arc_lift (s:Fin 3) (j:Fin 6) (t a b q:ℝ) (z:ℂ):
    lift (arcCentral j) ((arcMat s j t a b q z).submatrix (arcCentral j) (arcCentral j))=
      arcMat s j t a b q z:=
  lift_of_supported _ (arcCentral_inj j) _ (arc_supported s j t a b q z)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem physical_lift (v:Fin 25→ℝ) (z:Fin 6→ℂ):
    physical v z=coreLoad (centralMat 0 (fun _ _=>0) (v 0)) arcCentral
      (fun j=>(arcMat 0 j (v 0) (v (ai j)) (v (di j)) (v (qi j)) (arcPhaseFactor j*z j)).submatrix (arcCentral j) (arcCentral j)):=by
  unfold physical coreLoad
  simp only [arc_lift]
end HuckelPathCoreLift332
end


-- HuckelPathCoreCompare333
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelArcReverse227 HuckelPathPhysicalMatrix302
open HuckelPathNormalizePhysical299 HuckelPathPhysicalParams326 HuckelPathCoreLift332
open HuckelLoadForm314 HuckelLoadRotate308 HuckelSectorLift306 HuckelCentralAcc315
namespace HuckelPathCoreCompare333
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def colors2 (j:Fin 6):Fin 2→ℂ:=colours 0∘arcCentral j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem c2_sq (j:Fin 6) (a:Fin 2):colors2 j a*colors2 j a=1:=colours_sq 0 _
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem c2_sign :∀ j:Fin 6,colors2 j 0*colors2 j 1=arcSign 0 j:=by
  intro j;fin_cases j <;>norm_num [colors2,colours,Function.comp_apply,arcCentral,arcPort,central,port,signColour,arcSign,arcLen] <;> decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem arcSign_real (j:Fin 6):star (arcSign 0 j)=arcSign 0 j:=by unfold arcSign;split <;>simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem factor_norm (j:Fin 6):‖arcPhaseFactor j‖=1:=by fin_cases j <;>simp [arcPhaseFactor]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def normalizedArc (v:Fin 25→ℝ) (j:Fin 6) (z:ℂ):Load:=
  (arcMat 0 j (v 0) (v (ai j)) (v (di j)) (v (qi j)) (arcPhaseFactor j*z)).submatrix (arcCentral j) (arcCentral j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem normArc_model (v:Fin 25→ℝ) (j:Fin 6) (z:ℂ):
    normalizedArc v j z =
    model ((v 0)^2*v (ai j)) ((v 0)^2*v (di j)) ((v 0)^2*v (qi j)) (arcSign 0 j) (arcPhaseFactor j*z):=by
  ext a b
  fin_cases a <;>fin_cases b <;>
    simp [normalizedArc,model,Matrix.submatrix_apply,arcMat,arcCentral_ne,Ne.symm (arcCentral_ne j),Complex.ofReal_mul,Complex.ofReal_pow] <;>(first | ac_rfl | ring) <;> simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem load_phases (v:Fin 25→ℝ) (S:Fin 6→Load)
    (h:∀ j,valid (colors2 j) (S j))
    (hdiag0:∀ j,(S j 0 0).re=(v 0)^2*v (ai j))
    (hdiag1:∀ j,(S j 1 1).re=(v 0)^2*v (di j))
    (hnorm:∀ j,‖S j 0 1‖=(v 0)^2*v (qi j)):
    ∃ z:Fin 6→ℂ,(∀ j,‖z j‖=1)∧∀ j,S j=normalizedArc v j (z j):=by
  let z:Fin 6→ℂ:=fun j=>star (arcPhaseFactor j)*HuckelArcNormal226.unitPhase (S j 0 1)
  have hz:∀ j,‖z j‖=1:=by intro j;simp [z,norm_mul,factor_norm,HuckelArcNormal226.unitPhase_norm]
  refine ⟨z,hz,?_⟩
  intro j
  have hf:arcPhaseFactor j*z j=HuckelArcNormal226.unitPhase (S j 0 1):=by
    unfold z
    rw [←mul_assoc,mul_comm (arcPhaseFactor j) (star (arcPhaseFactor j)),phase_mul _ (factor_norm j),one_mul]
  rw [normArc_model,hf,←hdiag0,←hdiag1,←hnorm]
  exact model_of_valid (S j) (colors2 j) (c2_sq j) (arcSign 0 j) (c2_sign j) (arcSign_real j) (h j)
end HuckelPathCoreCompare333
end


-- HuckelFourGauge228
section
open scoped Matrix BigOperators Classical ComplexConjugate
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortPhysical211 HuckelRootPortSupport212
open HuckelRootCentral217 HuckelFourRootParts216 HuckelFourSectorGeometry218 HuckelFourLoaded219 HuckelFourSchur222
namespace HuckelFourGauge228
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsEdge verts)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def gauge (θ:Vertex→Vertex→ℝ) (g:Vertex→ℝ):Vertex→Vertex→ℝ:=fun u v=>θ u v+g u-g v
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem gauge_antisym (θ:Vertex→Vertex→ℝ) (g:Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v):
    ∀ u v,gauge θ g v u= -gauge θ g u v:=by
  intro u v
  unfold gauge
  rw [hθ]
  (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def expGauge (g:Vertex→ℝ) (u:Vertex):ℂ:=Complex.exp (Complex.I*(g u:ℂ))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def invGauge (g:Vertex→ℝ) (u:Vertex):ℂ:=Complex.exp (-(Complex.I*(g u:ℂ)))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma gauges_inverse (g:Vertex→ℝ) (u:Vertex):expGauge g u*invGauge g u=1:=by
  unfold expGauge invGauge
  rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma phase_gauge (θ:Vertex→Vertex→ℝ) (g:Vertex→ℝ) (u v:Vertex):
    phaseZ (gauge θ g) u v=expGauge g u*phaseZ θ u v*invGauge g v:=by
  unfold phaseZ gauge expGauge invGauge
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  (first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem loaded_gauge {ι:Type*} [Fintype ι] [DecidableEq ι]
    (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r g:Vertex→ℝ) (f:ι→Vertex) (t:ℝ):
    loadedShift H (gauge θ g) W r f t=
      Matrix.diagonal (expGauge g∘f)*loadedShift H θ W r f t*Matrix.diagonal (invGauge g∘f):=by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_apply,loadedShift_apply]
  simp only [Function.comp_apply]
  by_cases he:i=j
  · subst j
    simp only [if_true]
    calc
      _=(expGauge g (f i)*invGauge g (f i))*(((r (f i))^2:ℝ):ℂ):=by rw [gauges_inverse,one_mul]
      _=_:=by (first | ac_rfl | ring)
  · simp only [if_neg he]
    by_cases h:IsEdge H (f i) (f j)
    · simp only [if_pos h,phase_gauge]
      (first | ac_rfl | ring)
    · simp [h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_gauge {ι:Type*} [Fintype ι] [DecidableEq ι]
    (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r g:Vertex→ℝ) (f:ι→Vertex) (t:ℝ):
    (loadedShift H (gauge θ g) W r f t).det=(loadedShift H θ W r f t).det:=by
  rw [loaded_gauge,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  simp only [Function.comp_apply]
  calc
    _=((∏ i,expGauge g (f i))*(∏ i,invGauge g (f i)))*(loadedShift H θ W r f t).det:=by (first | ac_rfl | ring)
    _=_:=by rw [←Finset.prod_mul_distrib];simp [gauges_inverse]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def centralExtension (s:Fin 3) (θ:Vertex→Vertex→ℝ) (v:Vertex):ℝ:=
  if h:∃ k:CentralIndex,central s k=v then centralPotential s θ (Classical.choose h) else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem centralExtension_eq (s:Fin 3) (θ:Vertex→Vertex→ℝ) (k:CentralIndex):
    centralExtension s θ (central s k)=centralPotential s θ k:=by
  unfold centralExtension
  let h:∃ i:CentralIndex,central s i=central s k:=⟨k,rfl⟩
  rw [dif_pos h]
  have he:=central_inj s _ _ (Classical.choose_spec h)
  rw [he]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem centralGauge_core (s:Fin 3) (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v)
    (i j:Fin 4) (h:coreAdj s i j):
    gauge θ (centralExtension s θ) (core s i) (core s j)=0:=by
  unfold gauge
  change θ (core s i) (core s j)+centralExtension s θ (central s (.inl i))-
    centralExtension s θ (central s (.inl j))=0
  rw [centralExtension_eq,centralExtension_eq]
  exact core_gauge s θ hθ i j h
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem centralGauge_spoke (s:Fin 3) (θ:Vertex→Vertex→ℝ) (j:Fin 6):
    gauge θ (centralExtension s θ) (core s (coreOf s j)) (port s j)=0:=by
  unfold gauge
  change θ (core s (coreOf s j)) (port s j)+centralExtension s θ (central s (.inl (coreOf s j)))-
    centralExtension s θ (central s (.inr j))=0
  rw [centralExtension_eq,centralExtension_eq]
  exact spoke_gauge s θ j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem centralGauge_spoke_reverse (s:Fin 3) (θ:Vertex→Vertex→ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (j:Fin 6):
    gauge θ (centralExtension s θ) (port s j) (core s (coreOf s j))=0:=by
  rw [gauge_antisym θ (centralExtension s θ) hθ,centralGauge_spoke,neg_zero]
end HuckelFourGauge228
end


-- HuckelPathCentralGauge334
section
open scoped Matrix
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourGauge228
namespace HuckelPathCentralGauge334
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem type0_no_direct (i j:Fin 6):¬modelAdj 0 (.inr i) (.inr j):=by fin_cases i <;>fin_cases j <;>decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem type0_tree_phase (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v)
    (i j:CentralIndex) (h:modelAdj 0 i j):
    gauge θ (centralExtension 0 θ) (central 0 i) (central 0 j)=0:=by
  rcases i with i|i <;>rcases j with j|j
  · exact centralGauge_core 0 θ hθ i j h
  · change i=coreOf 0 j at h
    subst i;exact centralGauge_spoke 0 θ j
  · change j=coreOf 0 i at h
    subst j;exact centralGauge_spoke_reverse 0 θ hθ i
  · exact False.elim (type0_no_direct i j h)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem type0_central (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v) (t:ℝ):
    centralMat 0 (gauge θ (centralExtension 0 θ)) t=centralMat 0 (fun _ _=>0) t:=by
  classical
  ext i j
  by_cases hij:i=j
  · simp [centralMat,hij]
  · by_cases h:modelAdj 0 i j
    · have hg:=type0_tree_phase θ hθ i j h
      simp [centralMat,hij,h,phaseZ,hg]
    · simp [centralMat,hij,h]
end HuckelPathCentralGauge334
end


-- HuckelActualType0Factor351
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelArcLoad223 HuckelArcMatrix231 HuckelFourSchur222 HuckelArcReverse227 HuckelArcNormal226
open HuckelActualChainCompare343 HuckelPathCoreCompare333 HuckelPathPhysicalParams326 HuckelPathPhysicalMatrix302 HuckelPathCoreLift332 HuckelCentralAcc315 HuckelSectorReplace311 HuckelSectorLift306 HuckelLoadRotate308 HuckelLoadForm314
namespace HuckelActualType0Factor351
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def detWeights {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=(sectorD p θ W r t (arcRoot s j)).det.re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_lift {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (j:Fin 6) (hl:1<arcLen s j) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v):
    lift (arcCentral j) (sectorPairLoad p j θ W r t)=sectorLoad p θ W r t (arcRoot s j):=by
  unfold sectorPairLoad
  apply lift_of_supported _ (arcCentral_inj j)
  exact arc_load_off_zero p hroot θ W r t j hl hθ
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem factor {H:Finset Cell} (p:FourRootParts 0 H) (hroot:rootSet 0⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u)
    (hrC:∀ k:CentralIndex,r (central 0 k)=1)
    (hWC:∀ k:CentralIndex,∀ v:Vertex,W (central 0 k) v=1∧W v (central 0 k)=1):
    (loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det.re=
      score (centralMat 0 θ t) split (detWeights p θ W r t) (fun j=>sectorPairLoad p j θ W r t):=by
  rw [actual_loaded_det_factor p hroot θ W r t hθ hW hr hrC hWC]
  have hprod:(∏ i,(sectorD p θ W r t i).det)=
      ((∏ j,detWeights p θ W r t j:ℝ):ℂ):=by
    rw [Complex.ofReal_prod,←Equiv.prod_comp (arcEquiv 0) (fun i=>(sectorD p θ W r t i).det)]
    apply Finset.prod_congr rfl
    intro j _
    change (sectorD p θ W r t (arcRoot 0 j)).det=((sectorD p θ W r t (arcRoot 0 j)).det.re:ℂ)
    exact Complex.ext (by simp) (by simpa using (sector_det_bounds p θ W r t _ hθ hW hr).2)
  have hsum:(∑ i,sectorLoad p θ W r t i)=∑ j,lift (arcCentral j) (sectorPairLoad p j θ W r t):=by
    rw [←Equiv.sum_comp (arcEquiv 0) (fun i=>sectorLoad p θ W r t i)]
    apply Finset.sum_congr rfl
    intro j _
    exact (pair_lift p hroot j (nontrivial j) θ W r t hθ).symm
  rw [hprod,hsum]
  simp only [score,coreLoad,split_ends,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_data {H:Finset Cell} (p:FourRootParts 0 H) (hroot:rootSet 0⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u) (j:Fin 6):
    let u:=pack t (pa p θ W r t) (pb p θ W r t) (pq p θ W r t)
    let S:=sectorPairLoad p j θ W r t
    (S 0 0).re=(u 0)^2*u (ai j)∧(S 1 1).re=(u 0)^2*u (di j)∧‖S 0 1‖=(u 0)^2*u (qi j):=by
  dsimp only
  have h0:=arc_load_diag p hroot θ W r t j (nontrivial j) hθ hW hr 0
  have h1:=arc_load_diag p hroot θ W r t j (nontrivial j) hθ hW hr 1
  have h2:=arc_load_forward p hroot θ W r t j (nontrivial j) hθ
  dsimp only at h2
  refine ⟨?_,?_,?_⟩
  · unfold sectorPairLoad
    rw [Matrix.submatrix_apply,h0,pack_t,pack_a,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  · unfold sectorPairLoad
    rw [Matrix.submatrix_apply,h1,pack_t,pack_b,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  · unfold sectorPairLoad
    rw [Matrix.submatrix_apply,h2.2,pack_t,pack_q,norm_mul,norm_mul,h2.1,mul_one,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rw [Real.norm_eq_abs,sq_abs]
    rfl
end HuckelActualType0Factor351
end


-- HuckelActualReplaceAll366
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelFourSchur222 HuckelSafeSectorUpdate317 HuckelFourGauge228 HuckelPathCentralGauge334
open HuckelActualChainCompare343 HuckelPathLoadCompare324 HuckelActualPairValid348 HuckelPathPairCompare349 HuckelActualSectorCompare350 HuckelActualType0Factor351
open HuckelPathCoreCompare333 HuckelPathPhysicalParams326 HuckelPathPhysicalMatrix302 HuckelPathNormalizePhysical299 HuckelCentralAcc315 HuckelSectorReplace311 HuckelSectorLift306 HuckelLoadRotate308 HuckelLoadForm314 HuckelArcReverse227
open HuckelActualDirectSector356 HuckelArcLoad223 HuckelAccParity305
namespace HuckelActualReplaceAll366
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
theorem valid_det_pos (T:Load) (c:Fin 2→ℂ) (hc:∀ i,c i*c i=1) (h:valid c T):
    0<(1+T).det.re:=by
  have hd:Matrix.diagonal c*Matrix.diagonal c=1:=by
    rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1;funext i;exact hc i
  have hp:Matrix.diagonal c*(1+T)*Matrix.diagonal c=(1+T)ᴴ:=by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hd,h.2,Matrix.conjTranspose_add,Matrix.conjTranspose_one]
  have ha:((1+T)+(1+T)ᴴ-(1+1)).PosSemidef:=by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one]
    convert h.1 using 1 <;> abel
  exact det_real_pos _ _ hd hp ha
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
theorem rotate_unit (T:Load):rotate 1 T=T:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [rotate_apply]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
theorem replace_actual_all {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (hports:∀ j:Fin 6,¬cells (port s j)⊆H) (hg:∀ i:Fin 6,Good (p.part i))
    (θ W W':Vertex→Vertex→ℝ) (r r':Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hW':∀ u v,W' v u=W' u v)
    (hn:∀ u v,0≤ W u v) (hle:∀ u v,W u v≤ W' u v)
    (hr:∀ u,1≤ r u) (hrle:∀ u,r u≤ r' u)
    (hp:coreProtected H W r) (hp':coreProtected H W' r')
    (hrC:∀ k:CentralIndex,r (central s k)=1)
    (hrC':∀ k:CentralIndex,r' (central s k)=1)
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1)
    (hc':∀ k:CentralIndex,∀ v:Vertex,W' (central s k) v=1∧W' v (central s k)=1)
    (ht:0<t):
    let K:=centralMat s θ t
    let a:=detWeights p θ W r t
    let b:=detWeights p (fun _ _=>0) W' r' t
    let S:Fin 6→Load:=fun j=>sectorPairLoad p j θ W r t
    let U:Fin 6→Load:=fun j=>sectorPairLoad p j (fun _ _=>0) W' r' t
    ∃ R:Fin 6→Load,(∀ j,valid (colours s∘HuckelOutsideLift307.ends (split j)) (R j)) ∧
      (∀ j,data (b j) (R j)=data (b j) (U j)) ∧ score K split a S≤ score K split b R:=by
  classical
  dsimp only
  have hr':∀ u,1≤ r' u:=fun u=>(hr u).trans (hrle u)
  let K:=centralMat s θ t
  let a:=detWeights p θ W r t
  let b:=detWeights p (fun _ _=>0) W' r' t
  let S:Fin 6→Load:=fun j=>sectorPairLoad p j θ W r t
  let U:Fin 6→Load:=fun j=>sectorPairLoad p j (fun _ _=>0) W' r' t
  have ha:∀ j,0≤ a j:=fun j=>(sector_det_bounds p θ W r t _ hθ hW hr).1.le
  have hb:∀ j,0≤ b j:=fun j=>(sector_det_bounds p (fun _ _=>0) W' r' t _ (by simp) hW' hr').1.le
  have lenpos (j:Fin 6):0<arcLen s j:=by fin_cases s <;> fin_cases j <;> decide
  have hzero (j:Fin 6) (hd:arcLen s j=1): S j=0:=by
    unfold S sectorPairLoad;rw [direct_sectorLoad_zero p hroot θ W r t j hd hθ];rfl
  have hzero' (j:Fin 6) (hd:arcLen s j=1): U j=0:=by
    unfold U sectorPairLoad;rw [direct_sectorLoad_zero p hroot (fun _ _=>0) W' r' t j hd (by simp)];rfl
  have hS:∀ j,valid (colours s∘HuckelOutsideLift307.ends (split j)) (S j):=by
    intro j
    rw [split_ends]
    by_cases hd:arcLen s j=1
    · rw [hzero j hd];exact valid_zero _
    · exact sectorPair_valid p hroot j (by have h:=lenpos j;omega) θ W r t hθ hW hr
  have hU:∀ j,valid (colours s∘HuckelOutsideLift307.ends (split j)) (U j):=by
    intro j
    rw [split_ends]
    by_cases hd:arcLen s j=1
    · rw [hzero' j hd];exact valid_zero _
    · exact sectorPair_valid p hroot j (by have h:=lenpos j;omega) (fun _ _=>0) W' r' t (by simp) hW' hr'
  have hmid:∀ j (T:Load),valid (colours s∘HuckelOutsideLift307.ends (split j)) T→∃ ζ:ℂ,‖ζ‖=1∧
      a j*(1+S j+T).det.re≤ b j*(1+U j+rotate ζ T).det.re:=by
    intro j T hT
    rw [split_ends] at hT
    have hT':valid (pairColors s j) T:=hT
    have hsub:p.part (arcRoot s j)⊆H:=fun c h=>(p.cover c).mpr ⟨_,h⟩
    by_cases hd:arcLen s j=1
    · refine ⟨1,by simp,?_⟩
      have hh:a j≤ b j:=direct_compare p j hroot hports (hg _) θ W W' r r' t hθ hW hW' hn hle hr hrle
        (protected_restrict hsub W r hp) (protected_restrict hsub W' r' hp') hc hc' ht hd
      have hdet:0≤(1+T).det.re:=(valid_det_pos _ (pairColors s j) (color_sq s j) hT').le
      rw [hzero j hd,hzero' j hd,add_zero,rotate_unit]
      exact mul_le_mul_of_nonneg_right hh hdet
    · have hl:1<arcLen s j:=by have h:=lenpos j;omega
      obtain ⟨ζ,hζ,hrot⟩:=aligned_rotate (arcLen s j) (pairColors s j) (color_sq s j)
        ((color_sign s j hl).trans (arc_parity s j hl)) T hT'
      refine ⟨ζ,hζ,?_⟩
      rw [hrot]
      exact compare_aligned_actual p j hroot hports (hg _) θ W W' r r' t hθ hW hW' hn hle hr hrle
        (protected_restrict hsub W r hp) (protected_restrict hsub W' r' hp') hc hc' ht hl T hT'
  exact replace_every K split (colours s) (colours_sq s) (colours_real s)
    (core_herm s θ t hθ) (core_parity s θ t hθ) a b S U ha hb hS hU hmid
end HuckelActualReplaceAll366
end


-- HuckelStarPhysicalParams410
section
open scoped Matrix BigOperators
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootPortSupport212 HuckelRootCentral217 HuckelFourRootParts216
open HuckelFourLoaded219 HuckelArcLoad223 HuckelSectorParams224 HuckelSectorPSD225
namespace HuckelStarPhysicalParams410
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def nontrivial (j:Fin 6):1<arcLen 1 j:=by fin_cases j <;> decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pa {H:Finset Cell} (p:FourRootParts 1 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=
  (arcR p θ W r t j (arcIndex p j (nontrivial j) 0) (arcIndex p j (nontrivial j) 0)).re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pb {H:Finset Cell} (p:FourRootParts 1 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=
  (arcR p θ W r t j (arcIndex p j (nontrivial j) 1) (arcIndex p j (nontrivial j) 1)).re
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def pq {H:Finset Cell} (p:FourRootParts 1 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ) (j:Fin 6):ℝ:=
  ‖arcR p θ W r t j (arcIndex p j (nontrivial j) 0) (arcIndex p j (nontrivial j) 1)‖
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem actual_params {H:Finset Cell} (p:FourRootParts 1 H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u):
    let a:=pa p θ W r t;let b:=pb p θ W r t;let q:=pq p θ W r t
    (∀ j,0≤ a j ∧ a j≤1 ∧ 0≤ b j ∧ b j≤1 ∧ 0≤ q j ∧ q j^2≤ a j ∧ q j^2≤ b j ∧
      (arcLen 1 j=2→a j=q j∧b j=q j) ∧ (arcLen 1 j≠2→q j≤1/2)) ∧
    (∀ j,q j^2≤ a j*b j):=by
  dsimp only
  constructor
  · intro j
    have hh:=actual_arc_parameters p θ W r t j (nontrivial j) hθ hW hr
    dsimp only at hh
    obtain ⟨_,_,ha,hA,hb,hB,hq,hqa,hqb,h2,h4⟩:=hh
    exact ⟨ha,hA,hb,hB,hq,hqa,hqb,h2,fun h=>(h4 h).1⟩
  · intro j
    exact actual_arc_same_color p θ W r t j (nontrivial j) hθ hW hr (by fin_cases j <;>decide)
end HuckelStarPhysicalParams410
end


-- HuckelActualFactorAll365
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelArcLoad223 HuckelArcMatrix231 HuckelFourSchur222 HuckelArcReverse227 HuckelArcNormal226
open HuckelActualChainCompare343 HuckelPathCoreCompare333 HuckelPathPhysicalParams326 HuckelPathPhysicalMatrix302 HuckelPathCoreLift332 HuckelCentralAcc315 HuckelSectorReplace311 HuckelSectorLift306 HuckelLoadRotate308 HuckelLoadForm314
open HuckelActualType0Factor351
namespace HuckelActualFactorAll365
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem factor_all {s:Fin 3} {H:Finset Cell} (p:FourRootParts s H) (hroot:rootSet s⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u)
    (hrC:∀ k:CentralIndex,r (central s k)=1)
    (hWC:∀ k:CentralIndex,∀ v:Vertex,W (central s k) v=1∧W v (central s k)=1):
    (loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det.re=
      score (centralMat s θ t) split (detWeights p θ W r t) (fun j=>sectorPairLoad p j θ W r t):=by
  rw [actual_loaded_det_factor p hroot θ W r t hθ hW hr hrC hWC]
  have hprod:(∏ i,(sectorD p θ W r t i).det)=
      ((∏ j,detWeights p θ W r t j:ℝ):ℂ):=by
    rw [Complex.ofReal_prod,←Equiv.prod_comp (arcEquiv s) (fun i=>(sectorD p θ W r t i).det)]
    apply Finset.prod_congr rfl
    intro j _
    change (sectorD p θ W r t (arcRoot s j)).det=((sectorD p θ W r t (arcRoot s j)).det.re:ℂ)
    exact Complex.ext (by simp) (by simpa using (sector_det_bounds p θ W r t _ hθ hW hr).2)
  have hsum:(∑ i,sectorLoad p θ W r t i)=∑ j,lift (arcCentral j) (sectorPairLoad p j θ W r t):=by
    rw [←Equiv.sum_comp (arcEquiv s) (fun i=>sectorLoad p θ W r t i)]
    apply Finset.sum_congr rfl
    intro j _
    change sectorLoad p θ W r t (arcRoot s j)=lift (arcCentral j) (sectorPairLoad p j θ W r t)
    by_cases hd:arcLen s j=1
    · have hzero:=direct_sectorLoad_zero p hroot θ W r t j hd hθ
      unfold sectorPairLoad
      rw [hzero]
      simp [lift]
    · have hl:1<arcLen s j:=by
        have hp:0<arcLen s j:=by fin_cases s <;> fin_cases j <;> decide
        omega
      exact (pair_lift p hroot j hl θ W r t hθ).symm
  rw [hprod,hsum]
  simp only [score,coreLoad,split_ends,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end HuckelActualFactorAll365
end


-- HuckelStarCoreSchur405
section
open scoped Matrix ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelSectorLift306
namespace HuckelStarCoreSchur405
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def A (t:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=!![1,Complex.I*t,Complex.I*t,Complex.I*t;Complex.I*t,1,0,0;Complex.I*t,0,1,0;Complex.I*t,0,0,1]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def R (t:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>
  if i=0∧j=0 then 1/(1+3*(t:ℂ)^2)
  else if i=0∨j=0 then -(Complex.I*t)/(1+3*(t:ℂ)^2)
  else (if i=j then 1 else 0)-(t:ℂ)^2/(1+3*(t:ℂ)^2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem den_ne (t:ℝ):(1+3*(t:ℂ)^2)≠0:=by
  have h:0<(1+3*t^2:ℝ):=by nlinarith [sq_nonneg t]
  exact_mod_cast h.ne'
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem inv_mul (t:ℝ):A t*R t=1:=by
  ext i j;rw [Matrix.mul_apply,Matrix.one_apply];fin_cases i <;>fin_cases j <;>
    simp [A,R,Fin.sum_univ_succ] <;>
    field_simp [den_ne t] <;> ring_nf <;> (try simp [Complex.I_sq]) <;> (try (first | ac_rfl | ring)) <;> (try decide +kernel)
  all_goals have hne:1+(t:ℂ)^2*3≠0:=by simpa [mul_comm] using den_ne t
  all_goals field_simp [hne] <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem inverse (t:ℝ):(A t)⁻¹=R t:=Matrix.inv_eq_right_inv (inv_mul t)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem det_A (t:ℝ):(A t).det=1+3*(t:ℂ)^2:=by
  let e:Fin 1⊕Fin 3≃Fin 4:=(finSumFinEquiv : Fin 1⊕Fin 3≃Fin (1+3))
  let L:Matrix (Fin 1) (Fin 3) ℂ:=fun _ _=>Complex.I*t
  let K:Matrix (Fin 3) (Fin 1) ℂ:=fun _ _=>Complex.I*t
  have h:(A t).submatrix e e=Matrix.fromBlocks (1:Matrix (Fin 1) (Fin 1) ℂ) L K 1:=by
    ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>rfl
  rw [←Matrix.det_submatrix_equiv_self e _,h,Matrix.det_fromBlocks_one₂₂]
  rw [Matrix.det_fin_one,Matrix.sub_apply,Matrix.mul_apply]
  simp [L,K,Fin.sum_univ_succ,Matrix.one_apply] <;>ring_nf <;> (try simp [Complex.I_sq]) <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def B (t:ℝ):Matrix (Fin 4) (Fin 6) ℂ:=fun i j=>if i=coreOf 1 j then Complex.I*t else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def C (t:ℝ):Matrix (Fin 6) (Fin 4) ℂ:=fun j i=>if i=coreOf 1 j then Complex.I*t else 0
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def schurCorrection (t:ℝ):Matrix (Fin 6) (Fin 6) ℂ:=fun i j=>
   (if coreOf 1 i=coreOf 1 j then (t:ℂ)^2 else 0)-(t:ℂ)^4/(1+3*(t:ℂ)^2)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem schur_entry (t:ℝ):-(C t*R t*B t)=schurCorrection t:=by
  have hCR (i:Fin 6) (k:Fin 4):(C t*R t) i k=(Complex.I*t)*R t (coreOf 1 i) k:=by
    rw [Matrix.mul_apply,Finset.sum_eq_single (coreOf 1 i)]
    · simp [C]
    · intro b _ hb;simp [C,hb]
    · simp
  have hCRB (i j:Fin 6):(C t*R t*B t) i j=(Complex.I*t)*R t (coreOf 1 i) (coreOf 1 j)*(Complex.I*t):=by
    rw [Matrix.mul_apply,Finset.sum_eq_single (coreOf 1 j)]
    · rw [hCR];simp [B]
    · intro b _ hb;simp [B,hb]
    · simp
  have hn (i:Fin 6):coreOf 1 i≠0:=by fin_cases i <;>decide
  ext i j;rw [Matrix.neg_apply,hCRB]
  simp only [R,schurCorrection,hn,false_and,false_or,if_false]
  by_cases h:coreOf 1 i=coreOf 1 j <;>simp [h] <;>field_simp [den_ne t] <;>ring_nf <;> (try simp [Complex.I_sq]) <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem schur_det (t:ℝ) (D:Matrix (Fin 6) (Fin 6) ℂ):
    (Matrix.fromBlocks (A t) (B t) (C t) D).det=(1+3*(t:ℂ)^2)*(D+schurCorrection t).det:=by
  have h:=Matrix.isUnit_det_of_right_inverse (inv_mul t)
  letI := Matrix.invertibleOfIsUnitDet (A t) h
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,inverse,det_A,←schur_entry]
  simp [sub_eq_add_neg]
end HuckelStarCoreSchur405
end


-- HuckelPathType2Physical368
section
open scoped BigOperators Matrix ComplexConjugate Classical
open HuckelRootCentral217 HuckelFourLoaded219 HuckelArcMatrix231 HuckelRootPortAttach211 HuckelArcReverse227 HuckelArcLoad223
namespace HuckelPathType2Physical368
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
abbrev E:Fin 10≃CentralIndex:=(finSumFinEquiv : Fin 4 ⊕ Fin 6 ≃ Fin (4+6)).symm
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def ai (j:Fin 6):Fin 25:=⟨1+j.val,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def di (j:Fin 6):Fin 25:=⟨7+j.val,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def qi (j:Fin 6):Fin 25:=⟨13+j.val,by omega⟩
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
def arcPhaseFactor (j:Fin 6):ℂ:=(![-Complex.I,-1,1,-1,-Complex.I,-Complex.I]) j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def central2 (t:ℝ) (z:ℂ):Matrix CentralIndex CentralIndex ℂ:=
  fun i j=>if i=arcCentral 2 0∧j=arcCentral 2 1 then Complex.I*(t:ℂ)*z
    else if i=arcCentral 2 1∧j=arcCentral 2 0 then Complex.I*(t:ℂ)*star z
    else centralMat 2 (fun _ _=>0) t i j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def physical (v:Fin 25→ℝ) (z:Fin 6→ℂ):Matrix CentralIndex CentralIndex ℂ:=
  central2 (v 0) (z 2)+∑ j:Fin 6,if j=2 then 0 else arcMat 2 j (v 0) (v (ai j)) (v (di j)) (v (qi j)) (arcPhaseFactor j*z j)
end HuckelPathType2Physical368
end


-- HuckelPathType2Gauge373
section
open scoped Matrix ComplexConjugate Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourGauge228 HuckelArcLoad223
namespace HuckelPathType2Gauge373
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem direct_iff (i j:Fin 6):modelAdj 2 (.inr i) (.inr j)↔(i=2∧j=3)∨(i=3∧j=2):=by
  fin_cases i <;>fin_cases j <;> decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def central2 (t:ℝ) (z:ℂ):Matrix CentralIndex CentralIndex ℂ:=
  fun i j=>if i=arcCentral 2 0∧j=arcCentral 2 1 then Complex.I*(t:ℂ)*z
    else if i=arcCentral 2 1∧j=arcCentral 2 0 then Complex.I*(t:ℂ)*star z
    else centralMat 2 (fun _ _=>0) t i j
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem gauged (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v) (t:ℝ):
    let ϑ:=gauge θ (centralExtension 2 θ)
    let z:=phaseZ ϑ (port 2 2) (port 2 3)
    centralMat 2 ϑ t=central2 t z:=by
  dsimp only
  let ϑ:=gauge θ (centralExtension 2 θ)
  have hϑ:=gauge_antisym θ (centralExtension 2 θ) hθ
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · by_cases h:i=j
    · subst j;simp [central2,arcCentral,centralMat]
    · by_cases he:modelAdj 2 (.inl i) (.inl j)
      · have g:=centralGauge_core 2 θ hθ i j he
        simp [central2,arcCentral,centralMat,h,he,phaseZ,central,g]
      · simp [central2,arcCentral,centralMat,h,he]
  · by_cases he:modelAdj 2 (.inl i) (.inr j)
    · change i=coreOf 2 j at he;subst i
      have g:=centralGauge_spoke 2 θ j
      simp [central2,arcCentral,centralMat,modelAdj,phaseZ,central,g]
    · simp [central2,arcCentral,centralMat,he]
  · by_cases he:modelAdj 2 (.inr i) (.inl j)
    · change j=coreOf 2 i at he;subst j
      have g:=centralGauge_spoke_reverse 2 θ hθ i
      simp [central2,arcCentral,centralMat,modelAdj,phaseZ,central,g]
    · simp [central2,arcCentral,centralMat,he]
  · by_cases he:modelAdj 2 (.inr i) (.inr j)
    · rcases (direct_iff i j).mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [central2,arcCentral,arcPort,centralMat,he,central]
      · have hg:=phaseZ_star ϑ hϑ (port 2 2) (port 2 3)
        simp [central2,arcCentral,arcPort,centralMat,he,central]
        exact Or.inl (by simpa [ϑ] using hg.symm)
    · have hn:=mt (direct_iff i j).mpr he
      have h1:¬(i=2∧j=3):=fun hh=>hn (Or.inl hh)
      have h2:¬(i=3∧j=2):=fun hh=>hn (Or.inr hh)
      simp [central2,arcCentral,arcPort,centralMat,he,h1,h2]
end HuckelPathType2Gauge373
end


-- HuckelPathType2Core398
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelArcReverse227
open HuckelPathType2Physical368 HuckelPathCoreLift332 HuckelActualPairValid348 HuckelLoadForm314 HuckelLoadRotate308 HuckelSectorLift306
namespace HuckelPathType2Core398
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem factor_norm (j:Fin 6):‖arcPhaseFactor j‖=1:=by fin_cases j <;>simp [arcPhaseFactor]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def normalizedArc (v:Fin 25→ℝ) (j:Fin 6) (z:ℂ):Load:=
  if j=2 then 0 else (arcMat 2 j (v 0) (v (ai j)) (v (di j)) (v (qi j)) (arcPhaseFactor j*z)).submatrix (arcCentral j) (arcCentral j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem normArc_model (v:Fin 25→ℝ) (j:Fin 6) (hj:j≠2) (z:ℂ):
    normalizedArc v j z = model ((v 0)^2*v (ai j)) ((v 0)^2*v (di j)) ((v 0)^2*v (qi j)) (arcSign 2 j) (arcPhaseFactor j*z):=by
  ext a b
  fin_cases a <;>fin_cases b <;>
    simp [normalizedArc,hj,model,Matrix.submatrix_apply,arcMat,arcCentral_ne,Ne.symm (arcCentral_ne j),Complex.ofReal_mul,Complex.ofReal_pow] <;>(first | ac_rfl | ring) <;> simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem load_phases (v:Fin 25→ℝ) (S:Fin 6→Load) (zc:ℂ) (hzc:‖zc‖=1)
    (h:∀ j,valid (pairColors 2 j) (S j)) (hzero:S 2=0)
    (hdiag0:∀ j,(S j 0 0).re=(v 0)^2*v (ai j))
    (hdiag1:∀ j,(S j 1 1).re=(v 0)^2*v (di j))
    (hnorm:∀ j,‖S j 0 1‖=(v 0)^2*v (qi j)):
    ∃ z:Fin 6→ℂ,(∀ j,‖z j‖=1)∧z 2=zc∧∀ j,S j=normalizedArc v j (z j):=by
  let z:Fin 6→ℂ:=fun j=>if j=2 then zc else star (arcPhaseFactor j)*HuckelArcNormal226.unitPhase (S j 0 1)
  have hz:∀ j,‖z j‖=1:=by intro j;by_cases hj:j=2 <;> simp [z,hj,hzc,norm_mul,factor_norm,HuckelArcNormal226.unitPhase_norm]
  refine ⟨z,hz,by simp [z],?_⟩
  intro j
  by_cases hj:j=2
  · subst j;simp [normalizedArc,hzero]
  · have hlen:1<arcLen 2 j:=by fin_cases j <;>simp_all [arcLen]
    have hf:arcPhaseFactor j*z j=HuckelArcNormal226.unitPhase (S j 0 1):=by
      unfold z;rw [if_neg hj,←mul_assoc,mul_comm (arcPhaseFactor j) (star (arcPhaseFactor j)),phase_mul _ (factor_norm j),one_mul]
    rw [normArc_model v j hj,hf,←hdiag0,←hdiag1,←hnorm]
    exact model_of_valid (S j) (pairColors 2 j) (color_sq 2 j) (arcSign 2 j) (color_sign 2 j hlen) (sign_real 2 j) (h j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem physical_lift (v:Fin 25→ℝ) (z:Fin 6→ℂ):
    physical v z=coreLoad (HuckelPathType2Physical368.central2 (v 0) (z 2)) arcCentral (fun j=>normalizedArc v j (z j)):=by
  unfold physical coreLoad
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj:j=2
  · simp [hj,normalizedArc,lift]
  · simp only [if_neg hj,normalizedArc,arc_lift]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_core (v:Fin 25→ℝ) (S:Fin 6→Load) (zc:ℂ) (hzc:‖zc‖=1)
    (h:∀ j,valid (pairColors 2 j) (S j)) (hzero:S 2=0)
    (hdiag0:∀ j,(S j 0 0).re=(v 0)^2*v (ai j))
    (hdiag1:∀ j,(S j 1 1).re=(v 0)^2*v (di j))
    (hnorm:∀ j,‖S j 0 1‖=(v 0)^2*v (qi j))
    (hphase:∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1)→(physical v z).det.re≤(physical v (fun _=>1)).det.re):
    (coreLoad (HuckelPathType2Physical368.central2 (v 0) zc) arcCentral S).det.re≤
      (coreLoad (HuckelPathType2Physical368.central2 (v 0) 1) arcCentral (fun j=>normalizedArc v j 1)).det.re:=by
  obtain ⟨z,hz,hz2,hS⟩:=load_phases v S zc hzc h hzero hdiag0 hdiag1 hnorm
  rw [show S=(fun j=>normalizedArc v j (z j)) from funext hS,←hz2,←physical_lift v z,←physical_lift v (fun _=>1)]
  exact hphase z hz
end HuckelPathType2Core398
end


-- HuckelStarPhysical406
section
open scoped Matrix ComplexConjugate BigOperators Classical ComplexOrder
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelSectorLift306 HuckelArcReverse227
open HuckelStarCoreSchur405
namespace HuckelStarPhysical406
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def factor (j:Fin 6):ℂ:=if j.val%2=0 then 1 else -1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def phase (φ:Fin 6→ℝ) (j:Fin 6):ℂ:=Complex.exp ((φ j:ℂ)*Complex.I)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def physical (t:ℝ) (a b q:Fin 6→ℝ) (z:Fin 6→ℂ):Matrix CentralIndex CentralIndex ℂ:=
  centralMat 1 (fun _ _=>0) t+∑ j:Fin 6,arcMat 1 j t (a j) (b j) (q j) (factor j*z j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def ports (t:ℝ) (a b q:Fin 6→ℝ) (z:Fin 6→ℂ):Matrix (Fin 6) (Fin 6) ℂ:=(physical t a b q z).submatrix Sum.inr Sum.inr
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem block_eq (t:ℝ) (a b q:Fin 6→ℝ) (z:Fin 6→ℂ):
    physical t a b q z=Matrix.fromBlocks (A t) (B t) (C t) (ports t a b q z):=by
  ext i j;rcases i with i|i <;>rcases j with j|j
  · fin_cases i <;>fin_cases j <;>simp [physical,A,centralMat,modelAdj,coreAdj,coreEdges,phaseZ,arcMat,arcCentral,arcPort,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_succ]
  · fin_cases i <;>fin_cases j <;>simp [physical,B,centralMat,modelAdj,coreOf,phaseZ,arcMat,arcCentral,arcPort,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_succ]
  · fin_cases i <;>fin_cases j <;>simp [physical,C,centralMat,modelAdj,coreOf,phaseZ,arcMat,arcCentral,arcPort,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_succ]
  · rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def rot:Fin 6≃Fin 6:=Equiv.addRight 1
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def parameters (t:ℝ) (a b q:Fin 6→ℝ):Fin 16→ℝ:=![t^2,a 1,b 1,a 3,b 3,a 5,b 5,q 1,q 3,q 5,q 2,q 4,q 0,a 1*b 1-q 1^2,a 3*b 3-q 3^2,a 5*b 5-q 5^2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def target (v:Fin 16→ℝ) (φ:Fin 6→ℝ):Matrix (Fin 6) (Fin 6) ℂ:=
  let X:ℂ:=v 0
  let d:Fin 6→ℂ:=![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b:Fin 6→ℂ:=![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ:Fin 6→ℝ) (i:Fin 6):ℂ:=X*(if i.val%2=0 then 1-b i*phase φ i else b i*phase φ i)
  (fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem phase_star (φ:Fin 6→ℝ) (i:Fin 6):star (phase φ i)=phase (-φ) i:=by
  unfold phase;rw [Complex.star_def,←Complex.exp_conj];congr 1;simp [Complex.conj_I] <;>(first | ac_rfl | ring)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def shiftedPhase (φ:Fin 6→ℝ) (j:Fin 6):ℂ:=phase φ (j-1)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem port_target (t:ℝ) (a b q:Fin 6→ℝ) (φ:Fin 6→ℝ)
    (ha0:a 0=q 0) (hb0:b 0=q 0) (ha2:a 2=q 2) (hb2:b 2=q 2) (ha4:a 4=q 4) (hb4:b 4=q 4):
    ((ports t a b q (shiftedPhase φ)+schurCorrection t).submatrix rot rot)=target (parameters t a b q) φ:=by
  have hfin:(-1:Fin 6)=5:=by decide
  ext i j;fin_cases i <;>fin_cases j <;>
  simp [hfin,ports,physical,centralMat,modelAdj,arcLen,arcMat,arcCentral,arcPort,arcSign,factor,shiftedPhase,phase_star,schurCorrection,coreOf,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_succ,rot,parameters,target,ha0,hb0,ha2,hb2,ha4,hb4,Complex.ofReal_pow] <;>norm_num <;>(first | ac_rfl | ring)
end HuckelStarPhysical406
end


-- HuckelActualStarData411
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelArcLoad223 HuckelArcMatrix231 HuckelFourSchur222 HuckelArcReverse227 HuckelArcNormal226
open HuckelStarPhysicalParams410 HuckelStarPhysical406 HuckelActualChainCompare343 HuckelActualPairValid348 HuckelLoadRotate308 HuckelLoadForm314 HuckelActualSectorCompare350 HuckelPathPairCompare349 HuckelSafeSectorUpdate317 HuckelSectorLift306 HuckelPathCoreLift332
namespace HuckelActualStarData411
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem pair_data {H:Finset Cell} (p:FourRootParts 1 H) (hroot:rootSet 1⊆H)
    (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v) (hW:∀ u v,W v u=W u v) (hr:∀ u,1≤ r u) (j:Fin 6):
    let S:=sectorPairLoad p j θ W r t
    (S 0 0).re=t^2*pa p θ W r t j∧(S 1 1).re=t^2*pb p θ W r t j∧‖S 0 1‖=t^2*pq p θ W r t j:=by
  dsimp only
  have h0:=arc_load_diag p hroot θ W r t j (nontrivial j) hθ hW hr 0
  have h1:=arc_load_diag p hroot θ W r t j (nontrivial j) hθ hW hr 1
  have h2:=arc_load_forward p hroot θ W r t j (nontrivial j) hθ
  dsimp only at h2
  refine ⟨?_,?_,?_⟩
  · unfold sectorPairLoad
    rw [Matrix.submatrix_apply,h0,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  · unfold sectorPairLoad
    rw [Matrix.submatrix_apply,h1,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  · unfold sectorPairLoad
    rw [Matrix.submatrix_apply,h2.2,norm_mul,norm_mul,h2.1,mul_one,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rw [Real.norm_eq_abs,sq_abs]
    rfl
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
noncomputable def normalizedArc (t:ℝ) (a b q:Fin 6→ℝ) (j:Fin 6) (z:ℂ):Load:=
  (arcMat 1 j t (a j) (b j) (q j) (factor j*z)).submatrix (arcCentral j) (arcCentral j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem normArc_model (t:ℝ) (a b q:Fin 6→ℝ) (j:Fin 6) (z:ℂ):
    normalizedArc t a b q j z=model (t^2*a j) (t^2*b j) (t^2*q j) (arcSign 1 j) (factor j*z):=by
  ext i k;fin_cases i <;>fin_cases k <;>simp [normalizedArc,model,Matrix.submatrix_apply,arcMat,arcCentral_ne,Ne.symm (arcCentral_ne j),Complex.ofReal_mul,Complex.ofReal_pow] <;>(first | ac_rfl | ring) <;> simp
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem zero_phase_factor (j:Fin 6):inPhase (arcLen 1 j)=factor j:=by
  fin_cases j <;>simp [inPhase,arcLen,factor]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem zero_arc_model {H:Finset Cell} (p:FourRootParts 1 H) (hroot:rootSet 1⊆H)
    (hports:∀ j:Fin 6,¬cells (port 1 j)⊆H) (hg:∀ i:Fin 6,Good (p.part i))
    (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ)
    (hW:∀ u v,W v u=W u v) (hn:∀ u v,0≤ W u v) (hr:∀ u,1≤ r u)
    (hp:coreProtected H W r)
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central 1 k) v=1∧W v (central 1 k)=1)
    (ht:0<t) (j:Fin 6):
    sectorPairLoad p j (fun _ _=>0) W r t=normalizedArc t (pa p (fun _ _=>0) W r t) (pb p (fun _ _=>0) W r t) (pq p (fun _ _=>0) W r t) j 1:=by
  try dsimp only
  have hsub:p.part (arcRoot 1 j)⊆H:=fun c h=>(p.cover c).mpr ⟨_,h⟩
  have hpr:=protected_restrict hsub W r hp
  have hzero:=zero_model p j hroot hports (hg _) W r t hW hn hr hpr hc ht (nontrivial j)
  dsimp only at hzero
  obtain ⟨h00,h11,h01⟩:=pair_data p hroot (fun _ _=>0) W r t (by simp) hW hr j
  let U:=sectorPairLoad p j (fun _ _=>0) W r t
  change U=normalizedArc t (pa p (fun _ _=>0) W r t) (pb p (fun _ _=>0) W r t) (pq p (fun _ _=>0) W r t) j 1
  have h00' : (U 0 0).re=t^2*pa p (fun _ _=>0) W r t j:=h00
  have h11' : (U 1 1).re=t^2*pb p (fun _ _=>0) W r t j:=h11
  have h01' : ‖U 0 1‖=t^2*pq p (fun _ _=>0) W r t j:=h01
  have hsign:parity (arcLen 1 j)=arcSign 1 j:=(arc_parity 1 j (nontrivial j)).symm
  have hf:inPhase (arcLen 1 j)=factor j*1:=by rw [zero_phase_factor,mul_one]
  calc
    U=model (U 0 0).re (U 1 1).re ‖U 0 1‖ (parity (arcLen 1 j)) (inPhase (arcLen 1 j)):=hzero
    _=model (t^2*pa p (fun _ _=>0) W r t j) (t^2*pb p (fun _ _=>0) W r t j) (t^2*pq p (fun _ _=>0) W r t j) (arcSign 1 j) (factor j*1):=by
      rw [h00',h11',h01',hsign,hf]
    _=normalizedArc t (pa p (fun _ _=>0) W r t) (pb p (fun _ _=>0) W r t) (pq p (fun _ _=>0) W r t) j 1:=(normArc_model t _ _ _ j 1).symm
end HuckelActualStarData411
end


-- HuckelPathCoreAny355
section
open scoped Matrix ComplexConjugate ComplexOrder BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelArcReverse227 HuckelPathPhysicalMatrix302
open HuckelPathNormalizePhysical299 HuckelPathPhysicalParams326 HuckelPathCoreLift332
open HuckelLoadForm314 HuckelLoadRotate308 HuckelSectorLift306 HuckelCentralAcc315
open HuckelPathCoreCompare333
namespace HuckelPathCoreAny355
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_core_of (v:Fin 25→ℝ) (S:Fin 6→Load)
    (hv:∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1)→(physical v z).det.re≤(physical v (fun _=>1)).det.re)
    (h:∀ j,valid (colors2 j) (S j))
    (hdiag0:∀ j,(S j 0 0).re=(v 0)^2*v (ai j))
    (hdiag1:∀ j,(S j 1 1).re=(v 0)^2*v (di j))
    (hnorm:∀ j,‖S j 0 1‖=(v 0)^2*v (qi j)):
    (coreLoad (centralMat 0 (fun _ _=>0) (v 0)) arcCentral S).det.re≤
      (coreLoad (centralMat 0 (fun _ _=>0) (v 0)) arcCentral (fun j=>normalizedArc v j 1)).det.re:=by
  obtain ⟨z,hz,hS⟩:=load_phases v S h hdiag0 hdiag1 hnorm
  rw [show S=(fun j=>normalizedArc v j (z j)) from funext hS]
  change (coreLoad (centralMat 0 (fun _ _=>0) (v 0)) arcCentral (fun j=>normalizedArc v j (z j))).det.re≤_
  unfold normalizedArc
  rw [←HuckelPathCoreLift332.physical_lift v z,←HuckelPathCoreLift332.physical_lift v (fun _=>1)]
  exact hv z hz
end HuckelPathCoreAny355
end


-- HuckelPathScore361
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelFourSchur222 HuckelArcLoad223
open HuckelPathCoreCompare333 HuckelPathCoreAny355 HuckelPathNormalizePhysical299 HuckelPathPhysicalMatrix302 HuckelCentralAcc315 HuckelSectorReplace311 HuckelSectorLift306 HuckelLoadRotate308 HuckelPathPhysicalParams326 HuckelPathCoreLift332
namespace HuckelPathScore361
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem score_compare (v:Fin 25→ℝ) (b:Fin 6→ℝ) (R U:Fin 6→Load)
    (hb:∀ j,0≤ b j) (hR:∀ j,valid (colours 0∘HuckelOutsideLift307.ends (split j)) (R j))
    (hd:∀ j,(R j 0 0).re=(v 0)^2*v (ai j)∧(R j 1 1).re=(v 0)^2*v (di j)∧‖R j 0 1‖=(v 0)^2*v (qi j))
    (hU:U=(fun j=>normalizedArc v j 1))
    (hphase:∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1)→(physical v z).det.re≤(physical v (fun _=>1)).det.re):
    score (centralMat 0 (fun _ _=>0) (v 0)) split b R ≤ score (centralMat 0 (fun _ _=>0) (v 0)) split b U:=by
  have hRv (j:Fin 6):valid (colors2 j) (R j):=by
    change valid (colours 0∘arcCentral j) (R j)
    simpa only [split_ends] using hR j
  have hc:=compare_core_of v R hphase hRv (fun j=>(hd j).1) (fun j=>(hd j).2.1) (fun j=>(hd j).2.2)
  rw [←hU] at hc
  unfold score
  simp only [split_ends]
  exact mul_le_mul_of_nonneg_left hc (Finset.prod_nonneg (fun j _=>hb j))
end HuckelPathScore361
end


-- HuckelStarCore419
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelArcLoad223 HuckelArcMatrix231 HuckelArcReverse227 HuckelFourGauge228
open HuckelStarPhysical406 HuckelActualStarData411 HuckelStarPhysicalParams410 HuckelPathCoreLift332 HuckelActualPairValid348 HuckelLoadForm314 HuckelLoadRotate308 HuckelSectorLift306 HuckelCentralAcc315 HuckelSectorReplace311
namespace HuckelStarCore419
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem type1_no_direct (i j:Fin 6):¬modelAdj 1 (.inr i) (.inr j):=by fin_cases i <;>fin_cases j <;>decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem type1_tree_phase (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v)
    (i j:CentralIndex) (h:modelAdj 1 i j):
    gauge θ (centralExtension 1 θ) (central 1 i) (central 1 j)=0:=by
  rcases i with i|i <;>rcases j with j|j
  · exact centralGauge_core 1 θ hθ i j h
  · change i=coreOf 1 j at h
    subst i;exact centralGauge_spoke 1 θ j
  · change j=coreOf 1 i at h
    subst j;exact centralGauge_spoke_reverse 1 θ hθ i
  · exact False.elim (type1_no_direct i j h)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem type1_central (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v) (t:ℝ):
    centralMat 1 (gauge θ (centralExtension 1 θ)) t=centralMat 1 (fun _ _=>0) t:=by
  classical
  ext i j
  by_cases hij:i=j
  · simp [centralMat,hij]
  · by_cases h:modelAdj 1 i j
    · have hg:=type1_tree_phase θ hθ i j h
      simp [centralMat,hij,h,phaseZ,hg]
    · simp [centralMat,hij,h]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem factor_norm (j:Fin 6):‖factor j‖=1:=by fin_cases j <;>simp [factor]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem load_phases (t:ℝ) (a b q:Fin 6→ℝ) (S:Fin 6→Load)
    (h:∀ j,valid (pairColors 1 j) (S j))
    (hdiag0:∀ j,(S j 0 0).re=t^2*a j)
    (hdiag1:∀ j,(S j 1 1).re=t^2*b j)
    (hnorm:∀ j,‖S j 0 1‖=t^2*q j):
    ∃ z:Fin 6→ℂ,(∀ j,‖z j‖=1)∧∀ j,S j=normalizedArc t a b q j (z j):=by
  let z:Fin 6→ℂ:=fun j=>star (factor j)*HuckelArcNormal226.unitPhase (S j 0 1)
  have hz:∀ j,‖z j‖=1:=by intro j;simp [z,norm_mul,factor_norm,HuckelArcNormal226.unitPhase_norm]
  refine ⟨z,hz,?_⟩
  intro j
  have hf:factor j*z j=HuckelArcNormal226.unitPhase (S j 0 1):=by
    unfold z
    rw [←mul_assoc,mul_comm (factor j) (star (factor j)),phase_mul _ (factor_norm j),one_mul]
  rw [normArc_model,hf,←hdiag0,←hdiag1,←hnorm]
  exact model_of_valid (S j) (pairColors 1 j) (color_sq 1 j) (arcSign 1 j) (color_sign 1 j (nontrivial j)) (sign_real 1 j) (h j)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem physical_lift (t:ℝ) (a b q:Fin 6→ℝ) (z:Fin 6→ℂ):
    physical t a b q z=coreLoad (centralMat 1 (fun _ _=>0) t) arcCentral (fun j=>normalizedArc t a b q j (z j)):=by
  unfold physical coreLoad
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [normalizedArc,arc_lift]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare_core (t:ℝ) (a b q:Fin 6→ℝ) (S:Fin 6→Load)
    (h:∀ j,valid (pairColors 1 j) (S j))
    (hdiag0:∀ j,(S j 0 0).re=t^2*a j)
    (hdiag1:∀ j,(S j 1 1).re=t^2*b j)
    (hnorm:∀ j,‖S j 0 1‖=t^2*q j)
    (hphase:∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1)→(physical t a b q z).det.re≤(physical t a b q (fun _=>1)).det.re):
    (coreLoad (centralMat 1 (fun _ _=>0) t) arcCentral S).det.re≤
      (coreLoad (centralMat 1 (fun _ _=>0) t) arcCentral (fun j=>normalizedArc t a b q j 1)).det.re:=by
  obtain ⟨z,hz,hS⟩:=load_phases t a b q S h hdiag0 hdiag1 hnorm
  rw [show S=(fun j=>normalizedArc t a b q j (z j)) from funext hS,←physical_lift t a b q z,←physical_lift t a b q (fun _=>1)]
  exact hphase z hz
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem score_compare (t:ℝ) (a b q weights:Fin 6→ℝ) (R U:Fin 6→Load)
    (hb:∀ j,0≤ weights j) (hR:∀ j,valid (colours 1∘HuckelOutsideLift307.ends (split j)) (R j))
    (hd:∀ j,(R j 0 0).re=t^2*a j∧(R j 1 1).re=t^2*b j∧‖R j 0 1‖=t^2*q j)
    (hU:U=(fun j=>normalizedArc t a b q j 1))
    (hphase:∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1)→(physical t a b q z).det.re≤(physical t a b q (fun _=>1)).det.re):
    score (centralMat 1 (fun _ _=>0) t) split weights R ≤ score (centralMat 1 (fun _ _=>0) t) split weights U:=by
  have hRv (j:Fin 6):valid (pairColors 1 j) (R j):=by
    change valid (colours 1∘arcCentral j) (R j)
    simpa only [split_ends] using hR j
  have hc:=compare_core t a b q R hRv (fun j=>(hd j).1) (fun j=>(hd j).2.1) (fun j=>(hd j).2.2) hphase
  rw [←hU] at hc
  unfold score
  simp only [split_ends]
  exact mul_le_mul_of_nonneg_left hc (Finset.prod_nonneg (fun j _=>hb j))
end HuckelStarCore419
end


-- HuckelActualStarAny420
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelFourSchur222 HuckelSafeSectorUpdate317 HuckelFourGauge228 HuckelPathCentralGauge334
open HuckelActualChainCompare343 HuckelPathLoadCompare324 HuckelActualPairValid348 HuckelPathPairCompare349 HuckelActualSectorCompare350 HuckelActualType0Factor351
open HuckelStarPhysical406 HuckelStarPhysicalParams410 HuckelActualStarData411 HuckelStarCore419 HuckelCentralAcc315 HuckelSectorReplace311 HuckelSectorLift306 HuckelLoadRotate308 HuckelLoadForm314 HuckelArcReverse227
namespace HuckelActualStarAny420
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem compare_given {H:Finset Cell} (p:FourRootParts 1 H) (hroot:rootSet 1⊆H)
    (hports:∀ j:Fin 6,¬cells (port 1 j)⊆H) (hg:∀ i:Fin 6,Good (p.part i))
    (θ W W':Vertex→Vertex→ℝ) (r r':Vertex→ℝ) (t:ℝ)
    (hθ:∀ u v,θ v u= -θ u v)
    (hW:∀ u v,W v u=W u v) (hW':∀ u v,W' v u=W' u v)
    (hn:∀ u v,0≤ W u v) (hle:∀ u v,W u v≤ W' u v)
    (hr:∀ u,1≤ r u) (hrle:∀ u,r u≤ r' u)
    (hp:coreProtected H W r) (hp':coreProtected H W' r')
    (hrC:∀ k:CentralIndex,r (central 1 k)=1)
    (hrC':∀ k:CentralIndex,r' (central 1 k)=1)
    (hc:∀ k:CentralIndex,∀ v:Vertex,W (central 1 k) v=1∧W v (central 1 k)=1)
    (hc':∀ k:CentralIndex,∀ v:Vertex,W' (central 1 k) v=1∧W' v (central 1 k)=1)
    (ht:0<t)
    (hphase:∀ z:Fin 6→ℂ,(∀ j,‖z j‖=1)→
      (physical t (pa p (fun _ _=>0) W' r' t) (pb p (fun _ _=>0) W' r' t) (pq p (fun _ _=>0) W' r' t) z).det.re≤
      (physical t (pa p (fun _ _=>0) W' r' t) (pb p (fun _ _=>0) W' r' t) (pq p (fun _ _=>0) W' r' t) (fun _=>1)).det.re):
    ‖(loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det‖≤
      ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val:verts H→Vertex) t).det‖:=by
  classical
  let ϑ:=gauge θ (centralExtension 1 θ)
  have hϑ:=gauge_antisym θ (centralExtension 1 θ) hθ
  have ht':0<t:=ht
  have hr':∀ u,1≤ r' u:=fun u=>(hr u).trans (hrle u)
  let K:=centralMat 1 (fun _ _=>0) t
  let a:=detWeights p ϑ W r t
  let b:=detWeights p (fun _ _=>0) W' r' t
  let S:Fin 6→Load:=fun j=>sectorPairLoad p j ϑ W r t
  let U:Fin 6→Load:=fun j=>sectorPairLoad p j (fun _ _=>0) W' r' t
  have hb:∀ j,0≤ b j:=fun j=>(sector_det_bounds p (fun _ _=>0) W' r' t _ (by simp) hW' hr').1.le
  obtain ⟨R,hR,hdata,hscore⟩:=HuckelActualReplaceAll366.replace_actual_all p hroot hports hg ϑ W W' r r' t hϑ hW hW' hn hle hr hrle hp hp' hrC hrC' hc hc' ht
  let aa:=pa p (fun _ _=>0) W' r' t
  let bb:=pb p (fun _ _=>0) W' r' t
  let qq:=pq p (fun _ _=>0) W' r' t
  have hd (j:Fin 6):(R j 0 0).re=t^2*aa j∧(R j 1 1).re=t^2*bb j∧‖R j 0 1‖=t^2*qq j:=by
    have hh:=hdata j
    have hUdata:=pair_data p hroot (fun _ _=>0) W' r' t (by simp) hW' hr' j
    dsimp only at hUdata
    change (U j 0 0).re=t^2*aa j∧(U j 1 1).re=t^2*bb j∧‖U j 0 1‖=t^2*qq j at hUdata
    exact ⟨(congrArg (fun q:ℝ×ℝ×ℝ×ℝ=>q.2.1) hh).trans hUdata.1,
      (congrArg (fun q:ℝ×ℝ×ℝ×ℝ=>q.2.2.1) hh).trans hUdata.2.1,
      (congrArg (fun q:ℝ×ℝ×ℝ×ℝ=>q.2.2.2) hh).trans hUdata.2.2⟩
  have hUeq:U=(fun j=>normalizedArc t aa bb qq j 1):=funext (fun j=>HuckelActualStarData411.zero_arc_model p hroot hports hg W' r' t hW' (fun u v=>(hn u v).trans (hle u v)) hr' hp' hc' ht' j)
  have hcscore:score K split b R≤ score K split b U:=
    HuckelStarCore419.score_compare t aa bb qq b R U hb hR hd hUeq hphase
  have hgauge:centralMat 1 ϑ t=K:=type1_central θ hθ t
  change score (centralMat 1 ϑ t) split a S ≤ score (centralMat 1 ϑ t) split b R at hscore
  rw [hgauge] at hscore
  have hfinal:=hscore.trans hcscore
  have hL:=loaded_det_pos H θ W r (Subtype.val:verts H→Vertex) t hθ hW hr
  have hRpos:=loaded_det_pos H (fun _ _=>0) W' r' (Subtype.val:verts H→Vertex) t (by simp) hW' hr'
  have hLfactor:(loadedShift H ϑ W r (Subtype.val:verts H→Vertex) t).det.re=score K split a S:=by
    have hf:=HuckelActualFactorAll365.factor_all p hroot ϑ W r t hϑ hW hr hrC hc
    rw [hgauge] at hf
    exact hf
  have hRfactor:(loadedShift H (fun _ _=>0) W' r' (Subtype.val:verts H→Vertex) t).det.re=score K split b U:=
    HuckelActualFactorAll365.factor_all p hroot (fun _ _=>0) W' r' t (by simp) hW' hr' hrC' hc'
  calc
    _=(loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det.re:=norm_eq_re _ hL.1.le hL.2
    _=(loadedShift H ϑ W r (Subtype.val:verts H→Vertex) t).det.re:=congrArg Complex.re (det_gauge H θ W r (centralExtension 1 θ) Subtype.val t).symm
    _=score K split a S:=hLfactor
    _≤ score K split b U:=hfinal
    _= (loadedShift H (fun _ _=>0) W' r' (Subtype.val:verts H→Vertex) t).det.re:=hRfactor.symm
    _=_:=(norm_eq_re _ hRpos.1.le hRpos.2).symm
end HuckelActualStarAny420
end


-- HuckelStarPhysicalGiven435
section
open scoped Matrix ComplexConjugate BigOperators Classical ComplexOrder
open HuckelStarCoreSchur405 HuckelStarPhysical406
namespace HuckelStarPhysicalGiven435
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem phase_arg (w:ℂ) (hw:‖w‖=1):Complex.exp ((Complex.arg w:ℂ)*Complex.I)=w:=by
  have h:=Complex.norm_mul_exp_arg_mul_I w
  rw [hw,Complex.ofReal_one,one_mul] at h;exact h
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem compare (hH1:HuckelH3Interface429.H1) (t:ℝ) (a b q:Fin 6→ℝ)
    (ha:∀ j,0≤ a j) (hb:∀ j,0≤ b j) (hq:∀ j,0≤ q j)
    (hq1:q 1≤1/2) (hq3:q 3≤1/2) (hq5:q 5≤1/2) (hq0:q 0≤1) (hq2:q 2≤1) (hq4:q 4≤1)
    (ha0:a 0=q 0) (hb0:b 0=q 0) (ha2:a 2=q 2) (hb2:b 2=q 2) (ha4:a 4=q 4) (hb4:b 4=q 4)
    (h1:q 1^2≤ a 1*b 1) (h3:q 3^2≤ a 3*b 3) (h5:q 5^2≤ a 5*b 5)
    (z:Fin 6→ℂ) (hz:∀ i,‖z i‖=1):
    (physical t a b q z).det.re≤(physical t a b q (fun _=>1)).det.re:=by
  let v:=parameters t a b q
  let φ:Fin 6→ℝ:=fun j=>Complex.arg (z (j+1))
  have hzφ:shiftedPhase φ=z:=by
    funext j
    unfold shiftedPhase phase φ
    rw [sub_add_cancel,phase_arg _ (hz j)]
  have hzero:shiftedPhase (fun _=>0)=(fun _=>1):=by funext j;simp [shiftedPhase,phase]
  have hnonneg:∀ i,0≤ v i:=by
    intro i;fin_cases i
    · exact sq_nonneg t
    · exact ha 1
    · exact hb 1
    · exact ha 3
    · exact hb 3
    · exact ha 5
    · exact hb 5
    · exact hq 1
    · exact hq 3
    · exact hq 5
    · exact hq 2
    · exact hq 4
    · exact hq 0
    · exact sub_nonneg.mpr h1
    · exact sub_nonneg.mpr h3
    · exact sub_nonneg.mpr h5
  have hC1:v 1*v 2=v 13+(v 7)^2:=by change a 1*b 1=a 1*b 1-q 1^2+q 1^2;(first | ac_rfl | ring)
  have hC3:v 3*v 4=v 14+(v 8)^2:=by change a 3*b 3=a 3*b 3-q 3^2+q 3^2;(first | ac_rfl | ring)
  have hC5:v 5*v 6=v 15+(v 9)^2:=by change a 5*b 5=a 5*b 5-q 5^2+q 5^2;(first | ac_rfl | ring)
  have htarget:(target v φ).det.re≤(target v (fun _=>0)).det.re:=
    hH1 v φ hnonneg hq1 hq3 hq5 hq2 hq4 hq0 hC1 hC3 hC5
  have hdet (ψ:Fin 6→ℝ):(physical t a b q (shiftedPhase ψ)).det=(1+3*(t:ℂ)^2)*(target v ψ).det:=by
    rw [block_eq,schur_det,←Matrix.det_submatrix_equiv_self rot _,port_target t a b q ψ ha0 hb0 ha2 hb2 ha4 hb4]
  have hleft:=hdet φ;rw [hzφ] at hleft
  have hright:=hdet (fun _=>0);rw [hzero] at hright
  rw [hleft,hright]
  have he:(1+3*(t:ℂ)^2:ℂ)=((1+3*t^2:ℝ):ℂ):=by push_cast;(first | ac_rfl | ring)
  rw [he,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left htarget (by nlinarith [sq_nonneg t])
end HuckelStarPhysicalGiven435
end


-- HuckelActualStarGoodGiven436
section
open scoped Matrix ComplexOrder ComplexConjugate BigOperators Classical
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelRootCentral217 HuckelFourLoaded219 HuckelFourRootParts216 HuckelSafeSectorUpdate317
open HuckelActualStarAny420 HuckelActualDirectSector356 HuckelStarPhysicalParams410 HuckelStarPhysicalGiven435
namespace HuckelActualStarGoodGiven436
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem good (hH1:HuckelH3Interface429.H1) {H:Finset Cell} (p:FourRootParts 1 H) (hroot:rootSet 1⊆H)
    (hports:∀ j:Fin 6,¬cells (port 1 j)⊆H) (hg:∀ i:Fin 6,Good (p.part i)):Good H:=by
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hC:∀ k:CentralIndex,protectedAt H (central 1 k):=protected_central hroot
  apply compare_given p hroot hports hg θ W W' r r' t hθ hW hW' hn hle hr hrle hp hp'
    (fun k=>(hp (central 1 k) (hC k)).1) (fun k=>(hp' (central 1 k) (hC k)).1)
    (fun k=>(hp (central 1 k) (hC k)).2) (fun k=>(hp' (central 1 k) (hC k)).2) ht
  intro z hz
  have hr':∀ u,1≤ r' u:=fun u=>(hr u).trans (hrle u)
  obtain ⟨h,hpsd⟩:=actual_params p (fun _ _=>0) W' r' t (by simp) hW' hr'
  try dsimp only at h hpsd
  have he (j:Fin 6) (hj:arcLen 1 j=2):= (h j).2.2.2.2.2.2.2.1 hj
  have ho (j:Fin 6) (hj:arcLen 1 j≠2):= (h j).2.2.2.2.2.2.2.2 hj
  have h1:=ho 1 (by decide)
  have h3:=ho 3 (by decide)
  have h5:=ho 5 (by decide)
  have h0:=he 0 (by decide)
  have h2:=he 2 (by decide)
  have h4:=he 4 (by decide)
  have hq0:pq p (fun _ _=>0) W' r' t 0≤1:=by rw [←h0.1];exact (h 0).2.1
  have hq2:pq p (fun _ _=>0) W' r' t 2≤1:=by rw [←h2.1];exact (h 2).2.1
  have hq4:pq p (fun _ _=>0) W' r' t 4≤1:=by rw [←h4.1];exact (h 4).2.1
  apply HuckelStarPhysicalGiven435.compare hH1 t _ _ _ (fun j=>(h j).1) (fun j=>(h j).2.2.1) (fun j=>(h j).2.2.2.2.1)
    h1 h3 h5 hq0 hq2 hq4
    h0.1 h0.2 h2.1 h2.2 h4.1 h4.2 (hpsd 1) (hpsd 3) (hpsd 5) z hz
end HuckelActualStarGoodGiven436
end


-- HuckelNewNoPath461
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourRootParts216 HuckelSafeSectorUpdate317 HuckelFourScope428 HuckelLatticeGood425 HuckelCanonicalRoot426 HuckelNewInterface458 HuckelNewOrientation459
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelNewNoPath461
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem closed_ports {H:Finset Cell} (s:Fin 3) (h:Closed H (coreSet s)):
    rootSet s⊆H ∧ (∀ j:Fin 6,¬cells (port s j)⊆H):=by
  apply root_ports s h.1
  intro a ha b hb hab
  by_contra hn
  have hh:=h.2 a ha b hb hn
  change (cellsOf a∩cellsOf b).card=2 at hab
  omega
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_path_good (h1:HuckelH3Interface429.H1) (h2:HuckelH3Interface429.H2)
    (H:Finset Cell) (hB:IsBenzenoid H) (hp:NoPath H):Good H:=by
  classical
  induction hn:H.card using Nat.strong_induction_on generalizing H with
  | _ n ih=>
    by_cases hstar:FullStar H
    · obtain ⟨v,hv⟩:=hstar
      have hc:=star_closed_of_no_path hp v hv
      obtain ⟨e,he⟩:=star_auto_one v
      let K:=H.image e.cell
      have hk:IsBenzenoid K:=e.benzenoid hB
      have hcard:K.card=n:=(Finset.card_image_of_injective H e.cell.injective).trans hn
      have hclosed:Closed K (coreSet 1):=by rw [←he];exact closed_map_exact e hc
      obtain ⟨hroot,hports⟩:=closed_ports 1 hclosed
      obtain ⟨p⟩:=actual_four_root_parts 1 K hk hroot hports
      have hg (i:Fin 6):Good (p.part i):=by
        have hsub:p.part i⊆K:=fun c h=>(p.cover c).mpr ⟨i,h⟩
        have hlt:(p.part i).card<n:=(p.smaller i).trans_eq hcard
        exact ih _ hlt (p.part i) (p.benzenoid i) (no_path_restrict (no_path_map e hp) hsub) rfl
      exact good_back e H (HuckelActualStarGoodGiven436.good h1 p hroot hports hg)
    · exact HuckelH3Interface429.base h2 H hB (three_of_no_four hp hstar)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem no_path_exact : HuckelNewParent457.H3:=by
  intro h1 h2 H hb h
  have hn:NoPath H:=by
    intro hp
    obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩:=hp
    exact h u v w z hu hv hw hz huw hvz huz huv hvw hwz
  exact good_to_literal (no_path_good h1 h2 H hb hn)
end HuckelNewNoPath461
end

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := HuckelNewNoPath461.no_path_exact
