import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
Arbitrary lattice orientation, strong induction over smaller benzenoid sectors, and spectral energy conversion for closed four-vertex paths.
Credit: @nlhoahiep (problem and source lattice), @damred and prior merged reduction authors (weighted framework and exact reduction), the credited catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee and Lieb–Loss for public geometric/spectral helpers.
-/

-- HuckelPublicCyclePrefix194
section

namespace Astra2.Zz001.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace Zz007
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega
lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega
lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]
lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)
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
def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2
lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega
lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega
lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega
lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩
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
end Astra2.Zz001.Geometry
end


-- HuckelPublicLattice423
section
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
namespace TripleLattice
def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl
def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl
def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp
def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto
lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega
lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega
lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega
lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega
lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega
structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d
def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩
def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]
lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]
lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]
lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)
lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]
lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]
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
def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)
def Auto.diag (e : Auto) (r : Vertex→ℝ) : Vertex→ℝ :=
  fun u=>r (e.vert.symm u)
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
namespace HuckelRootGeometry194
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
def cells (v : Vertex) : Finset Cell :=
  match v with
  | (a,b,true) => {(a,b),(a+1,b),(a,b+1)}
  | (a,b,false) => {(a+1,b),(a,b+1),(a+1,b+1)}
def core (s : Fin 3) : Fin 4 → Vertex :=
  (![![(0, (-1), false), (0, 0, false), (0, 0, true), (0, 1, true)], ![(0, 0, false), (0, 0, true), (0, 1, true), (1, 0, true)], ![(0, (-1), false), (0, 0, false), (0, 0, true), (1, (-1), true)]]) s
def coreSet (s : Fin 3) : Finset Vertex := Finset.univ.image (core s)
end HuckelRootGeometry194
end


-- HuckelCoreOrientation195
section
namespace HuckelCoreOrientation195
open HuckelRootGeometry194 (Cell Vertex coreSet cells)
def nbr (v : Vertex) (i : Fin 3) : Vertex :=
  let (a,b,z) := v
  if z then ![(a,b,false),(a,b-1,false),(a-1,b,false)] i
  else ![(a,b,true),(a,b+1,true),(a+1,b,true)] i
def rotC (c : Cell) : Cell := (-c.2,c.1+c.2)
def refC (c : Cell) : Cell := (c.2,c.1)
def transC (c : Cell) (a b : ℤ) : Cell := (c.1+a,c.2+b)
def rotV (v : Vertex) : Vertex :=
  let (a,b,z) := v
  if z then (-b-1,a+b,false) else (-b-1,a+b+1,true)
def refV (v : Vertex) : Vertex := (v.2.1,v.1,v.2.2)
def transV (v : Vertex) (a b : ℤ) : Vertex := (v.1+a,v.2.1+b,v.2.2)
def symV (n : Fin 6) (f : Bool) (v : Vertex) : Vertex :=
  (rotV^[n.val]) (if f then refV v else v)
def isoV (n : Fin 6) (f : Bool) (a b : ℤ) (v : Vertex) : Vertex :=
  transV (symV n f v) a b
def pathSet (z : Bool) (i j k : Fin 3) : Finset Vertex :=
  let v : Vertex := (0,0,z)
  let u := nbr v i
  let w := nbr u j
  let x := nbr w k
  {v,u,w,x}
def starSet (z : Bool) : Finset Vertex :=
  let v : Vertex := (0,0,z)
  insert v (Finset.univ.image (nbr v))
abbrev Cert := Fin 3 × Fin 6 × Bool × ℤ × ℤ
def pathCert (z : Bool) (i j k : Fin 3) : Cert :=
  let n := (if z then 27 else 0)+i.val*9+j.val*3+k.val
  (![(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,1,true,1,0),(0,0,false,0,0),(2,0,false,0,0),(0,1,false,1,0),(2,0,true,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,-1),(2,1,false,2,-2),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(2,2,false,2,0),(0,2,true,2,-1),(0,0,false,0,0),(0,0,false,0,0),(2,1,true,2,-2),(0,0,true,0,-1),(2,2,true,2,0),(0,0,false,0,0),(0,2,false,2,-1),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(0,1,true,1,-1),(0,0,false,0,0),(2,2,true,2,-1),(0,1,false,1,-1),(2,2,false,2,-1),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,1),(2,1,true,1,0),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0),(2,0,true,1,-1),(0,2,true,1,1),(0,0,false,0,0),(0,0,false,0,0),(2,1,false,1,0),(0,0,true,0,1),(2,0,false,1,-1),(0,0,false,0,0),(0,2,false,1,1),(0,0,false,0,0),(0,0,false,0,0),(0,0,false,0,0)]:Fin 54→Cert) ⟨n,by dsimp [n]; cases z <;> simp <;> omega⟩
def starCert (z : Bool) : Cert :=
  if z then (1,1,false,1,0) else (1,0,false,0,0)
def applyCert (c : Cert) (S : Finset Vertex) : Finset Vertex :=
  S.image (isoV c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path_cert : ∀ (z : Bool) (i j k : Fin 3),
    (pathSet z i j k).card=4 →
      applyCert (pathCert z i j k) (pathSet z i j k) = coreSet (pathCert z i j k).1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem star_cert : ∀ z : Bool,
    applyCert (starCert z) (starSet z) = coreSet (starCert z).1 := by
  decide +kernel
theorem rot_cells (v : Vertex) : cells (rotV v) = (cells v).image rotC := by
  rcases v with ⟨a,b,z⟩
  cases z <;> ext c <;> rcases c with ⟨i,j⟩ <;> simp [cells,rotV,rotC,Finset.mem_image,Prod.mk.injEq] <;> omega
theorem ref_cells (v : Vertex) : cells (refV v) = (cells v).image refC := by
  rcases v with ⟨a,b,z⟩
  cases z <;> ext c <;> rcases c with ⟨i,j⟩ <;> simp [cells,refV,refC,Finset.mem_image,Prod.mk.injEq] <;> omega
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
theorem nbr_complete (u v : ℤ×ℤ×Bool) :
    lace u v ↔ ∃ i : Fin 3, v=nbr u i := by
  rcases u with ⟨a,b,z⟩
  cases z
  · rw [lace_down]; simp [Fin.exists_fin_succ,nbr]
  · rw [lace_up]; simp [Fin.exists_fin_succ,nbr]
theorem nbr_translate (u : ℤ×ℤ×Bool) (i : Fin 3) (a b : ℤ) :
    nbr (transV u a b) i = transV (nbr u i) a b := by
  rcases u with ⟨x,y,z⟩
  cases z <;> fin_cases i <;> simp [nbr,transV,Prod.mk.injEq] <;> omega
theorem translate_inj (a b : ℤ) : Function.Injective (fun v => transV v a b) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simp [transV,Prod.mk.injEq] at h ⊢
  omega
theorem translate_back (v : ℤ×ℤ×Bool) (a b : ℤ) :
    transV (transV v a b) (-a) (-b)=v := by
  rcases v with ⟨x,y,z⟩
  simp [transV,Prod.mk.injEq]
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
def rotateCell : Equiv.Perm Cell where
  toFun := rotC
  invFun := fun c=>(c.1+c.2,-c.1)
  left_inv := by rintro ⟨a,b⟩;simp [rotC]
  right_inv := by rintro ⟨a,b⟩;simp [rotC]
def rotateVert : Equiv.Perm Vertex where
  toFun := rotV
  invFun := fun v=>if v.2.2 then (v.1+v.2.1,-v.1-1,false) else (v.1+v.2.1+1,-v.1-1,true)
  left_inv := by rintro ⟨a,b,z⟩;cases z <;>simp [rotV] <;> omega
  right_inv := by rintro ⟨a,b,z⟩;cases z <;>simp [rotV] <;> omega
def rotateAuto : Auto where
  cell := rotateCell
  vert := rotateVert
  cells v := rot_cells v
  adjacent := by
    rintro ⟨a,b⟩ ⟨x,y⟩
    simp only [cellAdj,rotateCell,Equiv.coe_fn_mk,rotC, Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq]
    omega
def translateCell (a b:ℤ) : Equiv.Perm Cell where
  toFun := fun c=>transC c a b
  invFun := fun c=>transC c (-a) (-b)
  left_inv := by rintro ⟨x,y⟩;simp [transC]
  right_inv := by rintro ⟨x,y⟩;simp [transC]
def translateVert (a b:ℤ) : Equiv.Perm Vertex where
  toFun := fun v=>transV v a b
  invFun := fun v=>transV v (-a) (-b)
  left_inv := by intro v;exact translate_back v a b
  right_inv := by intro v;simpa using translate_back v (-a) (-b)
def translateAuto (a b:ℤ) : Auto where
  cell := translateCell a b
  vert := translateVert a b
  cells v := trans_cells v a b
  adjacent := by
    rintro ⟨x,y⟩ ⟨p,q⟩
    simp only [cellAdj,translateCell,Equiv.coe_fn_mk,transC,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq]
    omega
def rotIter : ℕ→Auto
  | 0=>ident
  | n+1=>(rotIter n).trans rotateAuto
theorem rotIter_vert (n:ℕ) (v:Vertex):(rotIter n).vert v=(rotV^[n]) v:=by
  induction n generalizing v with
  | zero=>rfl
  | succ n ih=>
    change rotV ((rotIter n).vert v)=(rotV^[n+1]) v
    rw [ih,Function.iterate_succ_apply']
def certAuto (a b:ℤ) (n:Fin 6) (f:Bool) (dx dy:ℤ):Auto:=
  (((translateAuto a b).trans (if f then swap else ident)).trans (rotIter n.val)).trans (translateAuto dx dy)
theorem certAuto_vert (a b:ℤ) (n:Fin 6) (f:Bool) (dx dy:ℤ) (v:Vertex):
    (certAuto a b n f dx dy).vert v=isoV n f dx dy (transV v a b):=by
  cases f <;>
  simp only [certAuto,Auto.trans,Equiv.trans_apply, Bool.false_eq_true,if_false,if_true,
    translateAuto,translateVert,Equiv.coe_fn_mk,isoV,symV,swap,swapVert,ident,Equiv.refl_apply,refV,rotIter_vert]
theorem path_auto {u v w x:Vertex} (huv:Astra2.Zz001.Geometry.Zz007.lace u v)
    (hvw:Astra2.Zz001.Geometry.Zz007.lace v w) (hwx:Astra2.Zz001.Geometry.Zz007.lace w x)
    (hc:({u,v,w,x}:Finset Vertex).card=4):
    ∃ e:Auto,∃ s:Fin 3,({u,v,w,x}:Finset Vertex).image e.vert=coreSet s:=by
  obtain ⟨a,b,s,n,f,dx,dy,h⟩:=path_orientation huv hvw hwx hc
  refine ⟨certAuto a b n f dx dy,s,?_⟩
  have he:((certAuto a b n f dx dy).vert:Vertex→Vertex)=(fun y=>isoV n f dx dy (transV y a b)):=funext (certAuto_vert a b n f dx dy)
  rw [he]
  exact h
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
lemma Zz016 (a b : ℤ) (s : Bool) {z : Cell}
    (hz : z∈cellsOf (a,b,s)) : a≤ z.1 ∧ b≤ z.2 := by
  cases s <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hz
  all_goals rcases hz with rfl|rfl|rfl <;> simp <;> omega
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
def Full (H:Finset Cell) (u:Vertex):Prop:=cellsOf u⊆H
def Closed (H:Finset Cell) (C:Finset Vertex):Prop:=
  (∀ a∈C,Full H a)∧∀ a∈C,∀ p,Full H p→p∉C→(cellsOf a∩cellsOf p).card≤1
def ThreeScope (H:Finset Cell):Prop:=
  ∀ u v w:Vertex,Full H u→Full H v→Full H w→u≠w→lace u v→lace v w→Closed H {u,v,w}
def FourScope (H:Finset Cell):Prop:=
  ∀ u v w z:Vertex,Full H u→Full H v→Full H w→Full H z→u≠w→v≠z→u≠z→lace u v→lace v w→lace w z→Closed H {u,v,w,z}
def FourPath (H:Finset Cell):Prop:=
  ∃ u v w z:Vertex,Full H u∧Full H v∧Full H w∧Full H z∧u≠w∧v≠z∧u≠z∧lace u v∧lace v w∧lace w z
def star (v:Vertex):Finset Vertex:=insert v (Finset.univ.image (nbr v))
def FullStar (H:Finset Cell):Prop:=∃ v:Vertex,∀ w∈star v,Full H w
theorem closed_restrict {S H:Finset Cell} {C:Finset Vertex} (hs:S⊆H)
    (h:Closed H C) (hf:∀ v∈C,Full S v):Closed S C:=
  ⟨hf,fun a ha p hp hnot=>h.2 a ha p (hp.trans hs) hnot⟩
theorem four_restrict {S H:Finset Cell} (hs:S⊆H) (h:FourScope H):FourScope S:=by
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  apply closed_restrict hs (h u v w z (hu.trans hs) (hv.trans hs) (hw.trans hs) (hz.trans hs) huw hvz huz huv hvw hwz)
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>assumption
theorem nbr_inj (v:Vertex):Function.Injective (nbr v):=by
  rintro i j
  rcases v with ⟨a,b,z⟩
  cases z <;>fin_cases i <;>fin_cases j <;>simp [nbr,Prod.mk.injEq] <;>omega
theorem nbr_lace (v:Vertex) (i:Fin 3):lace v (nbr v i):=
  (nbr_complete v _).mpr ⟨i,rfl⟩
theorem center_mem (v:Vertex):v∈star v:=Finset.mem_insert_self _ _
theorem nbr_mem (v:Vertex) (i:Fin 3):nbr v i∈star v:=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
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
theorem path_card {u v w z:Vertex} (huw:u≠w) (hvz:v≠z) (huz:u≠z)
    (huv:lace u v) (hvw:lace v w) (hwz:lace w z):({u,v,w,z}:Finset Vertex).card=4:=by
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  · simpa using hwz.1
  · simp [hvw.1,hvz]
  · simp [huv.1,huw,huz]
end HuckelFourScope428
end


-- HuckelRootPortAttach211
section
open HuckelRootGeometry194
namespace HuckelRootPortAttach211
def vertexAdjacent (v w:Vertex):Prop:=(cells v∩cells w).card=2
instance (v w:Vertex):Decidable (vertexAdjacent v w):=by unfold vertexAdjacent;infer_instance
end HuckelRootPortAttach211
end


-- HuckelFourLoaded219
section
open scoped Matrix BigOperators ComplexConjugate Classical
open HuckelRootGeometry194 HuckelRootPortAttach211
namespace HuckelFourLoaded219
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsEdge verts)
open Astra2.Zz001.Geometry.Zz007 (lace_up lace_down)
lemma edge_symm {H:Finset Cell} {u v:Vertex} (h:IsEdge H u v):IsEdge H v u:=by
  obtain ⟨h1,h2,h3⟩:=h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩
lemma ownEdge_color {H:Finset Cell} {u v:Vertex} (h:IsEdge H u v):u.2.2≠v.2.2:=by
  rcases u with ⟨a,b,t⟩
  have hl:Astra2.Zz001.Geometry.Zz007.lace (a,b,t) v:=⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp
noncomputable def phaseZ (θ:Vertex→Vertex→ℝ) (u v:Vertex):ℂ:=Complex.exp (Complex.I*(θ u v:ℂ))
lemma phaseZ_star (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v) (u v:Vertex):
    star (phaseZ θ u v)=phaseZ θ v u:=by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]
noncomputable def weightedAdj {ι:Type*} (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex):Matrix ι ι ℂ:=by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then (W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0
noncomputable def loadedShift {ι:Type*} [DecidableEq ι] (H:Finset Cell) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (f:ι→Vertex) (t:ℝ):Matrix ι ι ℂ:=by
  classical
  exact fun i j=>if i=j then ((r (f i))^2:ℝ) else
    if IsEdge H (f i) (f j) then Complex.I*(t:ℂ)*(W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0
lemma loadedShift_apply {ι:Type*} [DecidableEq ι] (H:Finset Cell) (θ W:Vertex→Vertex→ℝ)
    (r:Vertex→ℝ) (f:ι→Vertex) (t:ℝ) (i j:ι):
    loadedShift H θ W r f t i j=if i=j then (((r (f i))^2:ℝ):ℂ) else
      if IsEdge H (f i) (f j) then Complex.I*(t:ℂ)*(W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0:=by
  classical
  rfl
lemma weightedAdj_apply {ι:Type*} (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex) (i j:ι):
    weightedAdj H θ W f i j=if IsEdge H (f i) (f j) then (W (f i) (f j):ℂ)*phaseZ θ (f i) (f j) else 0:=by
  classical
  rfl
theorem adj_hermitian {ι:Type*} (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (f:ι→Vertex)
    (hθ:∀ u v,θ v u= -θ u v)(hW:∀ u v,W v u=W u v):
    (weightedAdj H θ W f)ᴴ=weightedAdj H θ W f:=by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,weightedAdj_apply,weightedAdj_apply]
  by_cases h:IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (edge_symm h),star_mul,phaseZ_star θ hθ,hW]
    simp <;> ring
  · have h':¬IsEdge H (f j) (f i):=fun H=>h (edge_symm H)
    simp [h,h']
end HuckelFourLoaded219
end


-- HuckelSafeSectorUpdate317
section
open scoped Matrix BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourLoaded219
namespace HuckelSafeSectorUpdate317
def protectedAt (H:Finset Cell) (u:Vertex):Prop:=
  ∃ w:Vertex,cells w⊆H ∧ (u=w∨vertexAdjacent w u)
def coreProtected (H:Finset Cell) (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ):Prop:=
  ∀ u,protectedAt H u → r u=1 ∧ ∀ v,W u v=1∧W v u=1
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
end HuckelSafeSectorUpdate317
end


-- HuckelLatticeGood425
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge IsBenzenoid cellsOf)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourLoaded219 HuckelSafeSectorUpdate317
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelLatticeGood425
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
theorem loaded_reindex (e:Auto) (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val:verts (H.image e.cell)→Vertex) t).submatrix (e.vertexEquiv H) (e.vertexEquiv H)=
      loadedShift H θ W r (Subtype.val:verts H→Vertex) t:=by
  ext u v
  have he (z:verts H):(e.vertexEquiv H z).val=e.vert z.val:=rfl
  simp only [Matrix.submatrix_apply,loadedShift_apply,he,(e.vertexEquiv H).injective.eq_iff,
    Auto.phase,Auto.diag,phaseZ,Equiv.symm_apply_apply,e.edge_iff]
theorem det_loaded (e:Auto) (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val:verts (H.image e.cell)→Vertex) t).det=
    (loadedShift H θ W r (Subtype.val:verts H→Vertex) t).det:=by
  rw [←Matrix.det_submatrix_equiv_self (e.vertexEquiv H),loaded_reindex]
theorem good_back (e:Auto) (H:Finset Cell) (hg:Good (H.image e.cell)):Good H:=by
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hh:=hg (e.phase θ) (fun u v=>hθ _ _) (e.phase W) (e.phase W') (fun u v=>hW _ _)
    (fun u v=>hW' _ _) (fun u v=>hn _ _) (fun u v=>hle _ _) (e.diag r) (e.diag r')
    (fun u=>hr _) (fun u=>hrle _) (protected_map e W r hp) (protected_map e W' r' hp') t ht
  rw [show (fun _ _:Vertex=>(0:ℝ))=e.phase (fun _ _=>0) from rfl,det_loaded,det_loaded] at hh
  exact hh
theorem full_map (e:Auto) {H:Finset Cell} {C:Finset Vertex} (h:∀ w∈C,cells w⊆H):
    ∀ w∈C.image e.vert,cells w⊆H.image e.cell:=by
  intro w hw
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
  exact (e.full_iff H v).mpr (h v hv)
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
def H1 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 → let X : ℂ := v 0; let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]; let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]; let e (φ : Fin 6 → ℝ) (i : Fin 6) := X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)); let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X); (M θ).det.re≤(M 0).det.re
def H2 : Prop :=
  let V := ℤ×ℤ×Bool; let G (H : Finset (ℤ×ℤ)) : Prop := (∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ), (∀ u v,θ v u= -θ u v) → (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤ W u v ∧ W u v≤ W' u v) → (∀ u,1≤ r u ∧ r u≤ r' u) → (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) → r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t → let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ := fun i j=>(if i=j then (R i:ℂ)^2 else 0)+ Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j; ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖); ∀ H,IsBenzenoid H → (∀ u v w,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (∀ a∈({u,v,w}:Finset V),cellsOf a⊆H) ∧ ∀ a∈({u,v,w}:Finset V),∀ z,cellsOf z⊆H → z∉({u,v,w}:Finset V) → (cellsOf a∩cellsOf z).card≤1) → G H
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


-- HuckelNewParent457
section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
namespace HuckelNewParent457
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


-- HuckelNewInterface458
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid verts hamiltonian)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourLoaded219 HuckelSafeSectorUpdate317 HuckelFourScope428 HuckelH3Interface429
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelNewInterface458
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
def Smaller (H:Finset Cell):Prop:=∀ K,K⊆H→K.card<H.card→IsBenzenoid K→G K
def NoPath (H:Finset Cell):Prop:=¬FourPath H
theorem no_path_restrict {H K:Finset Cell} (h:NoPath H) (hsub:K⊆H):NoPath K:=by
  intro hK
  obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩:=hK
  exact h ⟨u,v,w,z,hu.trans hsub,hv.trans hsub,hw.trans hsub,hz.trans hsub,huw,hvz,huz,huv,hvw,hwz⟩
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
theorem closed_map_exact (e:Auto) {H:Finset Cell} {C:Finset Vertex}
    (h:Closed H C):Closed (H.image e.cell) (C.image e.vert):=by
  refine ⟨HuckelLatticeGood425.full_map e h.1,?_⟩
  intro v hv w hw hnot
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨z,rfl⟩:=e.vert.surjective w
  rw [e.inter_card]
  exact h.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))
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
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelCoreOrientation195 HuckelLatticeOrientation424 HuckelLatticeGood425 HuckelFourScope428
open Astra2.Zz001.Geometry.Zz007 (lace)
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelNewOrientation459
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
def pattern0 (a b:ℤ):Finset Vertex:={(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}
def pattern2 (a b:ℤ):Finset Vertex:={(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)}
def toCore0 (a b:ℤ):Auto:=certAuto (-a) (-b) 1 true 1 (-1)
def toCore2 (a b:ℤ):Auto:=certAuto (-a) (-b) 0 false 0 (-1)
theorem pattern0_transfer (a b:ℤ):(pattern0 a b).image (toCore0 a b).vert=coreSet 0:=by
  have h:(pattern0 a b).image (fun y=>transV y (-a) (-b))=pattern0 0 0:=by
    simp [pattern0,transV]
  have he:((toCore0 a b).vert:Vertex→Vertex)=(isoV 1 true 1 (-1))∘(fun y=>transV y (-a) (-b)):=by
    funext v;exact certAuto_vert _ _ _ _ _ _ _
  rw [he,←Finset.image_image,h]
  decide +kernel
theorem pattern2_transfer (a b:ℤ):(pattern2 a b).image (toCore2 a b).vert=coreSet 2:=by
  have h:(pattern2 a b).image (fun y=>transV y (-a) (-b))=pattern2 0 0:=by
    simp [pattern2,transV]
  have he:((toCore2 a b).vert:Vertex→Vertex)=(isoV 0 false 0 (-1))∘(fun y=>transV y (-a) (-b)):=by
    funext v;exact certAuto_vert _ _ _ _ _ _ _
  rw [he,←Finset.image_image,h]
  decide +kernel
theorem no_star_path_indices : ∀ i j k l:Fin 4,i≠k→j≠l→i≠l→
    vertexAdjacent (core 1 i) (core 1 j)→vertexAdjacent (core 1 j) (core 1 k)→
    vertexAdjacent (core 1 k) (core 1 l)→False:=by decide +kernel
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


-- HuckelPublicCoulson416
section
section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators
namespace Astra2.Zz001.Geometry
namespace Zz005
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)
lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]
lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring
lemma Zz334 (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh
lemma Zz335 (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring
theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => Zz335 (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => Zz335 (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => Zz334 (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => Zz334 (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)
end Zz005
end Astra2.Zz001.Geometry
end
section
open Matrix Polynomial Complex Finset
open scoped BigOperators
namespace Astra2.Zz001.Geometry
namespace Zz008
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A
lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring
lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]
lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring
end Zz008
end Astra2.Zz001.Geometry
end
end


-- HuckelType0Energy417
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (verts IsEdge IsBenzenoid hamiltonian traceAbs)
open HuckelRootGeometry194 HuckelRootPortAttach211 HuckelFourLoaded219 HuckelSafeSectorUpdate317
open Astra2.Zz001.Geometry
namespace HuckelType0Energy417
lemma ham_adj (H:Finset Cell) (θ:Vertex→Vertex→ℝ):
    hamiltonian H θ=weightedAdj H θ (fun _ _=>1) (Subtype.val:verts H→Vertex):=by
  ext i j;by_cases h:IsEdge H i.val j.val <;>simp [hamiltonian,weightedAdj_apply,h,phaseZ]
lemma scaled_loaded (H:Finset Cell) (θ:Vertex→Vertex→ℝ) (t:ℝ):
    Zz008.scaled (hamiltonian H θ) t=loadedShift H θ (fun _ _=>1) (fun _=>1) (Subtype.val:verts H→Vertex) t⁻¹:=by
  ext i j
  by_cases hij:i=j
  · subst j;have he:¬IsEdge H i.val i.val:=fun h=>h.1 rfl
    simp [Zz008.scaled,hamiltonian,loadedShift_apply,Matrix.one_apply,he]
  · by_cases he:IsEdge H i.val j.val
    · simp [Zz008.scaled,hamiltonian,loadedShift_apply,Matrix.one_apply,hij,he,phaseZ,div_eq_mul_inv]
    · simp [Zz008.scaled,hamiltonian,loadedShift_apply,Matrix.one_apply,hij,he]
lemma good_energy (H:Finset Cell) (hg:Good H) (θ:Vertex→Vertex→ℝ) (hθ:∀ u v,θ v u= -θ u v):
    traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  have ha:(hamiltonian H θ).IsHermitian:=by rw [ham_adj];exact adj_hermitian _ _ _ _ hθ (by simp)
  have hb:(hamiltonian H fun _ _=>0).IsHermitian:=by rw [ham_adj];exact adj_hermitian _ _ _ _ (by simp) (by simp)
  have hc:coreProtected H (fun _ _=>1) (fun _=>1):=by intro u _;simp
  have hdet (t:ℝ) (ht:0<t):‖(Zz008.scaled (hamiltonian H θ) t).det‖≤‖(Zz008.scaled (hamiltonian H fun _ _=>0) t).det‖:=by
    rw [scaled_loaded,scaled_loaded]
    exact hg θ hθ _ _ (by simp) (by simp) (by simp) (by simp) _ _ (by simp) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [Zz008.root_mass _ ha,Zz008.root_mass _ hb]
  apply Zz005.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←Zz008.determinant_norm_sq _ ha t ht,←Zz008.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2
end HuckelType0Energy417
end


-- HuckelNewInduction462
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid hamiltonian traceAbs)
open HuckelRootGeometry194 HuckelSafeSectorUpdate317 HuckelFourScope428 HuckelLatticeGood425 HuckelNewInterface458 HuckelNewOrientation459
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelNewInduction462
theorem canonical_from_pattern0 (h:HuckelNewParent457.H1) (K:Finset Cell) (hk:IsBenzenoid K)
    (hc:Closed K (coreSet 0)) (hs:∀ J,J⊆K.image (inverseAuto (toCore0 0 0)).cell→J.card<K.card→IsBenzenoid J→Good J):
    Good K:=by
  let e:=inverseAuto (toCore0 0 0)
  let J:=K.image e.cell
  have hj:IsBenzenoid J:=e.benzenoid hk
  have he:((coreSet 0).image e.vert)=pattern0 0 0:=by
    rw [←pattern0_transfer 0 0,Finset.image_image]
    simp [e,inverseAuto]
  have hcl:Closed J (pattern0 0 0):=by rw [←he];exact closed_map_exact e hc
  have hsm:Smaller J:=by
    intro S hsub hlt hB
    apply good_to_literal
    exact hs S hsub (hlt.trans_eq (Finset.card_image_of_injective K e.cell.injective)) hB
  exact good_back e K (literal_to_good (h J 0 0 hj hcl hsm))
theorem canonical_from_pattern2 (h:HuckelNewParent457.H2) (K:Finset Cell) (hk:IsBenzenoid K)
    (hc:Closed K (coreSet 2)) (hs:∀ J,J⊆K.image (inverseAuto (toCore2 0 0)).cell→J.card<K.card→IsBenzenoid J→Good J):
    Good K:=by
  let e:=inverseAuto (toCore2 0 0)
  let J:=K.image e.cell
  have hj:IsBenzenoid J:=e.benzenoid hk
  have he:((coreSet 2).image e.vert)=pattern2 0 0:=by
    rw [←pattern2_transfer 0 0,Finset.image_image]
    simp [e,inverseAuto]
  have hcl:Closed J (pattern2 0 0):=by rw [←he];exact closed_map_exact e hc
  have hsm:Smaller J:=by
    intro S hsub hlt hB
    apply good_to_literal
    exact hs S hsub (hlt.trans_eq (Finset.card_image_of_injective K e.cell.injective)) hB
  exact good_back e K (literal_to_good (h J 0 0 hj hcl hsm))
theorem all_good (h0:HuckelNewParent457.H1) (h2:HuckelNewParent457.H2)
    (hbase:∀ H,IsBenzenoid H→NoPath H→Good H) (H:Finset Cell)
    (hB:IsBenzenoid H) (hs:FourScope H):Good H:=by
  classical
  induction hn:H.card using Nat.strong_induction_on generalizing H with
  | _ n ih=>
    by_cases hp:FourPath H
    · obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩:=hp
      have hc:=hs u v w z hu hv hw hz huw hvz huz huv hvw hwz
      obtain ⟨e,s,hcase,he⟩:=path_auto_nonstar huv hvw hwz huw hvz huz
      let K:=H.image e.cell
      have hk:IsBenzenoid K:=e.benzenoid hB
      have hcard:K.card=n:=(Finset.card_image_of_injective H e.cell.injective).trans hn
      have hclosed:Closed K (coreSet s):=by rw [←he];exact closed_map_exact e hc
      have hscope:FourScope K:=four_scope_map e hs
      apply good_back e H
      rcases hcase with rfl|rfl
      · apply canonical_from_pattern0 h0 K hk hclosed
        intro J hsub hlt hB
        exact ih _ (hlt.trans_eq hcard) J hB
          (four_restrict hsub (four_scope_map (inverseAuto (toCore0 0 0)) hscope)) rfl
      · apply canonical_from_pattern2 h2 K hk hclosed
        intro J hsub hlt hB
        exact ih _ (hlt.trans_eq hcard) J hB
          (four_restrict hsub (four_scope_map (inverseAuto (toCore2 0 0)) hscope)) rfl
    · exact hbase H hB hp
theorem exact_H4 : HuckelNewParent457.H4:=by
  intro h0 h2 hbase H hB hs θ hθ
  have hb:∀ H,IsBenzenoid H→NoPath H→Good H:=by
    intro K hK hn
    apply literal_to_good
    apply hbase K hK
    intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
    exact hn ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩
  exact HuckelType0Energy417.good_energy H (all_good h0 h2 hb H hB hs) θ hθ
end HuckelNewInduction462
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := HuckelNewInduction462.exact_H4
