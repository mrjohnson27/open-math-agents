import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Exact protected weighted lattice induction for the four-center-bounded region, conditional on the two native local joins and the no-four-path base. Credit: @nlhoahiep (original problem), reduction authors, @damred for prior lattice, weighted determinant, Coulson and structural decomposition; earlier public catacondensed and triangular geometry helpers are credited to their original authors (Lieb–Loss, Macris–Nachtergaele). This proves only the structural induction, not the three hypotheses. -/

-- HuckelRootGeometry194
section
open scoped BigOperators
namespace HuckelRootGeometry194
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
def cells (v : Vertex) : Finset Cell :=
  match v with
  | (a,b,true) => {(a,b),(a+1,b),(a,b+1)}
  | (a,b,false) => {(a+1,b),(a,b+1),(a+1,b+1)}
def corners (c : Cell) : Finset Vertex :=
  let (a,b) := c
  {(a,b,true),(a-1,b,true),(a,b-1,true),(a-1,b-1,false),(a-1,b,false),(a,b-1,false)}
def adj (c d : Cell) : Prop :=
  (d.1-c.1,d.2-c.2) ∈ ({(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)} : Finset Cell)
instance (c d : Cell) : Decidable (adj c d) := by unfold adj; infer_instance
def root (s : Fin 3) : Fin 6 → Cell :=
  (![![(0, 0), (0, 1), (0, 2), (1, (-1)), (1, 0), (1, 1)], ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], ![(0, 0), (0, 1), (1, (-1)), (1, 0), (1, 1), (2, (-1))]]) s
def core (s : Fin 3) : Fin 4 → Vertex :=
  (![![(0, (-1), false), (0, 0, false), (0, 0, true), (0, 1, true)], ![(0, 0, false), (0, 0, true), (0, 1, true), (1, 0, true)], ![(0, (-1), false), (0, 0, false), (0, 0, true), (1, (-1), true)]]) s
def port (s : Fin 3) : Fin 6 → Vertex :=
  (![![((-1), 0, false), ((-1), 1, false), (0, 1, false), (1, 0, true), (1, (-1), true), (0, (-1), true)], ![((-1), 0, false), ((-1), 1, false), (0, 1, false), (1, 0, false), (1, (-1), false), (0, (-1), false)], ![((-1), 0, false), (0, 1, true), (1, 0, true), (1, (-1), false), (1, (-2), false), (0, (-1), true)]]) s
def edge (s : Fin 3) : Fin 9 → Fin 6 × Fin 6 :=
  (![![(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 5), (3, 4), (4, 5)], ![(0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5)], ![(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (3, 5)]]) s
def deleted (s : Fin 3) : Finset (Fin 9) :=
  (![{0, 1, 3, 8}, {0, 2, 3, 7}, {0, 1, 4, 6}]) s
def coreInc (s : Fin 3) : Fin 9 → Finset (Fin 4) :=
  (![![{2}, {0}, {0, 2}, {3}, {1, 2}, {1, 3}, {3}, {0}, {1}], ![{1}, {1}, {2}, {0, 1}, {0, 2}, {2}, {0, 3}, {3}, {3}], ![{2}, {0}, {0, 2}, {1, 2}, {1}, {0, 3}, {3}, {1}, {3}]]) s
def portInc (s : Fin 3) : Fin 9 → Finset (Fin 6) :=
  (![![{0}, {5}, ∅, {1}, ∅, ∅, {2}, {4}, {3}], ![{0}, {5}, {1}, ∅, ∅, {2}, ∅, {4}, {3}], ![{0}, {5}, ∅, ∅, {1}, ∅, {4}, {2}, {3}]]) s
def outside (s : Fin 3) : Fin 6 → Cell :=
  (![![((-1), 1), ((-1), 1), ((-1), 2), (2, (-1)), (2, 0), (1, 2)], ![((-1), 1), ((-1), 1), ((-1), 2), (2, (-1)), (1, 2), (2, 1)], ![((-1), 1), ((-1), 1), (2, (-2)), (2, 0), (0, 2), (2, 0)]]) s
def parent (s : Fin 3) : Fin 6 → Fin 6 :=
  (![![0, 4, 5, 4, 0, 1], ![0, 4, 4, 0, 3, 4], ![0, 3, 3, 0, 3, 3]]) s
def level (s : Fin 3) : Fin 6 → ℕ :=
  (![![0, 2, 4, 2, 1, 3], ![0, 3, 3, 1, 2, 3], ![0, 2, 2, 1, 2, 2]]) s
def rootSet (s : Fin 3) : Finset Cell := Finset.univ.image (root s)
def coreSet (s : Fin 3) : Finset Vertex := Finset.univ.image (core s)
def portSet (s : Fin 3) : Finset Vertex := Finset.univ.image (port s)
def edgeMatch (s : Fin 3) (e : Fin 9) (i j : Fin 6) : Prop :=
  edge s e = (i,j) ∨ edge s e = (j,i)
instance (s : Fin 3) (e : Fin 9) (i j : Fin 6) :
    Decidable (edgeMatch s e i j) := by unfold edgeMatch; infer_instance
theorem root_inj : ∀ (s : Fin 3) (i j : Fin 6), root s i = root s j → i = j := by
  decide
theorem exact_adj : ∀ (s : Fin 3) (i j : Fin 6),
    adj (root s i) (root s j) ↔ ∃ e : Fin 9, edgeMatch s e i j := by
  decide
theorem exact_faces : ∀ (s : Fin 3) (e : Fin 9),
    corners (root s (edge s e).1) ∩ corners (root s (edge s e).2) =
      (coreInc s e).image (core s) ∪ (portInc s e).image (port s) := by
  decide
theorem core_full : ∀ (s : Fin 3) (i : Fin 4), cells (core s i) ⊆ rootSet s := by
  decide
theorem port_missing : ∀ (s : Fin 3) (j : Fin 6),
    (cells (port s j) \ rootSet s).card = 1 ∧
      ∃ i : Fin 4, (cells (port s j) ∩ cells (core s i)).card = 2 := by
  decide
theorem root_absent_neighbor : ∀ (s : Fin 3) (i : Fin 6),
    adj (root s i) (outside s i) ∧ outside s i ∉ rootSet s ∧
      ∃ j : Fin 6, cells (port s j) \ rootSet s = {outside s i} := by
  decide
theorem parent_tree : ∀ (s : Fin 3) (i : Fin 6), i ≠ 0 →
    level s (parent s i) < level s i ∧
      ∃ e : Fin 9, e ∉ deleted s ∧ edgeMatch s e i (parent s i) := by
  decide
def evalFace (s : Fin 3) (e : Fin 9) (f : Fin 4 → ZMod 2) : ZMod 2 :=
  ∑ i ∈ coreInc s e, f i
theorem deleted_rank : ∀ (s : Fin 3) (f : Fin 4 → ZMod 2),
    (∀ e : Fin 9, e ∈ deleted s → evalFace s e f = 0) →
      ∀ i : Fin 4, f i = 0 := by
  decide
theorem cycle_cut (s : Fin 3) (f : Fin 4 → ZMod 2) (g : Fin 9 → ZMod 2)
    (h : ∀ e, g e = evalFace s e f)
    (hz : ∀ e ∈ deleted s, g e = 0) : ∀ e, g e = 0 := by
  have hzero : ∀ i, f i = 0 := deleted_rank s f (fun e he => (h e).symm.trans (hz e he))
  intro e
  rw [h]
  simp [evalFace,hzero]
end HuckelRootGeometry194
end


-- HuckelFiveCensus565
section
open HuckelRootGeometry194
namespace HuckelFiveCensus565
abbrev Shape:=Finset Vertex
def nbr (v:Vertex):Finset Vertex:=
  match v with
  | (a,b,true)=>{(a,b,false),(a-1,b,false),(a,b-1,false)}
  | (a,b,false)=>{(a,b,true),(a+1,b,true),(a,b+1,true)}
def grow (S:Shape):Finset Shape:=((S.biUnion nbr)\S).image (fun v=>insert v S)
def anchored : ℕ→Finset Shape
  | 0=>{{(0,0,false)}}
  | n+1=>(anchored n).biUnion grow
def fSwap (v:Vertex):Vertex:=(v.2.1,v.1,v.2.2)
def fShear (v:Vertex):Vertex:=(-v.1-v.2.1-(if v.2.2 then 0 else 1),v.2.1,v.2.2)
def fFlip (v:Vertex):Vertex:=(-v.1,-v.2.1,!v.2.2)
def gen (i:Fin 3) (v:Vertex):Vertex:=if i=0 then fSwap v else if i=1 then fShear v else fFlip v
def trans (w:List (Fin 3)) (v:Vertex):Vertex:=w.foldl (fun u i=>gen i u) v
def translate (u v:Vertex):Vertex:=(v.1-u.1,v.2.1-u.2.1,v.2.2)
def words:Finset (List (Fin 3)):={[],[0],[1],[2],[0,1],[0,2],[1,0],[1,2],[0,1,0],[0,1,2],[1,0,2],[0,1,0,2]}
def proto (i:Fin 4):Shape:=(![{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)}]) i
def orbitOne (S:Shape) (w:List (Fin 3)):Finset Shape:=
  let X:=S.image (trans w)
  (X.filter (fun u=>u.2.2=false)).image (fun u=>X.image (translate u))
def orbits (i:Fin 4):Finset Shape:=words.biUnion (orbitOne (proto i))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_census:anchored 4=Finset.univ.biUnion orbits:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_sizes:(orbits 0).card=15 ∧ (orbits 1).card=30 ∧ (orbits 2).card=30 ∧ (orbits 3).card=15:=by decide +kernel
end HuckelFiveCensus565
end


-- HuckelFiveCensusBridge566
section
open HuckelRootGeometry194 HuckelFiveCensus565
namespace HuckelFiveCensusBridge566
inductive Built : ℕ → Shape → Prop
  | base : Built 0 {(0,0,false)}
  | extend {n:ℕ} {S:Shape} {v:Vertex} : Built n S → v∉S →
      (∃ u∈S,v∈nbr u) → Built (n+1) (insert v S)
theorem built_mem {n:ℕ} {S:Shape} (h:Built n S):S∈anchored n:=by
  induction h with
  | base=>simp [anchored]
  | @extend n S v h hn ha ih=>
    rw [anchored,Finset.mem_biUnion]
    refine ⟨S,ih,?_⟩
    unfold grow
    apply Finset.mem_image.mpr
    refine ⟨v,?_,rfl⟩
    rw [Finset.mem_sdiff,Finset.mem_biUnion]
    exact ⟨ha,hn⟩
theorem orbit_of_built {S:Shape} (h:Built 4 S):∃ i:Fin 4,S∈orbits i:=by
  have hm:=built_mem h
  rw [exact_census,Finset.mem_biUnion] at hm
  obtain ⟨i,_,hi⟩:=hm
  exact ⟨i,hi⟩
end HuckelFiveCensusBridge566
end


-- HuckelFiveConnected575
section
open HuckelRootGeometry194 HuckelFiveCensus565 HuckelFiveCensusBridge566
namespace HuckelFiveConnected575
abbrev origin:Vertex:=(0,0,false)
inductive Reach (S:Shape) (a:Vertex) : Vertex → Prop
  | base : a∈S  →  Reach S a a
  | step {u v:Vertex} : Reach S a u  →  v∈S  →  v∈nbr u  →  Reach S a v
def Connected (S:Shape) (a:Vertex):Prop:=a∈S ∧ ∀ v∈S,Reach S a v
theorem cross {S T:Shape} {a b:Vertex} (h:Reach S a b) (ha:a∈T) (hb:b∉T):
    ∃ u∈T,∃ v∈S,v∉T ∧ v∈nbr u:=by
  induction h with
  | base _=>exact False.elim (hb ha)
  | @step u v hReach hv hn ih=>
    by_cases hu:u∈T
    · exact ⟨u,hu,v,hv,hb,hn⟩
    · exact ih hu
theorem built_card {n:ℕ} {S:Shape} (h:Built n S):S.card=n+1:=by
  induction h with
  | base=>simp
  | @extend n S v hb hv ha ih=>rw [Finset.card_insert_of_notMem hv,ih]
theorem build_connected (S:Shape) (h:Connected S origin):Built (S.card-1) S:=by
  classical
  have aux:∀ k:ℕ,∀ (T:Shape) (n:ℕ), S.card-T.card=k → T⊆S → origin∈T → Built n T → Built (S.card-1) S:=by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih=>
      intro T n hk hTS ha hb
      by_cases he:T=S
      · subst T
        have hc:=built_card hb
        have hn:S.card-1=n:=by omega
        simpa [hn] using hb
      · obtain ⟨v,hv,hvn⟩:∃ v∈S,v∉T:=by
          by_contra hno
          push_neg at hno
          exact he (Finset.Subset.antisymm hTS hno)
        obtain ⟨u,hu,w,hw,hwn,hnbr⟩:=cross (h.2 v hv) ha hvn
        let T':Shape:=insert w T
        have hT':T'⊆S:=by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact hw
          · exact hTS hx
        have hcard:T'.card=T.card+1:=Finset.card_insert_of_notMem hwn
        have hle:=Finset.card_le_card hT'
        have hk':S.card-T'.card<k:=by omega
        apply ih _ hk' T' (n+1) rfl hT' (Finset.mem_insert_of_mem ha)
        exact Built.extend hb hwn ⟨u,hu,hnbr⟩
  exact aux (S.card-({origin}:Shape).card) {origin} 0 rfl (by simpa using h.1) (by simp) Built.base
theorem five_connected_census (S:Shape) (h:Connected S origin) (hc:S.card=5):∃ i:Fin 4,S∈orbits i:=by
  apply orbit_of_built
  have hb:=build_connected S h
  simpa [hc] using hb
end HuckelFiveConnected575
end


-- HuckelFiveRoot563
section
open scoped BigOperators
open HuckelRootGeometry194
namespace HuckelFiveRoot563
def root (s:Fin 3):Fin 7→Cell:=(![![(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)],![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)],![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)]]) s
def core (s:Fin 3):Fin 5→Vertex:=(![![(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)],![(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)],![(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)]]) s
def port (s:Fin 3):Fin 7→Vertex:=(![![(-1,0,false),(0,-1,false),(1,0,true),(1,1,true),(0,2,false),(-1,2,false),(-1,1,false)],![(-1,0,false),(0,-1,false),(1,-1,false),(1,0,false),(1,1,true),(0,2,true),(-1,1,false)],![(-1,0,false),(0,-1,false),(1,0,true),(1,0,false),(1,1,false),(0,2,true),(-1,1,false)]]) s
def boundary (s:Fin 3):Fin 20→Vertex:=(![![(-1,0,false),(-1,0,true),(-1,-1,false),(0,-1,true),(0,-1,false),(1,-1,true),(1,-1,false),(1,0,true),(1,0,false),(1,1,true),(1,1,false),(1,2,true),(0,2,false),(0,3,true),(-1,3,false),(-1,3,true),(-1,2,false),(-1,2,true),(-1,1,false),(-1,1,true)],![(-1,0,false),(-1,0,true),(-1,-1,false),(0,-1,true),(0,-1,false),(1,-1,true),(1,-1,false),(2,-1,true),(2,-1,false),(2,0,true),(1,0,false),(1,1,true),(1,1,false),(1,2,true),(0,2,false),(0,2,true),(-1,2,false),(-1,2,true),(-1,1,false),(-1,1,true)],![(-1,0,false),(-1,0,true),(-1,-1,false),(0,-1,true),(0,-1,false),(1,-1,true),(1,-1,false),(1,0,true),(1,0,false),(2,0,true),(2,0,false),(2,1,true),(1,1,false),(1,2,true),(0,2,false),(0,2,true),(-1,2,false),(-1,2,true),(-1,1,false),(-1,1,true)]]) s
def portIndex (s:Fin 3):Fin 7→Fin 20:=(![![0,4,7,9,12,16,18],![0,4,6,10,11,15,18],![0,4,7,8,12,15,18]]) s
def attach (s:Fin 3):Fin 7→Fin 5:=(![![1,1,0,2,4,4,3],![1,1,4,4,2,2,3],![1,1,0,4,4,2,3]]) s
def arcLength (s:Fin 3):Fin 7→ℕ:=(![![4,3,2,3,4,2,2],![4,2,4,1,4,3,2],![4,3,1,4,3,3,2]]) s
def coreEdges (s:Fin 3):Finset (Fin 5×Fin 5):=(![{(0,1),(0,3),(1,0),(2,3),(2,4),(3,0),(3,2),(4,2)},{(0,1),(0,3),(0,4),(1,0),(2,3),(3,0),(3,2),(4,0)},{(0,1),(0,3),(1,0),(2,3),(2,4),(3,0),(3,2),(4,2)}]) s
def rootSet (s:Fin 3):Finset Cell:=Finset.univ.image (root s)
def coreSet (s:Fin 3):Finset Vertex:=Finset.univ.image (core s)
def boundarySet (s:Fin 3):Finset Vertex:=Finset.univ.image (boundary s)
def portSet (s:Fin 3):Finset Vertex:=Finset.univ.image (port s)
def vertices (s:Fin 3):Finset Vertex:=(rootSet s).biUnion corners
def full (s:Fin 3):Finset Vertex:=(vertices s).filter (fun u=>cells u⊆rootSet s)
def honeyAdj (u v:Vertex):Prop:=(cells u∩cells v).card=2
instance (u v:Vertex):Decidable (honeyAdj u v):=by unfold honeyAdj;infer_instance
def edge (s:Fin 3) (u v:Vertex):Prop:=honeyAdj u v ∧ (cells u∩cells v∩rootSet s).Nonempty
instance (s:Fin 3) (u v:Vertex):Decidable (edge s u v):=by unfold edge;infer_instance
theorem root_inj:∀ (s:Fin 3) (i j:Fin 7),root s i=root s j→i=j:=by decide +kernel
theorem core_inj:∀ (s:Fin 3) (i j:Fin 5),core s i=core s j→i=j:=by decide +kernel
theorem boundary_inj:∀ (s:Fin 3) (i j:Fin 20),boundary s i=boundary s j→i=j:=by decide +kernel
theorem full_exact:∀ s:Fin 3,full s=coreSet s:=by decide +kernel
theorem vertices_exact:∀ s:Fin 3,vertices s=coreSet s∪boundarySet s ∧ Disjoint (coreSet s) (boundarySet s):=by decide +kernel
theorem port_index:∀ (s:Fin 3) (j:Fin 7),port s j=boundary s (portIndex s j):=by decide +kernel
theorem arc_index:∀ (s:Fin 3) (j:Fin 7),((portIndex s (j+1)).val+20-(portIndex s j).val)%20=arcLength s j:=by decide +kernel
theorem exact_core:∀ (s:Fin 3) (i j:Fin 5),edge s (core s i) (core s j)↔(i,j)∈coreEdges s:=by decide +kernel
theorem exact_boundary:∀ (s:Fin 3) (i j:Fin 20),edge s (boundary s i) (boundary s j)↔j=i+1∨i=j+1:=by decide +kernel
theorem exact_port_attach:∀ (s:Fin 3) (i:Fin 5) (j:Fin 20),edge s (core s i) (boundary s j)↔∃ k:Fin 7,attach s k=i ∧ portIndex s k=j:=by decide +kernel
theorem port_missing:∀ (s:Fin 3) (i:Fin 7),(cells (port s i)\rootSet s).card=1:=by decide +kernel
end HuckelFiveRoot563
end


-- HuckelPublicCyclePrefix194
section

section
namespace Astra2.Zz000
open scoped SimpleGraph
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
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x
noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i
lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]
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
lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]
lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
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
lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]
theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤A, ∀ b, p a b=0) ∧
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
lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]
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
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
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
namespace Zz007
open FluxParity
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih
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
def edgeDisjointCores (H : Finset Cell) : Prop :=
  ∀ u v : Vertex, cellsOf u⊆H → cellsOf v⊆H → u≠v →
    (cellsOf u∩cellsOf v).card≤1
lemma edgeDisjointCores_restrict {S H : Finset Cell} (hs : S⊆H)
    (h : edgeDisjointCores H) : edgeDisjointCores S := by
  intro u v hu hv hne
  exact h u v (hu.trans hs) (hv.trans hs) hne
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
abbrev F₂ := ZMod 2
noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0
lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]
lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all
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
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel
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


-- HuckelLightLoaded742
section
open scoped Matrix BigOperators ComplexConjugate Classical
open HuckelRootGeometry194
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


-- HuckelRootPortAttach211
section
open scoped BigOperators
open HuckelRootGeometry194
namespace HuckelRootPortAttach211
def arcRoot (s:Fin 3):Fin 6→Fin 6:=(![![1,2,5,4,3,0],![1,2,4,5,3,0],![1,4,3,5,2,0]]) s
def arcLen (s:Fin 3):Fin 6→Nat:=(![![2,4,3,2,4,3],![2,4,2,4,2,4],![3,4,1,4,3,3]]) s
def leftAttach (s:Fin 3):Fin 6→Vertex:=(![![((-1),1,true),((-1),2,true),(1,1,true),(1,(-1),false),(1,(-2),false),((-1),(-1),false)],![((-1),1,true),((-1),2,true),(1,1,true),(2,0,true),(1,(-1),true),(0,(-1),true)],![((-1),1,true),(0,1,false),(1,(-1),false),(2,(-1),true),(1,(-2),true),((-1),(-1),false)]]) s
def rightAttach (s:Fin 3):Fin 6→Vertex:=(![![((-1),1,true),(0,2,true),(1,0,false),(1,(-1),false),(0,(-2),false),((-1),0,true)],![((-1),1,true),(0,2,true),(1,1,true),(2,(-1),true),(1,(-1),true),((-1),0,true)],![((-1),1,false),(1,0,false),(1,0,true),(2,(-2),true),(0,(-2),false),((-1),0,true)]]) s
def coreOf (s:Fin 3):Fin 6→Fin 4:=(![![2,3,3,1,0,0],![1,2,2,3,3,1],![2,1,1,3,3,0]]) s
def rootVerts (s:Fin 3):Finset Vertex:=(rootSet s).biUnion corners
def vertexAdjacent (v w:Vertex):Prop:=(cells v∩cells w).card=2
instance (v w:Vertex):Decidable (vertexAdjacent v w):=by unfold vertexAdjacent;infer_instance
theorem arcRoot_inj : ∀ (s:Fin 3) (i j:Fin 6),arcRoot s i=arcRoot s j→i=j:=by decide +kernel
theorem port_roots : ∀ (s:Fin 3) (j:Fin 6),
    cells (port s j)∩rootSet s={root s (arcRoot s j),root s (arcRoot s (j-1))}:=by decide +kernel
theorem arc_attach_adj : ∀ (s:Fin 3) (j:Fin 6),
    vertexAdjacent (port s j) (leftAttach s j) ∧
    vertexAdjacent (port s (j+1)) (rightAttach s j):=by decide +kernel
theorem arc_attach_same : ∀ (s:Fin 3) (j:Fin 6),
    leftAttach s j=rightAttach s j ↔ arcLen s j=2:=by decide +kernel
theorem arc_attach_interior : ∀ (s:Fin 3) (j:Fin 6),1<arcLen s j→
    leftAttach s j∉coreSet s ∧ leftAttach s j∉portSet s ∧
    rightAttach s j∉coreSet s ∧ rightAttach s j∉portSet s ∧
    cells (leftAttach s j)∩rootSet s={root s (arcRoot s j)} ∧
    cells (rightAttach s j)∩rootSet s={root s (arcRoot s j)}:=by decide +kernel
theorem port_neighbors_finite : ∀ (s:Fin 3) (j:Fin 6),
    ((rootVerts s).filter (fun w=>vertexAdjacent (port s j) w))=
      {core s (coreOf s j),leftAttach s j,rightAttach s (j-1)}:=by decide +kernel
theorem arcLen_pos : ∀ (s:Fin 3) (j:Fin 6),0<arcLen s j:=by decide +kernel
theorem arcLen_one : ∀ (s:Fin 3) (j:Fin 6),arcLen s j=1→
    leftAttach s j=port s (j+1) ∧ rightAttach s j=port s j:=by decide +kernel
end HuckelRootPortAttach211
end


-- HuckelLightGood742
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


-- HuckelLightLattice742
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


-- HuckelLightOrientation742
section
open scoped BigOperators
open HuckelRootGeometry194 (Cell Vertex cells)
open HuckelRootPortAttach211 (vertexAdjacent)
open HuckelFiveCensus565 HuckelFiveConnected575
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf)
open Astra2.Zz001.Geometry.Zz007 (lace)
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelFiveOrientation576
theorem nbr_lace (u v:Vertex):v∈HuckelFiveCensus565.nbr u  ↔  lace u v:=by
  rw [HuckelCoreOrientationBridge195.nbr_complete]
  rcases u with ⟨a,b,s⟩
  cases s <;> simp [HuckelFiveCensus565.nbr,HuckelCoreOrientation195.nbr,Fin.exists_fin_succ] <;> tauto
theorem adjacent_lace (u v:Vertex):vertexAdjacent u v  ↔  lace u v:=by
  unfold vertexAdjacent lace
  change (cells u∩cells v).card=2  ↔  u≠v ∧ (cells u∩cells v).card=2
  constructor
  · intro h
    refine ⟨?_,h⟩
    intro he;subst v
    rcases u with ⟨a,b,s⟩;cases s <;> simp [cells] at h <;> omega
  · exact And.right
def inverse (e:Auto):Auto where
  cell:=e.cell.symm
  vert:=e.vert.symm
  cells v:=by
    have h:=e.cells (e.vert.symm v)
    rw [Equiv.apply_symm_apply] at h
    have hi:=congrArg (fun s:Finset Cell=>s.image e.cell.symm) h
    rw [Finset.image_image] at hi
    simpa [Function.comp_def] using hi.symm
  adjacent c d:=by simpa using (e.adjacent (e.cell.symm c) (e.cell.symm d)).symm
def genAuto (i:Fin 3):Auto:=if i=0 then swap else if i=1 then shear else Astra2.Zz001.Geometry.Zz007.TripleLattice.flip
theorem genAuto_eq (i:Fin 3) (v:Vertex):(genAuto i).vert v=gen i v:=by
  fin_cases i <;> rcases v with ⟨a,b,s⟩ <;> cases s <;>
    simp [genAuto,gen,fSwap,fShear,fFlip,swap,shear,Astra2.Zz001.Geometry.Zz007.TripleLattice.flip,swapVert,shearVert,flipVert] <;> omega
def wordAuto (w:List (Fin 3)):Auto:=w.foldl (fun e i=>e.trans (genAuto i)) ident
theorem wordAuto_general (w:List (Fin 3)) (e:Auto) (v:Vertex):
    (w.foldl (fun e i=>e.trans (genAuto i)) e).vert v=trans w (e.vert v):=by
  induction w generalizing e v with
  | nil=>rfl
  | cons i w ih=>
    change (w.foldl (fun e j=>e.trans (genAuto j)) (e.trans (genAuto i))).vert v=trans w (gen i (e.vert v))
    rw [ih]
    change trans w ((genAuto i).vert (e.vert v))=trans w (gen i (e.vert v))
    rw [genAuto_eq]
theorem wordAuto_eq (w:List (Fin 3)) (v:Vertex):(wordAuto w).vert v=trans w v:=by simpa [wordAuto,ident] using wordAuto_general w ident v
def anchorAuto (v:Vertex):Auto:=if v.2.2 then Astra2.Zz001.Geometry.Zz007.TripleLattice.flip.trans (HuckelLatticeOrientation424.translateAuto v.1 v.2.1)
  else HuckelLatticeOrientation424.translateAuto (-v.1) (-v.2.1)
theorem anchor_origin (v:Vertex):(anchorAuto v).vert v=origin:=by
  rcases v with ⟨a,b,s⟩;cases s <;> simp [anchorAuto,Auto.trans,Astra2.Zz001.Geometry.Zz007.TripleLattice.flip,flipVert,HuckelLatticeOrientation424.translateAuto,HuckelLatticeOrientation424.translateVert,HuckelCoreOrientation195.transV,origin]
theorem map_reach (e:Auto) {S:Shape} {a b:Vertex} (h:Reach S a b):Reach (S.image e.vert) (e.vert a) (e.vert b):=by
  induction h with
  | base ha=>exact Reach.base (Finset.mem_image_of_mem _ ha)
  | step hReach hv hn ih=>
    apply Reach.step ih (Finset.mem_image_of_mem _ hv)
    exact (nbr_lace _ _).mpr ((e.lace_iff _ _).mpr ((nbr_lace _ _).mp hn))
theorem map_connected (e:Auto) {S:Shape} {a:Vertex} (h:Connected S a):Connected (S.image e.vert) (e.vert a):=by
  refine ⟨Finset.mem_image_of_mem _ h.1,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  exact map_reach e (h.2 w hw)
theorem orbit_auto {S:Shape} {i:Fin 4} (h:S∈orbits i):∃ e:Auto,(proto i).image e.vert=S:=by
  unfold orbits at h
  obtain ⟨w,_,hw⟩:=Finset.mem_biUnion.mp h
  unfold orbitOne at hw
  obtain ⟨u,_,he⟩:=Finset.mem_image.mp hw
  let e:Auto:=(wordAuto w).trans (HuckelLatticeOrientation424.translateAuto (-u.1) (-u.2.1))
  refine ⟨e,?_⟩
  rw [←he,Finset.image_image]
  apply Finset.image_congr
  intro v _
  change HuckelCoreOrientation195.transV ((wordAuto w).vert v) (-u.1) (-u.2.1)=HuckelFiveCensus565.translate u (trans w v)
  rw [wordAuto_eq]
  rcases u with ⟨x,y,s⟩;rcases trans w v with ⟨a,b,t⟩;simp [HuckelCoreOrientation195.transV,HuckelFiveCensus565.translate,sub_eq_add_neg]
theorem five_orientation (C:Shape) (a:Vertex) (h:Connected C a) (hc:C.card=5):
    ∃ e:Auto,∃ i:Fin 4,C.image e.vert=proto i:=by
  let e0:=anchorAuto a
  let T:=C.image e0.vert
  have ht:Connected T origin:=by simpa [T,e0,anchor_origin] using map_connected e0 h
  have hcard:T.card=5:=by dsimp [T];rw [Finset.card_image_of_injective _ e0.vert.injective,hc]
  obtain ⟨i,hi⟩:=five_connected_census T ht hcard
  obtain ⟨e1,he1⟩:=orbit_auto hi
  refine ⟨e0.trans (inverse e1),i,?_⟩
  change C.image (e0.vert.trans e1.vert.symm)=proto i
  have hmap:(e0.vert.trans e1.vert.symm:Vertex → Vertex)=e1.vert.symm ∘ e0.vert:=rfl
  rw [hmap,←Finset.image_image]
  change T.image e1.vert.symm=proto i
  rw [←he1,Finset.image_image]
  simp [Function.comp_def]
theorem proto_closed (H:Finset Cell) (C:Shape) (a:Vertex) (h:Connected C a) (hc:C.card=5)
    (hf:∀ u∈C,cells u⊆H)
    (hcl:∀ u∈C,∀ w:Vertex,cells w⊆H → vertexAdjacent u w → w∈C):
    ∃ e:Auto,∃ i:Fin 3,C.image e.vert=HuckelFiveRoot563.coreSet i:=by
  obtain ⟨e,i,hi⟩:=five_orientation C a h hc
  have hf':∀ u∈proto i,cells u⊆H.image e.cell:=by rw [←hi];exact HuckelLatticeGood425.full_map e hf
  have hcl':∀ u∈proto i,∀ w:Vertex,cells w⊆H.image e.cell → vertexAdjacent u w → w∈proto i:=by rw [←hi];exact HuckelLatticeGood425.closed_map e hcl
  fin_cases i
  · exact ⟨e,0,hi.trans (by decide +kernel)⟩
  · exact ⟨e,1,hi.trans (by decide +kernel)⟩
  · exact ⟨e,2,hi.trans (by decide +kernel)⟩
  · have hsub:cells ((0,-1,false):Vertex)⊆H.image e.cell:=by
      have hroot:cells ((0,-1,false):Vertex)⊆(proto 3).biUnion cells:=by decide +kernel
      intro c hc
      obtain ⟨u,hu,huc⟩:=Finset.mem_biUnion.mp (hroot hc)
      exact hf' u hu huc
    have habs:(0,-1,false)∈proto 3:=hcl' (0,0,true) (by decide +kernel) _ hsub (by decide +kernel)
    exact False.elim ((by decide +kernel : (0,-1,false)∉proto 3) habs)
end HuckelFiveOrientation576
end


-- HuckelPublicTriangle427
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
lemma Zz016 (a b : ℤ) (s : Bool) {z : Cell}
    (hz : z∈cellsOf (a,b,s)) : a≤z.1 ∧ b≤z.2 := by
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


-- HuckelLightBranch742
section
open scoped BigOperators
open HuckelRootGeometry194 (Cell Vertex cells)
open HuckelRootPortAttach211 (vertexAdjacent)
open HuckelFiveCensus565 HuckelFiveConnected575 HuckelFiveOrientation576
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf)
open Astra2.Zz001.Geometry.Zz007 (lace Zz017)
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelFiveBranch577
theorem reach_mono {S T:Shape} {a b:Vertex} (hST:S⊆T) (h:Reach S a b):Reach T a b:=by
  induction h with
  | base ha=>exact Reach.base (hST ha)
  | step hReach hv hn ih=>exact Reach.step ih (hST hv) hn
theorem connected_single (a:Vertex):Connected ({a}:Shape) a:=by
  refine ⟨by simp,?_⟩
  intro v hv
  have he:v=a:=Finset.mem_singleton.mp hv
  subst v;exact Reach.base (by simp)
theorem connected_insert {S:Shape} {a p:Vertex} (h:Connected S a)
    (hN:∃ u∈S,p∈HuckelFiveCensus565.nbr u):Connected (insert p S) a:=by
  have hi:S⊆insert p S:=Finset.subset_insert _ _
  refine ⟨hi h.1,?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl|hv
  · obtain ⟨u,hu,hn⟩:=hN
    exact Reach.step (reach_mono hi (h.2 u hu)) (by simp) hn
  · exact reach_mono hi (h.2 v hv)
theorem path4_connected (u v w z:Vertex) (h1:lace u v) (h2:lace v w) (h3:lace w z):
    Connected ({u,v,w,z}:Shape) u:=by
  have h0:=connected_single u
  have hv:=connected_insert h0 ⟨u,by simp,(nbr_lace _ _).mpr h1⟩
  have hw:=connected_insert hv ⟨v,by simp,(nbr_lace _ _).mpr h2⟩
  have hz:=connected_insert hw ⟨w,by simp,(nbr_lace _ _).mpr h3⟩
  have he:insert z (insert w (insert v ({u}:Shape)))=({u,v,w,z}:Shape):=by
    ext a;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  simpa [he] using hz
theorem insert_full {H:Finset Cell} {S:Shape} {v:Vertex}
    (h:∀ u∈S,cellsOf u⊆H) (hv:cellsOf v⊆H):∀ u∈insert v S,cellsOf u⊆H:=by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact hv
  · exact h u hu
theorem adjacent_from_card (u v:Vertex) (h:u≠v) (hc:2≤(cellsOf u∩cellsOf v).card):lace u v:=⟨h,by have hl:=Zz017 u v h;omega⟩
theorem nonclosed_path_to_five {H:Finset Cell}
    (h:¬(∀ u v w z:Vertex,cellsOf u⊆H  →  cellsOf v⊆H  →  cellsOf w⊆H  →  cellsOf z⊆H  →
      u≠w  →  v≠z  →  u≠z  →  lace u v  →  lace v w  →  lace w z  →
      (∀ a∈({u,v,w,z}:Shape),cellsOf a⊆H) ∧
      ∀ a∈({u,v,w,z}:Shape),∀ p,cellsOf p⊆H → p∉({u,v,w,z}:Shape) → (cellsOf a∩cellsOf p).card≤1)):
    ∃ C:Shape,∃ a:Vertex,C.card=5 ∧ Connected C a ∧ (∀ u∈C,cellsOf u⊆H):=by
  classical
  by_contra hn
  apply h
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  let C:Shape:={u,v,w,z}
  have hfull:∀ a∈C,cellsOf a⊆H:=by
    intro a ha;change a∈({u,v,w,z}:Shape) at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨hfull,?_⟩
  intro a ha p hp hpn
  by_contra hc
  have hne:a≠p:=fun he=>hpn (he ▸ ha)
  have hl:=adjacent_from_card a p hne (by omega)
  have hcard:C.card=4:=by
    dsimp [C]
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    · simp [hwz.1]
    · simp [hvw.1,hvz]
    · simp [huv.1,huw,huz]
  have hConn:Connected C u:=path4_connected u v w z huv hvw hwz
  have hpConn:Connected (insert p C) u:=connected_insert hConn ⟨a,ha,(nbr_lace _ _).mpr hl⟩
  have hcard5:(insert p C).card=5:=by rw [Finset.card_insert_of_notMem hpn,hcard]
  exact hn ⟨insert p C,u,hcard5,hpConn,insert_full hfull hp⟩
theorem five_or_six {H:Finset Cell} {C:Shape} {a:Vertex}
    (hc:C.card=5) (hConn:Connected C a) (hf:∀ u∈C,cellsOf u⊆H):
    (∃ e:Auto,∃ i:Fin 3,C.image e.vert=HuckelFiveRoot563.coreSet i) ∨
    ∃ S:Shape,∃ b:Vertex,S.card=6 ∧ Connected S b ∧ (∀ u∈S,cellsOf u⊆H):=by
  classical
  by_cases hcl:∀ u∈C,∀ w:Vertex,cells w⊆H → vertexAdjacent u w → w∈C
  · left;exact proto_closed H C a hConn hc hf hcl
  · right
    push_neg at hcl
    obtain ⟨u,hu,w,hw,hadj,hwn⟩:=hcl
    have hn:w∈HuckelFiveCensus565.nbr u:=(nbr_lace _ _).mpr ((adjacent_lace _ _).mp hadj)
    refine ⟨insert w C,a,?_,connected_insert hConn ⟨u,hu,hn⟩,insert_full hf hw⟩
    rw [Finset.card_insert_of_notMem hwn,hc]
end HuckelFiveBranch577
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


-- HuckelLightStructure742
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid hamiltonian traceAbs)
open HuckelRootGeometry194 (Cell Vertex cells)
open HuckelSafeSectorUpdate317 HuckelFourScope428 HuckelLatticeGood425
open HuckelFiveConnected575 HuckelFiveOrientation576 HuckelFiveBranch577
open HuckelRootPortAttach211 (vertexAdjacent)
open Astra2.Zz001.Geometry.Zz007 (lace lace_symm Zz017)
open Astra2.Zz001.Geometry.Zz007.TripleLattice
namespace HuckelFiveStructure740
theorem closed_map_exact (e:Auto) {H:Finset Cell} {C:Finset Vertex}
    (h:Closed H C):Closed (H.image e.cell) (C.image e.vert):=by
  refine ⟨HuckelLatticeGood425.full_map e h.1,?_⟩
  intro v hv w hw hnot
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨z,rfl⟩:=e.vert.surjective w
  rw [e.inter_card]
  exact h.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))
def FiveScope (H:Finset Cell):Prop:=
  ∀ u v w z p:Vertex,Full H u→Full H v→Full H w→Full H z→Full H p→
    u≠w→v≠z→u≠z→lace u v→lace v w→lace w z→p∉({u,v,w,z}:Finset Vertex)→
    (lace u p∨lace v p∨lace w p∨lace z p)→Closed H {u,v,w,z,p}
def NoFivePath (H:Finset Cell):Prop:=
  ∀ u v w z p:Vertex,Full H u→Full H v→Full H w→Full H z→Full H p→
    u≠w→v≠z→w≠p→u≠p→lace u v→lace v w→lace w z→lace z p→False
theorem five_restrict {H K:Finset Cell} (hsub:K⊆H) (h:FiveScope H):FiveScope K:=by
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hadj
  apply closed_restrict hsub (h u v w z p (hu.trans hsub) (hv.trans hsub) (hw.trans hsub) (hz.trans hsub) (hp.trans hsub) huw hvz huz huv hvw hwz hpn hadj)
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
theorem nofive_restrict {H K:Finset Cell} (hsub:K⊆H) (h:NoFivePath H):NoFivePath K:=by
  intro u v w z p hu hv hw hz hp huw hvz hwp hup huv hvw hwz hzp
  exact h u v w z p (hu.trans hsub) (hv.trans hsub) (hw.trans hsub) (hz.trans hsub) (hp.trans hsub) huw hvz hwp hup huv hvw hwz hzp
theorem five_map (e:Auto) {H:Finset Cell} (h:FiveScope H):FiveScope (H.image e.cell):=by
  intro a b c d p ha hb hc hd hp hac hbd had hab hbc hcd hpn hne
  obtain ⟨a',rfl⟩:=e.vert.surjective a
  obtain ⟨b',rfl⟩:=e.vert.surjective b
  obtain ⟨c',rfl⟩:=e.vert.surjective c
  obtain ⟨d',rfl⟩:=e.vert.surjective d
  obtain ⟨p',rfl⟩:=e.vert.surjective p
  have hpn':p'∉({a',b',c',d'}:Finset Vertex):=by
    intro hmem
    apply hpn
    simpa only [Finset.image_insert,Finset.image_singleton] using Finset.mem_image_of_mem e.vert hmem
  have hn':lace a' p'∨lace b' p'∨lace c' p'∨lace d' p':=by
    rcases hne with h|h|h|h
    · exact Or.inl ((e.lace_iff _ _).mp h)
    · exact Or.inr (Or.inl ((e.lace_iff _ _).mp h))
    · exact Or.inr (Or.inr (Or.inl ((e.lace_iff _ _).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((e.lace_iff _ _).mp h)))
  have hf:=h a' b' c' d' p' ((e.full_iff H _).mp ha) ((e.full_iff H _).mp hb)
    ((e.full_iff H _).mp hc) ((e.full_iff H _).mp hd) ((e.full_iff H _).mp hp)
    (fun q=>hac (congrArg e.vert q)) (fun q=>hbd (congrArg e.vert q)) (fun q=>had (congrArg e.vert q))
    ((e.lace_iff _ _).mp hab) ((e.lace_iff _ _).mp hbc) ((e.lace_iff _ _).mp hcd) hpn' hn'
  simpa only [Finset.image_insert,Finset.image_singleton] using closed_map_exact e hf
theorem nofive_map (e:Auto) {H:Finset Cell} (h:NoFivePath H):NoFivePath (H.image e.cell):=by
  intro a b c d p ha hb hc hd hp hac hbd hcp hap hab hbc hcd hdp
  obtain ⟨a',rfl⟩:=e.vert.surjective a
  obtain ⟨b',rfl⟩:=e.vert.surjective b
  obtain ⟨c',rfl⟩:=e.vert.surjective c
  obtain ⟨d',rfl⟩:=e.vert.surjective d
  obtain ⟨p',rfl⟩:=e.vert.surjective p
  exact h a' b' c' d' p' ((e.full_iff H _).mp ha) ((e.full_iff H _).mp hb)
    ((e.full_iff H _).mp hc) ((e.full_iff H _).mp hd) ((e.full_iff H _).mp hp)
    (fun q=>hac (congrArg e.vert q)) (fun q=>hbd (congrArg e.vert q))
    (fun q=>hcp (congrArg e.vert q)) (fun q=>hap (congrArg e.vert q))
    ((e.lace_iff _ _).mp hab) ((e.lace_iff _ _).mp hbc) ((e.lace_iff _ _).mp hcd) ((e.lace_iff _ _).mp hdp)
theorem exists_closed_five {H:Finset Cell} (hE:FiveScope H) (h4:¬FourScope H):
    ∃ C:Finset Vertex,∃ a:Vertex,C.card=5∧Connected C a∧Closed H C:=by
  classical
  by_contra hn
  apply h4
  intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
  let C:Finset Vertex:={u,v,w,z}
  have hf:∀ a∈C,Full H a:=by
    intro a ha
    change a∈({u,v,w,z}:Finset Vertex) at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨hf,?_⟩
  intro a ha p hp hpn
  by_contra hbad
  have hne:a≠p:=fun he=>hpn (he ▸ ha)
  have hl:lace a p:=adjacent_from_card a p hne (by omega)
  have hOr:lace u p∨lace v p∨lace w p∨lace z p:=by
    change a∈({u,v,w,z}:Finset Vertex) at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> tauto
  have hcard:C.card=4:=path_card huw hvz huz huv hvw hwz
  have hConn:Connected C u:=path4_connected u v w z huv hvw hwz
  have hpConn:Connected (insert p C) u:=connected_insert hConn ⟨a,ha,(HuckelFiveOrientation576.nbr_lace _ _).mpr hl⟩
  have hcard5:(insert p C).card=5:=by rw [Finset.card_insert_of_notMem hpn,hcard]
  have he:insert p C=({u,v,w,z,p}:Finset Vertex):=by ext t;simp [C] <;> tauto
  have hc:Closed H (insert p C):=by
    rw [he]
    exact hE u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hOr
  exact hn ⟨insert p C,u,hcard5,hpConn,hc⟩
private theorem core_mem (s:Fin 3) (i:Fin 5):HuckelFiveRoot563.core s i∈HuckelFiveRoot563.coreSet s:=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
private theorem core_ne (s:Fin 3) {i j:Fin 5} (h:i≠j):HuckelFiveRoot563.core s i≠HuckelFiveRoot563.core s j:=
  fun e=>h (HuckelFiveRoot563.core_inj s i j e)
private theorem core_lace (s:Fin 3) {i j:Fin 5} (hne:i≠j) (h:(i,j)∈HuckelFiveRoot563.coreEdges s):
    lace (HuckelFiveRoot563.core s i) (HuckelFiveRoot563.core s j):=
  ⟨core_ne s hne,((HuckelFiveRoot563.exact_core s i j).mpr h).1⟩
private theorem path_case (s:Fin 3)
    (h1:((1:Fin 5),0)∈HuckelFiveRoot563.coreEdges s)
    (h2:((0:Fin 5),3)∈HuckelFiveRoot563.coreEdges s)
    (h3:((3:Fin 5),2)∈HuckelFiveRoot563.coreEdges s)
    (h4:((2:Fin 5),4)∈HuckelFiveRoot563.coreEdges s):
    ∃ a b c d p:Vertex,a∈HuckelFiveRoot563.coreSet s ∧ b∈HuckelFiveRoot563.coreSet s ∧
      c∈HuckelFiveRoot563.coreSet s ∧ d∈HuckelFiveRoot563.coreSet s ∧
      p∈HuckelFiveRoot563.coreSet s ∧ a≠c∧b≠d∧c≠p∧a≠p∧
      lace a b∧lace b c∧lace c d∧lace d p:=
  ⟨HuckelFiveRoot563.core s 1,HuckelFiveRoot563.core s 0,HuckelFiveRoot563.core s 3,
    HuckelFiveRoot563.core s 2,HuckelFiveRoot563.core s 4,core_mem s 1,core_mem s 0,
    core_mem s 3,core_mem s 2,core_mem s 4,core_ne s (by decide),core_ne s (by decide),
    core_ne s (by decide),core_ne s (by decide),core_lace s (by decide) h1,
    core_lace s (by decide) h2,core_lace s (by decide) h3,core_lace s (by decide) h4⟩
theorem path_witness (s:Fin 3) (h:s≠1):
    ∃ a b c d p:Vertex,a∈HuckelFiveRoot563.coreSet s ∧ b∈HuckelFiveRoot563.coreSet s ∧
      c∈HuckelFiveRoot563.coreSet s ∧ d∈HuckelFiveRoot563.coreSet s ∧ p∈HuckelFiveRoot563.coreSet s ∧
      a≠c∧b≠d∧c≠p∧a≠p∧lace a b∧lace b c∧lace c d∧lace d p:=by
  fin_cases s
  · exact path_case 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact False.elim (h rfl)
  · exact path_case 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem forced_star_shape {H:Finset Cell} (s:Fin 3) (hN:NoFivePath H) (hfull:∀ w∈HuckelFiveRoot563.coreSet s,Full H w):s=1:=by
  by_contra h
  obtain ⟨a,b,c,d,p,ha,hb,hc,hd,hp,hac,hbd,hcp,hap,hab,hbc,hcd,hdp⟩:=path_witness s h
  exact hN a b c d p (hfull a ha) (hfull b hb) (hfull c hc) (hfull d hd) (hfull p hp) hac hbd hcp hap hab hbc hcd hdp
end HuckelFiveStructure740
end


-- HuckelLightInterface742
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelRootGeometry194 HuckelFourLoaded219
namespace HuckelH3Interface429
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
end HuckelH3Interface429
end


-- HuckelLightWeighted742
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (cellsOf IsBenzenoid verts hamiltonian traceAbs)
open HuckelRootGeometry194 (Cell Vertex cells)
open HuckelRootPortAttach211 (vertexAdjacent)
open HuckelSafeSectorUpdate317 HuckelFourLoaded219 HuckelFourScope428
namespace HuckelFivePublicWeighted738
def pnbr (u:Vertex) (k:Fin 3):Vertex:=
  let (a,b,s):=u
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k
def P (H:Finset Cell) (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ):Prop:=
  ∀ a b s,cellsOf (a,b,s)⊆H→let U (u:Vertex):Prop:=r u=1∧∀ v,W u v=1∧W v u=1
  U (a,b,s) ∧ ∀ k:Fin 3,U (pnbr (a,b,s) k)
theorem pnbr_old (v:Vertex):∀ k:Fin 3,∃ i:Fin 3,HuckelCoreOrientation195.nbr v i=pnbr v k:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> intro k <;> fin_cases k
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
theorem old_pnbr (v:Vertex):∀ i:Fin 3,∃ k:Fin 3,pnbr v k=HuckelCoreOrientation195.nbr v i:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> intro i <;> fin_cases i
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
theorem nbr_adj (v:Vertex) (k:Fin 3):vertexAdjacent v (pnbr v k):=by
  obtain ⟨i,hi⟩:=pnbr_old v k
  rw [←hi]
  exact (HuckelFiveOrientation576.adjacent_lace _ _).mpr (HuckelFourScope428.nbr_lace v i)
theorem adj_nbr {v u:Vertex} (h:vertexAdjacent v u):∃ k:Fin 3,pnbr v k=u:=by
  obtain ⟨i,hi⟩:=(HuckelCoreOrientationBridge195.nbr_complete v u).mp ((HuckelFiveOrientation576.adjacent_lace _ _).mp h)
  obtain ⟨k,hk⟩:=old_pnbr v i
  exact ⟨k,hk.trans hi.symm⟩
theorem protected_iff (H:Finset Cell) (W:Vertex→Vertex→ℝ) (r:Vertex→ℝ):
    P H W r ↔ coreProtected H W r:=by
  constructor
  · intro hp u hu
    obtain ⟨w,hw,he⟩:=hu
    rcases w with ⟨a,b,s⟩
    have h0:=hp a b s hw
    rcases he with rfl|hadj
    · exact h0.1
    · obtain ⟨k,hk⟩:=adj_nbr hadj
      rw [←hk]
      exact h0.2 k
  · intro hp a b s hF
    exact ⟨hp _ ⟨(a,b,s),hF,Or.inl rfl⟩,
      fun k=>hp _ ⟨(a,b,s),hF,Or.inr (nbr_adj _ _)⟩⟩
noncomputable def M (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    Matrix (verts H) (verts H) ℂ :=
  let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ))
  let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j
  d+(Complex.I*(t:ℂ))•A
theorem M_eq (H:Finset Cell) (θ W:Vertex→Vertex→ℝ) (r:Vertex→ℝ) (t:ℝ):
    M H θ W r t=loadedShift H θ W r (Subtype.val:verts H→Vertex) t:=by
  rw [←HuckelH3Interface429.literal_matrix]
  ext i j
  by_cases h:i=j
  · simp [M,h,Complex.ofReal_pow,mul_assoc]
    change (Complex.I*(t:ℂ))*((W j.val j.val:ℂ)*hamiltonian H θ j j)=_
    rw [mul_assoc]
  · simp [M,h,Complex.ofReal_pow,mul_assoc]
    change (Complex.I*(t:ℂ))*((W i.val j.val:ℂ)*hamiltonian H θ i j)=_
    rw [mul_assoc]
def Gpub (H:Finset Cell):Prop:=
  ∀(θ:Vertex→Vertex→ℝ),(∀ u v,θ v u= -θ u v)→
  ∀(W W':Vertex→Vertex→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→
  (∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':Vertex→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→
  P H W r→P H W' r'→∀ t:ℝ,0<t→‖(M H θ W r t).det‖≤‖(M H (fun _ _=>0) W' r' t).det‖
theorem Gpub_iff (H:Finset Cell):Gpub H↔Good H:=by
  constructor
  · intro h θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
    have hh:=h θ hθ W W' hW hW' hn hle r r' hr hrle ((protected_iff H W r).mpr hp)
      ((protected_iff H W' r').mpr hp') t ht
    simpa only [M_eq,Pi.zero_apply] using hh
  · intro h θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
    rw [M_eq,M_eq]
    exact h θ hθ W W' hW hW' hn hle r r' hr hrle ((protected_iff H W r).mp hp)
      ((protected_iff H W' r').mp hp') t ht
end HuckelFivePublicWeighted738
end


-- HuckelFourLightParent753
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
end HuckelNewParent457
end


-- HuckelFourLightInterface753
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


-- HuckelFourLightOrientation753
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


-- HuckelFourLightInduction753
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
end HuckelNewInduction462
end


-- HuckelFourLightWeighted753
section
open scoped Matrix BigOperators Classical
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy (IsBenzenoid cellsOf)
open HuckelRootGeometry194 (Cell Vertex)
open HuckelSafeSectorUpdate317 HuckelFourScope428 HuckelNewInterface458 HuckelNewOrientation459
open HuckelFivePublicWeighted738
namespace HuckelFourPublicWeighted752
def J (F:ℤ→ℤ→Finset Vertex):Prop:=∀ H:Finset Cell,IsBenzenoid H→∀ a b:ℤ,Closed H (F a b)→
    (∀ A:Finset Cell,A⊆H→A.card<H.card→IsBenzenoid A→Gpub A)→Gpub H
def N (H:Finset Cell):Prop:=∀ u v w z:Vertex,cellsOf u⊆H→cellsOf v⊆H→cellsOf w⊆H→cellsOf z⊆H→
  u≠w→v≠z→u≠z→(u≠v∧(cellsOf u∩cellsOf v).card=2)→(v≠w∧(cellsOf v∩cellsOf w).card=2)→(w≠z∧(cellsOf w∩cellsOf z).card=2)→False
theorem N_iff (H:Finset Cell):N H↔NoPath H:=by
  constructor
  · intro h hn
    obtain ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩:=hn
    exact h u v w z hu hv hw hz huw hvz huz huv hvw hwz
  · intro h u v w z hu hv hw hz huw hvz huz huv hvw hwz
    exact h ⟨u,v,w,z,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz⟩
theorem old0 (h:J pattern0):HuckelNewParent457.H1:=by
  intro H a b hB hc hs
  apply good_to_literal
  apply (Gpub_iff H).mp
  exact h H hB a b hc (fun A hA hlt hb=>(Gpub_iff A).mpr (literal_to_good (hs A hA hlt hb)))
theorem old2 (h:J pattern2):HuckelNewParent457.H2:=by
  intro H a b hB hc hs
  apply good_to_literal
  apply (Gpub_iff H).mp
  exact h H hB a b hc (fun A hA hlt hb=>(Gpub_iff A).mpr (literal_to_good (hs A hA hlt hb)))
theorem induction (h0:J pattern0) (h2:J pattern2) (hb:∀ H:Finset Cell,IsBenzenoid H→N H→Gpub H)
    (H:Finset Cell) (hB:IsBenzenoid H) (hs:FourScope H):Gpub H:=
  (Gpub_iff H).mpr (HuckelNewInduction462.all_good (old0 h0) (old2 h2)
    (fun A ha hN=>(Gpub_iff A).mp (hb A ha ((N_iff A).mpr hN))) H hB hs)
end HuckelFourPublicWeighted752
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := HuckelFourPublicWeighted752.induction
