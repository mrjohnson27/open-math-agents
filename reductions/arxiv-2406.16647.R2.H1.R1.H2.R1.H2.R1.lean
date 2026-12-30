import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Set.Card

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1
open Set Topology Graph OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1

open Set

theorem finiteIncidences (α β : Type) :
    ∃! D : Set (Set α × Set β × (β → α → Prop)), ∀ V E I, (V,E,I) ∈ D ↔
      (∀ ⦃e v⦄, I e v → v ∈ V) ∧ (∀ ⦃e v⦄, I e v → e ∈ E) ∧ V.Finite ∧ E.Finite := by
  refine ⟨{p | (∀ ⦃e v⦄, p.2.2 e v → v ∈ p.1) ∧ (∀ ⦃e v⦄, p.2.2 e v → e ∈ p.2.1) ∧
    p.1.Finite ∧ p.2.1.Finite}, fun _ _ _ => Iff.rfl, ?_⟩
  intro S h
  apply Set.ext
  rintro ⟨V,E,I⟩
  exact h V E I

theorem separationsOn (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let sub := fun A G : D =>
      A.1.1 ⊆ G.1.1 ∧ A.1.2.1 ⊆ G.1.2.1 ∧ ∀ e ∈ A.1.2.1, {v | G.1.2.2 e v} = {v | A.1.2.2 e v}
    ∃! P : D → D → D → Prop, ∀ G A B,
      P G A B ↔ sub A G ∧ sub B G ∧
        (A.1.1 ∪ B.1.1, A.1.2.1 ∪ B.1.2.1, fun e v => A.1.2.2 e v ∨ B.1.2.2 e v) = G.val ∧
        A.1.2.1 ∩ B.1.2.1 = ∅ := by
  intro D sub
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro Q h
  funext G A B
  exact propext (h G A B)

theorem tanglesOn (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let sep := (separationsOn α β).exists.choose
    let ord := fun A B : D => (A.1.1 ∩ B.1.1).ncard
    ∃! R : D → ℕ → Set (D × D) → Prop, ∀ G k T,
      R G k T ↔ 1 ≤ k ∧ (∀ A B, (A,B) ∈ T → sep G A B) ∧
        (∀ A B, (A,B) ∈ T → ord A B < k) ∧
        (∀ A B, sep G A B → ord A B < k → (A,B) ∈ T ∨ (B,A) ∈ T) ∧
        (∀ A B C E F H : D, (A,B) ∈ T → (C,E) ∈ T → (F,H) ∈ T →
          (A.1.1 ∪ C.1.1 ∪ F.1.1, A.1.2.1 ∪ C.1.2.1 ∪ F.1.2.1,
            fun e v => (A.1.2.2 e v ∨ C.1.2.2 e v) ∨ F.1.2.2 e v) ≠ G.val) ∧
        (∀ A B : D, (A,B) ∈ T → A.1.1 ≠ G.1.1) := by
  intro D sep ord
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro Q h
  funext G k T
  exact propext (h G k T)

theorem rootedIncidences (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    ∃! R : Set (D × List α), ∀ G r, (G,r) ∈ R ↔
      r.Nodup ∧ ∀ v ∈ r, v ∈ G.1.1 := by
  intro D
  refine ⟨{p | p.2.Nodup ∧ ∀ v ∈ p.2, v ∈ p.1.1.1}, fun _ _ => Iff.rfl, ?_⟩
  intro R h
  apply Set.ext
  rintro ⟨G,r⟩
  exact h G r

theorem groupingsOn (α : Type) :
    ∃! R : Set α → (⊤ : SimpleGraph α).Subgraph → Prop, ∀ V K,
      R V K ↔ K.verts ⊆ V ∧ ∀ a b c, a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c := by
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro Q h
  funext V K
  exact propext (h V K)

theorem patchesOn (α : Type) :
    let grp := (groupingsOn α).exists.choose
    ∃! D : Set (Set α × Set ((⊤ : SimpleGraph α).Subgraph)), ∀ V U, (V,U) ∈ D ↔
      (∀ K ∈ U, grp V K) ∧ (∀ K ∈ U, K.verts = V) := by
  intro grp
  refine ⟨{p | (∀ K ∈ p.2, grp p.1 K) ∧ (∀ K ∈ p.2, K.verts = p.1)}, fun _ _ => Iff.rfl, ?_⟩
  intro R h
  apply Set.ext
  rintro ⟨V,U⟩
  exact h V U

theorem freePatchesOn (α : Type) :
    let P := ↥(patchesOn α).exists.choose
    ∃! R : P → Prop, ∀ p, R p ↔ ∀ K, (groupingsOn α).exists.choose p.1.1 K →
      K.verts = p.1.1 → K ∈ p.1.2 := by
  intro P
  refine ⟨_, fun _ => Iff.rfl, ?_⟩
  intro Q h
  funext p
  exact propext (h p)

theorem patchworksOn (Ω α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    let P := ↥(patchesOn α).exists.choose
    let ok := fun (r : R) (d : Set β) (m : β → List α) (Δ : β → P) =>
      let G := r.1.1.1
      d ⊆ G.2.1 ∧ (∀ e ∈ d, (m e).Nodup) ∧
      (∀ e ∈ d, {v | v ∈ m e} = {v | G.2.2 e v}) ∧
      (∀ e ∈ G.2.1, (Δ e).1.1 = {v | G.2.2 e v}) ∧
      (∀ e ∈ G.2.1, e ∉ d → (freePatchesOn α).exists.choose (Δ e))
    ∃! D : Set (R × Set β × (β → List α) × (β → P) × (β → Ω)), ∀ r d m Δ φ,
      (r,d,m,Δ,φ) ∈ D ↔ ok r d m Δ := by
  intro R P ok
  refine ⟨{x | ok x.1 x.2.1 x.2.2.1 x.2.2.2.1}, fun _ _ _ _ _ => Iff.rfl, ?_⟩
  intro Q h
  apply Set.ext
  rintro ⟨r,d,m,Δ,φ⟩
  exact h r d m Δ φ

theorem dropVertices (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    ∃! q : D → Set α → D, ∀ G W, (q G W).val =
      (G.1.1 \ W, G.1.2.1, fun e v => G.1.2.2 e v ∧ v ∉ W) := by
  intro D
  have existsQ (G : D) (W : Set α) :
      (G.1.1 \ W, G.1.2.1, fun e v => G.1.2.2 e v ∧ v ∉ W) ∈ (finiteIncidences α β).exists.choose := by
    have h := ((finiteIncidences α β).exists.choose_spec G.1.1 G.1.2.1 G.1.2.2).mp G.property
    exact ((finiteIncidences α β).exists.choose_spec _ _ _).mpr
      ⟨fun _ _ e => ⟨h.1 e.1,e.2⟩,fun _ _ e => h.2.1 e.1,h.2.2.1.sdiff,h.2.2.2⟩
  refine ⟨fun G W => ⟨_,existsQ G W⟩, fun _ _ => rfl, ?_⟩
  intro t h
  funext G W
  exact Subtype.ext (h G W)

theorem quotientsOn (α β : Type) :
    let D := ↥(finiteIncidences α β).exists.choose
    let q := (dropVertices α β).exists.choose
    let sep := (separationsOn α β).exists.choose
    ∃! p : D → Set (D × D) → Set α → Set (D × D), ∀ G T W A B,
      (A,B) ∈ p G T W ↔ sep (q G W) A B ∧
        ∃ X Y : D, (X,Y) ∈ T ∧ W ⊆ X.1.1 ∩ Y.1.1 ∧ q X W = A ∧ q Y W = B := by
  intro D q sep
  refine ⟨fun G T W => {p | sep (q G W) p.1 p.2 ∧
    ∃ X Y : D, (X,Y) ∈ T ∧ W ⊆ X.1.1 ∩ Y.1.1 ∧ q X W = p.1 ∧ q Y W = p.2},
    fun _ _ _ _ _ => Iff.rfl, ?_⟩
  intro Q h
  funext G T W
  apply Set.ext
  rintro ⟨A,B⟩
  exact h G T W A B

theorem simulationsOn (Ω α β : Type) [Preorder Ω] :
    let W := ↥(patchworksOn Ω α β).exists.choose
    let Sub := (⊤ : SimpleGraph α).Subgraph
    let same := fun (l r : List α) (x y : α) =>
      ∃ (i : ℕ) (h : i < l.length) (h' : i < r.length), l[i] = x ∧ r[i] = y
    let transfer := fun (l r : List α) (K : Sub) =>
      ({ verts := {y | ∃ x ∈ K.verts, same l r x y}
         Adj := fun u v => u ≠ v ∧ ∃ x y, same l r x u ∧ same l r y v ∧ K.Adj x y
         adj_sub := fun h => h.1
         edge_vert := by
           rintro _ _ ⟨_, x, y, hx, _, e⟩
           exact ⟨x,K.edge_vert e,hx⟩
         symm := ⟨by
           rintro _ _ ⟨h,x,y,hx,hy,e⟩
           exact ⟨h.symm,y,x,hy,hx,K.adj_symm e⟩⟩ } : (⊤ : SimpleGraph α).Subgraph)
    let empty := fun V : Set α =>
      ({ verts := V
         Adj := fun _ _ => False
         adj_sub := False.elim
         edge_vert := False.elim } : (⊤ : SimpleGraph α).Subgraph)
    let comp := fun H D : Sub =>
      ∃ x : H.verts, D = H.induce {v | ∃ h : v ∈ H.verts, H.coe.Reachable x ⟨v,h⟩}
    ∃! sim : W → W → Prop, ∀ P Q, sim P Q ↔
      let A := P.1.1.1.1.1
      let B := Q.1.1.1.1.1
      let s := P.1.1.1.2
      let t := Q.1.1.1.2
      let d := P.1.2.1
      let r := Q.1.2.1
      let m := P.1.2.2.1
      let n := Q.1.2.2.1
      let D := P.1.2.2.2.1
      let E := Q.1.2.2.2.1
      ∃ (f : α → Set α) (g : β → β),
        (∀ v ∈ A.1, (f v).Nonempty) ∧ (∀ v ∈ A.1, f v ⊆ B.1) ∧
        (∀ e ∈ A.2.1, g e ∈ B.2.1) ∧
        (∀ v ∈ A.1, ∀ w ∈ A.1, v ≠ w → Disjoint (f v) (f w)) ∧
        Set.InjOn g A.2.1 ∧ (∀ e ∈ A.2.1, e ∈ d ↔ g e ∈ r) ∧
        (∀ e ∈ A.2.1, e ∉ d → ∀ v, A.2.2 e v → ∃ w ∈ f v, B.2.2 (g e) w) ∧
        (∀ e ∈ d, (m e).length = (n (g e)).length) ∧
        (∀ e ∈ d, ∀ (i : ℕ) (h : i < (m e).length) (l : i < (n (g e)).length),
          (n (g e))[i] ∈ f (m e)[i]) ∧
        s.length = t.length ∧ (∀ (i : ℕ) (h : i < s.length) (l : i < t.length), t[i] ∈ f s[i]) ∧
        (∀ e ∈ d, Set.MapsTo (transfer (m e) (n (g e))) (D e).1.2 (E (g e)).1.2) ∧
        (∀ e ∈ A.2.1, P.1.2.2.2.2 e ≤ Q.1.2.2.2.2 (g e)) ∧
        ∃ H : Sub, (∃ δ : β → Sub,
          (∀ e ∈ B.2.1 \ (g '' A.2.1), δ e ∈ (E e).1.2) ∧
          H = empty B.1 ⊔ ⨆ e ∈ B.2.1 \ (g '' A.2.1), δ e) ∧
          ∀ v ∈ A.1, ∃ K, comp H K ∧ K.verts = f v := by
  intro W Sub same transfer empty comp
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro Q h
  funext P T
  exact propext (h P T)

theorem wellBehavedOn (α β : Type) :
    let W := fun Ω : Type => ↥(patchworksOn Ω α β).exists.choose
    ∃! good : Set (W Unit) → Prop, ∀ F, good F ↔
      ∀ (Ω : Type) [Preorder Ω], WellQuasiOrderedLE Ω →
      ∀ Q : ℕ → W Ω, (∀ i, ∃ P ∈ F,
        (Q i).1.1 = P.1.1 ∧ (Q i).1.2.1 = P.1.2.1 ∧
        (∀ e ∈ P.1.2.1, (Q i).1.2.2.1 e = P.1.2.2.1 e) ∧
        (∀ e ∈ P.1.1.1.1.1.2.1, (Q i).1.2.2.2.1 e = P.1.2.2.2.1 e)) →
        ∃ i j, i < j ∧ (simulationsOn Ω α β).exists.choose (Q i) (Q j) := by
  intro W
  refine ⟨_, fun _ => Iff.rfl, ?_⟩
  intro Q h
  funext F
  exact propext (h F)

theorem smallSide (α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    let I := ↥(finiteIncidences α β).exists.choose
    ∃! comp : R → R → I, ∀ G A,
      let X := G.1.1.1
      let Y := A.1.1.1
      let V := X.1 \ Y.1 ∪ (X.1 ∩ {v | v ∈ A.1.2})
      (comp G A).val = (V, X.2.1 \ Y.2.1, fun e v => e ∈ X.2.1 \ Y.2.1 ∧ X.2.2 e v ∧ v ∈ V) := by
  intro R I
  have ex (G A : R) :
      let X := G.1.1.1
      let Y := A.1.1.1
      let V := X.1 \ Y.1 ∪ (X.1 ∩ {v | v ∈ A.1.2})
      (V, X.2.1 \ Y.2.1, fun e v => e ∈ X.2.1 \ Y.2.1 ∧ X.2.2 e v ∧ v ∈ V) ∈
        (finiteIncidences α β).exists.choose := by
    intro X Y V
    have h := ((finiteIncidences α β).exists.choose_spec X.1 X.2.1 X.2.2).mp G.1.1.property
    exact ((finiteIncidences α β).exists.choose_spec _ _ _).mpr ⟨fun _ _ a => a.2.2,
      fun _ _ a => a.1,h.2.2.1.sdiff.union (h.2.2.1.inter_of_left _),h.2.2.2.sdiff⟩
  refine ⟨fun G A => ⟨_,ex G A⟩, fun _ _ => rfl, ?_⟩
  intro q h
  funext G A
  exact Subtype.ext (h G A)

theorem fineOn (α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    ∃! fine : R → Set R → Prop, ∀ G L, fine G L ↔
      (∀ v ∈ G.1.1.1.1, ∃ A ∈ L, v ∈ A.1.1.1.1) ∧
      (∀ e ∈ G.1.1.1.2.1, ∃ A ∈ L, e ∈ A.1.1.1.2.1) := by
  intro R
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro q h
  funext G L
  exact propext (h G L)

theorem subIncidence (α β : Type) :
    let I := ↥(finiteIncidences α β).exists.choose
    ∃! sub : I → I → Prop, ∀ A B, sub A B ↔ A.1.1 ⊆ B.1.1 ∧ A.1.2.1 ⊆ B.1.2.1 ∧
      ∀ e ∈ A.1.2.1, {v | B.1.2.2 e v} = {v | A.1.2.2 e v} := by
  intro I
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro q h
  funext A B
  exact propext (h A B)

theorem linkedOn (α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    let D := ↥(finiteIncidences α β).exists.choose
    let sub := (subIncidence α β).exists.choose
    let comp := (smallSide α β).exists.choose
    ∃! linked : R → Set (D × D) → Set R → Prop, ∀ G T L, linked G T L ↔
      (∀ A ∈ L, (A.1.1,comp G A) ∈ T) ∧
      ∀ A ∈ L, ∀ X Y : D, (X,Y) ∈ T → sub A.1.1 X → sub Y (comp G A) →
        {v | v ∈ A.1.2}.ncard ≤ (X.1.1 ∩ Y.1.1).ncard := by
  intro R D sub comp
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro q h
  funext G T L
  exact propext (h G T L)

theorem locationOn (α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    let sub := (subIncidence α β).exists.choose
    ∃! loc : R → Set R → Prop, ∀ G L, loc G L ↔
      (∀ A ∈ L, sub A.1.1 G.1.1 ∧
        (∀ v ∈ A.1.1.1.1, v ∈ G.1.2 → v ∈ A.1.2) ∧
        (∀ v e, v ∈ A.1.1.1.1 → e ∈ G.1.1.1.2.1 \ A.1.1.1.2.1 → G.1.1.1.2.2 e v → v ∈ A.1.2)) ∧
      (∀ A ∈ L, ∀ B ∈ L, A ≠ B →
        A.1.1.1.1 ⊆ G.1.1.1.1 \ B.1.1.1.1 ∪ {v | v ∈ B.1.2} ∧
        A.1.1.1.2.1 ⊆ G.1.1.1.2.1 \ B.1.1.1.2.1 ∧
        ∀ e ∈ A.1.1.1.2.1, {v | e ∈ G.1.1.1.2.1 \ B.1.1.1.2.1 ∧ G.1.1.1.2.2 e v} =
          {v | A.1.1.1.2.2 e v}) := by
  intro R sub
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro q h
  funext G L
  exact propext (h G L)

theorem coresOn (α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    let comp := (smallSide α β).exists.choose
    ∃! core : R → Set R → Set α × Set β, ∀ G L, core G L =
      ({v ∈ G.1.1.1.1 | ∀ A ∈ L, v ∈ (comp G A).1.1},
       {e ∈ G.1.1.1.2.1 | ∀ A ∈ L, e ∈ (comp G A).1.2.1}) := by
  intro R comp
  refine ⟨_, fun _ _ => rfl, ?_⟩
  intro q h
  funext G L
  exact h G L

theorem feasibleOn (α β : Type) :
    let R := ↥(rootedIncidences α β).exists.choose
    let P := ↥(patchesOn α).exists.choose
    let Sub := (⊤ : SimpleGraph α).Subgraph
    let empty := fun V : Set α =>
      ({ verts := V
         Adj := fun _ _ => False
         adj_sub := False.elim
         edge_vert := False.elim } : (⊤ : SimpleGraph α).Subgraph)
    let comp := fun H D : Sub =>
      ∃ x : H.verts, D = H.induce {v | ∃ h : v ∈ H.verts, H.coe.Reachable x ⟨v,h⟩}
    ∃! feas : R → (β → P) → Set Sub, ∀ A Δ K, K ∈ feas A Δ ↔
      let V := {v | v ∈ A.1.2}
      let G := A.1.1.1
      (groupingsOn α).exists.choose V K ∧ K.verts = V ∧
        ∃ H : Sub, (∃ δ : β → Sub, (∀ e ∈ G.2.1, δ e ∈ (Δ e).1.2) ∧
          H = empty G.1 ⊔ ⨆ e ∈ G.2.1, δ e) ∧
          ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ((∃ D, comp H D ∧ x ∈ D.verts ∧ y ∈ D.verts) ↔ K.Adj x y) := by
  intro R P Sub empty comp
  refine ⟨fun A Δ => {K |
    let V := {v | v ∈ A.1.2}
    let G := A.1.1.1
    (groupingsOn α).exists.choose V K ∧ K.verts = V ∧
      ∃ H : Sub, (∃ δ : β → Sub, (∀ e ∈ G.2.1, δ e ∈ (Δ e).1.2) ∧
        H = empty G.1 ⊔ ⨆ e ∈ G.2.1, δ e) ∧
        ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ((∃ D, comp H D ∧ x ∈ D.verts ∧ y ∈ D.verts) ↔ K.Adj x y)},
    fun _ _ _ => Iff.rfl, ?_⟩
  intro q h
  funext A Δ
  exact Set.ext (h A Δ)

theorem heartsOn (α β : Type) :
    let W := ↥(patchworksOn Unit α β).exists.choose
    let R := ↥(rootedIncidences α β).exists.choose
    let roots := fun A : R => {v | v ∈ A.1.2}
    let ends := fun (P : W) (e : β) => {v | P.1.1.1.1.1.2.2 e v}
    ∃! heart : W → Set R → W → Prop, ∀ P L Q, heart P L Q ↔
      let core := (coresOn α β).exists.choose P.1.1 L
      let D := P.1.2.2.2.1
      let E := Q.1.2.2.2.1
      ∃ t : R → β, (locationOn α β).exists.choose P.1.1 L ∧ Set.InjOn t L ∧
        (∀ A ∈ L, t A ∉ core.2) ∧ Q.1.1.1.1.1.1 = core.1 ∧
        Q.1.1.1.1.1.2.1 = core.2 ∪ t '' L ∧ Q.1.1.1.2 = P.1.1.1.2 ∧
        (∀ e ∈ core.2, ends Q e = ends P e) ∧ (∀ A ∈ L, ends Q (t A) = roots A) ∧
        Q.1.2.1 = (core.2 ∩ P.1.2.1) ∪ t '' L ∧
        (∀ e ∈ core.2 ∩ P.1.2.1, Q.1.2.2.1 e = P.1.2.2.1 e) ∧
        (∀ A ∈ L, Q.1.2.2.1 (t A) = A.1.2) ∧ (∀ e ∈ core.2, E e = D e) ∧
        (∀ A ∈ L, (E (t A)).val = (roots A,(feasibleOn α β).exists.choose A D)) := by
  intro W R roots ends
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro q h
  funext P L Q
  exact propext (h P L Q)

open scoped Classical in
theorem cutsOn (α β : Type) :
    let W := ↥(patchworksOn Unit α β).exists.choose
    let m := fun (Z : Set α) (l : List α) => l.filter (· ∉ Z)
    let empty := fun V : Set α =>
      ({ verts := V
         Adj := fun _ _ => False
         adj_sub := False.elim
         edge_vert := False.elim } : (⊤ : SimpleGraph α).Subgraph)
    ∃! cut : W → Set α → W → Prop, ∀ P Z Q, cut P Z Q ↔
      Q.1.1.1.1 = (dropVertices α β).exists.choose P.1.1.1.1 Z ∧
      Q.1.1.1.2 = m Z P.1.1.1.2 ∧ Q.1.2.1 = P.1.2.1 ∧
      (∀ e, Q.1.2.2.1 e = m Z (P.1.2.2.1 e)) ∧
      ∀ e, let V := (P.1.2.2.2.1 e).1.1
           (Q.1.2.2.2.1 e).val = (V \ Z, {K |
             (groupingsOn α).exists.choose (V \ Z) K ∧ K.verts = V \ Z ∧
             K ⊔ empty (Z ∩ V) ∈ (P.1.2.2.2.1 e).1.2}) := by
  intro W m empty
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro q h
  funext P Z Q
  exact propext (h P Z Q)

theorem decompositionsOn (α β : Type) :
    let W := ↥(patchworksOn Unit α β).exists.choose
    let R := ↥(rootedIncidences α β).exists.choose
    let I := ↥(finiteIncidences α β).exists.choose
    ∃! dec : W → ℕ → Set W → Prop, ∀ P θ F, dec P θ F ↔
      ∀ k (T : Set (I × I)), (tanglesOn α β).exists.choose P.1.1.1.1 k T → θ ≤ k →
      ∃ (Z : Set α) (L : Set R) (Q : W), Z ⊆ P.1.1.1.1.1.1 ∧ Z.ncard < θ ∧
        (cutsOn α β).exists.choose P Z Q ∧ (fineOn α β).exists.choose Q.1.1 L ∧
        (linkedOn α β).exists.choose Q.1.1 ((quotientsOn α β).exists.choose P.1.1.1.1 T Z) L ∧
        ∃ U ∈ F, (heartsOn α β).exists.choose Q L U := by
  intro W R I
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro q h
  funext P θ F
  exact propext (h P θ F)

theorem patchability :
    ∃! r : Type → Type → Prop, ∀ α β, r α β ↔
      let W := ↥(patchworksOn Unit α β).exists.choose
      ∀ F : Set W, (wellBehavedOn α β).exists.choose F → ∀ θ : ℕ, 1 ≤ θ →
        ∀ P : ℕ → W, (∀ i, ∀ e ∈ (P i).1.1.1.1.1.2.1,
          (freePatchesOn α).exists.choose ((P i).1.2.2.2.1 e)) →
        (∀ i, {v | v ∈ (P i).1.1.1.2} = ∅) →
        (∀ i, (decompositionsOn α β).exists.choose (P i) θ F) →
        ∃ i j, i < j ∧ (simulationsOn Unit α β).exists.choose (P i) (P j) := by
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro q h
  funext α β
  exact propext (h α β)

def H1 : Prop := patchability.exists.choose ℕ (Sym2 ℕ)

def H2 : Prop :=
  patchability.exists.choose ℕ (Sym2 ℕ) →
  OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose →
 (∀ (S:Type) [TopologicalSpace S],
 let P:=EuclideanSpace ℝ (Fin 2)
 let bd:=fun (T:Type) [TopologicalSpace T] =>
 {x:T | ¬ ∃ U:Set T,IsOpen U∧x∈U∧Nonempty (U ≃ₜ Metric.ball (0:P) 1)}
 let B:=fun D:Set S =>Subtype.val '' bd D
 (CompactSpace S∧T2Space S∧∀ x:S,∃ U:Set S,∃ V:Set (EuclideanHalfSpace 2),
 IsOpen U∧IsOpen V∧x∈U∧Nonempty (U ≃ₜ V))→
 ∀ (ι:Type) [Finite ι] (N Z:Set S) (D L:ι→Set S),N.Finite→IsClosed Z→
 (∀ i,Nonempty (Metric.closedBall (0:P) 1 ≃ₜ D i))→
 (∀ i,∃ a b,(∃ f:unitInterval ≃ₜ L i,(f 0).1 = a∧(f 1).1 = b)∧D i∩N = {a,b}∧
 a∈B (D i)∧b∈B (D i)∧L i⊆D i∧
 ((L i \ {a,b}⊆D i \ B (D i)∧D i∩bd S⊆N) ∨ L i = D i∩bd S))→
 (∀ i j,i ≠ j→D i∩D j⊆N)→(∀ i,D i∩Z⊆N)→
 ∀ F:Set S,Nonempty (Circle ≃ₜ F)→F∩Z⊆N→(∀ i,F∩L i⊆N)→
 ∃ h:S ≃ₜ S,(∀ n∈N,h n = n)∧(h '' F)∩Z⊆N∧∀ i,(h '' F)∩D i⊆N)→
 ∀ L:ℕ→Graph ℕ (Sym2 ℕ),(∀ i,V(L i).Finite)→(∀ i,E(L i).Finite)→
 ∃ i j,i < j∧∃ (B:ℕ→Set ℕ) (f:Sym2 ℕ→Sym2 ℕ),
 let A:=L i
 let D:=L j
 (∀ v∈V(A),(B v).Nonempty)∧
 (∀ v∈V(A),B v⊆V(D))∧
 (∀ e∈E(A),f e∈E(D))∧
 (∀ v∈V(A),∀ w∈V(A),v ≠ w→Disjoint (B v) (B w))∧
 Set.InjOn f E(A)∧
 (∀ v∈V(A),∀ e∈E(A),A.Inc e v↔∃ x∈B v,D.Inc (f e) x)∧
 (∀ v∈V(A),∀ e∈E(A),A.IsLoopAt e v↔∀ x,D.Inc (f e) x→x∈B v)∧
 ∀ v∈V(A),∃ K≤D.deleteEdges (f '' E(A)),V(K) = B v∧
 V(K).Nonempty∧∀ x∈V(K),∀ y∈V(K),Relation.ReflTransGen K.Adj x y

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.H2 := fun h k => k h

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1
