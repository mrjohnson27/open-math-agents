import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Set Topology Graph Sym2
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1

theorem discPaintings (S : Type) [TopologicalSpace S] :
    let P := EuclideanSpace ℝ (Fin 2)
    let F := fun (T : Type) [TopologicalSpace T] =>
      {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    let B := fun A : Set S => Subtype.val '' F A
    let d := fun A : Set S => closure A \ A
    let cell := (cellsOn S).exists.choose
    let closed := fun A : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ A)
    let ends := fun L : Set S => {x | ∃ y : S, ∃ f : unitInterval ≃ₜ L, (f 0).1 = x ∧ (f 1).1 = y}
    ∃! ok : Set S → Set S → (Set S → List S) → Prop, ∀ U N γ, ok U N γ ↔
      IsClosed U ∧ N ⊆ U ∧ N.Finite ∧ F S ⊆ U ∧ (cell U N).Finite ∧
      (∀ c ∈ cell U N, closed (closure c)) ∧
      (∀ c ∈ cell U N, (d c).Finite ∧ ((d c).ncard = 2 ∨ (d c).ncard = 3)) ∧
      (∀ c ∈ cell U N, closure c ∩ N = d c) ∧
      (∀ c ∈ cell U N, d c ⊆ B (closure c)) ∧
      (∀ c ∈ cell U N, (c ∩ F S).Nonempty → (d c).ncard = 2 ∧
        Nonempty (unitInterval ≃ₜ (closure c ∩ F S : Set S)) ∧ ends (closure c ∩ F S) = d c) ∧
      (∀ c ∈ cell U N, (γ c).Nodup) ∧ (∀ c ∈ cell U N, {v | v ∈ γ c} = d c) ∧
      (∀ L : Set S, Nonempty (Circle ≃ₜ L) → L ∩ U ⊆ N → (L ∩ N).ncard ≤ 2 →
        ∃ D, closed D ∧ B D = L ∧ {c ∈ cell U N | c ⊆ D}.ncard ≤ 1 ∧ D ∩ N ⊆ L) ∧
      (∀ L : Set S, Nonempty (unitInterval ≃ₜ L) → L ∩ U ⊆ N → (L ∩ N).ncard ≤ 2 →
        L ∩ F S = ends L → ∃ D, closed D ∧ L ⊆ B D ∧ B D ⊆ L ∪ F S ∧
          {c ∈ cell U N | c ⊆ D}.ncard ≤ 1 ∧ D ∩ N ⊆ L) := by
  intro P F B d cell closed ends
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro p h
  funext U N γ
  exact propext (h U N γ)

theorem matchedCells (α : Type) :
    let Sub := (⊤ : SimpleGraph α).Subgraph
    let comp := fun H D : Sub =>
      ∃ x : H.verts, D = H.induce {v | ∃ h : v ∈ H.verts, H.coe.Reachable x ⟨v,h⟩}
    ∃! matchCells : α → α → Set α → Set α → Sub → Prop, ∀ a b X Y M,
      matchCells a b X Y M ↔ (groupingsOn α).exists.choose M.verts M ∧
      (∀ D, comp M D → D.verts.ncard ≤ 2) ∧ M.verts = X ∪ Y ∪ {a,b} ∧ M.Adj a b ∧
      ∀ D, comp M D → (D.verts ∩ (X ∪ {a})).ncard = 1 ∧ (D.verts ∩ (Y ∪ {b})).ncard = 1 := by
  intro Sub comp
  refine ⟨_, fun _ _ _ _ _ => Iff.rfl, ?_⟩
  intro p h
  funext a b X Y M
  exact propext (h a b X Y M)

set_option maxHeartbeats 1000000 in
theorem hulledOn (S : Type) [TopologicalSpace S] (α β : Type) :
    let W := ↥(patchworksOn Unit α β).exists.choose
    let P := EuclideanSpace ℝ (Fin 2)
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    let cuffs := (connectedComponentIn F) '' F
    let d := fun A : Set S => closure A \ A
    let cyclic := fun (T : Set S) (a b c e : S) =>
      ∃ (f : Circle ≃ₜ T) (i j k l : ℝ), i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l ≤ i + 2 * Real.pi ∧
        (f (Circle.exp i)).1 = a ∧ (f (Circle.exp j)).1 = b ∧
        (f (Circle.exp k)).1 = c ∧ (f (Circle.exp l)).1 = e
    ∃! hull : (Set S → ℕ) → W → Prop, ∀ r w, hull r w ↔
      ∃ (U N : Set S) (γ : Set S → List S) (f : S → α) (g : Set S → β) (b : S → Set α),
        let C := (cellsOn S).exists.choose U N
        let G := w.1.1.1.1.1
        let Δ := w.1.2.2.2.1
        let members := fun c => (Δ (g c)).1.2
        (discPaintings S).exists.choose U N γ ∧
        InjOn f N ∧ (∀ n ∈ N, f n ∈ G.1) ∧ BijOn g C G.2.1 ∧
        (∀ n ∈ N, ∀ c ∈ C, n ∈ d c ↔ G.2.2 (g c) (f n)) ∧
        (∀ n ∈ N ∩ F, b n ⊆ G.1) ∧ (∀ n ∈ N ∩ F, Disjoint (b n) (f '' N)) ∧
        (∀ T ∈ cuffs, ∀ n ∈ N ∩ T, (b n).ncard = r T) ∧
        (∀ T ∈ cuffs, ∀ V ∈ cuffs, T ≠ V → ∀ x ∈ N ∩ T, ∀ y ∈ N ∩ V, Disjoint (b x) (b y)) ∧
        G.1 = f '' N ∪ ⋃ n ∈ N ∩ F, b n ∧
        (∀ c ∈ C, ¬(c ∩ F).Nonempty → {v | G.2.2 (g c) v} = f '' d c) ∧
        (∀ c ∈ C, (c ∩ F).Nonempty → {v | G.2.2 (g c) v} = f '' d c ∪ ⋃ n ∈ d c, b n) ∧
        (∀ T ∈ cuffs, ∀ x ∈ N ∩ T, ∀ y ∈ N ∩ T, ∀ z ∈ N ∩ T, ∀ t ∈ N ∩ T,
          cyclic T x y z t → b x ∩ b z ⊆ b y ∪ b t) ∧
        (∀ c ∈ C, ¬(c ∩ F).Nonempty → (freePatchesOn α).exists.choose (Δ (g c))) ∧
        (∀ c ∈ C, (c ∩ F).Nonempty → ∀ x ∈ d c, ∀ y ∈ d c, x ≠ y →
          ∃ M, (matchedCells α).exists.choose (f x) (f y) (b x) (b y) M ∧
            (M ∈ members c ∨ (M.deleteEdges {s(f x, f y)} ∈ members c ∧
              ∃ a ∈ C, ¬(a ∩ F).Nonempty ∧ x ∈ d a ∧ y ∈ d a))) ∧
        w.1.1.1.2 = [] ∧ w.1.2.1 = G.2.1 ∧
        ∀ c ∈ C, ¬(c ∩ F).Nonempty → w.1.2.2.1 (g c) = (γ c).map f := by
  intro W P F cuffs d cyclic
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro p h
  funext r w
  exact propext (h r w)

theorem hasCliqueOn (α β : Type) :
    let I := ↥(finiteIncidences α β).exists.choose
    ∃! clique : I → ℕ → Prop, ∀ G p, clique G p ↔
      let adj := fun x y => x ≠ y ∧ ∃ e, G.1.2.2 e x ∧ G.1.2.2 e y
      ∃ a : Fin p → Set α, (∀ i, (a i).Nonempty ∧ a i ⊆ G.1.1 ∧ ∀ x ∈ a i, ∀ y ∈ a i,
        Relation.ReflTransGen (fun u v => adj u v ∧ u ∈ a i ∧ v ∈ a i) x y) ∧
        (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧
        ∀ i j, i ≠ j → ∃ x ∈ a i, ∃ y ∈ a j, adj x y := by
  intro I
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro q h
  funext G p
  exact propext (h G p)

theorem finiteHullDecomposition :
    ∃! dec : Type → Type → Prop, ∀ α β, dec α β ↔
      let W := ↥(patchworksOn Unit α β).exists.choose
      ∀ p : ℕ, ∃ (θ : ℕ) (T : Set (Set W)), 1 ≤ θ ∧ T.Finite ∧
        (∀ F ∈ T, ∃ (S : Type) (_ : TopologicalSpace S) (r : Set S → ℕ),
          (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, ∃ B : Set (EuclideanHalfSpace 2),
            IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ Nonempty (A ≃ₜ B)) ∧ ConnectedSpace S ∧
          ∀ w ∈ F, (hulledOn S α β).exists.choose r w) ∧
        ∀ w : W, (∀ e ∈ w.1.1.1.1.1.2.1, (freePatchesOn α).exists.choose (w.1.2.2.2.1 e)) →
          w.1.1.1.2 = [] → ¬(hasCliqueOn α β).exists.choose w.1.1.1.1 p →
          (decompositionsOn α β).exists.choose w θ (⋃₀ T) := by
  refine ⟨_, fun _ _ => Iff.rfl, ?_⟩
  intro q h
  funext α β
  exact propext (h α β)

def H1 : Prop := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ finiteHullDecomposition.exists.choose ℕ (Sym2 ℕ)

def H2 : Prop :=
  finiteHullDecomposition.exists.choose ℕ (Sym2 ℕ) →
  patchability.exists.choose ℕ (Sym2 ℕ) →
  (∀ (S:Type) [TopologicalSpace S] {Ω:Type} [Preorder Ω],
 (CompactSpace S∧T2Space S∧∀ x:S,∃ A:Set S,∃ B:Set (EuclideanHalfSpace 2),
 IsOpen A∧IsOpen B∧x∈A∧Nonempty (A ≃ₜ B))→
 ConnectedSpace S→WellQuasiOrderedLE Ω→
 ∀ (U V:ℕ→Set S) (γ:ℕ→Set S→List S) (φ:ℕ→Set S→Ω),
 (∀ i,(admissiblePainting S).exists.choose (U i) (V i) (γ i))→
 ∃ i j,i < j∧∃ (f:S→Set S) (g:Set S→Set S),
 (linearInflations S).exists.choose (U i) (V i) (γ i) (U j) (V j) (γ j) f g∧
 ∀ e∈(cellsOn S).exists.choose (U i) (V i),φ i e≤φ j (g e))→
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

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1.H2 := fun a b hp e => b (a e).2 hp (OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose_spec.mp (a e).1)

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1
