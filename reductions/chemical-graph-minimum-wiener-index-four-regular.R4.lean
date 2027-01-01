import OMAStatements.S_chemical_graph_minimum_wiener_index_four_regular
import Mathlib

/-! Credit: @mrjohnson27
    The deficient vertices form a clique (Knor–Škrekovski–Tepeh,
    MATCH 81 (2019) 119–132, Proposition 6; arXiv:2303.11405 Observation 3).
    Prove it from the exact Wiener
    index encoding, then reduce to one, two, or three deficient vertices.
    Their degree sum has even total deficiency by handshaking.
    Added: a radius-independent Moore shell bound and a strict tight-graph
    comparison, plus generalized quadrangle and hexagon orders. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R4

open SimpleGraph
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
noncomputable section
open Classical

private theorem degree_sup_edge_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (a b x : Fin n) (hab : a ≠ b) :
    (G ⊔ edge a b).degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  by_cases ha : x = a
  · subst x
    have he : (edge a b).neighborFinset a = {b} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab, eq_comm]; aesop
    rw [he, if_pos (Or.inl rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  by_cases hb : x = b
  · subst x
    have he : (edge a b).neighborFinset b = {a} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab.symm, eq_comm]; aesop
    rw [he, if_pos (Or.inr rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  · have he : (edge a b).neighborFinset x = ∅ := by
      ext y
      simp [mem_neighborFinset, edge_adj, ha, hb]
    simp [he, ha, hb]

private theorem sum_gap_at {α : Type} [Fintype α] (f g : α → ℕ) (x : α)
    (h : ∀ y, f y ≤ g y) (hx : f x + 1 ≤ g x) :
    (∑ y, f y) + 1 ≤ ∑ y, g y := by
  have hrest : (∑ y ∈ Finset.univ.erase x, f y) ≤
      ∑ y ∈ Finset.univ.erase x, g y := Finset.sum_le_sum fun y _ => h y
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  have hg := Finset.sum_erase_add Finset.univ g (Finset.mem_univ x)
  omega

private theorem wiener_strict_sup_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (a b : Fin n) (hab : a ≠ b) (hna : ¬G.Adj a b) :
    wiener (G ⊔ edge a b) < wiener G := by
  let H := G ⊔ edge a b
  have hle : G ≤ H := le_sup_left
  have hdist : ∀ u v, H.dist u v ≤ G.dist u v :=
    fun u v => (hconn u v).dist_anti hle
  have hd : H.dist a b + 1 ≤ G.dist a b := by
    have hha : H.Adj a b := Or.inr <| (edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
    rw [dist_eq_one_iff_adj.mpr hha]
    exact hconn.one_lt_dist_of_ne_of_not_adj hab hna
  have hdb : H.dist b a + 1 ≤ G.dist b a := by
    rw [SimpleGraph.dist_comm (G:=H) (u:=b) (v:=a), SimpleGraph.dist_comm (G:=G) (u:=b) (v:=a)]
    exact hd
  let f : Fin n → ℕ := fun u => ∑ v, H.dist u v
  let g : Fin n → ℕ := fun u => ∑ v, G.dist u v
  have hrow : ∀ u, f u ≤ g u := fun u => Finset.sum_le_sum fun v _ => hdist u v
  have ha : f a + 1 ≤ g a := sum_gap_at _ _ b (hdist a) hd
  have hb : f b + 1 ≤ g b := sum_gap_at _ _ a (hdist b) hdb
  have hrows : ∀ u, f u + (if u = a ∨ u = b then 1 else 0) ≤ g u := by
    intro u
    split_ifs with hu
    · rcases hu with rfl|rfl <;> assumption
    · simpa using hrow u
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun u _ => hrows u
  rw [Finset.sum_add_distrib] at hs
  have hcount : (∑ u : Fin n, if u = a ∨ u = b then (1:ℕ) else 0) = 2 := by
    have h : (Finset.univ.filter fun u : Fin n => u = a ∨ u = b) = {a,b} := by
      ext u; simp
    rw [← Finset.sum_filter, h]
    simp [hab]
  rw [hcount] at hs
  change (∑ u, f u) / 2 < (∑ u, g u) / 2
  omega

private theorem deficient_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : Chemical G) (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (a b : Fin n) (ha : G.degree a < 4) (hb : G.degree b < 4) (hab : a ≠ b) :
    G.Adj a b := by
  by_contra hna
  let H := G ⊔ edge a b
  have hH : Chemical H := by
    refine ⟨hc.1.mono le_sup_left, ?_⟩
    intro x
    have h : H.degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
      unfold H
      convert degree_sup_edge_bound G a b x hab using 1
    have hdegree : H.degree x ≤ 4 := by
      split_ifs at h with hx
      · rcases hx with rfl | rfl <;> omega
      · have hm := hc.2 x
        omega
    convert hdegree using 1
    exact congrArg (fun i : Fintype (H.neighborSet x) => @SimpleGraph.degree _ H x i)
      (Subsingleton.elim _ _)
  exact (not_lt_of_ge (hmin H hH)) (wiener_strict_sup_edge G hc.1 a b hab hna)

private theorem closed_finset_eq_univ {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  obtain ⟨w,hw⟩ := hne
  apply Finset.eq_univ_of_forall
  intro v
  have h := (reachable_iff_reflTransGen w v).mp (hconn w v)
  induction h with
  | refl => exact hw
  | tail _ e ih => exact hclosed _ ih _ e

private theorem deficient_size {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n))
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    S.card ≤ 3 := by
  by_contra hbig
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu⟩ := hne
  have hdu := (hmem u).mp hu
  have hcu := hdeg u hu
  have hsize : S.card = 4 := by omega
  have hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro w hw v hv
    have hd := (hmem w).mp hw
    have hde := hdeg w hw
    have he : S.erase w = G.neighborFinset w := by
      apply Finset.eq_of_subset_of_card_le (hsubset w hw)
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw]
      omega
    have hv' : v ∈ S.erase w := he ▸ (G.mem_neighborFinset w v).mpr hv
    exact Finset.mem_of_mem_erase hv'
  have hfull := closed_finset_eq_univ G hc.1 S ⟨u,hu⟩ hclosed
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hsize
  omega

/-- A nonempty clique of deficient vertices has total deficiency two or four.
Evenness comes from the handshaking lemma, and connectedness supplies
at least one edge leaving the proper clique. -/
private theorem deficit_two_or_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (∑ v, (4 - G.degree v)) = 2 ∨ (∑ v, (4 - G.degree v)) = 4 := by
  have hs := deficient_size hn G hc S hmem hcl
  have hp : 0 < S.card := Finset.card_pos.mpr hne
  have hproper : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hcross : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
    by_contra hn
    push Not at hn
    apply hproper
    apply closed_finset_eq_univ G hc.1 S hne
    intro u hu v hv
    by_contra hv'
    exact hn u hu v hv' hv
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu,v,hv,hadj⟩ := hcross
  have hdu : S.card ≤ G.degree u := by
    have hss : insert v (S.erase u) ⊆ G.neighborFinset u := by
      intro w hw
      rcases Finset.mem_insert.mp hw with he|hw
      · rw [he]
        exact (G.mem_neighborFinset u v).mpr hadj
      · exact hsubset u hu hw
    have hv' : v ∉ S.erase u := fun he => hv (Finset.mem_of_mem_erase he)
    have h := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu,
      card_neighborFinset_eq_degree] at h
    omega
  have hbound : ∀ w ∈ S, 4 - G.degree w ≤ 5 - S.card := by
    intro w hw
    have h := hdeg w hw
    omega
  have hstrict : 4 - G.degree u < 5 - S.card := by omega
  have htotal : (∑ w ∈ S, (4 - G.degree w)) < S.card * (5 - S.card) := by
    have h := Finset.sum_lt_sum hbound ⟨u,hu,hstrict⟩
    simpa using h
  have hsum : (∑ w ∈ S, (4 - G.degree w)) = ∑ w, (4 - G.degree w) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro w _ hw
    have h := hc.2 w
    have hn : ¬ G.degree w < 4 := fun hlt => hw ((hmem w).mpr hlt)
    omega
  have hupper : S.card * (5 - S.card) ≤ 6 := by
    interval_cases h : S.card <;> omega
  have hpositive : 0 < ∑ w, (4 - G.degree w) := by
    have h := (hmem u).mp hu
    have hl := Finset.single_le_sum (f := fun w => 4-G.degree w)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum' : (∑ w, (4 - G.degree w)) + (∑ w, G.degree w) = 4 * n := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ w : Fin n, (4 - G.degree w) + G.degree w = 4 :=
      fun w => Nat.sub_add_cancel (hc.2 w)
    simp [h, Nat.mul_comm]
  rw [hsum] at htotal
  omega


theorem shell_mem {n:ℕ}(G:SimpleGraph (Fin n))(u v:Fin n)(r:ℕ):
    v∈(Finset.univ.filter fun v : Fin n => G.dist u v = r) ↔ G.dist u v=r:=by simp
theorem predecessor {n:ℕ}(G:SimpleGraph (Fin n))(hc:G.Connected)(u v:Fin n)(r:ℕ)
    (hd:G.dist u v=r+1):∃ x,G.Adj v x ∧ G.dist u x=r:=by
  obtain ⟨p,hp⟩:=hc.exists_walk_length_eq_dist v u
  rw [SimpleGraph.dist_comm,hd] at hp
  cases p with
  | nil=>simp at hp
  | @cons _ x _ ha p=>
    have hlen:p.length=r:=by simpa using hp
    refine ⟨x,ha,?_⟩
    have hupper:G.dist x u≤r:=(G.dist_le p).trans_eq hlen
    have htri:=hc.dist_triangle (u:=v) (v:=x) (w:=u)
    rw [SimpleGraph.dist_comm (G:=G) (u:=v) (v:=u),hd,dist_eq_one_iff_adj.mpr ha] at htri
    rw [SimpleGraph.dist_comm (G:=G) (u:=u) (v:=x)]
    omega
theorem shell_succ {n:ℕ}(G:SimpleGraph (Fin n))(hc:G.Connected)(hd:∀ v,G.degree v≤4)
    (u:Fin n)(r:ℕ)(hr:1≤r):((Finset.univ.filter fun v : Fin n => G.dist u v = (r+1))).card≤((Finset.univ.filter fun v : Fin n => G.dist u v = r)).card*3:=by
  let S:=(Finset.univ.filter fun v : Fin n => G.dist u v = r)
  let next (x:Fin n):Finset (Fin n):=(G.neighborFinset x).filter fun v=>G.dist u v=r+1
  have hsub:(Finset.univ.filter fun v : Fin n => G.dist u v = (r+1))⊆S.biUnion next:=by
    intro v hv
    obtain ⟨x,hadj,hx⟩:=predecessor G hc u v r ((shell_mem G u v (r+1)).mp hv)
    apply Finset.mem_biUnion.mpr
    exact ⟨x,(shell_mem G u x r).mpr hx,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x v).mpr hadj.symm,(shell_mem G u v (r+1)).mp hv⟩⟩
  have hnext:∀ x∈S,(next x).card≤3:=by
    intro x hx
    have hdist: G.dist u x=(r-1)+1:=by have h:=(shell_mem G u x r).mp hx; omega
    obtain ⟨y,hy,hdy⟩:=predecessor G hc u x (r-1) hdist
    have hmem:y∈G.neighborFinset x:=(G.mem_neighborFinset x y).mpr hy
    have hs:next x⊆(G.neighborFinset x).erase y:=by
      intro v hv
      obtain ⟨hv,hdv⟩:=Finset.mem_filter.mp hv
      have hne:v≠y:=by intro e;subst v;omega
      exact Finset.mem_erase.mpr ⟨hne,hv⟩
    have hcard:=Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hmem,card_neighborFinset_eq_degree] at hcard
    have h:=hd x
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul S next 3 hnext)
theorem shell_one {n:ℕ}(G:SimpleGraph (Fin n))(u:Fin n):((Finset.univ.filter fun v : Fin n => G.dist u v = 1)).card=G.degree u:=by
  have h:(Finset.univ.filter fun v : Fin n => G.dist u v = 1)=G.neighborFinset u:=by ext v; simp [dist_eq_one_iff_adj,mem_neighborFinset]
  rw [h,card_neighborFinset_eq_degree]

theorem shell_card {n:ℕ}(G:SimpleGraph (Fin n))(hc:G.Connected)(hd:∀ v,G.degree v≤4)
    (u:Fin n)(r:ℕ):((Finset.univ.filter fun v : Fin n => G.dist u v = (r+1))).card≤G.degree u*3^r:=by
  induction r with
  | zero=>simpa using le_of_eq (shell_one G u)
  | succ r ih=>
    calc
      _ ≤ ((Finset.univ.filter fun v : Fin n => G.dist u v = (r+1))).card*3:=shell_succ G hc hd u (r+1) (by omega)
      _ ≤ (G.degree u*3^r)*3:=Nat.mul_le_mul_right 3 ih
      _ = _ := by rw [pow_succ,Nat.mul_assoc]
theorem weighted_row {n:ℕ}(G:SimpleGraph (Fin n))(hc:G.Connected)(hd:∀ v,G.degree v≤4)
    (u:Fin n)(d:ℕ)(hpos:0<d):d*n≤(∑ v,G.dist u v)+d+(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)*G.degree u:=by
  have pointwise (v:Fin n):d≤G.dist u v+∑ k∈Finset.range d,(if G.dist u v=k then d-k else 0):=by
    by_cases hv:G.dist u v<d
    · have hm:G.dist u v∈Finset.range d:=Finset.mem_range.mpr hv
      have hz:∑ k∈Finset.range d,(if G.dist u v=k then d-k else 0)=d-G.dist u v:=by
        rw [Finset.sum_eq_single (G.dist u v)]
        · simp
        · intro b hb hne; simp [Ne.symm hne]
        · intro h;exact (h hm).elim
      rw [hz]
      omega
    · omega
  have h:=Finset.sum_le_sum (s:=Finset.univ) fun v _=>pointwise v
  rw [Finset.sum_add_distrib,Finset.sum_comm] at h
  have eqk (k:ℕ):(∑ v:Fin n, if G.dist u v=k then d-k else 0)=((Finset.univ.filter fun v : Fin n => G.dist u v = k)).card*(d-k):=by
    rw [←Finset.sum_filter];simp
  simp_rw [eqk] at h
  have hzero:((Finset.univ.filter fun v : Fin n => G.dist u v = 0)).card=1:=by
    have e:(Finset.univ.filter fun v : Fin n => G.dist u v = 0)={u}:=by ext v;simp [hc.dist_eq_zero_iff,eq_comm]
    rw [e]; simp
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [Finset.sum_range_succ'] at h
  simp only [hzero,Nat.sub_zero,Nat.one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hb:(∑ k∈Finset.range r,((Finset.univ.filter fun v : Fin n => G.dist u v = (k+1))).card*(r+1-(k+1)))≤(∑ k∈Finset.range ((r+1)-1),((r+1)-(k+1))*3^k)*G.degree u:=by
    rw [Nat.add_sub_cancel,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    calc
      _ ≤ (G.degree u*3^k)*(r+1-(k+1)):=Nat.mul_le_mul_right _ (shell_card G hc hd u k)
      _ = _:=by ac_rfl
  change n*(r+1)≤(∑ v,G.dist u v)+((∑ k∈Finset.range r,((Finset.univ.filter fun v : Fin n => G.dist u v = (k+1))).card*(r+1-(k+1)))+(r+1)) at h
  change (r+1)*n≤(∑ v,G.dist u v)+(r+1)+(∑ k∈Finset.range ((r+1)-1),((r+1)-(k+1))*3^k)*G.degree u
  rw [Nat.mul_comm n (r+1)] at h
  omega

theorem B_ge_two (d:ℕ)(h:3≤d):2≤(∑ k∈Finset.range (d-1),(d-(k+1))*3^k):=by
  have hm:0∈Finset.range (d-1):=Finset.mem_range.mpr (by omega)
  have hh:=Finset.single_le_sum (f:=fun k:ℕ=>(d-(k+1))*3^k) (fun k _=>Nat.zero_le _) hm
  simp at hh
  omega
theorem strict_compare {n:ℕ}(G H:SimpleGraph (Fin n))(hc:G.Connected)(hd:∀ v,G.degree v≤4)
    (d:ℕ)(hpos:3≤d)
    (hT:∀ u:Fin n,(∑ v,H.dist u v)+d+4*(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)≤d*n)
    (x:Fin n)(hx:G.degree x<4):
    (∑ u:Fin n,∑ v,H.dist u v)/2<(∑ u:Fin n,∑ v,G.dist u v)/2:=by
  have hrow (u:Fin n):(∑ v,H.dist u v)≤∑ v,G.dist u v:=by
    have h:=weighted_row G hc hd u d (by omega)
    have hb:=Nat.mul_le_mul_left ((∑ k∈Finset.range (d-1),(d-(k+1))*3^k)) (hd u)
    rw [Nat.mul_comm ((∑ k∈Finset.range (d-1),(d-(k+1))*3^k)) 4] at hb
    have a:=hT u
    omega
  have hstrict:(∑ v,H.dist x v)+2≤∑ v,G.dist x v:=by
    have h:=weighted_row G hc hd x d (by omega)
    have hb:=Nat.mul_le_mul_left ((∑ k∈Finset.range (d-1),(d-(k+1))*3^k)) (by omega : G.degree x≤3)
    have hb2:=B_ge_two d hpos
    have e:(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)*3+ (∑ k∈Finset.range (d-1),(d-(k+1))*3^k)=4*(∑ k∈Finset.range (d-1),(d-(k+1))*3^k):=by omega
    have a:=hT x
    omega
  let f:Fin n→ℕ:=fun u=>∑ v,H.dist u v
  let g:Fin n→ℕ:=fun u=>∑ v,G.dist u v
  have rest:(∑ u∈Finset.univ.erase x,f u)≤∑ u∈Finset.univ.erase x,g u:=Finset.sum_le_sum fun u _=>hrow u
  have hf:=Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  have hg:=Finset.sum_erase_add Finset.univ g (Finset.mem_univ x)
  change (∑ u,f u)/2<(∑ u,g u)/2
  change f x+2≤g x at hstrict
  omega


theorem aggregate_row {n:ℕ}(G:SimpleGraph (Fin n))(hc:G.Connected)(hd:∀ v,G.degree v≤4)
    (d:ℕ)(hpos:0<d):
    d*n*n≤(∑ u,∑ v,G.dist u v)+d*n+(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)*(∑ v,G.degree v):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) fun u=>fun _=>weighted_row G hc hd u d hpos
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  calc
    _ = n*(d*n) := by ac_rfl
    _ ≤ (∑ u,∑ v,G.dist u v)+n*d+(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)*(∑ v,G.degree v) := h
    _ = _ := by rw [Nat.mul_comm n d]
theorem degree_deficit {n:ℕ}(G:SimpleGraph (Fin n))(hd:∀ v,G.degree v≤4)
    (k:ℕ)(hk:(∑ v, (4 - G.degree v))=k):
    (∑ v,G.degree v)=4*n-k:=by
  have h:(∑ v, (4 - G.degree v))+(∑ v,G.degree v)=4*n:=by
    rw [←Finset.sum_add_distrib]
    have a:∀ v:Fin n,(4-G.degree v)+G.degree v=4:=fun v=>Nat.sub_add_cancel (hd v)
    simp [a,Nat.mul_comm]
  omega
theorem strict_aggregate {n:ℕ}(G H:SimpleGraph (Fin n))(hc:G.Connected)(hd:∀ v,G.degree v≤4)
    (k:ℕ)(hk:(∑ v, (4 - G.degree v))=k)
    (d:ℕ)(hpos:0<d)
    (hT:(∑ u:Fin n,∑ v,H.dist u v)+2+d*n+(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)*(4*n-k)≤d*n*n):
    (∑ u:Fin n,∑ v:Fin n,H.dist u v)/2<(∑ u:Fin n,∑ v:Fin n,G.dist u v)/2:=by
  have h:=aggregate_row G hc hd d hpos
  rw [degree_deficit G hd k hk] at h
  omega

/-- Remaining one-bond-deficit case after excluding every competitor
meeting the aggregate Moore bound with the exact valence deficit, and the two explicit generalized-polygon orders. -/
def H1 : Prop := ∀ (n : ℕ), 5 ≤ n → n ≠ 80 → n ≠ 728 →
  ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 2 →
  (∀ H : SimpleGraph (Fin n), Chemical H → ∀ d : ℕ, 0 < d →
    d*n*n < (∑ u : Fin n, ∑ v : Fin n, H.dist u v)+2+d*n+
      (∑ i∈Finset.range (d-1),(d-(i+1))*3^i)*(4*n-2)) →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- The corresponding two-bond-deficit case. -/
def H2 : Prop := ∀ (n : ℕ), 5 ≤ n → n ≠ 80 → n ≠ 728 →
  ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 4 →
  (∀ H : SimpleGraph (Fin n), Chemical H → ∀ d : ℕ, 0 < d →
    d*n*n < (∑ u : Fin n, ∑ v : Fin n, H.dist u v)+2+d*n+
      (∑ i∈Finset.range (d-1),(d-(i+1))*3^i)*(4*n-4)) →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- The incidence graph of the symplectic generalized quadrangle W(3,3)
provides a degree-four tight row bound at order 80. -/
def H3 : Prop := ∃ H : SimpleGraph (Fin 80), Chemical H ∧
  ∀ u : Fin 80, (∑ v, H.dist u v) ≤ 244

/-- The incidence graph of the split Cayley generalized hexagon H(3)
provides a degree-four tight row bound at order 728. -/
def H4 : Prop := ∃ H : SimpleGraph (Fin 728), Chemical H ∧
  ∀ u : Fin 728, (∑ v, H.dist u v) ≤ 3646

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_chemical_graph_minimum_wiener_index_four_regular.main := by
  intro h1 h2 h3 h4 n hn G hc hmin x
  by_contra hne
  have hlt : G.degree x < 4 := by
    have h := hc.2 x
    omega
  have noA (k : ℕ) (hk : (∑ v, (4 - G.degree v)) = k) :
      ∀ H : SimpleGraph (Fin n), Chemical H → ∀ d : ℕ, 0 < d →
        d*n*n < (∑ u : Fin n, ∑ v : Fin n, H.dist u v)+2+d*n+
          (∑ i∈Finset.range (d-1),(d-(i+1))*3^i)*(4*n-k) := by
    intro H hH d hd
    by_contra! ht
    have hl := strict_aggregate G H hc.1 hc.2 k hk d hd ht
    exact (not_lt_of_ge (hmin H hH)) hl
  have noT : (∀ H : SimpleGraph (Fin n), Chemical H → ∀ d : ℕ, 3 ≤ d →
    ∃ u : Fin n, d*n < (∑ v, H.dist u v)+d+4*(∑ k∈Finset.range (d-1),(d-(k+1))*3^k)) := by
    intro H hH d hd
    by_contra! ht
    have hl := strict_compare G H hc.1 hc.2 d hd ht x hlt
    exact (not_lt_of_ge (hmin H hH)) hl
  have hn80 : n ≠ 80 := by
    intro h
    subst n
    obtain ⟨H,hH,hb⟩ := h3
    obtain ⟨u,hu⟩ := noT H hH 4 (by decide)
    have h := hb u
    norm_num [Finset.sum_range_succ] at hu
    omega
  have hn728 : n ≠ 728 := by
    intro h
    subst n
    obtain ⟨H,hH,hb⟩ := h4
    obtain ⟨u,hu⟩ := noT H hH 6 (by decide)
    have h := hb u
    norm_num [Finset.sum_range_succ] at hu
    omega
  have hcl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v :=
    fun u v hu hv huv => deficient_clique G hc hmin u v hu hv huv
  let S := (Finset.univ.filter fun v : Fin n => G.degree v < 4)
  have hmem : ∀ v, v ∈ S ↔ G.degree v < 4 := by intro v; simp [S]
  have hs : S.Nonempty := ⟨x,(hmem x).mpr hlt⟩
  have hcl' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v :=
    fun u hu v hv huv => hcl u v ((hmem u).mp hu) ((hmem v).mp hv) huv
  rcases deficit_two_or_four hn G hc S hs hmem hcl' with h|h
  · obtain ⟨H,hH,hW⟩ := h1 n hn hn80 hn728 G hc hcl h (noA 2 h)
    exact (not_lt_of_ge (hmin H hH)) hW
  · obtain ⟨H,hH,hW⟩ := h2 n hn hn80 hn728 G hc hcl h (noA 4 h)
    exact (not_lt_of_ge (hmin H hH)) hW

end
end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R4
