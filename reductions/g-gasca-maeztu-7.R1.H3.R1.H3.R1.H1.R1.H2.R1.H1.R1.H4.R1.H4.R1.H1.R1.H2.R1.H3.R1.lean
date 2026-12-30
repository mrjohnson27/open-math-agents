import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
# Split the three-row unique-cross case by large-block count and sum injectivity

Partition `H3` into four disjoint cases according to:
- `(univ.image large).card ∈ {5, 6}` (the lower bound `5` is given by `H3`,
  and the upper bound `6` holds because `Fin 6` has cardinality `6`), and
- whether `U i = X i + Y i` is injective (`7` distinct sums) or not (`6` distinct sums).

Original degree-seven problem by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
open Finset Function

/-- Case with `|image large| = 5` and `Injective U`. -/
def H1 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=5∧Injective U

/-- Case with `|image large| = 5` and `¬ Injective U`. -/
def H2 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=5∧¬Injective U

/-- Case with `|image large| = 6` and `Injective U`. -/
def H3 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=6∧Injective U

/-- Case with `|image large| = 6` and `¬ Injective U`. -/
def H4 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ), let u := fun h i => Z i + Y (P h i); let U := fun i => X i + Y i; (∀ h i,X i + Y (P h i)=U (S h i))∧(∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧Injective X∧Injective Y∧Injective Z∧Injective W∧Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧(∀ h j,(∃ i,u h i=c j)↔j≠h)∧(∀ h g,h≠g→∀ i, ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→(∃ b,u g b=u h i)→((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ h i,(P h i).val < 3↔i.val < 3)∧(∀ i,P 1 i=i↔i.val < 3)∧(∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3)→(i.val < 3↔j.val < 3)→X i < X j)∧18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧(∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧let F := fun h g => univ.filter fun i => P h i=P g i; let D := fun h g => univ.filter fun i => P h i≠P g i; (∀ h g,h≠g→let C := ((univ.erase h).erase g).image c; Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧(C \ (F h g).image (u h)).card=(D h g).card - 3)∧(∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧let T := ({0,1,2}:Finset (Fin 7)); let small := fun h (i:T) => P h i; let large := fun h (i:↥(univ \ T)) => P h i; let n := (univ.image small).card; 5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧(∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧(n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧(∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧(∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧(∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧Injective U∧univ.image U = (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image (fun p => X (a p.1) + Y (b p.2)))∧(univ.image large).card=6∧¬Injective U

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  rintro ⟨P, S, X, Y, Z, W, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩
  have hlo : 5 ≤ (univ.image (fun h (i : ↥(univ \ ({0,1,2} : Finset (Fin 7)))) => P h i)).card := a21
  have hhi : (univ.image (fun h (i : ↥(univ \ ({0,1,2} : Finset (Fin 7)))) => P h i)).card ≤ 6 :=
    card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  by_cases hb : (univ.image (fun h (i : ↥(univ \ ({0,1,2} : Finset (Fin 7)))) => P h i)).card = 5
  · by_cases hu : Injective (fun i => X i + Y i)
    · exact h1 ⟨P, S, X, Y, Z, W, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hb, hu⟩
    · exact h2 ⟨P, S, X, Y, Z, W, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hb, hu⟩
  · have hb6 : (univ.image (fun h (i : ↥(univ \ ({0,1,2} : Finset (Fin 7)))) => P h i)).card = 6 := by omega
    by_cases hu : Injective (fun i => X i + Y i)
    · exact h3 ⟨P, S, X, Y, Z, W, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hb6, hu⟩
    · exact h4 ⟨P, S, X, Y, Z, W, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hb6, hu⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
