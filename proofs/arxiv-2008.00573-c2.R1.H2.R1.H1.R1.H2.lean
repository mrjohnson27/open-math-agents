import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

namespace Ribbon43
open Finset
section
open Classical
variable {n m : ℕ}

def h {α : Type} [DecidableEq α] (i j : α) : ℕ := if i = j then 1 else 0
def wt {α : Type} [DecidableEq α] (p : α × α) (i : α) := h p.1 i + h p.2 i
def vx (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) := (L.map fun e => wt e.1 i).sum
def fy (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (j : (Fin m)) := (L.map fun e => wt e.2 j).sum
def xy (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) := (L.map fun e => wt e.1 i * wt e.2 j).sum
def vol (d : (Fin n) → ℕ) (s : List (Fin n)) (i : (Fin n)) := (s.map fun v => d v * h v i).sum
def C (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) :=
  ∃ e ∈ L, (e.1.1 = i ∨ e.1.2 = i) ∧ (e.2.1 = j ∨ e.2.2 = j)
def Lo (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (j : (Fin m)) := ∃ e ∈ L, e.2.1 = j ∧ e.2.2 = j
def Row (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (g : (Fin n) → (Fin m) → Bool) :=
  ∀ e ∈ L, g e.1.1 e.2.1 = g e.1.1 e.2.2 ∧ g e.1.2 e.2.1 = g e.1.2 e.2.2
def Col (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (g : (Fin n) → (Fin m) → Bool) :=
  ∀ e ∈ L, g e.1.1 e.2.1 = g e.1.2 e.2.1 ∧ g e.1.1 e.2.2 = g e.1.2 e.2.2
def ConstR (Q : (Fin n) → (Fin m) → Prop) (g : (Fin n) → (Fin m) → Bool) (i : (Fin n)) :=
  ∃ b, ∀ j, Q i j → g i j = b
def ConstC (Q : (Fin n) → (Fin m) → Prop) (g : (Fin n) → (Fin m) → Bool) (j : (Fin m)) :=
  ∃ b, ∀ i, Q i j → g i j = b
def Link (Q : (Fin n) → (Fin m) → Prop) :=
  ∀ (a : (Fin n) → Bool) (b : (Fin m) → Bool), (∀ i j, Q i j → a i = b j) →
    ∃ z, ∀ i j, Q i j → a i = z
def Ends (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (u : (Fin n)) (A : (Fin m)) (v : (Fin n)) (B : (Fin m)) (i : (Fin n)) (j : (Fin m)) :=
  C L i j ∨ u = i ∧ A = j ∨ v = i ∧ B = j

variable (d : (Fin n) → ℕ) (D : ℕ) (Y : (Fin m))

structure Local (A B : (Fin m)) (s : List (Fin n)) (t : (Fin m) → ℕ) (P : Prop)
    (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (u v : (Fin n)) : Prop where
  dv : ∀ i, vx L i + h u i + h v i = vol d s i
  df : ∀ j, fy L j + h A j + h B j = t j
  parity : ∀ i j, Even (xy L i j)
  inside : ∀ i j, Ends L u A v B i j → i ∈ s ∧ 0 < t j
  row : ∀ g, Row L g → ∀ i, ConstR (Ends L u A v B) g i
  col : ∀ g, Col L g → ∀ j, ConstC (Ends L u A v B) g j
  link : Link (Ends L u A v B)
  mark : P → ∃ i, d i = D ∧ Ends L u A v B i Y

def Tile (A B : (Fin m)) (w : List ℕ) (t : (Fin m) → ℕ) (P : Prop) :=
  ∀ s : List (Fin n), s.Nodup → s.map d = w → ∃ L u v, Local d D Y A B s t P L u v

inductive Walk (d : Fin n → ℕ) (D : ℕ) (Y : Fin m) : (Fin m) → (Fin m) → List ℕ → ((Fin m) → ℕ) → Prop → ((Fin m) → Prop) → Prop
  | stop {A w} {t : Fin m → ℕ} {P : Prop} {R : Fin m → Prop} (hw : w = []) (ht : ∀ j, t j = 0) (hp : ¬ P)
      (hr : ∀ j, R j → j = A) : Walk d D Y A A w t P R
  | step {A B Z w w' t t' P P' R'} {T : Fin m → ℕ} {Q : Prop} {R : Fin m → Prop}
      (tile : Tile d D Y A B w t P)
      (ends : ∀ j, A = j ∨ B = j → 0 < t j)
      (rest : Walk d D Y B Z w' t' P' R')
      (apart : ∀ j, 0 < t j → 0 < t' j ∨ Z = j ∨ B = j → j = B)
      (add : ∀ j, T j = t j + t' j)
      (mark : Q → P ∨ P') (touch : ∀ j, R j → j = A ∨ R' j) :
      Walk d D Y A Z (w ++ w') T Q R

structure Run (A Z : (Fin m)) (s : List (Fin n)) (t : (Fin m) → ℕ) (P : Prop) (R : (Fin m) → Prop)
    (l r : (Fin n)) (L : List ((Fin n × Fin n) × (Fin m × Fin m))) : Prop where
  dv : ∀ i, vx L i = vol d s i + h l i + h r i
  df : ∀ j, fy L j = t j + h A j + h Z j
  parity : ∀ i j, Even (xy L i j)
  inside : ∀ i j, C L i j → (i ∈ s ∨ l = i ∧ A = j ∨ r = i ∧ Z = j) ∧
    (0 < t j ∨ Z = j ∨ A = j)
  left : C L l A
  right : C L r Z
  row : ∀ g, Row L g → ∀ i ∈ s, ConstR (C L) g i
  col : ∀ g, Col L g → ∀ j, ConstC (C L) g j
  link : Link (C L)
  mark : P → ∃ i, d i = D ∧ C L i Y
  spare : ∀ j, R j → Lo L j

theorem catC (L K : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) : C (L ++ K) i j ↔ C L i j ∨ C K i j := by
  simp only [C, List.mem_append]
  grind
theorem edgeC (e : ((Fin n × Fin n) × (Fin m × Fin m))) (K : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) :
    C (e :: K) i j ↔ ((e.1.1 = i ∨ e.1.2 = i) ∧ (e.2.1 = j ∨ e.2.2 = j)) ∨ C K i j := by
  simp only [C,List.mem_cons]
  grind
theorem splitList {α β : Type} {s : List α} {f : α → β} {u v : List β}
    (he : s.map f = u ++ v) :
    ∃ a b, s = a ++ b ∧ a.map f = u ∧ b.map f = v := by
  induction u generalizing s with
  | nil => exact ⟨[],s,rfl,rfl,he⟩
  | cons x u ih =>
    cases s with
    | nil => simp at he
    | cons y s =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at he
      obtain ⟨a,b,rfl,h1,h2⟩ := ih he.2
      exact ⟨y::a,b,rfl,by simp [he.1,h1],h2⟩

variable {d D Y}
theorem runWalk {A Z : (Fin m)} {w : List ℕ} {t : (Fin m) → ℕ} {P : Prop} {R : (Fin m) → Prop}
    (hw : Walk d D Y A Z w t P R) :
    ∀ (s : List (Fin n)), s.Nodup → s.map d = w → ∀ l r, l ∉ s → r ∉ s →
      ∃ L, Run d D Y A Z s t P R l r L := by
  induction hw with
  | @stop A w t P R ew et ep er =>
    intro s hs he l r _ _
    have es : s = [] := by simpa [ew] using he
    subst s
    refine ⟨[((l,r),(A,A))], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [vx,wt,vol]
    · simp [fy,wt,et]
    · intro i j
      simp only [xy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wt]
      exact Even.mul_left ⟨_,rfl⟩ _
    · simp [C]
    · simp [C]
    · simp [C]
    · simp
    · intro g hg j
      have h0 := (hg ((l,r),(A,A)) (by simp)).1
      refine ⟨g l j,?_⟩
      simp [C] ; grind
    · unfold Link
      intro a b hab
      refine ⟨b A,?_⟩
      simp [C] at hab ⊢ ; grind
    · exact fun hp => (ep hp).elim
    · intro j hj
      rw [er j hj]
      simp [Lo]
  | @step A B Z w w' t t' P P' R' T Q R tile ends rest apart add mark touch ih =>
    intro s hs he l r hl hr
    obtain ⟨a,b,rfl,ea,eb⟩ := splitList he
    rw [List.nodup_append'] at hs
    simp only [List.mem_append,not_or] at hl hr
    obtain ⟨L,u,v,U⟩ := tile a hs.1 ea
    have hu := (U.inside u A (.inr (.inl ⟨rfl,rfl⟩))).1
    have hv := (U.inside v B (.inr (.inr ⟨rfl,rfl⟩))).1
    obtain ⟨K,H⟩ := ih b hs.2.1 eb v r (hs.2.2 hv) hr.2
    let M := ((l,u),(A,A)) :: (L ++ K)
    let J := Ends L u A v B
    have ju : J u A := .inr (.inl ⟨rfl,rfl⟩)
    have jv : J v B := .inr (.inr ⟨rfl,rfl⟩)
    have cm (i j) : C M i j ↔ l = i ∧ A = j ∨ J i j ∨ C K i j := by
      simp only [M,edgeC,catC,J,Ends]
      have := H.left
      grind
    have sub (i j) (hij : J i j) : C M i j := (cm i j).mpr (.inr (.inl hij))
    have sk (i j) (hij : C K i j) : C M i j := (cm i j).mpr (.inr (.inr hij))
    refine ⟨M,?_,?_,?_,?_,(cm _ _).mpr (.inl ⟨rfl,rfl⟩),sk _ _ H.right,?_,?_,?_,?_,?_⟩
    · intro i
      have h1 := U.dv i
      have h2 := H.dv i
      simp only [M,vx,vol,wt,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at h1 h2 ⊢
      omega
    · intro j
      have h1 := U.df j
      have h2 := H.df j
      rw [add]
      simp only [M,fy,wt,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at h1 h2 ⊢
      omega
    · intro i j
      obtain ⟨p,hp⟩ := U.parity i j
      obtain ⟨q,hq⟩ := H.parity i j
      refine ⟨(h l i + h u i) * h A j + p + q,?_⟩
      simp only [M,xy,wt,List.map_cons,List.sum_cons,List.map_append,List.sum_append,mul_add] at hp hq ⊢
      omega
    · intro i j hij
      rw [add]
      rcases (cm i j).mp hij with h0 | h0 | h0
      · exact ⟨.inr (.inl h0),.inr (.inr h0.2)⟩
      · have h1 := U.inside _ _ h0
        exact ⟨.inl (List.mem_append_left _ h1.1),.inl (by omega)⟩
      have h1 := H.inside _ _ h0
      have hb := (U.inside _ _ jv).2
      simp only [List.mem_append]
      grind
    · intro g hg i hi
      simp only [M,Row,List.forall_mem_cons,List.forall_mem_append] at hg
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨z,hz⟩ := U.row g hg.2.1 i
        refine ⟨z,fun j hij => hz j ?_⟩
        rcases (cm i j).mp hij with h0 | h0 | h0
        · exact (hl.1 (h0.1.symm ▸ hi)).elim
        · exact h0
        rcases (H.inside _ _ h0).1 with h1 | ⟨rfl,rfl⟩ | h1
        · exact (hs.2.2 hi h1).elim
        · exact jv
        · exact (hr.1 (h1.1.symm ▸ hi)).elim
      obtain ⟨z,hz⟩ := H.row g hg.2.2 i hi
      refine ⟨z,fun j hij => hz j ?_⟩
      rcases (cm i j).mp hij with h0 | h0 | h0
      · exact (hl.2 (h0.1.symm ▸ hi)).elim
      · exact (hs.2.2 (U.inside _ _ h0).1 hi).elim
      exact h0
    · intro g hg j
      simp only [M,Col,List.forall_mem_cons,List.forall_mem_append] at hg
      obtain ⟨x,hx⟩ := U.col g hg.2.1 j
      obtain ⟨y,hy⟩ := H.col g hg.2.2 j
      by_cases ht : 0 < t j
      · refine ⟨x,fun i hij => ?_⟩
        rcases (cm i j).mp hij with ⟨rfl,rfl⟩ | h0 | h0
        · exact hg.1.1.trans (hx _ ju)
        · exact hx _ h0
        have he := apart j ht (H.inside _ _ h0).2
        subst j
        exact (hy _ h0).trans ((hy _ H.left).symm.trans (hx _ jv))
      refine ⟨y,fun i hij => ?_⟩
      rcases (cm i j).mp hij with ⟨rfl,rfl⟩ | h0 | h0
      · exact (ht (U.inside _ _ ju).2).elim
      · exact (ht (U.inside _ _ h0).2).elim
      exact hy _ h0
    · intro f g hg
      obtain ⟨x,hx⟩ := U.link f g (fun i j h0 => hg i j (sub i j h0))
      obtain ⟨y,hy⟩ := H.link f g (fun i j h0 => hg i j (sk i j h0))
      refine ⟨x,fun i j hij => ?_⟩
      rcases (cm i j).mp hij with h0 | h0 | h0
      · rw [hg _ _ hij,← h0.2,← hg _ _ (sub _ _ ju),hx _ _ ju]
      · exact hx _ _ h0
      exact (hy _ _ h0).trans ((hy _ _ H.left).symm.trans (hx _ _ jv))
    · intro hq
      rcases mark hq with hp | hp
      · obtain ⟨i,hi,hj⟩ := U.mark hp
        exact ⟨i,hi,sub _ _ hj⟩
      obtain ⟨i,hi,hj⟩ := H.mark hp
      exact ⟨i,hi,sk _ _ hj⟩
    · intro j hj
      rcases touch j hj with rfl | hj
      · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
      obtain ⟨e,he,h1,h2⟩ := H.spare j hj
      exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_right _ he),h1,h2⟩


def Bill (w : List ℕ) (a b c : ℕ) :=
  (∀ k ∈ w, k = 1 ∨ k = 2 ∨ k = 3) ∧ w.count 1 = a ∧ w.count 2 = b ∧ w.count 3 = a + 2*c

def Bit (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) (a b c : ℕ) (t : Fin m → ℕ) (P : Prop) :=
  (∀ j, A = j ∨ B = j → 0 < t j) ∧ ∃ w, Bill w a b c ∧ Tile d D Y A B w t P

def Path (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) (a b c : ℕ) (t : Fin m → ℕ) (P : Prop)
    (R : Fin m → Prop) :=
  ∃ w, Bill w a b c ∧ Walk d D Y A B w t P R

variable {A B Z : Fin m} {a b c a' b' c' : ℕ} {t u : Fin m → ℕ} {P Q : Prop} {R : Fin m → Prop}

theorem billAdd {w v : List ℕ} (hw : Bill w a b c) (hv : Bill v a' b' c') :
    Bill (w ++ v) (a+a') (b+b') (c+c') := by
  unfold Bill at *
  simp only [List.forall_mem_append,List.count_append]
  exact ⟨⟨hw.1,hv.1⟩,by omega,by omega,by omega⟩

theorem walkInfo {w} (hw : Walk d D Y A Z w t P R) (j) (hj : R j) :
    0 < t j ∨ Z = j ∨ A = j := by
  induction hw with
  | stop _ _ _ er => exact .inr (.inr (er j hj).symm)
  | step tile ends rest apart add mark touch ih =>
    rcases touch j hj with h0 | h0
    · exact .inr (.inr h0.symm)
    have hi := ih h0
    rw [add]
    rcases hi with hi | hi | hi
    · exact .inl (by omega)
    · exact .inr (.inl hi)
    · have := ends j (.inr hi)
      exact .inl (by omega)

theorem pre {T : Fin m → ℕ} {G : Prop} {S : Fin m → Prop}
    (piece : Bit d D Y A B a b c t P) (path : Path d D Y B Z a' b' c' u Q R)
    (apart : ∀ j, 0 < t j → 0 < u j ∨ Z = j ∨ B = j → j = B)
    (add : ∀ j, T j = t j + u j) (mark : G → P ∨ Q) (touch : ∀ j, S j → j = A ∨ R j) :
    Path d D Y A Z (a+a') (b+b') (c+c') T G S := by
  obtain ⟨ends,w,hb,ht⟩ := piece
  obtain ⟨v,hv,hw⟩ := path
  exact ⟨_,billAdd hb hv,.step ht ends hw apart add mark touch⟩

theorem insertBit {w v} (hw : Walk d D Y A Z w t P R)
    (tile : Tile d D Y B B v u Q) (ends : ∀ j, B = j ∨ B = j → 0 < u j)
    (hb : R B)
    (apart : ∀ j, 0 < u j → 0 < t j ∨ Z = j ∨ A = j → j = B) :
    ∃ w', List.Perm w' (v ++ w) ∧ Walk d D Y A Z w' (fun j => u j + t j) (Q ∨ P) R := by
  induction hw with
  | @stop A w t P R ew et ep er =>
    have := er B hb
    subst A
    exact ⟨_,.refl _,.step tile ends (.stop ew et ep er) apart (fun _ => rfl) id
      (fun _ hr => .inr hr)⟩
  | @step A X Z w w' f g p q r T G S piece e rest dis add mark touch ih =>
    by_cases he : B = A
    · subst A
      exact ⟨_,.refl _,.step tile ends (.step piece e rest dis add mark touch) apart
        (fun _ => rfl) id (fun _ hr => .inr hr)⟩
    have hr := (touch B hb).resolve_left he
    have hB := walkInfo rest B hr
    obtain ⟨z,hz,hwalk⟩ := ih hr (by
      intro j hj hj'
      apply apart j hj
      rw [add]
      rcases hj' with h1 | h1 | h1
      · exact .inl (by omega)
      · exact .inr (.inl h1)
      have := e j (.inr h1)
      exact .inl (by omega))
    refine ⟨w ++ z,?_,.step piece e hwalk ?_ ?_ ?_ touch⟩
    · rw [← List.append_assoc]
      exact (List.Perm.append_left w hz).trans (by
        rw [← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm)
    · intro j hj h
      apply dis j hj
      by_cases hu : 0 < u j
      · have heq := apart j hu (.inl (by rw [add] ; omega))
        exact heq.symm ▸ hB
      rcases h with h0 | h0 | h0
      · exact .inl (by omega)
      · exact .inr (.inl h0)
      exact .inr (.inr h0)
    · intro j
      rw [add]
      omega
    · rintro (h | h)
      · exact .inr (.inl h)
      exact (mark h).imp_right Or.inr

theorem put (path : Path d D Y A Z a b c t P R)
    (piece : Bit d D Y B B a' b' c' u Q) (hb : R B)
    (apart : ∀ j, 0 < u j → 0 < t j ∨ Z = j ∨ A = j → j = B) :
    Path d D Y A Z (a'+a) (b'+b) (c'+c) (fun j => u j + t j) (Q ∨ P) R := by
  obtain ⟨w,hw,hwalk⟩ := path
  obtain ⟨ends,v,hv,tile⟩ := piece
  obtain ⟨z,hz,hw'⟩ := insertBit hwalk tile ends hb apart
  have hsum := billAdd hv hw
  exact ⟨z,⟨fun k hk => hsum.1 k (hz.mem_iff.mp hk),
    (hz.count_eq 1).trans hsum.2.1,(hz.count_eq 2).trans hsum.2.2.1,
    (hz.count_eq 3).trans hsum.2.2.2⟩,hw'⟩

def pay (A B : Fin m) (r s : ℕ) (j : Fin m) := r * h A j + s * h B j


theorem flat {α : Type} {p : α → Prop} {g : α → Bool}
    (hc : ∀ i j, p i → p j → g i = g j) : ∃ z, ∀ i, p i → g i = z := by
  by_cases he : ∃ i, p i
  · obtain ⟨i,hi⟩ := he
    exact ⟨g i,fun j hj => hc j i hj hi⟩
  exact ⟨false,fun i hi => (he ⟨i,hi⟩).elim⟩


theorem one (d : Fin n → ℕ) (D : ℕ) (Y A : Fin m) :
    Bit d D Y A A 0 1 0 (fun j => 2 * h A j) (D = 2 ∧ Y = A) := by
  refine ⟨?_,[2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2
  subst s
  simp only [List.nodup_cons,List.not_mem_nil] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := []
  have eq (i j) : Ends L x0 A x0 A i j ↔ (x0 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp

  refine ⟨L,x0,x0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1]
    ; omega
  · intro j
    simp [fy,L,wt]
    ; omega
  · intro i j
    simp only [xy,L,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem tail (d : Fin n → ℕ) (D : ℕ) (Y A : Fin m) :
    Bit d D Y A A 1 0 0 (fun j => 4 * h A j) False := by
  refine ⟨?_,[3,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,A))]
  have eq (i j) : Ends L x0 A x0 A i j ↔ (x0 = i ∧ A = j) ∨ (x1 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1]
    ; omega
  · intro j
    simp [fy,L,wt]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem handle (d : Fin n → ℕ) (D : ℕ) (Y A : Fin m) :
    Bit d D Y A A 0 0 1 (fun j => 6 * h A j) False := by
  refine ⟨?_,[3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,A)),((x0,x1),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ A = j) ∨ (x1 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1]
    ; omega
  · intro j
    simp [fy,L,wt]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brbase (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 1 (pay A B 3 3) False := by
  refine ⟨?_,[3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brsub (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 1 1 (pay A B 4 4) False := by
  refine ⟨?_,[3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brlone (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 1 0 1 (pay A B 4 6) False := by
  refine ⟨?_,[3,3,3,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x2,x3),(B,B))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brlthree (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 1 0 1 (pay A B 6 4) False := by
  refine ⟨?_,[3,3,3,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x2,x3),(A,A))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brltwo (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 2 0 1 (pay A B 5 9) False := by
  refine ⟨?_,[3,3,3,3,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x4),(B,B)),((x3,x5),(B,B))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ B = j) ∨ (x5 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brctwo (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 2 (pay A B 5 7) False := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x3),(B,B))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brcfour (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 2 (pay A B 7 5) False := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x3),(A,A))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brcone (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 2 (pay A B 4 8) False := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x0,x3),(B,B)),((x1,x3),(B,B))]
  have eq (i j) : Ends L x2 A x3 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x2,x3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brcfive (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 2 (pay A B 8 4) False := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x0,x3),(A,A)),((x1,x3),(A,A))]
  have eq (i j) : Ends L x3 A x2 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x3,x2,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem brcthree (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 3 (pay A B 6 12) False := by
  refine ⟨?_,[3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x1,x5),(B,B)),((x2,x5),(B,B)),((x3,x5),(B,B))]
  have eq (i j) : Ends L x0 A x4 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x4,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

theorem bud0x1 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 1 (pay A B 5 1) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x0),(A,B)),((x0,x1),(A,A))]
  have eq (i j) : Ends L x1 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x1,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0x2 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 1 (pay A B 4 2) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a3 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 1 0 1 (pay A B 7 3) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x2,x3),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b3 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 1 (pay A B 5 3) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c3 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 2 (pay A B 9 3) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x0,x3),(A,A)),((x1,x2),(A,A))]
  have eq (i j) : Ends L x3 A x3 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x3,x3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a4 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 2 0 1 (pay A B 10 4) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x4),(A,A)),((x3,x5),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ A = j) ∨ (x5 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b4 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 2 1 (pay A B 6 4) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c4 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 2 (pay A B 8 4) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x3),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a5 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 1 0 1 (pay A B 5 5) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x2,x3),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b5 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 3 1 (pay A B 7 5) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c5 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 2 (pay A B 7 5) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B)),((x0,x3),(A,A)),((x1,x2),(B,B))]
  have eq (i j) : Ends L x3 A x3 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x3,x3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a6 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 2 0 1 (pay A B 8 6) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x4),(B,B)),((x3,x5),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ B = j) ∨ (x5 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b6 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 4 1 (pay A B 8 6) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c6 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 2 (pay A B 6 6) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x3),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a7 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 3 0 1 (pay A B 11 7) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x5),(B,B)),((x3,x6),(A,A)),((x4,x7),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ B = j) ∨ (x6 = i ∧ A = j) ∨ (x7 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b7 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 5 1 (pay A B 9 7) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c7 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 3 (pay A B 11 7) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x0,x5),(A,A)),((x1,x2),(B,B)),((x3,x4),(A,A))]
  have eq (i j) : Ends L x5 A x5 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x5,x5,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a8 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 2 0 1 (pay A B 6 8) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x4),(B,B)),((x3,x5),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ B = j) ∨ (x5 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b8 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 6 1 (pay A B 10 8) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c8 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 3 (pay A B 10 8) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a9 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 3 0 1 (pay A B 9 9) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x5),(B,B)),((x3,x6),(B,B)),((x4,x7),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ B = j) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b9 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 7 1 (pay A B 11 9) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c9 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 3 (pay A B 9 9) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x0,x5),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B))]
  have eq (i j) : Ends L x5 A x5 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x5,x5,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a10 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 4 0 1 (pay A B 12 10) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x6),(B,B)),((x3,x7),(B,B)),((x4,x8),(A,A)),((x5,x9),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ A = j) ∨ (x9 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b10 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 8 1 (pay A B 12 10) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c10 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 3 (pay A B 8 10) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a11 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 3 0 1 (pay A B 7 11) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x5),(B,B)),((x3,x6),(B,B)),((x4,x7),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ B = j) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b11 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 9 1 (pay A B 13 11) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c11 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 4 (pay A B 13 11) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x0,x7),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B)),((x5,x6),(A,A))]
  have eq (i j) : Ends L x7 A x7 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x7,x7,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a12 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 4 0 1 (pay A B 10 12) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x6),(B,B)),((x3,x7),(B,B)),((x4,x8),(B,B)),((x5,x9),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b12 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 10 1 (pay A B 14 12) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c12 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 4 (pay A B 12 12) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(B,B)),((x6,x7),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a13 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 5 0 1 (pay A B 13 13) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,1,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x2,x7),(B,B)),((x3,x8),(B,B)),((x4,x9),(B,B)),((x5,x10),(A,A)),((x6,x11),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ B = j) ∨ (x10 = i ∧ A = j) ∨ (x11 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b13 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 11 1 (pay A B 15 13) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x12),(A,B)),((x12,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) ∨ (x12 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    have h12B := hg x12 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c13 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 4 (pay A B 11 13) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x0,x7),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B)),((x5,x6),(B,B))]
  have eq (i j) : Ends L x7 A x7 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x7,x7,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0a14 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 4 0 1 (pay A B 8 14) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x6),(B,B)),((x3,x7),(B,B)),((x4,x8),(B,B)),((x5,x9),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0b14 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 12 1 (pay A B 16 14) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x13,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x12),(A,B)),((x12,x13),(A,B)),((x13,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) ∨ (x12 = i ∧ (A = j ∨ B = j)) ∨ (x13 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    have h12B := hg x12 B ((eq _ _).mpr (by simp))
    have h13A := hg x13 A ((eq _ _).mpr (by simp))
    have h13B := hg x13 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud0c14 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 0 4 (pay A B 10 14) (D = 3 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(B,B)),((x6,x7),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x0,he.1,(eq _ _).mpr (by simp)⟩

theorem bud1x1 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 1 (pay A B 6 2) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x0),(A,B)),((x0,x2),(A,A))]
  have eq (i j) : Ends L x2 A x2 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x2,x2,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x1,he.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1x2 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 1 (pay A B 5 3) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a3 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 1 1 1 (pay A B 8 4) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,2,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x4),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x3,he.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b3 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 2 1 (pay A B 6 4) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c3 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 2 (pay A B 10 4) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x0,x4),(A,A)),((x1,x2),(A,A))]
  have eq (i j) : Ends L x4 A x4 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x4,x4,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x3,he.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a4 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 2 1 1 (pay A B 11 5) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,2,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x5),(A,A)),((x3,x6),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ A = j) ∨ (x6 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x4,he.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b4 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 3 1 (pay A B 7 5) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c4 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 2 (pay A B 9 5) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x3),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x4,he.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a5 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 1 1 1 (pay A B 6 6) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,2,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x2,x4),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x3,he.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b5 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 4 1 (pay A B 8 6) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c5 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 2 (pay A B 8 6) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x0),(A,B)),((x0,x4),(A,A)),((x1,x2),(B,B))]
  have eq (i j) : Ends L x4 A x4 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x4,x4,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x3,he.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a6 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 2 1 1 (pay A B 9 7) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,2,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x5),(B,B)),((x3,x6),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ B = j) ∨ (x6 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x4,he.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b6 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 5 1 (pay A B 9 7) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c6 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 2 (pay A B 7 7) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x3),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x4,he.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a7 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 3 1 1 (pay A B 12 8) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,2,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x6),(B,B)),((x3,x7),(A,A)),((x4,x8),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ A = j) ∨ (x8 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x5,he.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b7 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 6 1 (pay A B 10 8) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c7 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 3 (pay A B 12 8) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x0,x6),(A,A)),((x1,x2),(B,B)),((x3,x4),(A,A))]
  have eq (i j) : Ends L x6 A x6 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x6,x6,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x5,he.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a8 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 2 1 1 (pay A B 7 9) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,2,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x0),(A,B)),((x2,x5),(B,B)),((x3,x6),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ B = j) ∨ (x6 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x4,he.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b8 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 7 1 (pay A B 11 9) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c8 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 3 (pay A B 11 9) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x6,he.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a9 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 3 1 1 (pay A B 10 10) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,2,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x6),(B,B)),((x3,x7),(B,B)),((x4,x8),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x5,he.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b9 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 8 1 (pay A B 12 10) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c9 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 3 (pay A B 10 10) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x0,x6),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B))]
  have eq (i j) : Ends L x6 A x6 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x6,x6,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x5,he.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a10 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 4 1 1 (pay A B 13 11) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,2,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x2,x7),(B,B)),((x3,x8),(B,B)),((x4,x9),(A,A)),((x5,x10),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ A = j) ∨ (x10 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x6,he.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b10 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 9 1 (pay A B 13 11) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c10 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 3 (pay A B 9 11) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x6,he.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a11 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 3 1 1 (pay A B 8 12) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,2,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x0),(A,B)),((x2,x6),(B,B)),((x3,x7),(B,B)),((x4,x8),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ B = j) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x5,he.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b11 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 10 1 (pay A B 14 12) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c11 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 4 (pay A B 14 12) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B)),((x0,x8),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B)),((x5,x6),(A,A))]
  have eq (i j) : Ends L x8 A x8 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x8,x8,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x7,he.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a12 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 4 1 1 (pay A B 11 13) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,2,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x2,x7),(B,B)),((x3,x8),(B,B)),((x4,x9),(B,B)),((x5,x10),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ B = j) ∨ (x10 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x6,he.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b12 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 11 1 (pay A B 15 13) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x12),(A,B)),((x12,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) ∨ (x12 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    have h12B := hg x12 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c12 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 4 (pay A B 13 13) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(B,B)),((x6,x7),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x8,he.2.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a13 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 5 1 1 (pay A B 14 14) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,2,1,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B)),((x2,x8),(B,B)),((x3,x9),(B,B)),((x4,x10),(B,B)),((x5,x11),(A,A)),((x6,x12),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ B = j) ∨ (x10 = i ∧ B = j) ∨ (x11 = i ∧ A = j) ∨ (x12 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x7,he.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b13 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 12 1 (pay A B 16 14) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x13,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x12),(A,B)),((x12,x13),(A,B)),((x13,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) ∨ (x12 = i ∧ (A = j ∨ B = j)) ∨ (x13 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    have h12B := hg x12 B ((eq _ _).mpr (by simp))
    have h13A := hg x13 A ((eq _ _).mpr (by simp))
    have h13B := hg x13 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c13 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 4 (pay A B 12 14) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B)),((x0,x8),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B)),((x5,x6),(B,B))]
  have eq (i j) : Ends L x8 A x8 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x8,x8,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x7,he.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a14 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 4 1 1 (pay A B 9 15) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,2,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x0),(A,B)),((x2,x7),(B,B)),((x3,x8),(B,B)),((x4,x9),(B,B)),((x5,x10),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ B = j) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ B = j) ∨ (x10 = i ∧ B = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x6,he.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b14 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 13 1 (pay A B 17 15) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x13,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x14,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x12),(A,B)),((x12,x13),(A,B)),((x13,x14),(A,B)),((x14,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) ∨ (x12 = i ∧ (A = j ∨ B = j)) ∨ (x13 = i ∧ (A = j ∨ B = j)) ∨ (x14 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    have h12B := hg x12 B ((eq _ _).mpr (by simp))
    have h13A := hg x13 A ((eq _ _).mpr (by simp))
    have h13B := hg x13 B ((eq _ _).mpr (by simp))
    have h14A := hg x14 A ((eq _ _).mpr (by simp))
    have h14B := hg x14 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c14 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 4 (pay A B 11 15) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x0),(A,B)),((x2,x3),(B,B)),((x4,x5),(B,B)),((x6,x7),(B,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x8,he.2.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1a15 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 5 1 1 (pay A B 12 16) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,2,1,1,1,1,1],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x0),(A,B)),((x2,x8),(B,B)),((x3,x9),(B,B)),((x4,x10),(B,B)),((x5,x11),(B,B)),((x6,x12),(A,A))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ B = j) ∨ (x9 = i ∧ B = j) ∨ (x10 = i ∧ B = j) ∨ (x11 = i ∧ B = j) ∨ (x12 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x7,he.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1b15 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 14 1 (pay A B 18 16) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x11,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x12,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x13,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x14,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x15,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x10),(A,B)),((x10,x11),(A,B)),((x11,x12),(A,B)),((x12,x13),(A,B)),((x13,x14),(A,B)),((x14,x15),(A,B)),((x15,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ (A = j ∨ B = j)) ∨ (x11 = i ∧ (A = j ∨ B = j)) ∨ (x12 = i ∧ (A = j ∨ B = j)) ∨ (x13 = i ∧ (A = j ∨ B = j)) ∨ (x14 = i ∧ (A = j ∨ B = j)) ∨ (x15 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    have h10B := hg x10 B ((eq _ _).mpr (by simp))
    have h11A := hg x11 A ((eq _ _).mpr (by simp))
    have h11B := hg x11 B ((eq _ _).mpr (by simp))
    have h12A := hg x12 A ((eq _ _).mpr (by simp))
    have h12B := hg x12 B ((eq _ _).mpr (by simp))
    have h13A := hg x13 A ((eq _ _).mpr (by simp))
    have h13B := hg x13 B ((eq _ _).mpr (by simp))
    have h14A := hg x14 A ((eq _ _).mpr (by simp))
    have h14B := hg x14 B ((eq _ _).mpr (by simp))
    have h15A := hg x15 A ((eq _ _).mpr (by simp))
    have h15B := hg x15 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x2,he.2.2.1,(eq _ _).mpr (by simp)⟩

theorem bud1c15 (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A A 0 1 5 (pay A B 16 16) (D = 2 ∧ Y = B) := by
  refine ⟨?_,[3,3,3,3,3,3,3,3,3,2,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x2,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x3,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x4,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x5,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x6,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x7,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x8,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x9,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x10,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2.2.2.2.2.2.2.2.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x2),(A,B)),((x2,x3),(A,B)),((x3,x4),(A,B)),((x4,x5),(A,B)),((x5,x6),(A,B)),((x6,x7),(A,B)),((x7,x8),(A,B)),((x8,x9),(A,B)),((x9,x0),(A,B)),((x0,x10),(A,A)),((x1,x2),(B,B)),((x3,x4),(B,B)),((x5,x6),(B,B)),((x7,x8),(A,A))]
  have eq (i j) : Ends L x10 A x10 A i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) ∨ (x2 = i ∧ (A = j ∨ B = j)) ∨ (x3 = i ∧ (A = j ∨ B = j)) ∨ (x4 = i ∧ (A = j ∨ B = j)) ∨ (x5 = i ∧ (A = j ∨ B = j)) ∨ (x6 = i ∧ (A = j ∨ B = j)) ∨ (x7 = i ∧ (A = j ∨ B = j)) ∨ (x8 = i ∧ (A = j ∨ B = j)) ∨ (x9 = i ∧ (A = j ∨ B = j)) ∨ (x10 = i ∧ A = j) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x10,x10,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    have h2A := hg x2 A ((eq _ _).mpr (by simp))
    have h2B := hg x2 B ((eq _ _).mpr (by simp))
    have h3A := hg x3 A ((eq _ _).mpr (by simp))
    have h3B := hg x3 B ((eq _ _).mpr (by simp))
    have h4A := hg x4 A ((eq _ _).mpr (by simp))
    have h4B := hg x4 B ((eq _ _).mpr (by simp))
    have h5A := hg x5 A ((eq _ _).mpr (by simp))
    have h5B := hg x5 B ((eq _ _).mpr (by simp))
    have h6A := hg x6 A ((eq _ _).mpr (by simp))
    have h6B := hg x6 B ((eq _ _).mpr (by simp))
    have h7A := hg x7 A ((eq _ _).mpr (by simp))
    have h7B := hg x7 B ((eq _ _).mpr (by simp))
    have h8A := hg x8 A ((eq _ _).mpr (by simp))
    have h8B := hg x8 B ((eq _ _).mpr (by simp))
    have h9A := hg x9 A ((eq _ _).mpr (by simp))
    have h9B := hg x9 B ((eq _ _).mpr (by simp))
    have h10A := hg x10 A ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · rintro ⟨rfl,rfl⟩
    exact ⟨x9,he.2.2.2.2.2.2.2.2.2.1,(eq _ _).mpr (by simp)⟩


-- The last transition is deferred. It contributes three sides at each end.
def Cap (d : Fin n → ℕ) (D : ℕ) (Y A : Fin m) (a b c : ℕ) (t : Fin m → ℕ)
    (P : Prop) (S : Fin m → Prop) :=
  ∃ Z k f R, k + 1 = c ∧ Path d D Y A Z a b k f P R ∧
    (∀ j, t j = f j + 3*h A j + 3*h Z j) ∧ (∀ j, S j → R j)

def Done (d : Fin n → ℕ) (D : ℕ) (Y : Fin m) (a b c : ℕ) (t : Fin m → ℕ)
    (P : Prop) (S : Fin m → Prop) := ∃ A, Cap d D Y A a b c t P S

variable {S T : Fin m → Prop} {f : Fin m → ℕ} {i k l : ℕ} {G : Prop}

theorem install (old : Cap d D Y A a b c t P S)
    (piece : Bit d D Y B B i k l u Q) (hb : S B)
    (apart : ∀ j, 0 < u j → 0 < t j → j = B)
    (sum : ∀ j, f j = u j + t j) (ha : i+a = a') (hk : k+b = b') (hl : l+c = c')
    (mark : G → Q ∨ P) (req : ∀ j, T j → S j) :
    Cap d D Y A a' b' c' f G T := by
  obtain ⟨Z,r,g,R,hr,path,eq,touch⟩ := old
  have pp := put path piece (touch B hb) (by
    intro j hj hh
    apply apart j hj
    rw [eq]
    unfold h
    split_ifs <;> grind)
  rw [ha,hk] at pp
  obtain ⟨w,bill,walk⟩ := pp
  have weaken : ∀ {p q : Prop} {A Z w t R}, Walk d D Y A Z w t p R → (q → p) →
      Walk d D Y A Z w t q R := by
    intro p q A Z w t R h0 hm
    cases h0 with
    | stop x y z r => exact .stop x y (fun hq => z (hm hq)) r
    | step t1 e1 w1 a1 s1 m1 r1 => exact .step t1 e1 w1 a1 s1 (fun hq => m1 (hm hq)) r1
  exact ⟨Z,l+r,fun j => u j + g j,R,by omega,⟨w,bill,weaken walk mark⟩,fun j => by
    rw [sum,eq]; dsimp only; omega,fun j hj => touch j (req j hj)⟩

theorem extendCap {x y : ℕ} (old : Cap d D Y B a b c t P S)
    (piece : Bit d D Y A B i k l (pay A B x y) False) (hA : t A = 0)
    (sum : ∀ j, f j + 3*h B j = pay A B x y j + t j + 3*h A j)
    (ha : i+a = a') (hk : k+b = b') (hl : l+c = c')
    (req : ∀ j, T j → j = A ∨ S j) :
    Cap d D Y A a' b' c' f P T := by
  obtain ⟨Z,r,g,R,hr,path,eq,touch⟩ := old
  let v := fun j => pay A B x y j + g j
  have pp : Path d D Y A Z (i+a) (k+b) (l+r) v P (fun j => j = A ∨ R j) :=
    pre piece path (by
      intro j hj hj'
      by_cases hB : B = j
      · exact hB.symm
      have hAj : A = j := by by_contra hn; simp [pay,h,hn,hB] at hj
      have he := eq j
      rw [← hAj,hA] at he
      rw [← hAj] at hj' hB
      unfold h at he
      split_ifs at he ; grind) (fun _ => rfl) Or.inr (fun _ => id)
  rw [ha,hk] at pp
  refine ⟨Z,l+r,v,_,by omega,pp,?_,fun j hj => (req j hj).imp_right (touch j)⟩
  intro j
  have := sum j
  rw [eq] at this
  unfold v
  omega

theorem subSum (f : Fin m → ℕ) (A : Fin m) (q : ℕ) (hq : q ≤ f A) :
    (∑ j, (f j - q*h A j)) + q = ∑ j, f j := by
  have he : (∑ j, (f j - q*h A j + q*h A j)) = ∑ j, f j := by
    refine sum_congr rfl fun j _ => Nat.sub_add_cancel ?_
    by_cases he : A = j
    · subst j; simpa [h] using hq
    simp [h,he]
  rw [sum_add_distrib,← Finset.mul_sum] at he
  simpa [h] using he

theorem bridge (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m)
    (a b c r : ℕ) (hs : r + 9 ≤ 4*a + 2*b + 6*c)
    (ha : 0 < a → r < 4) (hb : 0 < b → r < 2) (hc : 0 < c → r < 6) :
    ∃ i k l y, i ≤ a ∧ k ≤ b ∧ l ≤ c+1 ∧ 3 ≤ y ∧ y ≤ 12 ∧
      6+r+y = 3+4*i+2*k+6*l ∧ Bit d D Y A B i k l (pay A B (3+r) y) False := by
  by_cases hbrbase : r = 0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c+1
  · rw [hbrbase.1]
    exact ⟨0,0,1,3,hbrbase.2.1,hbrbase.2.2.1,hbrbase.2.2.2,by decide,by decide,by decide,brbase d D Y A B⟩
  by_cases hbrsub : r = 1 ∧ 0 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c+1
  · rw [hbrsub.1]
    exact ⟨0,1,1,4,hbrsub.2.1,hbrsub.2.2.1,hbrsub.2.2.2,by decide,by decide,by decide,brsub d D Y A B⟩
  by_cases hbrlone : r = 1 ∧ 1 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c+1
  · rw [hbrlone.1]
    exact ⟨1,0,1,6,hbrlone.2.1,hbrlone.2.2.1,hbrlone.2.2.2,by decide,by decide,by decide,brlone d D Y A B⟩
  by_cases hbrlthree : r = 3 ∧ 1 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c+1
  · rw [hbrlthree.1]
    exact ⟨1,0,1,4,hbrlthree.2.1,hbrlthree.2.2.1,hbrlthree.2.2.2,by decide,by decide,by decide,brlthree d D Y A B⟩
  by_cases hbrltwo : r = 2 ∧ 2 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c+1
  · rw [hbrltwo.1]
    exact ⟨2,0,1,9,hbrltwo.2.1,hbrltwo.2.2.1,hbrltwo.2.2.2,by decide,by decide,by decide,brltwo d D Y A B⟩
  by_cases hbrctwo : r = 2 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ c+1
  · rw [hbrctwo.1]
    exact ⟨0,0,2,7,hbrctwo.2.1,hbrctwo.2.2.1,hbrctwo.2.2.2,by decide,by decide,by decide,brctwo d D Y A B⟩
  by_cases hbrcfour : r = 4 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ c+1
  · rw [hbrcfour.1]
    exact ⟨0,0,2,5,hbrcfour.2.1,hbrcfour.2.2.1,hbrcfour.2.2.2,by decide,by decide,by decide,brcfour d D Y A B⟩
  by_cases hbrcone : r = 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ c+1
  · rw [hbrcone.1]
    exact ⟨0,0,2,8,hbrcone.2.1,hbrcone.2.2.1,hbrcone.2.2.2,by decide,by decide,by decide,brcone d D Y A B⟩
  by_cases hbrcfive : r = 5 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ c+1
  · rw [hbrcfive.1]
    exact ⟨0,0,2,4,hbrcfive.2.1,hbrcfive.2.2.1,hbrcfive.2.2.2,by decide,by decide,by decide,brcfive d D Y A B⟩
  by_cases hbrcthree : r = 3 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 3 ≤ c+1
  · rw [hbrcthree.1]
    exact ⟨0,0,3,12,hbrcthree.2.1,hbrcthree.2.2.1,hbrcthree.2.2.2,by decide,by decide,by decide,brcthree d D Y A B⟩
  omega


theorem large (d : Fin n → ℕ) (D : ℕ) (Y : Fin m) :
    ∀ (fuel : ℕ) (U : Finset (Fin m)) (A : Fin m) (a b c : ℕ) (t : Fin m → ℕ),
    a+b+c = fuel → A ∈ U → U.card ≤ c → 6 ≤ t A →
    (∀ j ∈ U, j ≠ A → 15 ≤ t j) → (∀ j ∉ U, t j = 0) →
    (∑ j, t j) = 4*a+2*b+6*c →
    Cap d D Y A a b c t False (fun j => j ∈ U) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro U A a b c t hf hu hc ht other off total
    have bound : 15 * U.card + t A ≤ 4*a+2*b+6*c+15 := by
      have he : ∑ j ∈ U, t j = 4*a+2*b+6*c :=
        (sum_subset (subset_univ U) (fun j _ hj => off j hj)).trans total
      rw [← sum_erase_add _ t hu] at he
      have hlo : ∑ _j ∈ U.erase A, 15 ≤ ∑ j ∈ U.erase A, t j :=
        sum_le_sum fun j hj => other j (mem_erase.mp hj).2 (mem_erase.mp hj).1
      rw [sum_const,smul_eq_mul] at hlo
      have := card_erase_add_one hu
      omega
    have spend (i k l q : ℕ) (P : Prop) (bit : Bit d D Y A A i k l (fun j => q*h A j) P)
        (h1 : i ≤ a) (h2 : k ≤ b) (h3 : l+U.card ≤ c) (h4 : 6+q ≤ t A)
        (h5 : q = 4*i+2*k+6*l) (h6 : 0 < q) :
        Cap d D Y A a b c t False (fun j => j ∈ U) := by
      let f := fun j => t j - q*h A j
      have old := ih ((a-i)+(b-k)+(c-l)) (by omega) U A (a-i) (b-k) (c-l) f rfl hu
        (by omega) (by simp [f,h] ; omega)
        (fun j hj hn => by simpa [f,h,Ne.symm hn] using other j hj hn)
        (fun j hj => by simp [f,off j hj])
        (by have := subSum t A q (by omega); unfold f; omega)
      refine install old bit hu ?_ ?_ (by omega) (by omega) (by omega) False.elim (fun _ => id)
      · intro j hj _
        by_contra hn
        simp [h,Ne.symm hn] at hj
      intro j
      by_cases he : A = j
      · subst j; simp [f,h] ; omega
      simp [f,h,he]
    by_cases h1 : 0 < a ∧ 10 ≤ t A
    · exact spend 1 0 0 4 _ (tail d D Y A) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    by_cases h2 : 0 < b ∧ 8 ≤ t A
    · exact spend 0 1 0 2 _ (one d D Y A) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    by_cases h3 : U.card < c ∧ 12 ≤ t A
    · exact spend 0 0 1 6 _ (handle d D Y A) (by omega) (by omega) (by omega) (by omega) rfl (by decide)
    by_cases hn : (U.erase A).Nonempty
    · obtain ⟨B,hB⟩ := hn
      have hne := (mem_erase.mp hB).1
      have hb := other B (mem_erase.mp hB).2 hne
      have hcard := card_erase_add_one hu
      have hpos := card_pos.mpr (show (U.erase A).Nonempty from ⟨_,hB⟩)
      obtain ⟨i,k,l,y,hi,hk,hl,hy,hy',he,bit⟩ := bridge d D Y A B a b (c-U.card)
        (t A-6) (by omega) (by omega) (by omega) (by omega)
      let f := fun j => t j - t A*h A j - (y-3)*h B j
      have hfa : f A = 0 := by simp [f,h]
      have hfb : f B = t B - (y-3) := by simp [f,h,Ne.symm hne]
      have eq (j) (hja : j ≠ A) (hjb : j ≠ B) : f j = t j := by
        simp [f,h,Ne.symm hja,Ne.symm hjb]
      have fs : ∑ j, f j = 4*(a-i)+2*(b-k)+6*(c-l) := by
        have hs1 := subSum t A (t A) le_rfl
        have hs2 := subSum (fun j => t j - t A*h A j) B (y-3)
          (by simp [h,Ne.symm hne] ; omega)
        unfold f
        omega
      have old := ih _ (show (a-i)+(b-k)+(c-l) < fuel by omega)
        (U.erase A) B (a-i) (b-k) (c-l) f rfl hB (by omega) (by omega)
        (fun j hj hjb => by
          rw [eq j (mem_erase.mp hj).1 hjb]
          exact other _ (mem_erase.mp hj).2 (mem_erase.mp hj).1)
        (fun j hj => by
          by_cases he : j = A
          · exact he.symm ▸ hfa
          have ho : j ∉ U := fun h => hj (mem_erase.mpr ⟨he,h⟩)
          simp [f,off j ho]) fs
      refine extendCap old bit hfa ?_ (by omega) (by omega) (by omega) ?_
      · intro j
        by_cases hj : j = A
        · subst j; simp [hfa,pay,h,hne] ; omega
        by_cases hj' : j = B
        · subst j; simp [hfb,pay,h,Ne.symm hne] ; omega
        simp [eq j hj hj',pay,h,Ne.symm hj,Ne.symm hj']
      intro j hj
      by_cases hj' : j = A
      · exact .inl hj'
      exact .inr (mem_erase.mpr ⟨hj',hj⟩)
    have alone (j) (hj : j ∈ U) : j = A := by
      by_contra hn'
      exact hn ⟨j,mem_erase.mpr ⟨hn',hj⟩⟩
    have hU : U = {A} := by ext j; simp only [mem_singleton]; exact ⟨alone j,fun e => e.symm ▸ hu⟩
    have hcard : U.card = 1 := by simp [hU]
    have hz (j) (hj : j ≠ A) : t j = 0 := off j (fun h => hj (alone j h))
    have he : t A = 4*a+2*b+6*c := by
      rw [← total,sum_eq_single_of_mem A (mem_univ A) (fun j _ hj => hz j hj)]
    have ea : a = 0 := by omega
    have eb : b = 0 := by omega
    subst a b
    refine ⟨A,0,fun _ => 0,fun j => j ∈ U,by omega,
      ⟨[],by simp [Bill],.stop rfl (fun _ => rfl) id alone⟩,?_,fun _ => id⟩
    intro j
    by_cases hj : j = A
    · subst j; simp [h] ; omega
    simp [h,hz j hj,Ne.symm hj]

theorem bud (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) (a b c r : ℕ) (P : Prop)
    (hp : P → Y = B ∧ ((D = 2 ∧ 0 < b ∧ 3 ≤ r ∧ r ≤ 16) ∨ (D = 3 ∧ r ≤ 5)))
    (hr : 0 < r) (hu : r ≤ 14 ∨ P)
    (hs : 64 ≤ 4*a+2*b+6*c) :
    ∃ i k l x Q, i ≤ a ∧ k ≤ b ∧ l ≤ c+1 ∧ x ≤ 18 ∧
      x+r = 4*i+2*k+6*l ∧ (P → Q) ∧ Bit d D Y A A i k l (pay A B x r) Q := by
  by_cases hm : P ∧ D = 2
  · have hy := hp hm.1
    have lo : 3 ≤ r := by omega
    have hi : r ≤ 16 := by omega
    have bpos : 0 < b := by omega
    by_cases ha : 5 ≤ a
    · interval_cases r
      · exact ⟨0,1,1,5,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1x2 d D Y A B⟩
      · exact ⟨1,1,1,8,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a3 d D Y A B⟩
      · exact ⟨2,1,1,11,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a4 d D Y A B⟩
      · exact ⟨1,1,1,6,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a5 d D Y A B⟩
      · exact ⟨2,1,1,9,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a6 d D Y A B⟩
      · exact ⟨3,1,1,12,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a7 d D Y A B⟩
      · exact ⟨2,1,1,7,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a8 d D Y A B⟩
      · exact ⟨3,1,1,10,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a9 d D Y A B⟩
      · exact ⟨4,1,1,13,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a10 d D Y A B⟩
      · exact ⟨3,1,1,8,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a11 d D Y A B⟩
      · exact ⟨4,1,1,11,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a12 d D Y A B⟩
      · exact ⟨5,1,1,14,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a13 d D Y A B⟩
      · exact ⟨4,1,1,9,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a14 d D Y A B⟩
      · exact ⟨5,1,1,12,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1a15 d D Y A B⟩
    by_cases hb : 14 ≤ b
    · interval_cases r
      · exact ⟨0,1,1,5,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1x2 d D Y A B⟩
      · exact ⟨0,2,1,6,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b3 d D Y A B⟩
      · exact ⟨0,3,1,7,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b4 d D Y A B⟩
      · exact ⟨0,4,1,8,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b5 d D Y A B⟩
      · exact ⟨0,5,1,9,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b6 d D Y A B⟩
      · exact ⟨0,6,1,10,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b7 d D Y A B⟩
      · exact ⟨0,7,1,11,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b8 d D Y A B⟩
      · exact ⟨0,8,1,12,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b9 d D Y A B⟩
      · exact ⟨0,9,1,13,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b10 d D Y A B⟩
      · exact ⟨0,10,1,14,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b11 d D Y A B⟩
      · exact ⟨0,11,1,15,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b12 d D Y A B⟩
      · exact ⟨0,12,1,16,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b13 d D Y A B⟩
      · exact ⟨0,13,1,17,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b14 d D Y A B⟩
      · exact ⟨0,14,1,18,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1b15 d D Y A B⟩
    have hc : 4 ≤ c := by omega
    interval_cases r
    · exact ⟨0,1,1,5,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1x2 d D Y A B⟩
    · exact ⟨0,1,2,10,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c3 d D Y A B⟩
    · exact ⟨0,1,2,9,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c4 d D Y A B⟩
    · exact ⟨0,1,2,8,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c5 d D Y A B⟩
    · exact ⟨0,1,2,7,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c6 d D Y A B⟩
    · exact ⟨0,1,3,12,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c7 d D Y A B⟩
    · exact ⟨0,1,3,11,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c8 d D Y A B⟩
    · exact ⟨0,1,3,10,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c9 d D Y A B⟩
    · exact ⟨0,1,3,9,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c10 d D Y A B⟩
    · exact ⟨0,1,4,14,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c11 d D Y A B⟩
    · exact ⟨0,1,4,13,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c12 d D Y A B⟩
    · exact ⟨0,1,4,12,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c13 d D Y A B⟩
    · exact ⟨0,1,4,11,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c14 d D Y A B⟩
    · exact ⟨0,1,5,16,(D = 2 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,fun _ => ⟨hm.2,hy.1⟩,bud1c15 d D Y A B⟩
  have hd : P → D ≠ 2 := fun p he => hm ⟨p,he⟩
  have hi : r ≤ 14 := by
    rcases hu with h0 | h0
    · exact h0
    have h1 := hp h0
    have h2 := hd h0
    omega
  have hy : P → D = 3 ∧ Y = B := by
    intro p
    have h1 := hp p
    have h2 := hd p
    exact ⟨by omega,h1.1⟩
  by_cases ha : 5 ≤ a
  · interval_cases r
    · exact ⟨0,0,1,5,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0x1 d D Y A B⟩
    · exact ⟨0,0,1,4,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0x2 d D Y A B⟩
    · exact ⟨1,0,1,7,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a3 d D Y A B⟩
    · exact ⟨2,0,1,10,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a4 d D Y A B⟩
    · exact ⟨1,0,1,5,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a5 d D Y A B⟩
    · exact ⟨2,0,1,8,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a6 d D Y A B⟩
    · exact ⟨3,0,1,11,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a7 d D Y A B⟩
    · exact ⟨2,0,1,6,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a8 d D Y A B⟩
    · exact ⟨3,0,1,9,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a9 d D Y A B⟩
    · exact ⟨4,0,1,12,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a10 d D Y A B⟩
    · exact ⟨3,0,1,7,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a11 d D Y A B⟩
    · exact ⟨4,0,1,10,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a12 d D Y A B⟩
    · exact ⟨5,0,1,13,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a13 d D Y A B⟩
    · exact ⟨4,0,1,8,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0a14 d D Y A B⟩
  by_cases hb : 12 ≤ b
  · interval_cases r
    · exact ⟨0,0,1,5,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0x1 d D Y A B⟩
    · exact ⟨0,0,1,4,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0x2 d D Y A B⟩
    · exact ⟨0,1,1,5,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b3 d D Y A B⟩
    · exact ⟨0,2,1,6,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b4 d D Y A B⟩
    · exact ⟨0,3,1,7,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b5 d D Y A B⟩
    · exact ⟨0,4,1,8,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b6 d D Y A B⟩
    · exact ⟨0,5,1,9,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b7 d D Y A B⟩
    · exact ⟨0,6,1,10,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b8 d D Y A B⟩
    · exact ⟨0,7,1,11,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b9 d D Y A B⟩
    · exact ⟨0,8,1,12,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b10 d D Y A B⟩
    · exact ⟨0,9,1,13,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b11 d D Y A B⟩
    · exact ⟨0,10,1,14,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b12 d D Y A B⟩
    · exact ⟨0,11,1,15,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b13 d D Y A B⟩
    · exact ⟨0,12,1,16,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0b14 d D Y A B⟩
  have hc : 3 ≤ c := by omega
  interval_cases r
  · exact ⟨0,0,1,5,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0x1 d D Y A B⟩
  · exact ⟨0,0,1,4,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0x2 d D Y A B⟩
  · exact ⟨0,0,2,9,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c3 d D Y A B⟩
  · exact ⟨0,0,2,8,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c4 d D Y A B⟩
  · exact ⟨0,0,2,7,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c5 d D Y A B⟩
  · exact ⟨0,0,2,6,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c6 d D Y A B⟩
  · exact ⟨0,0,3,11,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c7 d D Y A B⟩
  · exact ⟨0,0,3,10,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c8 d D Y A B⟩
  · exact ⟨0,0,3,9,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c9 d D Y A B⟩
  · exact ⟨0,0,3,8,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c10 d D Y A B⟩
  · exact ⟨0,0,4,13,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c11 d D Y A B⟩
  · exact ⟨0,0,4,12,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c12 d D Y A B⟩
  · exact ⟨0,0,4,11,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c13 d D Y A B⟩
  · exact ⟨0,0,4,10,(D = 3 ∧ Y = B),by omega,by omega,by omega,by decide,by decide,hy,bud0c14 d D Y A B⟩


theorem active (d : Fin n → ℕ) (D : ℕ) (Y : Fin m) :
    ∀ (fuel : ℕ) (U : Finset (Fin m)) (a b c : ℕ) (t : Fin m → ℕ) (P : Prop),
    a+b+c = fuel → U.Nonempty → U.card ≤ c →
    (∀ j ∈ U, 0 < t j) → (∀ j ∉ U, t j = 0) →
    (∑ j, t j) = 4*a+2*b+6*c →
    38*U.card ≤ 4*a+2*b+6*c →
    (P → 38*U.card+2 ≤ 4*a+2*b+6*c ∧ Y ∈ U ∧
      ((D = 2 ∧ 0 < b ∧ 3 ≤ t Y) ∨ (D = 3 ∧ t Y ≤ 5))) →
    Done d D Y a b c t P (fun j => (if P then 17 else 15) ≤ t j) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro U a b c t P hf hu hc pos off total avg mark
    have sumU : ∑ j ∈ U, t j = 4*a+2*b+6*c :=
      (sum_subset (subset_univ U) (fun j _ hj => off j hj)).trans total
    have hpos := card_pos.mpr hu
    obtain ⟨A,hA,ha⟩ : ∃ A ∈ U, 38 ≤ t A := by
      by_contra! hl
      have he : ∑ j ∈ U, t j ≤ ∑ _j ∈ U, 37 :=
        sum_le_sum fun j hj => by have := hl j hj; omega
      rw [sum_const,smul_eq_mul] at he
      omega
    by_cases hbig : P ∧ 17 ≤ t Y
    · obtain ⟨hs,hy,hd⟩ := mark hbig.1
      have hy17 := hbig.2
      let f := fun j => t j - 2*h Y j
      have eq (j) (hj : Y ≠ j) : f j = t j := by simp [f,h,hj]
      have fy : f Y + 2 = t Y := by simp [f,h] ; omega
      obtain ⟨X,old⟩ := ih (a+(b-1)+c) (by omega) U a (b-1) c f False rfl hu hc
        (by
          intro j hj
          by_cases he : Y = j
          · subst j; omega
          rw [eq j he]; exact pos j hj)
        (fun j hj => by simp [f,off j hj])
        (by have := subSum t Y 2 (by omega); unfold f; omega) (by omega) False.elim
      simp only [if_false] at old
      refine ⟨X,install old (one d D Y Y) (by omega) ?_ ?_ (by omega) (by omega) (by omega)
        (fun _ => .inl ⟨by omega,rfl⟩) ?_⟩
      · intro j hj _
        by_contra he
        simp [h,Ne.symm he] at hj
      · intro j
        by_cases he : Y = j
        · subst j; simp [h] ; omega
        simp [eq j he,h,he]
      intro j hj
      simp [hbig.1] at hj
      by_cases he : Y = j
      · subst j; omega
      rw [eq j he]; omega
    by_cases hex : ∃ B ∈ U, (t B ≤ 14 ∨ P) ∧ (P → Y = B)
    · obtain ⟨B,hB,small,ym⟩ := hex
      have hm : P → Y = B ∧ ((D = 2 ∧ 0 < b ∧ 3 ≤ t B ∧ t B ≤ 16) ∨
          (D = 3 ∧ t B ≤ 5)) := by
        intro hp
        have := mark hp
        have hn : t Y < 17 := Nat.lt_of_not_ge fun h0 => hbig ⟨hp,h0⟩
        rw [← ym hp]
        exact ⟨rfl,by omega⟩
      have low : t B ≤ 16 := by
        rcases small with hh | hh
        · omega
        have := hm hh
        omega
      have hn : A ≠ B := by intro he; rw [he] at ha; omega
      have hcard := card_erase_add_one hB
      have hA' : A ∈ U.erase B := mem_erase.mpr ⟨hn,hA⟩
      have := card_pos.mpr (show (U.erase B).Nonempty from ⟨A,hA'⟩)
      obtain ⟨i,k,l,x,Q,hi,hk,hl,hx,eq,hq,bit⟩ := bud d D Y A B a b (c-U.card)
        (t B) P hm (pos B hB) small (by omega)
      let f := fun j => t j - x*h A j - t B*h B j
      have fa : f A + x = t A := by simp [f,h,Ne.symm hn] ; omega
      have fb : f B = 0 := by simp [f,h,hn]
      have fe (j) (h1 : A ≠ j) (h2 : B ≠ j) : f j = t j := by simp [f,h,h1,h2]
      have fs : ∑ j, f j = 4*(a-i)+2*(b-k)+6*(c-l) := by
        have hs := subSum t A x (by omega)
        have hs' := subSum (fun j => t j - x*h A j) B (t B) (by simp [h,hn])
        unfold f
        omega
      obtain ⟨X,old⟩ := ih ((a-i)+(b-k)+(c-l)) (by have := pos B hB; omega)
        (U.erase B) (a-i) (b-k) (c-l) f False rfl ⟨A,hA'⟩ (by omega)
        (by
          intro j hj
          by_cases he : A = j
          · subst j; omega
          rw [fe j he (Ne.symm (mem_erase.mp hj).1)]
          exact pos j (mem_erase.mp hj).2)
        (by
          intro j hj
          by_cases he : B = j
          · subst j; exact fb
          have ho : j ∉ U := fun h0 => hj (mem_erase.mpr ⟨Ne.symm he,h0⟩)
          simp [f,off j ho]) fs (by omega) False.elim
      simp only [if_false] at old
      refine ⟨X,install old bit (by omega) ?_ ?_ (by omega) (by omega) (by omega)
        (fun hp => .inl (hq hp)) ?_⟩
      · intro j hj hj'
        by_contra hn'
        have hbj : B ≠ j := by intro he; subst j; omega
        simp [pay,h,Ne.symm hn',hbj] at hj
      · intro j
        by_cases h1 : A = j
        · subst j; simp [pay,h,Ne.symm hn] ; omega
        by_cases h2 : B = j
        · subst j; simp [pay,h,hn,fb]
        simp [pay,h,h1,h2,fe j h1 h2]
      intro j hj
      have hj' : 15 ≤ t j := by split at hj <;> omega
      by_cases h1 : A = j
      · subst j; omega
      by_cases h2 : B = j
      · subst j
        by_cases hp : P
        · simp [hp] at hj; omega
        have h14 := small.resolve_right hp
        omega
      rw [fe j h1 h2]
      exact hj'
    have np : ¬ P := fun hp => hex ⟨Y,(mark hp).2.1,.inr hp,fun _ => rfl⟩
    have all (j) (hj : j ∈ U) : 15 ≤ t j := by
      by_contra! he
      exact hex ⟨j,hj,.inl (by omega),fun hp => (np hp).elim⟩
    simp only [eq_false np,if_false]
    obtain ⟨Z,k,g,R,hk,path,eq,touch⟩ :=
      large d D Y (a+b+c) U A a b c t rfl hA hc (by omega) (fun j hj _ => all j hj) off total
    refine ⟨A,Z,k,g,R,hk,path,eq,?_⟩
    intro j hj
    apply touch
    by_contra hn
    have := off j hn
    omega


def contrib (p : Fin m → Fin m) (t : Fin m → ℕ) (j z : Fin m) :=
  if p z = j ∧ z ≠ j then 6-t z else 0

theorem assemble (d : Fin n → ℕ) (D : ℕ) (Y : Fin m)
    (U : Finset (Fin m)) (p : Fin m → Fin m) (hy : Y ∈ U) (a b : ℕ) :
    ∀ N : Finset (Fin m), ∀ (c : ℕ) (t : Fin m → ℕ),
    (∀ j ∈ N, j ∉ U) → U.card + N.card ≤ c →
    (∀ j ∈ U, 0 < t j) → (∀ j, j ∉ U → j ∉ N → t j = 0) →
    (∀ j ∈ N, p j ∈ N ∧ p (p j) = p j ∧
      (p j ≠ j → t j = 1 ∨ t j = 2) ∧
      (p j = j → t j = 6 + ∑ z ∈ N, contrib p t j z)) →
    (∑ j, t j) = 4*a+2*b+6*c →
    38*U.card+2+6*N.card ≤ 4*a+2*b+6*c →
    ((D = 2 ∧ 0 < b ∧ 3 ≤ t Y) ∨ (D = 3 ∧ t Y ≤ 5)) →
    Done d D Y a b c t True (fun j => 17 ≤ t j ∨ j ∈ N ∧ p j = j) := by
  intro N
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    intro c t dis hc pos off ok total bound mark
    by_cases hn : N.Nonempty
    · obtain ⟨B,hB,choice⟩ : ∃ B ∈ N, (p B = B → ∀ j ∈ N, p j = j) := by
        by_cases hex : ∃ j ∈ N, p j ≠ j
        · obtain ⟨B,hB,hne⟩ := hex
          exact ⟨B,hB,fun he => (hne he).elim⟩
        push Not at hex
        obtain ⟨B,hB⟩ := hn
        exact ⟨B,hB,fun _ => hex⟩
      let A := p B
      obtain ⟨hA,hfix,small,big⟩ := ok B hB
      change A ∈ N at hA
      change p A = A at hfix
      have splitB : (A = B ∧ t B = 6) ∨ (A ≠ B ∧ (t B = 1 ∨ t B = 2)) := by
        by_cases he : A = B
        · refine .inl ⟨he,?_⟩
          rw [big he,sum_eq_zero (fun z hz => ?_),add_zero]
          simp [contrib,choice he z hz]
        exact .inr ⟨he,small he⟩
      let q := 6-t B
      let f := fun j => t j - t B*h B j - q*h A j
      have fb : f B = 0 := by simp [f,h]
      have fe (j) (hj : j ≠ B) (hj' : A ≠ j) : f j = t j := by
        simp [f,h,Ne.symm hj,hj']
      have same (j) (hj : j ∈ U) : f j = t j :=
        fe j (by rintro rfl; exact dis _ hB hj) (by rintro rfl; exact dis _ hA hj)
      have center (j) (hj : j ∈ N.erase B) (he : p j = j) :
          f j = 6 + ∑ z ∈ N.erase B, contrib p f j z := by
        have hh := (ok j (mem_erase.mp hj).2).2.2.2 he
        rw [← sum_erase_add _ (contrib p t j) hB] at hh
        have hs : ∑ z ∈ N.erase B, contrib p f j z = ∑ z ∈ N.erase B, contrib p t j z := by
          refine sum_congr rfl fun z hz => ?_
          by_cases h0 : A = z
          · subst z
            simp [contrib,hfix]
          rw [contrib,contrib,fe z (mem_erase.mp hz).1 h0]
        rw [hs]
        have hn' := Ne.symm (mem_erase.mp hj).1
        by_cases ha : A = j
        · have heq : p B = j := ha
          have hh' : t j = 6 + ((∑ z ∈ N.erase B, contrib p t j z) + (6 - t B)) := by
            simpa [contrib,heq,hn'] using hh
          simp [f,h,hn',ha,q]
          omega
        have hne : p B ≠ j := ha
        simp [contrib,hne] at hh
        rw [fe j (mem_erase.mp hj).1 ha]
        exact hh
      have fa (he : A ≠ B) : 6 ≤ f A := by
        rw [center A (mem_erase.mpr ⟨he,hA⟩) hfix]
        omega
      have fs : ∑ j, f j = 4*a+2*b+6*(c-1) := by
        have hs := subSum t B (t B) le_rfl
        have hq : q ≤ t A - t B*h B A := by
          by_cases he : A = B
          · unfold q; omega
          have := fa he
          unfold f at this
          simp [h] at this ⊢
          omega
        have hs' := subSum (fun j => t j - t B*h B j) A q hq
        have hNpos := card_pos.mpr hn
        have htb : t B ≤ 6 := by
          rcases splitB with ⟨_,ht⟩ | ⟨_,ht|ht⟩ <;> omega
        unfold f
        simp only [q] at hs' ⊢
        omega
      have card := card_erase_add_one hB
      obtain ⟨X,old⟩ := ih (N.erase B) (erase_ssubset hB) (c-1) f
        (fun j hj => dis j (mem_erase.mp hj).2) (by omega)
        (fun j hj => by rw [same j hj]; exact pos j hj)
        (by
          intro j hj hj'
          by_cases he : j = B
          · subst j; exact fb
          have hno : j ∉ N := fun h0 => hj' (mem_erase.mpr ⟨he,h0⟩)
          simp [f,off j hj hno])
        (by
          intro j hj
          obtain ⟨h1,h2,h3,_⟩ := ok j (mem_erase.mp hj).2
          have hne : p j ≠ B := by
            intro he
            rw [he] at h2
            exact (mem_erase.mp hj).1 ((choice h2 j (mem_erase.mp hj).2).symm.trans he)
          refine ⟨mem_erase.mpr ⟨hne,h1⟩,h2,fun he => ?_,center j hj⟩
          rw [fe j (mem_erase.mp hj).1 (by intro hj'; rw [← hj'] at he; exact he hfix)]
          exact h3 he)
        fs (by omega) (by rw [same Y hy]; exact mark)
      have protect (j) (hj : 17 ≤ t j ∨ j ∈ N ∧ p j = j) (hj' : j ≠ B) :
          17 ≤ f j ∨ j ∈ N.erase B ∧ p j = j := by
        by_cases he : A = j
        · subst j; exact .inr ⟨mem_erase.mpr ⟨hj',hA⟩,hfix⟩
        rw [fe j hj' he]
        exact hj.imp_right fun h0 => ⟨mem_erase.mpr ⟨hj',h0.1⟩,h0.2⟩
      rcases splitB with ⟨he,h6⟩ | ⟨hne,ht⟩
      · refine ⟨B,extendCap old (brbase d D Y B X) fb ?_ (by omega) (by omega) (by omega) ?_⟩
        · intro j
          by_cases hj : B = j
          · subst j; simp [pay,h,fb,h6] ; omega
          simp [fe j (Ne.symm hj) (he.symm ▸ hj),pay,h,hj] ; omega
        intro j hj
        by_cases he' : j = B
        · exact .inl he'
        exact .inr (protect j hj he')
      have bit : Bit d D Y A A 0 0 1 (pay A B q (t B)) (D = 3 ∧ Y = B) := by
        unfold q
        rcases ht with ht | ht
        · rw [ht]; exact bud0x1 d D Y A B
        rw [ht]; exact bud0x2 d D Y A B
      refine ⟨X,install old bit (.inr ⟨mem_erase.mpr ⟨hne,hA⟩,hfix⟩)
        ?_ ?_ (by omega) (by omega) (by omega) Or.inr ?_⟩
      · intro j hj hf
        by_contra he
        have hbj : B ≠ j := by intro h0; subst j; omega
        simp [pay,h,Ne.symm he,hbj] at hj
      · intro j
        by_cases hj : B = j
        · subst j; simp [pay,h,fb,hne]
        by_cases hj' : A = j
        · subst j
          have := fa hne
          simp [f,pay,h,hj] at this ⊢
          omega
        simp [fe j (Ne.symm hj) hj',pay,h,hj,hj']
      intro j hj
      apply protect j hj
      intro he
      subst j
      exact hne (hj.resolve_left (by omega)).2
    have hnil := not_nonempty_iff_eq_empty.mp hn
    subst N
    rw [card_empty] at hc bound
    simpa using active d D Y (a+b+c) U a b c t True rfl ⟨Y,hy⟩ (by omega) pos
      (fun j hj => off j hj (by simp)) total (by omega) (fun _ => ⟨by omega,hy,mark⟩)


theorem matchBill {s w : List ℕ} (h1 : Bill s a b c) (h2 : Bill w a b c) :
    List.Perm s w := by
  rw [List.perm_iff_count]
  intro k
  by_cases hk : k = 1 ∨ k = 2 ∨ k = 3
  · rcases hk with rfl | rfl | rfl <;> unfold Bill at * <;> omega
  have hs : k ∉ s := fun h0 => hk (h1.1 k h0)
  have hw : k ∉ w := fun h0 => hk (h2.1 k h0)
  simp [List.count_eq_zero_of_not_mem hs,List.count_eq_zero_of_not_mem hw]

theorem close {s : List (Fin n)} (bill : Bill (s.map d) a b c) (sn : s.Nodup)
    (vs : ∀ i, vol d s i = d i)
    (done : Done d D Y a b c t True S) :
    ∃ L : List ((Fin n × Fin n) × (Fin m × Fin m)),
      (∀ i, vx L i = d i) ∧ (∀ j, fy L j = t j) ∧ (∀ i j, Even (xy L i j)) ∧
      (∀ g, Row L g → ∀ i, ConstR (C L) g i) ∧
      (∀ g, Col L g → ∀ j, ConstC (C L) g j) ∧ Link (C L) ∧
      (∃ i, d i = D ∧ C L i Y) ∧ ∀ j, S j → Lo L j := by
  obtain ⟨A,Z,k,f,R,hk,⟨w,bw,walk⟩,eq,touch⟩ := done
  obtain ⟨_,z,bz,tile⟩ := brbase d D Y A Z
  have bb := billAdd bz bw
  rw [Nat.zero_add,Nat.zero_add,Nat.add_comm 1,hk] at bb
  have pe := matchBill bb bill
  have ex : Relation.Comp (fun l r => l = List.map d r) List.Perm (z ++ w) s := by
    rw [List.eq_map_comp_perm]
    exact pe
  obtain ⟨s',es,ps⟩ := ex
  obtain ⟨p,q,rfl,ep,eq'⟩ := splitList es.symm
  have nod := ps.nodup_iff.mpr sn
  rw [List.nodup_append'] at nod
  obtain ⟨L,u,v,H⟩ := tile p nod.1 ep
  let J := Ends L u A v Z
  have ju : J u A := .inr (.inl ⟨rfl,rfl⟩)
  have jv : J v Z := .inr (.inr ⟨rfl,rfl⟩)
  have hu := (H.inside _ _ ju).1
  have hv := (H.inside _ _ jv).1
  obtain ⟨K,W⟩ := runWalk walk q nod.2.1 eq' u v (nod.2.2 hu) (nod.2.2 hv)
  have cm (i j) : C (L ++ K) i j ↔ J i j ∨ C K i j := by
    rw [catC]
    have := W.left
    have := W.right
    unfold J Ends
    grind
  refine ⟨L ++ K,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hs : vol d (p ++ q) i = d i :=
      ((ps.map (fun v => d v * h v i)).sum_eq).trans (vs i)
    have h1 := H.dv i
    have h2 := W.dv i
    simp only [vx,vol,List.map_append,List.sum_append] at h1 h2 hs ⊢
    omega
  · intro j
    have h1 := H.df j
    have h2 := W.df j
    rw [eq]
    simp only [fy,pay,List.map_append,List.sum_append] at h1 h2 ⊢
    omega
  · intro i j
    simpa only [xy,List.map_append,List.sum_append] using (H.parity i j).add (W.parity i j)
  · intro g hg i
    simp only [Row,List.forall_mem_append] at hg
    by_cases hi : i ∈ q
    · obtain ⟨b,hb⟩ := W.row g hg.2 i hi
      refine ⟨b,fun j hj => hb _ ?_⟩
      exact ((cm i j).mp hj).resolve_left fun h0 => nod.2.2 (H.inside _ _ h0).1 hi
    obtain ⟨b,hb⟩ := H.row g hg.1 i
    refine ⟨b,fun j hj => hb _ ?_⟩
    rcases (cm i j).mp hj with h0 | h0
    · exact h0
    exact .inr (((W.inside _ _ h0).1).resolve_left hi)
  · intro g hg j
    simp only [Col,List.forall_mem_append] at hg
    obtain ⟨b,hb⟩ := W.col g hg.2 j
    obtain ⟨x,hx⟩ := H.col g hg.1 j
    refine ⟨b,fun i hi => ?_⟩
    rcases (cm i j).mp hi with h0 | h0
    · have hj := (H.inside _ _ h0).2
      by_cases ha : A = j
      · subst j
        exact (hx i h0).trans ((hx u ju).symm.trans (hb u W.left))
      have hz : Z = j := by by_contra hz; simp [pay,h,ha,hz] at hj
      subst j
      exact (hx i h0).trans ((hx v jv).symm.trans (hb v W.right))
    exact hb i h0
  · intro a b hab
    obtain ⟨x,hx⟩ := W.link a b (fun i j h0 => hab i j ((cm _ _).mpr (.inr h0)))
    obtain ⟨y,hy⟩ := H.link a b (fun i j h0 => hab i j ((cm _ _).mpr (.inl h0)))
    refine ⟨x,fun i j hij => ?_⟩
    rcases (cm i j).mp hij with h0 | h0
    · exact (hy _ _ h0).trans ((hy _ _ ju).symm.trans (hx _ _ W.left))
    exact hx _ _ h0
  · obtain ⟨i,hi,hj⟩ := W.mark trivial
    exact ⟨i,hi,(cm _ _).mpr (.inr hj)⟩
  intro j hj
  obtain ⟨e,he,h1,h2⟩ := W.spare j (touch j hj)
  exact ⟨e,List.mem_append_right _ he,h1,h2⟩


-- List conversion adapted from the staged reduction by @PythonProgrammer77.
def Packed {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (S : Fin m → Prop) :=
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∀ j, S j → ∃ k, F k false = j ∧ F k true = j

private theorem sum_fin_eq_list_map_sum {α : Type} (L : List α) (f : α → ℕ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (a :: t).length => f ((a :: t).get k))

private theorem card_filter_prod_bool {e : ℕ} {α : Type} [DecidableEq α]
    (V : Fin e → Bool → α) (i : α) :
    (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      ∑ k : Fin e, ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem card_filter_prod_bool_bool {e : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (V : Fin e → Bool → α) (F : Fin e → Bool → β) (i : α) (j : β) :
    (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
      ∑ k : Fin e,
        ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
        ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : V k false = i <;> by_cases h2 : V k true = i <;>
    by_cases h3 : F k false = j <;> by_cases h4 : F k true = j <;>
    simp [h1, h2, h3, h4]

private theorem des_of_list {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (C : Fin n → Fin m → Prop)
    (hlen : L.length = e)
    (hd : ∀ i, (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum = d i)
    (ht : ∀ j, (L.map fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)).sum = t j)
    (hev : ∀ i j, Even (L.map fun r =>
      ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum)
    (hC : ∀ r ∈ L, C r.1.1 r.2.1 ∧ C r.1.1 r.2.2 ∧ C r.1.2 r.2.1 ∧ C r.1.2 r.2.2)
    (hV : ∀ g : Fin n → Fin m → Bool,
      (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2) →
      ∀ i j j', C i j → C i j' → g i j = g i j')
    (hF : ∀ g : Fin n → Fin m → Bool,
      (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.2 r.2.1 ∧ g r.1.1 r.2.2 = g r.1.2 r.2.2) →
      ∀ j i i', C i j → C i' j → g i j = g i' j)
    (hG : ∀ (a : Fin n → Bool) (b : Fin m → Bool),
      (∀ r ∈ L, a r.1.1 = b r.2.1 ∧ a r.1.1 = b r.2.2 ∧ a r.1.2 = b r.2.1 ∧ a r.1.2 = b r.2.2) →
      ∀ i j i' j', C i j → C i' j' → a i = a i')
    (hcor : ∃ r ∈ L, (r.1.1 = x ∨ r.1.2 = x) ∧ (r.2.1 = y ∨ r.2.2 = y)) :
    ∀ (S : Fin m → Prop), (∀ j, S j → Lo L j) → Packed e d t x y S := by
  intro S loop
  subst hlen
  let V : Fin L.length → Bool → Fin n := fun k b => bif b then (L.get k).1.2 else (L.get k).1.1
  let F : Fin L.length → Bool → Fin m := fun k c => bif c then (L.get k).2.2 else (L.get k).2.1
  have hCVF : ∀ k b c, C (V k b) (F k c) := by
    intro k b c
    have hm := hC (L.get k) (List.get_mem L k)
    cases b <;> cases c <;> simp only [V, F, cond_false, cond_true] <;> tauto
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_filter_prod_bool]
    simpa [V] using (sum_fin_eq_list_map_sum L
      (fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0))).trans (hd i)
  · intro j
    rw [card_filter_prod_bool]
    simpa [F] using (sum_fin_eq_list_map_sum L
      (fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).trans (ht j)
  · intro i j
    rw [card_filter_prod_bool_bool]
    have hs := sum_fin_eq_list_map_sum L (fun r =>
      ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)))
    change Even (∑ k : Fin L.length,
      ((if (L.get k).1.1 = i then 1 else 0) + (if (L.get k).1.2 = i then 1 else 0)) *
      ((if (L.get k).2.1 = j then 1 else 0) + (if (L.get k).2.2 = j then 1 else 0)))
    rw [hs]
    exact hev i j
  · intro g hg k b c k' b' c' hvv
    rw [hvv]
    refine hV g ?_ (V k' b') (F k c) (F k' c') (hvv ▸ hCVF k b c) (hCVF k' b' c')
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro g hg k b c k' b' c' hff
    rw [hff]
    refine hF g ?_ (F k' c') (V k b) (V k' b') (hff ▸ hCVF k b c) (hCVF k' b' c')
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro a b hab k k'
    refine hG a b ?_ (V k false) (F k false) (V k' false) (F k' false)
      (hCVF k false false) (hCVF k' false false)
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hab k0 false false,
           by simpa [V, F] using hab k0 false true,
           by simpa [V, F] using hab k0 true false,
           by simpa [V, F] using hab k0 true true⟩
  · obtain ⟨r, hr, hx, hy⟩ := hcor
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ⟨k, false, false, hx, hy⟩
    · exact ⟨k, false, true, hx, hy⟩
    · exact ⟨k, true, false, hx, hy⟩
    · exact ⟨k, true, true, hx, hy⟩

  intro j hj
  obtain ⟨r,hr,h1,h2⟩ := loop j hj
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨k,h1,h2⟩



theorem pack {e : ℕ} {x : Fin n} {s : List (Fin n)}
    (bill : Bill (s.map d) a b c) (sn : s.Nodup) (vs : ∀ i, vol d s i = d i)
    (st : ∑ j, t j = 2*e) (done : Done d (d x) Y a b c t True S) :
    Packed e d t x Y S := by
  obtain ⟨L,hd,ht,par,row,col,gl,⟨i,hi,cor⟩,loops⟩ := close bill sn vs done
  have len : L.length = e := by
    have aux (M : List ((Fin n × Fin n) × (Fin m × Fin m))) :
        ∑ j, fy M j = 2*M.length := by
      induction M with
      | nil => simp [fy]
      | cons r M ih =>
        simp only [fy,List.map_cons,List.sum_cons,sum_add_distrib,List.length_cons] at ih ⊢
        rw [ih]
        simp [wt,h,sum_add_distrib]
        ; omega
    have := aux L
    simp only [ht,st] at this
    omega
  have built : Packed e d t i Y S := by
    refine des_of_list L (C L) len hd ht par ?_ ?_ ?_ ?_ cor S loops
    · intro r hr
      exact ⟨⟨r,hr,.inl rfl,.inl rfl⟩,⟨r,hr,.inl rfl,.inr rfl⟩,
        ⟨r,hr,.inr rfl,.inl rfl⟩,⟨r,hr,.inr rfl,.inr rfl⟩⟩
    · intro g hg i j k hj hk
      obtain ⟨_,hz⟩ := row g hg i
      exact (hz j hj).trans (hz k hk).symm
    · intro g hg j i k hi hk
      obtain ⟨_,hz⟩ := col g hg j
      exact (hz i hi).trans (hz k hk).symm
    · intro a b hab i j i' j' h1 h2
      have test : ∀ v w, C L v w → a v = b w := by
        rintro v w ⟨r,hr,hv,hw⟩
        have := hab r hr
        grind
      obtain ⟨_,hz⟩ := gl a b test
      exact (hz i j h1).trans (hz i' j' h2).symm
  obtain ⟨V,F,hv,hf,ev,lv,lf,lc,⟨k,p,q,h1,h2⟩,sp⟩ := built
  let σ := Equiv.swap i x
  have same (j) : d (σ j) = d j := by
    by_cases h : j = i
    · subst j; simp [σ,hi]
    by_cases h' : j = x
    · subst j; simp [σ,hi]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  refine ⟨fun k b => σ (V k b),F,?_,hf,?_,?_,?_,?_,⟨k,p,q,by simp [h1,σ],h2⟩,sp⟩
  · intro j
    obtain ⟨v,rfl⟩ := σ.surjective j
    simpa only [σ.injective.eq_iff,same] using hv v
  · intro j y
    obtain ⟨v,rfl⟩ := σ.surjective j
    simpa only [σ.injective.eq_iff] using ev v y
  · intro g hg k b c k' b' c' he
    exact lv (fun i j => g (σ i) j) hg k b c k' b' c' (σ.injective he)
  · intro g hg
    exact lf (fun i j => g (σ i) j) hg
  · intro a b hab
    exact lc (fun i => a (σ i)) b hab

theorem inventory (w : List ℕ) (hw : ∀ i ∈ w, i = 1 ∨ i = 2 ∨ i = 3) :
    w.length = w.count 1 + w.count 2 + w.count 3 ∧
    w.sum = w.count 1 + 2*w.count 2 + 3*w.count 3 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h1 := hw i List.mem_cons_self
    have h2 := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    rcases h1 with rfl | rfl | rfl <;> simp [] <;> omega

theorem solve : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1.H2 := by
  intro n m e d t x y pos ht sd st gap _ bound mark U p hy ok _ lo
  let s := (univ : Finset (Fin n)).toList
  let w := s.map d
  let a := w.count 1
  let b := w.count 2
  let c := e-n
  have good : ∀ i ∈ w, i = 1 ∨ i = 2 ∨ i = 3 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    have := pos j
    have := bound j
    omega
  have len : w.length = n := by simp [w,s]
  have sm : w.sum = 2*e := (Finset.sum_map_toList univ d).trans sd
  have hh := inventory w good
  have he : 4*a+2*b+6*c = 2*e := by unfold a b c; omega
  have bill : Bill (s.map d) a b c := by
    change Bill w a b c
    exact ⟨good,rfl,rfl,by unfold a c; omega⟩
  have volEq (i) : vol d s i = d i := by
    unfold vol s
    rw [Finset.sum_map_toList]
    simp [h]
  have plus : U.card + Uᶜ.card = m := by simp [card_add_card_compl]
  have upos := card_pos.mpr (show U.Nonempty from ⟨_,hy⟩)
  have hp : (d x = 2 ∧ 0 < b ∧ 3 ≤ t y) ∨ (d x = 3 ∧ t y ≤ 5) := by
    rcases mark with ⟨h1,h2⟩ | ⟨h1,_,h2⟩
    · refine .inl ⟨h1,List.count_pos_iff.mpr ?_,h2⟩
      exact List.mem_map.mpr ⟨x,by simp [s],h1⟩
    exact .inr ⟨h1,h2⟩
  have hn : ∀ j ∈ Uᶜ, p j ∈ Uᶜ ∧ p (p j) = p j ∧ (p j ≠ j → t j = 1 ∨ t j = 2) ∧
      (p j = j → t j = 6 + ∑ z ∈ Uᶜ, contrib p t j z) := by
    intro j hj
    obtain ⟨h1,h2,h3,h4⟩ := ok j (mem_compl.mp hj)
    refine ⟨mem_compl.mpr h1,h2,h3,fun h5 => ?_⟩
    rw [h4 h5]
    have eq : (univ.filter fun z => z ∉ U ∧ p z = j ∧ z ≠ j) =
        Uᶜ.filter (fun z => p z = j ∧ z ≠ j) := by ext; simp
    rw [eq,sum_filter]
    rfl
  have done := assemble d (d x) y U p hy a b Uᶜ c t
    (fun _ h => mem_compl.mp h) (by unfold c; omega) (fun j _ => ht j)
    (fun j hj hj' => (hj' (mem_compl.mpr hj)).elim) hn (st.trans he.symm) (by omega) hp
  obtain ⟨V,F,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
    pack (x := x) bill (Finset.nodup_toList _) volEq st done
  exact ⟨V,F,h1,h2,h3,h4,h5,h6,h7,fun j _ hj => h8 j (.inl (by omega))⟩

end
end Ribbon43

theorem OMA.solution : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1.H2 := by
  exact Ribbon43.solve
