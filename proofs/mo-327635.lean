import OMAStatements.S_mo_327635
open OMA.S_mo_327635

namespace LobsterProof

variable {X : Type} {m : X → X → X → X}

def R (m : X → X → X → X) (o a b : X) : Prop := m o a b = a

lemma rev (h : IsMedian m) (a b c : X) : m a b c = m c b a :=
  (h.2.1 a b c).trans (h.2.2.1 c a b)

lemma front (h : IsMedian m) (a b c : X) : m a b c = m b a c :=
  (h.2.2.1 a b c).trans (h.2.1 a c b)

lemma assoc (h : IsMedian m) (o a b c : X) :
    m o (m o a b) c = m o a (m o b c) := by
  simpa only [front h o] using h.2.2.2 a o b c

lemma reflR (h : IsMedian m) (o a : X) : R m o a a := h.1 o a

lemma botR (h : IsMedian m) (o a : X) : R m o o a :=
  (rev h o o a).trans (h.1 a o)

lemma flipR (h : IsMedian m) {o a b : X} (e : R m o a b) : R m b a o :=
  (rev h b a o).trans e

lemma antiR (h : IsMedian m) {o a b : X} (e : R m o a b) (f : R m o b a) : a = b :=
  e.symm.trans ((h.2.2.1 o a b).trans f)

lemma transR (h : IsMedian m) {o a b c : X} (e : R m o a b) (f : R m o b c) :
    R m o a c := by
  change m o a b = a at e
  change m o b c = b at f
  change m o a c = a
  rw [← e, assoc h, f, e]

lemma meetR (h : IsMedian m) (o a b : X) : R m o (m o a b) b := by
  change m o (m o a b) b = m o a b
  rw [assoc h, h.1]

lemma meetL (h : IsMedian m) (o a b : X) : R m o (m o a b) a := by
  rw [h.2.2.1 o a b]
  exact meetR h o b a

lemma lower (h : IsMedian m) {o a b c : X} (e : R m o a b) (f : R m o a c) :
    R m o a (m o b c) := by
  change m o a b = a at e
  change m o a c = a at f
  change m o a (m o b c) = a
  rw [← assoc h, e, f]

lemma chain (h : IsMedian m) {o a b c : X} (e : R m o a b) (f : R m o b c) :
    R m a b c := by
  have ee := flipR h e
  have ff := flipR h f
  have ll := meetL h b a c
  have rr := meetR h b a c
  have tt := lower h (transR h ll ee) rr
  have hh : m b o c = b := (h.2.1 b o c).trans ff
  rw [hh] at tt
  exact (front h a b c).trans (antiR h tt (botR h b _))

def D (m : X → X → X → X) (o a b : X) : Prop := m o a b ≠ o

lemma symD (h : IsMedian m) {o a b : X} (e : D m o a b) : D m o b a := by
  unfold D at *
  rwa [h.2.2.1]

lemma transD (h : IsLobster m) {o a b c : X}
    (e : D m o a b) (f : D m o b c) : D m o a c := by
  have e₁ := meetR h.1 o a b
  have e₂ := meetL h.1 o b c
  have hh := h.2 o b (m o a b) (m o b c)
    ((h.1.2.2.1 o b _).trans e₁) ((h.1.2.2.1 o b _).trans e₂)
  intro k
  rcases hh with hh | hh
  · have t := lower h.1 (meetL h.1 o a b)
      (transR h.1 hh.symm (meetR h.1 o b c))
    rw [k] at t
    exact e (antiR h.1 t (botR h.1 o _))
  · have t := lower h.1
      (transR h.1 hh.symm (meetL h.1 o a b)) (meetR h.1 o b c)
    rw [k] at t
    exact f (antiR h.1 t (botR h.1 o _))

lemma between (h : IsMedian m) {o a b : X} :
    (¬ D m o a b) ↔ R m a o b := by
  classical
  simpa only [D, R, not_not, front h o a]

lemma dir (h : IsMedian m) {o a b : X} (e : R m o a b) (n : a ≠ o) :
    D m o a b := by
  unfold D
  rwa [(show m o a b = a from e)]

lemma uniqueMed (h : IsMedian m) {p a b c : X}
    (ab : ¬ D m p a b) (ac : ¬ D m p a c) (bc : ¬ D m p b c) :
    m a b c = p := by
  have ab' := (between h).mp ab
  have ac' := (between h).mp ac
  have bc' := (between h).mp bc
  have l := lower h ab' ac'
  have l₁ := chain h l (meetL h a b c)
  have l₂ := chain h l (meetR h a b c)
  have t := lower h l₁ l₂
  have eq : m p b c = p := (front h p b c).trans bc'
  rw [eq] at t
  exact antiR h t (botR h p _)

lemma medSides (h : IsMedian m) (a b c : X) :
    ¬ D m (m a b c) a b ∧ ¬ D m (m a b c) a c ∧ ¬ D m (m a b c) b c := by
  refine ⟨(between h).mpr (meetL h a b c), (between h).mpr (meetR h a b c), ?_⟩
  apply (between h).mpr
  rw [front h a b c]
  exact meetR h b a c

end LobsterProof
namespace LobsterProof

abbrev B := BraidGroup ⊤

def idx (k : ℕ) : Gen ⊤ :=
  ⟨k, ENat.add_lt_top.mpr ⟨ENat.coe_lt_top k, by simp⟩⟩

def gen (k : ℕ) : B := PresentedGroup.of (idx k)

lemma braid_rels_one (w : FreeGroup (Gen ⊤)) (hw : w ∈ braidRels ⊤) :
    FreeGroup.lift (fun _ : Gen ⊤ => Multiplicative.ofAdd (1 : ℤ)) w = 1 := by
  obtain ⟨i, j, h | h⟩ := hw
  all_goals rw [h.2]; simp

def exponent : B →* Multiplicative ℤ := PresentedGroup.toGroup braid_rels_one

lemma gen_sq_ne (k : ℕ) : gen k * gen k ≠ (1 : B) := by
  intro e
  have t := congrArg exponent e
  simp only [map_mul, map_one, gen, exponent, PresentedGroup.toGroup.of] at t
  change (1 : ℤ) + 1 = 0 at t
  omega

lemma gen_comm (i j : Gen ⊤) (h : i.val + 2 ≤ j.val) :
    Commute (PresentedGroup.of i : B) (PresentedGroup.of j) := by
  have hw : (FreeGroup.of i * FreeGroup.of j *
      (FreeGroup.of j * FreeGroup.of i)⁻¹) ∈ braidRels ⊤ := ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  have t := PresentedGroup.one_of_mem hw
  simp only [map_mul, map_inv] at t
  exact mul_inv_eq_one.mp t

lemma farComm (x : B) : ∃ n : ℕ, ∀ k ≥ n, Commute (gen k) x := by
  refine PresentedGroup.induction_on (C := fun x => ∃ n : ℕ, ∀ k ≥ n, Commute (gen k) x) x ?_
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun k _ => by simp⟩
  | of i => exact ⟨i.val + 2, fun k hk => (gen_comm i (idx k) hk).symm⟩
  | inv_of i ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n, fun k hk => by simpa only [map_inv] using (hn k hk).inv_right⟩
  | mul u v hu hv =>
      obtain ⟨n, hn⟩ := hu
      obtain ⟨l, hl⟩ := hv
      exact ⟨max n l, fun k hk => by
        simpa only [map_mul] using
          (hn k ((le_max_left n l).trans hk)).mul_right (hl k ((le_max_right n l).trans hk))⟩

end LobsterProof
namespace LobsterProof

variable {X : Type} {m : X → X → X → X}

lemma extendMed (h : IsLobster m) {o a b x a' b' : X}
    (na : m o a b ≠ a) (nb : m o a b ≠ b)
    (xa : ¬ D m o x a) (xb : ¬ D m o x b)
    (aa : R m o a a') (bb : R m o b b') :
    m x a' b' = m o a b := by
  let p := m o a b
  obtain ⟨oa, ob, ab⟩ := medSides h.1 o a b
  have da : D m p a a' := dir h.1 (chain h.1 (meetL h.1 o a b) aa) (Ne.symm na)
  have db : D m p b b' := dir h.1 (chain h.1 (meetR h.1 o a b) bb) (Ne.symm nb)
  have nx : ¬ D m p x a ∧ ¬ D m p x b := by
    by_cases ep : p = o
    · simpa only [ep] using And.intro xa xb
    · have r : R m a o x := flipR h.1 ((between h.1).mp xa)
      have d : D m p o x := dir h.1 (chain h.1 (flipR h.1 (meetL h.1 o a b)) r) (fun et => ep et.symm)
      exact ⟨fun t => oa (transD h d t), fun t => ob (transD h d t)⟩
  apply uniqueMed h.1
  · exact fun t => nx.1 (transD h t (symD h.1 da))
  · exact fun t => nx.2 (transD h t (symD h.1 db))
  · exact fun t => ab (transD h (transD h da t) (symD h.1 db))

variable {G : Type} [Group G] {f : G → G → G → G}

def Invariant (f : G → G → G → G) : Prop :=
  ∀ r x y z, r * f x y z = f (r * x) (r * y) (r * z)

lemma shiftRay (h : IsMedian f) (hi : Invariant f) {g x : G}
    (n : ¬ D f 1 x g⁻¹) : R f 1 g (g * x) := by
  classical
  have e : f 1 x g⁻¹ = 1 := not_not.mp n
  have t := (hi g 1 x g⁻¹).symm.trans (congrArg (g * ·) e)
  rw [mul_one, mul_inv_cancel] at t
  exact (h.2.1 g (g * x) 1).symm.trans t

lemma squareMed (h : IsMedian f) (hi : Invariant f) {g : G}
    (e : f 1 g⁻¹ g = g) : f 1 (g⁻¹ * g⁻¹) (g * g) = 1 := by
  have l : R f 1 g g⁻¹ := (h.2.2.1 1 g g⁻¹).trans e
  have t := (hi g 1 g⁻¹ g).symm.trans (congrArg (g * ·) e)
  rw [mul_one, mul_inv_cancel] at t
  have r : R f 1 (g * g) g := ((rev h 1 (g * g) g).trans (h.2.2.1 g (g * g) 1)).trans t
  have u := (hi g⁻¹ 1 g⁻¹ g).symm.trans (congrArg (g⁻¹ * ·) e)
  rw [mul_one, inv_mul_cancel] at u
  have v : f 1 (g⁻¹ * g⁻¹) g⁻¹ = 1 := (rev h 1 (g⁻¹ * g⁻¹) g⁻¹).trans u
  have w := lower h (meetL h 1 (g⁻¹ * g⁻¹) (g * g))
    (transR h (meetR h 1 (g⁻¹ * g⁻¹) (g * g)) (transR h r l))
  rw [v] at w
  exact antiR h w (botR h 1 _)

lemma chooseDirection (h : IsLobster f) {a b c u v : G}
    (ab : ¬ D f 1 a b) (ac : ¬ D f 1 a c) (bc : ¬ D f 1 b c) :
    (¬ D f 1 a u ∧ ¬ D f 1 a v) ∨ (¬ D f 1 b u ∧ ¬ D f 1 b v) ∨
      (¬ D f 1 c u ∧ ¬ D f 1 c v) := by
  classical
  have aux : ∀ {x y z : G}, ¬ D f 1 x y → D f 1 x z → D f 1 y z → False :=
    fun n l r => n (transD h l (symD h.1 r))
  have abu := aux (z := u) ab
  have abv := aux (z := v) ab
  have acu := aux (z := u) ac
  have acv := aux (z := v) ac
  have bcu := aux (z := u) bc
  have bcv := aux (z := v) bc
  tauto

lemma fixFromRay (h : IsLobster f) (hi : Invariant f) {g x : G}
    (na : f 1 g⁻¹ g ≠ g⁻¹) (nb : f 1 g⁻¹ g ≠ g)
    (xa : ¬ D f 1 x g⁻¹) (xb : ¬ D f 1 x g) (comm : Commute g x) :
    x = 1 := by
  have aa : R f 1 g⁻¹ (g⁻¹ * x) := shiftRay h.1 hi (by simpa only [inv_inv] using xb)
  have bb := shiftRay h.1 hi xa
  have e := extendMed h na nb xa xb aa bb
  have t := hi x 1 g⁻¹ g
  rw [mul_one, ← comm.inv_left.eq, ← comm.eq, e] at t
  exact mul_right_cancel (t.trans (one_mul _).symm)

lemma normalized (h : IsLobster f) (hi : Invariant f) {g a b c : G}
    (hg : g * g ≠ 1) (ca : Commute g a) (cb : Commute g b) (cc : Commute g c)
    (e : f a b c = 1) : a = 1 ∨ b = 1 ∨ c = 1 := by
  have run : ∀ k : G, Commute k a → Commute k b → Commute k c →
      f 1 k⁻¹ k ≠ k⁻¹ → f 1 k⁻¹ k ≠ k → a = 1 ∨ b = 1 ∨ c = 1 := by
    intro k ka kb kc na nb
    obtain ⟨ab, ac, bc⟩ := medSides h.1 a b c
    rw [e] at ab ac bc
    rcases chooseDirection h (u := k⁻¹) (v := k) ab ac bc with ha | hb | hc
    · exact Or.inl (fixFromRay h hi na nb ha.1 ha.2 ka)
    · exact Or.inr (Or.inl (fixFromRay h hi na nb hb.1 hb.2 kb))
    · exact Or.inr (Or.inr (fixFromRay h hi na nb hc.1 hc.2 kc))
  by_cases na : f 1 g⁻¹ g = g⁻¹
  · have ee : f 1 (g⁻¹)⁻¹ g⁻¹ = g⁻¹ := by simpa only [inv_inv, h.1.2.2.1 1 g g⁻¹] using na
    have ss := squareMed h.1 hi ee
    have ss' : f 1 (g * g)⁻¹ (g * g) = 1 := by
      simpa only [inv_inv, mul_inv_rev, h.1.2.2.1 1 (g * g) (g⁻¹ * g⁻¹)] using ss
    apply run (g * g) (ca.mul_left ca) (cb.mul_left cb) (cc.mul_left cc)
    · rw [ss']
      intro ee
      have et := congrArg (fun z : G => z⁻¹) ee
      exact hg (by simpa [mul_inv_rev] using et.symm)
    · rw [ss']; exact hg.symm
  · by_cases nb : f 1 g⁻¹ g = g
    · have ss : f 1 (g * g)⁻¹ (g * g) = 1 := by
        simpa only [mul_inv_rev] using squareMed h.1 hi nb
      apply run (g * g) (ca.mul_left ca) (cb.mul_left cb) (cc.mul_left cc)
      · rw [ss]
        intro ee
        have et := congrArg (fun z : G => z⁻¹) ee
        exact hg (by simpa [mul_inv_rev] using et.symm)
      · rw [ss]; exact hg.symm
    · exact run g ca cb cc na nb

lemma conservativeB {f : B → B → B → B} (h : IsLobster f) (hi : Invariant f)
    (a b c : B) : f a b c = a ∨ f a b c = b ∨ f a b c = c := by
  let p := f a b c
  obtain ⟨i, ha⟩ := farComm (p⁻¹ * a)
  obtain ⟨j, hb⟩ := farComm (p⁻¹ * b)
  obtain ⟨k, hc⟩ := farComm (p⁻¹ * c)
  let l := max (max i j) k
  have il : i ≤ l := (le_max_left i j).trans (le_max_left (max i j) k)
  have jl : j ≤ l := (le_max_right i j).trans (le_max_left (max i j) k)
  have kl : k ≤ l := le_max_right (max i j) k
  have e : f (p⁻¹ * a) (p⁻¹ * b) (p⁻¹ * c) = 1 := (hi p⁻¹ a b c).symm.trans (inv_mul_cancel p)
  rcases normalized h hi (gen_sq_ne l) (ha l il) (hb l jl) (hc l kl) e with u | u | u
  · exact Or.inl (inv_mul_eq_one.mp u)
  · exact Or.inr (Or.inl (inv_mul_eq_one.mp u))
  · exact Or.inr (Or.inr (inv_mul_eq_one.mp u))

end LobsterProof
namespace LobsterProof

variable {X : Type} {m : X → X → X → X}

def LR (m : X → X → X → X) (o a x y : X) : Prop :=
  (D m o a x → D m o a y ∧ R m o x y) ∧
    (¬ D m o a x → ¬ D m o a y → R m o y x)

lemma linear (h : IsLobster m) (cons : ∀ x y z, m x y z = x ∨ m x y z = y ∨ m x y z = z)
    (o a : X) (ha : a ≠ o) : IsLinearMedian m := by
  classical
  have cmp : ∀ x y, (D m o a x ↔ D m o a y) → R m o x y ∨ R m o y x := by
    intro x y e
    by_cases ex : x = o
    · subst x
      exact Or.inl (botR h.1 o y)
    by_cases ey : y = o
    · subst y
      exact Or.inr (botR h.1 o x)
    rcases cons o x y with t | t | t
    · have n : ¬ D m o x y := fun w => w t
      by_cases p : D m o a x
      · exact False.elim (n (transD h (symD h.1 p) (e.mp p)))
      · have q : ¬ D m o a y := fun w => p (e.mpr w)
        have u := uniqueMed h.1 p q n
        rcases cons a x y with j | j | j
        · exact False.elim (ha (j.symm.trans u))
        · exact False.elim (ex (j.symm.trans u))
        · exact False.elim (ey (j.symm.trans u))
    · exact Or.inl t
    · exact Or.inr ((h.1.2.2.1 o y x).trans t)
  have rf : ∀ x, LR m o a x x := by
    intro x
    by_cases px : D m o a x <;> simp [LR, px, reflR h.1]
  have tr : ∀ x y z, LR m o a x y → LR m o a y z → LR m o a x z := by
    intro x y z xy yz
    by_cases px : D m o a x <;> by_cases py : D m o a y <;> by_cases pz : D m o a z <;>
      simp [LR, px, py, pz] at * <;> first | exact transR h.1 xy yz | exact transR h.1 yz xy
  have an : ∀ x y, LR m o a x y → LR m o a y x → x = y := by
    intro x y xy yx
    by_cases px : D m o a x <;> by_cases py : D m o a y <;>
      simp [LR, px, py] at * <;> first | exact antiR h.1 xy yx | exact antiR h.1 yx xy
  have tot : ∀ x y, LR m o a x y ∨ LR m o a y x := by
    intro x y
    by_cases px : D m o a x <;> by_cases py : D m o a y <;> simp [LR, px, py]
    · exact cmp x y (by simp [px, py])
    · exact cmp y x (by simp [px, py])
  have sorted : ∀ x y z, LR m o a x y → LR m o a y z → m x y z = y := by
    intro x y z xy yz
    have sep : ∀ u v, ¬ D m o a u → D m o a v → R m u o v :=
      fun u v nu pv => (between h.1).mp (fun d => nu (transD h pv (symD h.1 d)))
    by_cases px : D m o a x <;> by_cases py : D m o a y <;> by_cases pz : D m o a z <;>
      simp [LR, px, py, pz] at xy yz
    · exact chain h.1 xy yz
    · exact flipR h.1 (transR h.1 (flipR h.1 yz) (flipR h.1 (sep x z px pz)))
    · exact transR h.1 (flipR h.1 xy) (sep x z px pz)
    · exact flipR h.1 (chain h.1 yz xy)
  let L : LinearOrder X :=
    { le := LR m o a
      le_refl := rf
      le_trans := fun _ _ _ => tr _ _ _
      le_antisymm := fun _ _ => an _ _
      le_total := tot
      toDecidableLE := Classical.decRel _ }
  refine ⟨L, ?_⟩
  letI := L
  have s (x y z : X) (xy : x ≤ y) (yz : y ≤ z) : m x y z = y :=
    sorted x y z xy yz
  intro x y z
  rcases le_total x y with xy | yx
  · rcases le_total y z with yz | zy
    · simp [min_eq_left xy, min_eq_left (xy.trans yz), min_eq_left yz, max_eq_right xy, s x y z xy yz]
    · rcases le_total x z with xz | zx
      · simp [min_eq_left xy, min_eq_left xz, min_eq_right zy, max_eq_right xz,
          h.1.2.2.1 x y z, s x z y xz zy]
      · simp [min_eq_left xy, min_eq_right zx, min_eq_right zy, max_eq_left zx,
          h.1.2.1 x y z, s z x y zx xy]
  · rcases le_total x z with xz | zx
    · simp [min_eq_right yx, min_eq_left xz, min_eq_left (yx.trans xz), max_eq_right yx, max_eq_left yx,
        front h.1 x y z, s y x z yx xz]
    · rcases le_total y z with yz | zy
      · simp [min_eq_right yx, min_eq_right zx, min_eq_left yz, max_eq_right yz, max_eq_left yz,
          (h.1.2.1 x y z).trans (h.1.2.1 z x y), s y z x yz zx]
      · simp [min_eq_right yx, min_eq_right zx, min_eq_right zy, max_eq_left zy,
          rev h.1 x y z, s z y x zy yx]

end LobsterProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327635.main) := by
  rintro ⟨m, hm, hn, hi⟩
  apply hn
  exact LobsterProof.linear hm (LobsterProof.conservativeB hm hi) 1 (LobsterProof.gen 0)
    (fun e => LobsterProof.gen_sq_ne 0 (by rw [e, one_mul]))
