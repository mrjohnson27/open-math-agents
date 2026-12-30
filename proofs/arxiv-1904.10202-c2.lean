import OMAStatements.S_arxiv_1904_10202_c2

-- Credit: @pankajarm
-- The mathematics is due to Josef Rukavicka, Construction Of A Rich Word
-- Containing Given Two Factors, arXiv:1904.10202 (2019), especially Theorem
-- 4.12, Proposition 5.1 and Corollary 5.5. The shortening argument follows
-- the paper with the adaptation in worker h's plan of 30 December 2026:
-- minimize allowing either orientation, and count distinct short palindromes.
-- We bound the length of the palindromic closure directly, accounting for
-- the standard steps after the final flex in the length of that closure.
-- The bound on distinct palindromes is due to Droubay, Justin and Pirillo
-- (2001), and the prefix criterion to Glen, Justin, Widmer and Zamboni (2009).
-- @marcusbuffett submitted the parent statement and proof (PRs 92173 and
-- 92192, 29 November 2026). @leyanpan and @Oceanswave submitted duplicate
-- parent proofs (PRs 130232 and 131684, 30 November 2026). The review by
-- @jswiergo (issue 127229, 30 November 2026) identified the missing question.
-- DeepMind's PaperLib, Combinatorics/Words/Palindrome.lean,
-- palSubwordCount_le_length (4 December 2026), also proves the count bound.
-- Only this Lean proof is claimed here.

namespace OMA.S_arxiv_1904_10202_c2

open List
variable {A : Type} [DecidableEq A]

-- The suffix invariants for shortening.
variable {p q w u v f g a b c : List A} {x y : A}

abbrev Pal (p : List A) : Prop := p.reverse = p

def EndPal (w p : List A) : Prop := Pal p ∧ p <:+ w

def Long (w p : List A) : Prop :=
  EndPal w p ∧ ∀ q, EndPal w q → q.length ≤ p.length

def Fresh (w p : List A) : Prop :=
  ∀ a b, w = a ++ p ++ b → b = []

lemma memFactors : p ∈ factors w ↔ p <:+: w := by
  simp only [factors, mem_toFinset, mem_flatMap, mem_tails, mem_inits, infix_iff_prefix_suffix, and_comm]

lemma memPal : p ∈ palFactors w ↔ p <:+: w ∧ Pal p := by
  rw [palFactors, Finset.mem_filter, memFactors]

lemma back (h : Pal p) (e : p <:+ w) (hw : Pal w) : p <+: w := by
  unfold Pal at h hw
  simpa only [h, hw] using e.reverse

lemma suffixSame (h : p <:+ w) (e : q <:+ w) (l : p.length = q.length) : p = q :=
  (suffix_of_suffix_length_le h e l.le).eq_of_length l

lemma lastSplit (h : w ≠ []) : ∃ f x, w = f ++ [x] := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton f x => exact ⟨f, x, rfl⟩

lemma splitLast (h : p <:+: f ++ [x]) : p <:+: f ∨ p <:+ f ++ [x] := by
  obtain ⟨a,b,e⟩ := h
  by_cases hb : b = []
  · exact Or.inr ⟨a, by simpa [hb] using e⟩
  obtain ⟨c,y,rfl⟩ := lastSplit hb
  rw [← append_assoc] at e
  exact Or.inl ⟨a,c,append_inj_left' e rfl⟩

lemma freshStep : Fresh (f ++ [x]) p ↔ ¬ p <:+: f := by
  constructor
  · rintro h ⟨a,b,e⟩
    have := h a (b ++ [x]) (by rw [← append_assoc,e])
    simp at this
  · intro h a b e
    by_contra hb
    obtain ⟨c,y,rfl⟩ := lastSplit hb
    rw [← append_assoc] at e
    exact h ⟨a,c,append_inj_left' e.symm rfl⟩

lemma hasLong (w : List A) : ∃ p, Long w p := by
  let s := (palFactors w).filter (fun p => p <:+ w)
  have ne : s.Nonempty := ⟨[], Finset.mem_filter.mpr
    ⟨memPal.mpr ⟨nil_infix,rfl⟩,nil_suffix⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image s List.length ne
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
  exact ⟨p,⟨(memPal.mp hp).2,hs⟩,fun q h =>
    hm q (Finset.mem_filter.mpr ⟨memPal.mpr ⟨h.2.isInfix,h.1⟩,h.2⟩)⟩

lemma Long.unique (h : Long w p) (h' : Long w q) : p = q :=
  suffixSame h.1.2 h'.1.2 (le_antisymm (h'.2 p h.1) (h.2 q h'.1))

lemma freshLong (h : EndPal w p) (hf : Fresh w p) : Long w p := by
  refine ⟨h,fun q hq => ?_⟩
  by_contra! hl
  have hp := back h.1 (suffix_of_suffix_length_le h.2 hq.2 hl.le) hq.1
  obtain ⟨b,rfl⟩ := hp
  obtain ⟨a,e⟩ := hq.2
  have := hf a b (by rw [append_assoc,e])
  simp [this] at hl

lemma addPal (h : Long (f ++ [x]) p) :
    palFactors (f ++ [x]) = insert p (palFactors f) := by
  ext q
  rw [Finset.mem_insert,memPal,memPal]
  constructor
  · rintro ⟨hq,hpal⟩
    rcases splitLast hq with hq|hq
    · exact Or.inr ⟨hq,hpal⟩
    have le := h.2 q ⟨hpal,hq⟩
    rcases le.eq_or_lt with he|hl
    · exact Or.inl (suffixSame hq h.1.2 he)
    have hp := back hpal (suffix_of_suffix_length_le hq h.1.2 le) h.1.1
    obtain ⟨b,rfl⟩ := hp
    obtain ⟨a,e⟩ := h.1.2
    have hb : b ≠ [] := by intro he; simp [he] at hl
    obtain ⟨c,y,rfl⟩ := lastSplit hb
    simp only [← append_assoc] at e
    exact Or.inr ⟨⟨a,c,append_inj_left' e rfl⟩,hpal⟩
  · rintro (rfl|⟨hq,hpal⟩)
    · exact ⟨h.1.2.isInfix,h.1.1⟩
    · exact ⟨infix_append_of_infix_left hq,hpal⟩

lemma palEmpty : palFactors ([] : List A) = {[]} := by
  ext p
  rw [memPal, Finset.mem_singleton]
  constructor
  · exact fun h => sublist_nil.mp h.1.sublist
  · rintro rfl; exact ⟨nil_infix,rfl⟩

lemma palCount (w : List A) : (palFactors w).card ≤ w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [palEmpty]
  | append_singleton f x ih =>
    obtain ⟨p,h⟩ := hasLong (f ++ [x])
    rw [addPal h,length_append,length_singleton]
    have := Finset.card_insert_le p (palFactors f)
    omega

lemma richStep (h : Long (f ++ [x]) p) :
    rich (f ++ [x]) ↔ rich f ∧ Fresh (f ++ [x]) p := by
  rw [rich, addPal h, length_append, length_singleton, rich, freshStep]
  by_cases he : p <:+: f
  · rw [Finset.insert_eq_of_mem (memPal.mpr ⟨he,h.1.1⟩)]
    have := palCount f
    simp [he]
    omega
  · rw [Finset.card_insert_of_notMem (fun hm => he (memPal.mp hm).1)]
    simp [he]

lemma extendRich (hf : rich f) (hp : EndPal (f ++ [x]) p) (hn : ¬p <:+: f) :
    rich (f ++ [x]) :=
  (richStep (freshLong hp (freshStep.mpr hn))).mpr ⟨hf,freshStep.mpr hn⟩

lemma richPrefix (hw : rich w) (h : f <+: w) : rich f := by
  induction w using List.reverseRecOn with
  | nil => rwa [h.eq_of_length_le (by simp)]
  | append_singleton v x ih =>
    by_cases he : f = v ++ [x]
    · exact he.symm ▸ hw
    obtain ⟨p,hp⟩ := hasLong (v ++ [x])
    exact ih ((richStep hp).mp hw).1 (prefix_of_prefix_length_le h (prefix_append v [x])
      (by have := h.length_le; simp only [length_append,length_singleton] at this
          by_contra! hl
          exact he (h.eq_of_length (by simp; omega))))

lemma richFresh (hw : rich w) (h : Long w p) (hne : w ≠ []) : Fresh w p := by
  obtain ⟨f,x,rfl⟩ := lastSplit hne
  exact ((richStep h).mp hw).2

lemma richReverse (hw : rich w) : rich w.reverse := by
  have eq : palFactors w.reverse = palFactors w := by
    ext p
    rw [memPal,memPal]
    constructor <;> rintro ⟨hp,he⟩ <;> exact ⟨by unfold Pal at he; simpa only [he,reverse_reverse] using hp.reverse,he⟩
  simpa [rich, eq] using hw

lemma richFactor (hw : rich w) (h : p <:+: w) : rich p := by
  obtain ⟨g,hp,hg⟩ := infix_iff_prefix_suffix.mp h
  apply richPrefix _ hp
  simpa using richReverse (richPrefix (richReverse hw) hg.reverse)

lemma prefixTest : rich w ↔ ∀ f, f <+: w → f ≠ [] → ∀ p, Long f p → Fresh f p := by
  refine ⟨fun hw _ hf hn _ hp => richFresh (richPrefix hw hf) hp hn, ?_⟩
  induction w using List.reverseRecOn with
  | nil => simp [rich, palEmpty]
  | append_singleton f x ih =>
    intro h
    obtain ⟨p,hp⟩ := hasLong (f ++ [x])
    exact (richStep hp).mpr ⟨ih (fun g hg => h g (hg.trans (prefix_append f [x]))),
      h _ (prefix_refl _) (by simp) p hp⟩

-- Proper palindromic suffixes and standard extensions.
def Proper (f p : List A) : Prop := EndPal f p ∧ p.length < f.length

def Best (f p : List A) : Prop :=
  Proper f p ∧ ∀ q, Proper f q → q.length ≤ p.length

lemma hasBest (h : 2 ≤ f.length) : ∃ p, Best f p := by
  obtain ⟨g,x,rfl⟩ := lastSplit (show f ≠ [] by intro e; simp [e] at h)
  let s := (palFactors (g ++ [x])).filter (fun p => p <:+ g ++ [x] ∧ p.length < (g ++ [x]).length)
  have ne : s.Nonempty := ⟨[x], Finset.mem_filter.mpr
    ⟨memPal.mpr ⟨(suffix_append g [x]).isInfix,rfl⟩,suffix_append _ _,by simp only [length_append,length_singleton] at h ⊢; omega⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image s List.length ne
  obtain ⟨hp,hs,hl⟩ := Finset.mem_filter.mp hp
  exact ⟨p,⟨⟨(memPal.mp hp).2,hs⟩,hl⟩,fun q hq =>
    hm q (Finset.mem_filter.mpr ⟨memPal.mpr ⟨hq.1.2.isInfix,hq.1.1⟩,hq.1.2,hq.2⟩)⟩

lemma Best.unique (hp : Best f p) (hq : Best f q) : p = q :=
  suffixSame hp.1.1.2 hq.1.1.2 (le_antisymm (hq.2 _ hp.1) (hp.2 _ hq.1))

lemma longBest (hp : Long f p) (hn : ¬Pal f) : Best f p := by
  refine ⟨⟨hp.1,lt_of_le_of_ne hp.1.2.length_le ?_⟩,fun q h => hp.2 q h.1⟩
  intro e
  apply hn
  rw [← hp.1.2.eq_of_length e]
  exact hp.1.1

lemma Best.split (hp : Best f p) : ∃ a x, f = a ++ [x] ++ p := by
  obtain ⟨g,e⟩ := hp.1.1.2
  have hn : g ≠ [] := by
    have := hp.1.2
    intro he
    simp [← e,he] at this
  obtain ⟨a,x,rfl⟩ := lastSplit hn
  exact ⟨a,x,e.symm⟩

lemma Best.pos (hp : Best f p) (hn : 2 ≤ f.length) : 0 < p.length := by
  obtain ⟨g,x,rfl⟩ := lastSplit (show f ≠ [] by intro e; simp [e] at hn)
  exact hp.2 [x] ⟨⟨rfl,suffix_append _ _⟩,by simp only [length_append,length_singleton] at hn ⊢; omega⟩

-- A shortest suffix returning to p is palindromic, even for overlapping copies.
lemma returnPal (hw : rich w) (hp : Pal p) (hs : p <:+ w)
    (h : ∃ g, g <:+ w ∧ p <+: g ∧ p.length < g.length) :
    ∃ g, g <:+ w ∧ Pal g ∧ p.length < g.length ∧
      (∀ q, q <:+ w → p <+: q → p.length < q.length → g.length ≤ q.length) := by
  let s := w.tails.toFinset.filter (fun g => p <+: g ∧ p.length < g.length)
  have mem : ∀ g, g ∈ s ↔ g <:+ w ∧ p <+: g ∧ p.length < g.length := by
    intro g
    simp only [s, Finset.mem_filter, mem_toFinset, mem_tails]
  obtain ⟨g,hg,hm⟩ := Finset.exists_min_image s List.length (by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(mem _).mpr hg⟩)
  obtain ⟨hg,hp',hl⟩ := (mem _).mp hg
  have least : ∀ q, q <:+ w → p <+: q → p.length < q.length → g.length ≤ q.length :=
    fun q hq hq' hq'' => hm q ((mem _).mpr ⟨hq,hq',hq''⟩)
  refine ⟨g,hg,?_,hl,least⟩
  have hs' := suffix_of_suffix_length_le hs hg hl.le
  obtain ⟨q,hq⟩ := hasLong g
  have fl := richFresh (richFactor hw hg.isInfix) hq (by intro e; simp [e] at hl)
  have lt : p.length < q.length := by
    have le := hq.2 p ⟨hp,hs'⟩
    by_contra! hn
    have he := suffixSame hs' hq.1.2 (le_antisymm le hn)
    subst q
    obtain ⟨b,e⟩ := hp'
    have := fl [] b (by simpa using e.symm)
    simp [← e,this] at hl
  have hq' := back hp (suffix_of_suffix_length_le hs' hq.1.2 lt.le) hq.1.1
  rw [← hq.1.2.eq_of_length_le (least q (hq.1.2.trans hg) hq' lt)]
  exact hq.1.1

lemma noInside (hf : rich f) (hp : Best f p) (ha : a ≠ []) (hb : b ≠ [])
    (he : f = a ++ p ++ b) : False := by
  have h : p ++ b <:+ f ∧ p <+: p ++ b ∧ p.length < (p ++ b).length :=
    ⟨⟨a,by rw [← append_assoc,he]⟩,prefix_append _ _,by simp; exact length_pos_iff.mpr hb⟩
  obtain ⟨g,hg,hpal,hl,hm⟩ := returnPal hf hp.1.1.1 hp.1.1.2 ⟨_,h⟩
  have le := hm (p ++ b) h.1 h.2.1 h.2.2
  have ha' := length_pos_iff.mpr ha
  have lt : g.length < f.length := by rw [he]; simp only [length_append] at *; omega
  exact (hp.2 g ⟨⟨hpal,hg⟩,lt⟩).not_gt hl

def Wrap (x : A) (p : List A) : List A := [x] ++ p ++ [x]

lemma palWrap (hp : Pal p) : Pal (Wrap x p) := by
  simp [Pal,Wrap,hp]

lemma wrapEnd (he : [x] ++ p <:+ f) (hp : Pal p) : EndPal (f ++ [x]) (Wrap x p) :=
  ⟨palWrap hp,suffix_append_self_iff.mpr he⟩

lemma unwrap (hq : EndPal (f ++ [x]) q) (hl : 1 < q.length) :
    ∃ p, q = Wrap x p ∧ Proper f p ∧ [x] ++ p <:+ f := by
  have hs := suffix_of_suffix_length_le (suffix_append f [x]) hq.2 (by simp; omega)
  have hb := back (show Pal [x] from rfl) hs hq.1
  obtain ⟨a,e⟩ := hs
  obtain ⟨b,e'⟩ := hb
  have hn : b ≠ [] := by intro he; simp [← e',he] at hl
  obtain ⟨p,y,rfl⟩ := lastSplit hn
  rw [← append_assoc] at e'
  obtain ⟨_,ey⟩ := append_inj' (e'.trans e.symm) rfl
  have : y = x := by simpa using ey
  subst y
  have eq : q = Wrap x p := e'.symm
  have hp : Pal p := by
    have h := hq.1
    rw [eq] at h
    simpa [Pal,Wrap,append_assoc] using h
  have ha := suffix_append_self_iff.mp (show [x] ++ p ++ [x] <:+ f ++ [x] by rw [e']; exact hq.2)
  refine ⟨p,eq,⟨⟨hp,(suffix_append [x] p).trans ha⟩,?_⟩,ha⟩
  have := ha.length_le
  simp at this
  omega

def Standard (f : List A) (x : A) : Prop :=
  ∃ p, Best f p ∧ [x] ++ p <:+ f

lemma standardLong (hp : Best f p) (hs : [x] ++ p <:+ f) : Long (f ++ [x]) (Wrap x p) := by
  refine ⟨wrapEnd hs hp.1.1.1,fun q hq => ?_⟩
  by_cases hl : 1 < q.length
  · obtain ⟨s,rfl,hs',_⟩ := unwrap hq hl
    have := hp.2 s hs'
    simp [Wrap]
    omega
  · simp [Wrap]; omega

lemma flexLength (hp : Best f p) (hn : ¬Standard f x) (hq : Long (f ++ [x]) q) :
    q.length ≤ p.length + 1 := by
  by_cases hl : 1 < q.length
  · obtain ⟨s,rfl,hs,he⟩ := unwrap hq.1 hl
    have h := hp.2 s hs
    have ne : s.length ≠ p.length := by
      intro e
      have := suffixSame hs.1.2 hp.1.1.2 e
      exact hn ⟨p,hp,this ▸ he⟩
    simp [Wrap]
    omega
  · omega

lemma noWrap (hf : rich f) (hp : Best f p) : ¬ Wrap x p <:+: f := by
  rintro ⟨a,b,e⟩
  exact noInside hf hp (a := a ++ [x]) (b := [x] ++ b) (by simp) (by simp)
    (by simpa [Wrap,append_assoc] using e.symm)

lemma standardRich (hf : rich f) (hp : Best f p) (hs : [x] ++ p <:+ f) :
    rich (f ++ [x]) :=
  extendRich hf (wrapEnd hs hp.1.1.1) (noWrap hf hp)

-- New palindromes, and why the missing mirror cannot occur later.
def FlexAt (f : List A) (x : A) : Prop := 2 ≤ f.length ∧ ¬Standard f x

def Flexed (w p : List A) : Prop :=
  ∃ f x, f ++ [x] <+: w ∧ FlexAt f x ∧ Long (f ++ [x]) p

lemma firstHit (h : p <:+: w) (hn : p ≠ []) :
    ∃ f x, f ++ [x] <+: w ∧ p <:+ f ++ [x] ∧ ¬p <:+: f := by
  induction w using List.reverseRecOn with
  | nil => exact (hn (sublist_nil.mp h.sublist)).elim
  | append_singleton f x ih =>
    by_cases he : p <:+: f
    · obtain ⟨g,y,hg,hp,hg'⟩ := ih he
      exact ⟨g,y,hg.trans (prefix_append _ _),hp,hg'⟩
    exact ⟨f,x,prefix_refl _, (splitLast h).resolve_left he,he⟩

lemma firstUnique (hp : p <:+ f ++ [x]) (hn : ¬p <:+: f)
    (hq : p <:+ g ++ [y]) (hn' : ¬p <:+: g)
    (hf : f ++ [x] <+: w) (hg : g ++ [y] <+: w) : f ++ [x] = g ++ [y] := by
  rcases prefix_or_prefix_of_prefix hf hg with he|he
  · by_contra hne
    have lt := lt_of_le_of_ne he.length_le (fun e => hne (he.eq_of_length e))
    exact hn' (hp.isInfix.trans (prefix_of_prefix_length_le he (prefix_append g [y])
      (by simp only [length_append,length_singleton] at lt ⊢; omega)).isInfix)
  · by_contra hne
    have lt := lt_of_le_of_ne he.length_le (fun e => hne (he.eq_of_length e).symm)
    exact hn (hq.isInfix.trans (prefix_of_prefix_length_le he (prefix_append f [x])
      (by simp only [length_append,length_singleton] at lt ⊢; omega)).isInfix)

lemma forbidden (hw : rich w) (hp : Pal p) (hn : 0 < p.length)
    (ha : (a ++ [x] ++ p ++ [y]) <+: w) (hb : ¬Wrap x p <:+: a ++ [x] ++ p ++ [y])
    (hc : Wrap x p <:+: w) : Flexed w (Wrap x p) := by
  obtain ⟨g,z,hg,hs,hg'⟩ := firstHit hc (by simp [Wrap])
  have hl : Long (g ++ [z]) (Wrap x p) := freshLong ⟨palWrap hp,hs⟩ (freshStep.mpr hg')
  have hzx : x = z := by
    have hx := (suffix_append ([x] ++ p) [x]).trans hs
    exact (singleton_suffix_append_singleton_iff.mp hx)
  subst z
  have hpre : a ++ [x] ++ p ++ [y] <+: g := by
    have le : (a ++ [x] ++ p ++ [y]).length < (g ++ [x]).length := by
      by_contra! h
      exact hb (hs.isInfix.trans (prefix_of_prefix_length_le hg ha h).isInfix)
    exact prefix_of_prefix_length_le ha ((prefix_append g [x]).trans hg) (by simp only [length_append,length_singleton] at le ⊢; omega)
  have he : [x] ++ p <:+ g := suffix_append_self_iff.mp hs
  have hlen := he.length_le
  simp only [length_append,length_singleton] at hlen
  refine ⟨g,x,hg,⟨by omega,?_⟩,hl⟩
  rintro ⟨q,hq,hsq⟩
  have eq := hl.unique (standardLong hq hsq)
  have hqp : p = q := by
    simpa [Wrap,append_assoc] using eq
  subst q
  obtain ⟨b,e⟩ := hpre
  exact noInside (richPrefix hw ((prefix_append g [x]).trans hg)) hq
    (a := a ++ [x]) (b := [y] ++ b) (by simp) (by simp) (by rw [← append_assoc,e])

-- If a standard extension would introduce a forbidden factor, all the
-- subsequent new palindromes of the reflected extension contain it.
lemma reflectRun {d : List A} (hf : rich f) (hp : Best f p) (he : d ++ p <:+ f)
    (h : d ≠ []) :
    rich (f ++ d.reverse) ∧ Long (f ++ d.reverse) (d ++ p ++ d.reverse) ∧
      (∃ x, [x] ++ p <:+ f ∧ Wrap x p <:+: d ++ p ++ d.reverse) ∧
      ∀ q, q ∈ palFactors (f ++ d.reverse) → q ∈ palFactors f ∨
        ∃ x, [x] ++ p <:+ f ∧ Wrap x p <:+: q := by
  induction d with
  | nil => contradiction
  | cons x d ih =>
    have hs : d ++ p <:+ f := (suffix_cons x _).trans he
    have eq : (x :: d) ++ p ++ (x :: d).reverse = Wrap x (d ++ p ++ d.reverse) := by
      simp [Wrap,append_assoc]
    rw [eq,reverse_cons,← append_assoc]
    cases d with
    | nil =>
      simp only [nil_append,reverse_nil,append_nil] at *
      have hl := standardLong hp he
      refine ⟨standardRich hf hp he,hl,⟨x,he,(suffix_refl _).isInfix⟩,fun q hq => ?_⟩
      rw [addPal hl,Finset.mem_insert] at hq
      rcases hq with rfl|hq
      · exact Or.inr ⟨x,he,(suffix_refl _).isInfix⟩
      · exact Or.inl hq
    | cons y d =>
      obtain ⟨hr,hl,⟨z,hz,hw⟩,hi⟩ := ih hs (by simp)
      have hn : ¬Pal (f ++ (y :: d).reverse) := by
        intro hpal
        have le := hl.2 _ ⟨hpal,suffix_refl _⟩
        have hle := he.length_le
        simp [length_append] at le hle
        omega
      have hbest := longBest hl hn
      have hh : [x] ++ ((y :: d) ++ p ++ (y :: d).reverse) <:+ f ++ (y :: d).reverse :=
        suffix_append_self_iff.mpr he
      have hlong := standardLong hbest hh
      have hsub : Wrap z p <:+: Wrap x ((y :: d) ++ p ++ (y :: d).reverse) :=
        hw.trans (infix_append [x] _ [x])
      refine ⟨standardRich hr hbest hh,hlong,⟨z,hz,hsub⟩,fun q hq => ?_⟩
      rw [addPal hlong,Finset.mem_insert] at hq
      rcases hq with rfl|hq
      · exact Or.inr ⟨z,hz,hsub⟩
      · exact hi _ hq

-- Transport the last segment, preserving the longest suffix after its first letter.
def Covered (w f u : List A) : Prop :=
  ∀ q, Pal q → q <:+: w → q <:+: u → q <:+: f

lemma transfer {s t : List A} (hc : Covered w f u) (hu : s <:+ u) (hf : s <:+ f)
    (hp : Pal p) (hpw : p <:+: w) (hl : p.length ≤ s.length + 1)
    (he : p <:+: u ++ t) : p <:+: f ++ t := by
  rcases infix_append_iff_ne_nil.mp he with h|h|⟨l,r,_,hr,rfl,hlu,hrt⟩
  · exact infix_append_of_infix_left (hc _ hp hpw h)
  · exact infix_append_of_infix_right h
  have hn := length_pos_iff.mpr hr
  simp only [length_append] at hl
  exact infix_append_iff.mpr (Or.inr (Or.inr ⟨l,r,rfl,
    (suffix_of_suffix_length_le hlu hu (by omega)).trans hf,hrt⟩))

lemma wrapFresh (h : Fresh f p) : ¬Wrap x p <:+: f := by
  rintro ⟨a,b,e⟩
  have := h (a ++ [x]) ([x] ++ b) (by simpa [Wrap,append_assoc] using e.symm)
  simp at this

lemma addSuffix (h : p <:+ w) (a : List A) : p ++ a <:+ w ++ a :=
  suffix_append_self_iff.mpr h

lemma addPrefix (h : p <+: w) (a : List A) : a ++ p <+: a ++ w :=
  prefix_self_append_iff.mpr h

lemma stdIdentify (hp : Best f p) (h : Standard f x) : [x] ++ p <:+ f := by
  obtain ⟨q,hq,he⟩ := h
  rw [hp.unique hq]
  exact he

lemma stepRest {s t : List A} (hw : rich w) (hf : f ++ t ++ [x] <+: w)
    (hc : Covered w f u) (hu : s <:+ u) (hs : s <:+ f)
    (hr : rich (u ++ t)) (hn : 2 ≤ (f ++ t).length)
    (hpal : ¬Pal (f ++ t))
    (hm : ∀ q, Flexed w q → q.length ≤ s.length + 1)
    (hprev : Standard (f ++ t) x →
      ∃ p, Long (f ++ t) p ∧ Long (u ++ t) p ∧ p.length ≤ (s ++ t).length)
    (hbound : ∀ q, EndPal (f ++ t ++ [x]) q → q.length ≤ (s ++ t ++ [x]).length + 1 →
      q.length ≤ (s ++ t ++ [x]).length) :
    rich (u ++ t ++ [x]) ∧ ∃ q, Long (f ++ t ++ [x]) q ∧
      Long (u ++ t ++ [x]) q ∧ q.length ≤ (s ++ t ++ [x]).length := by
  have hfr := richPrefix hw hf
  have hstep : ∃ q, Long (f ++ t ++ [x]) q ∧ q.length ≤ (s ++ t ++ [x]).length ∧
      ¬q <:+: u ++ t := by
    by_cases h : Standard (f ++ t) x
    · obtain ⟨p,hp,hp',hl⟩ := hprev h
      have hb := longBest hp hpal
      have hq := standardLong hb (stdIdentify hb h)
      refine ⟨_,hq,hbound _ hq.1 (by simp only [Wrap,length_append,length_singleton] at hl ⊢; omega),?_⟩
      exact wrapFresh (richFresh hr hp' (by
        have pos : 0 < p.length := hb.pos hn
        intro he
        have le := hp'.1.2.length_le
        rw [he,length_nil] at le
        omega))
    · obtain ⟨q,hq⟩ := hasLong (f ++ t ++ [x])
      have hl := hm q ⟨f ++ t,x,hf,⟨hn,h⟩,hq⟩
      refine ⟨q,hq,by simp; omega,fun he => ?_⟩
      exact (freshStep.mp ((richStep hq).mp hfr).2)
        (transfer hc hu hs hq.1.1 (hq.1.2.isInfix.trans hf.isInfix) hl he)
  obtain ⟨q,hq,hl,hno⟩ := hstep
  have he : EndPal (u ++ t ++ [x]) q :=
    ⟨hq.1.1,(suffix_of_suffix_length_le hq.1.2 (addSuffix (addSuffix hs t) [x]) hl).trans
      (addSuffix (addSuffix hu t) [x])⟩
  exact ⟨extendRich hr he hno,q,hq,freshLong he (freshStep.mpr hno),hl⟩

-- The shared suffix begins one letter after the last occurrence of r.
lemma restore {s t r : List A} {z : A} (hw : rich w) (hf : f ++ t <+: w)
    (hc : Covered w f u) (hu : s <:+ u) (hs : s <:+ f) (hr : rich u)
    (hn : 2 ≤ s.length)
    (hm : ∀ q, Flexed w q → q.length ≤ s.length + 1)
    (hpal : ∀ p, p <+: t → ¬Pal (f ++ p))
    (hlast : ∀ p x, p ++ [x] <+: t → ¬r <:+ f ++ p ++ [x])
    (hstart : ∀ x, [x] <+: t → ¬Standard f x)
    (he : Pal r) (hshared : z :: s <:+ f) (hfirst : r <+: z :: s) :
    rich (u ++ t) ∧ (t ≠ [] → ∃ q, Long (f ++ t) q ∧
      Long (u ++ t) q ∧ q.length ≤ (s ++ t).length) := by
  induction t using List.reverseRecOn with
  | nil => simp [hr]
  | append_singleton p x ih =>
    have hf' : f ++ p ++ [x] <+: w := by simpa [append_assoc] using hf
    have hp := prefix_append p [x]
    obtain ⟨hr',hprev⟩ := ih ((addPrefix hp f).trans hf)
      (fun q h => hpal q (h.trans hp)) (fun q y h => hlast q y (h.trans hp))
      (fun y h => hstart y (h.trans hp))
    simp only [← append_assoc]
    obtain ⟨hr'',hnext⟩ := stepRest hw hf' hc hu hs hr'
      (by have := hs.length_le; simp; omega) (hpal p hp) hm
      (fun h => hprev (by
        intro e
        subst p
        exact hstart x (prefix_refl _) (by simpa using h))) (by
        intro q hq hle
        by_contra! hlt
        have ha := addSuffix (addSuffix hshared p) [x]
        have le := suffixSame hq.2 ha (by simp only [length_append,length_cons,length_singleton] at *; omega)
        have hpr : r <+: q := by rw [le]; exact prefix_append_of_prefix (prefix_append_of_prefix hfirst)
        have hrev := hpr.reverse
        rw [he,hq.1] at hrev
        exact hlast p x (prefix_refl _) (hrev.trans hq.2))
    exact ⟨hr'',fun _ => hnext⟩

-- Write the word up to its last occurrence of r, then follow standard steps.
lemma lastHit (hr : p <:+: w) :
    ∃ a b, w = a ++ p ++ b ∧ ∀ c d, p ++ b = c ++ p ++ d → c = [] := by
  classical
  let s := w.inits.toFinset.filter (fun a => ∃ b, w = a ++ p ++ b)
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image s List.length (by
    obtain ⟨a,b,e⟩ := hr
    exact ⟨a,Finset.mem_filter.mpr ⟨mem_toFinset.mpr ((mem_inits _ _).mpr
      ⟨p ++ b,by rw [← append_assoc,e]⟩),b,e.symm⟩⟩)
  obtain ⟨b,e⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨a,b,e,fun c d h => ?_⟩
  have he : w = a ++ c ++ p ++ d := by rw [e,append_assoc a p,h]; simp [append_assoc]
  have le := hm (a ++ c) (Finset.mem_filter.mpr ⟨mem_toFinset.mpr ((mem_inits _ _).mpr
    ⟨p ++ d,by rw [← append_assoc,he]⟩),d,he⟩)
  simpa using le

lemma runToEnd {t : List A} (hf : Long f p)
    (hn : ∀ g, g <+: t → ¬Pal (f ++ g)) :
    ∃ z v, t = z ++ v ∧ Long (f ++ z) (z.reverse ++ p ++ z) ∧
      ∀ x, [x] <+: v → ¬Standard (f ++ z) x := by
  induction t generalizing f p with
  | nil =>
    exact ⟨[],[],rfl,by simpa using hf,fun x h => by simp at h⟩
  | cons x t ih =>
    by_cases hs : Standard f x
    · have hb := longBest hf (by simpa using hn [] nil_prefix)
      have hnext := standardLong hb (stdIdentify hb hs)
      obtain ⟨z,v,e,hl,hstop⟩ := ih hnext (fun g hg => by
        simpa [append_assoc] using hn (x :: g) (addPrefix hg [x]))
      refine ⟨x :: z,v,by rw [e]; rfl,?_,?_⟩
      · simpa [Wrap,append_assoc] using hl
      · simpa [append_assoc] using hstop
    · exact ⟨[],x :: t,rfl,by simpa using hf,fun y hy => by
        have eq := singleton_prefix_cons_iff.mp hy
        subst y
        simpa using hs⟩

lemma earlierReturn {z : List A} (hw : rich (f ++ [x])) (hp : Pal p)
    (hs : p <:+ f ++ [x]) (hprev : p <:+: f) (hz : z.reverse ++ p <:+ f ++ [x])
    (hlast : ∀ a b, p ++ z = a ++ p ++ b → a = []) :
    ∃ u, u <+: f ++ [x] ∧ u.length < (f ++ [x]).length ∧ p ++ z <:+ u := by
  obtain ⟨a,b,e⟩ := hprev
  have h : ∃ g, g <:+ f ++ [x] ∧ p <+: g ∧ p.length < g.length :=
    ⟨p ++ b ++ [x],⟨a,by simp only [← append_assoc,e]⟩,prefix_append_of_prefix (prefix_append _ _),
      by simp⟩
  obtain ⟨g,hg,he,hl,_⟩ := returnPal hw hp hs h
  have lt : (z.reverse ++ p).length < g.length := by
    by_contra! le
    have hsub := suffix_of_suffix_length_le hg hz le
    have hpre : g <+: p ++ z := by simpa [he,hp] using hsub.reverse
    obtain ⟨c,hc⟩ := hpre
    obtain ⟨d,hd⟩ := suffix_of_suffix_length_le hs hg hl.le
    have := hlast d c (by rw [← hc,hd])
    simp [this] at hd
    simp [← hd] at hl
  have hsub := suffix_of_suffix_length_le hz hg lt.le
  have hpre : p ++ z <+: g := by simpa [he,hp] using hsub.reverse
  obtain ⟨c,hc⟩ := hpre
  obtain ⟨a,ha⟩ := hg
  refine ⟨a ++ (p ++ z),⟨c,by rw [append_assoc,hc,ha]⟩,?_,suffix_append _ _⟩
  rw [← ha]
  simp only [length_append,length_reverse] at lt ⊢
  omega

lemma replaceFirst {d : List A} (hw : rich w) (hf : f ++ [y] <+: w)
    (hr : Flexed w p) (hm : ∀ q, Flexed w q → q.length ≤ p.length)
    (hp : p <:+ f ++ [y]) (hn : ¬p <:+: f)
    (hd : d.reverse <:+ f) (hsize : p.length ≤ d.length + 1)
    :
    ∃ u, rich u ∧ d <:+ u ∧ u.length < (f ++ [y]).length + (d.length + 1 - p.length) ∧
      (f <+: u ∨ u <+: f) ∧ Covered w f u := by
  have hrf := richPrefix hw ((prefix_append f [y]).trans hf)
  obtain ⟨g,x,hg,hflex,hl⟩ := hr
  have eq := firstUnique hl.1.2 (freshStep.mp ((richStep hl).mp (richPrefix hw hg)).2)
    hp hn hg hf
  obtain ⟨eg,hxy⟩ := append_inj' eq (by simp)
  subst g
  have : x = y := by simpa using hxy
  subst x
  obtain ⟨q,hq⟩ := hasBest hflex.1
  have he := flexLength hq hflex.2 hl
  by_cases hle : d.length ≤ q.length
  · have hsub := suffix_of_suffix_length_le hd hq.1.1.2 (by simpa using hle)
    have hpre : d <+: q := by simpa [hq.1.1.1] using hsub.reverse
    obtain ⟨a,ha⟩ := hq.1.1.2
    have huf : a ++ d <+: f := by rw [← ha]; exact addPrefix hpre _
    exact ⟨_,richPrefix hrf huf,suffix_append _ _,by
        have := huf.length_le; simp only [length_append,length_singleton] at this ⊢; omega,
      Or.inr huf,fun _ _ _ hi => hi.trans huf.isInfix⟩
  have hsub := suffix_of_suffix_length_le hq.1.1.2 hd (by simp; omega)
  obtain ⟨b,hb⟩ := hsub
  have hbn : b ≠ [] := by intro e; simp [e] at hb; rw [hb,length_reverse] at hle; exact hle le_rfl
  have hbs : b ++ q <:+ f := by rw [hb]; exact hd
  obtain ⟨hrich,_,_,hnew⟩ := reflectRun hrf hq hbs hbn
  refine ⟨f ++ b.reverse,hrich,?_,?_,Or.inl (prefix_append _ _),?_⟩
  · have hs := addSuffix hbs b.reverse
    have ed : d = q ++ b.reverse := by
      simpa [hq.1.1.1] using congrArg List.reverse hb.symm
    rw [ed]
    rw [append_assoc b q] at hs
    exact (suffix_append b _).trans hs
  · have le := congrArg List.length hb
    simp only [length_append,length_reverse,length_singleton] at le ⊢
    omega
  · intro v hv hvw hvi
    rcases hnew v (memPal.mpr ⟨hvi,hv⟩) with h|⟨x,hx,hx'⟩
    · exact (memPal.mp h).1
    have hn' : ¬ Wrap x q <:+: f ++ [y] := by
      intro he'
      rcases splitLast he' with hi|hi
      · exact noWrap hrf hq hi
      · have eq' := (suffix_append ([x] ++ q) [x]).trans hi
        have := singleton_suffix_append_singleton_iff.mp eq'
        subst x
        exact hflex.2 ⟨_,hq,hx⟩
    obtain ⟨a,ha⟩ := hx
    have hforbid := forbidden hw hq.1.1.1 (hq.pos hflex.1) (a := a) (x := x) (y := y)
      (by rw [append_assoc a [x] q,ha]; exact hf) (by rw [append_assoc a [x] q,ha]; exact hn')
      (hx'.trans hvw)
    have := hm _ hforbid
    simp [Wrap] at this
    omega

lemma agree {n : ℕ} (h : u <+: v) (hn : n ≤ u.length) : u.take n = v.take n := by
  obtain ⟨b,rfl⟩ := h
  rw [take_append_of_le_length hn]

-- The prefix ending at the last r may be shortened before restoring the tail.
lemma replacePrefix {z d : List A} (hw : rich w) (hf : f <+: w)
    (hr : Flexed w p) (hm : ∀ q, Flexed w q → q.length ≤ p.length)
    (he : Pal p)
    (hstart : ∃ a, a ++ z.reverse ++ p <+: f ∧ (a ++ z.reverse ++ p).length + z.length ≤ f.length)
    (hlast : ∀ a b, p ++ z = a ++ p ++ b → a = [])
    (hmin : 3 ≤ p.length) (hd : p ++ z = x :: d) :
    ∃ u, rich u ∧ d <:+ u ∧ u.length < f.length ∧
      u.take (p.length - 1) = f.take (p.length - 1) ∧ Covered w f u := by
  obtain ⟨a,ha,hlen⟩ := hstart
  let g := a ++ z.reverse
  have hg : g ++ p <+: f := ha
  change (g ++ p).length + z.length ≤ f.length at hlen
  obtain ⟨b,y,ep⟩ := lastSplit (show p ≠ [] by intro e; simp [e] at hmin)
  have eq : g ++ p = g ++ b ++ [y] := by rw [ep,append_assoc g b [y]]
  have ht : (p.length - 1) ≤ d.length := by
    have := congrArg List.length hd
    simp at this
    omega
  have hsg : (p.length - 1) ≤ (g ++ b).length := by rw [ep]; simp
  have hgf : g ++ b ++ [y] <+: f := by rw [← eq]; exact hg
  have hgf' := hgf.trans hf
  by_cases hv : p <:+: g ++ b
  · have hz : z.reverse ++ p <:+ g ++ b ++ [y] := by
      rw [← eq,show g = a ++ z.reverse from rfl,append_assoc]
      exact suffix_append _ _
    have hsum : p <:+ g ++ b ++ [y] := by rw [← eq]; exact suffix_append _ _
    obtain ⟨u,hu,hl,hs⟩ := earlierReturn (richPrefix hw hgf') he hsum hv hz hlast
    have huf : u <+: f := hu.trans hgf
    have hdu : d <:+ u := by rw [hd] at hs; exact (suffix_cons x _).trans hs
    exact ⟨u,richPrefix (richPrefix hw hf) huf,hdu,by rw [← eq] at hl; omega,
      (agree huf (ht.trans hdu.length_le)),fun _ _ _ h => h.trans huf.isInfix⟩
  have hdr : d.reverse <:+ g ++ b := by
    have rev := congrArg List.reverse hd
    rw [reverse_append,he,ep,reverse_cons] at rev
    have hh : z.reverse ++ b = d.reverse := (show z.reverse ++ b = d.reverse ∧ y = x by simpa [← append_assoc] using rev).1
    rw [← hh,show g = a ++ z.reverse from rfl,append_assoc]
    exact suffix_append _ _
  have hpd : p.length ≤ d.length + 1 := by omega
  obtain ⟨u,hu,hdu,hl,hpre,hc⟩ := replaceFirst hw hgf' hr hm
    (by rw [← eq]; exact suffix_append _ _) hv hdr hpd
  refine ⟨u,hu,hdu,?_,?_,fun q h h' h'' => (hc q h h' h'').trans
    ((prefix_append (g ++ b) [y]).trans hgf).isInfix⟩
  · rw [← eq] at hl
    have := congrArg List.length hd
    simp at this
    omega
  · have hgf := (prefix_append (g ++ b) [y]).trans hgf
    rcases hpre with h|h
    · exact (agree h hsg).symm.trans (agree hgf hsg)
    · exact agree (h.trans hgf) (ht.trans hdu.length_le)

def Ends (n : ℕ) (w u : List A) : Prop :=
  n ≤ u.length ∧ u.take n = w.take n ∧ u.reverse.take n = w.reverse.take n

lemma shorten (hw : rich w) (hr : Flexed w p) (hm : ∀ q, Flexed w q → q.length ≤ p.length)
    (hmin : 3 ≤ p.length) (hpal : ∀ f, f <+: w → p <:+: f → ¬Pal f) :
    ∃ u, rich u ∧ u.length < w.length ∧ Ends (p.length - 1) w u := by
  have hex := hr
  obtain ⟨g,y,hg,_,hgp⟩ := hex
  have he : Pal p := hgp.1.1
  have hi : p <:+: w := hgp.1.2.isInfix.trans hg.isInfix
  obtain ⟨a,t,rfl,hno⟩ := lastHit hi
  obtain ⟨q,hq⟩ := hasLong (a ++ p)
  have hs : p <:+ a ++ p := suffix_append _ _
  have hpq := suffix_of_suffix_length_le hs hq.1.2 (hq.2 p ⟨he,hs⟩)
  have hpre := back he hpq hq.1.1
  obtain ⟨z,v,rfl,hl,hstop⟩ := runToEnd hq (fun g hg =>
    hpal _ (addPrefix hg _) (infix_append_of_infix_left hs.isInfix))
  rw [← append_assoc (a ++ p) z v] at hw hr hm hpal ⊢
  have hf : a ++ p ++ z <+: a ++ p ++ z ++ v := prefix_append _ _
  have hs' := addSuffix hs z
  have hno' : ∀ b c, p ++ z = b ++ p ++ c → b = [] := by
    intro b c e
    exact hno b (c ++ v) (by rw [← append_assoc p,e,append_assoc])
  have hstart : ∃ b, b ++ z.reverse ++ p <+: a ++ p ++ z ∧
      (b ++ z.reverse ++ p).length + z.length ≤ (a ++ p ++ z).length := by
    obtain ⟨b,hb⟩ := hl.1.2
    have hpre' := addPrefix hpre (b ++ z.reverse)
    refine ⟨b,?_,?_⟩
    · rw [← hb]
      simpa only [append_assoc] using prefix_append_of_prefix (l₃ := z) hpre'
    · rw [← hb]
      have := hpre.length_le
      simp only [length_append]
      omega
  cases p with
  | nil => simp at hmin
  | cons x r =>
    let d := r ++ z
    have hsize : 2 ≤ d.length := by simp [d] at hmin ⊢; omega
    have hlen : r.length ≤ d.length := by simp [d]
    obtain ⟨u,hu,hdu,hlen',hagree,hcov⟩ :=
      replacePrefix hw hf hr hm he
        hstart hno' hmin (show (x :: r) ++ z = x :: d from rfl)
    have hpal' : ∀ b, b <+: v → ¬Pal (a ++ (x :: r) ++ z ++ b) :=
      fun b hb => hpal _ (addPrefix hb _) (infix_append_of_infix_left
        (infix_append_of_infix_left hs.isInfix))
    have hlast : ∀ b y, b ++ [y] <+: v → ¬ (x :: r) <:+ a ++ (x :: r) ++ z ++ b ++ [y] := by
      intro b y hb h
      have hsub := suffix_of_suffix_length_le h (addSuffix (addSuffix hs' b) [y])
        (by simp)
      obtain ⟨c,hc⟩ := hsub
      obtain ⟨e,he'⟩ := hb
      have hc' := hno c e (by rw [← he']; simp only [← append_assoc, hc])
      simp [hc'] at hc
    have hds : d <:+ a ++ (x :: r) ++ z := (suffix_cons x d).trans hs'
    have hres := restore hw (t := v) (prefix_refl _) hcov hdu hds hu hsize
      (fun q h => by have := hm q h; simp [d] at this ⊢; omega)
      hpal' hlast hstop he (show x :: d <:+ a ++ (x :: r) ++ z from hs') (prefix_append _ z)
    have le := hlen.trans hdu.length_le
    have le' := hlen.trans hds.length_le
    refine ⟨u ++ v,hres.1,by simp only [length_append] at hlen' ⊢; omega,by simp; omega,?_,?_⟩
    · have n : (x :: r).length - 1 ≤ u.length := by simpa using le
      have n' : (x :: r).length - 1 ≤ (a ++ (x :: r) ++ z).length := by simpa using le'
      rw [take_append_of_le_length n,take_append_of_le_length n']
      exact hagree
    · have hs1 := (addSuffix hdu v).reverse
      have hs2 := (addSuffix hds v).reverse
      have ll : (x :: r).length - 1 ≤ (d ++ v).reverse.length := by simp [d]; omega
      exact (agree hs1 ll).symm.trans (agree hs2 ll)

-- Finish a palindrome by reflecting the prefix before the longest suffix.
lemma closeAux (hw : rich w) (hp : Long w p) (he : w = a ++ p) :
    rich (w ++ a.reverse) := by
  induction a using List.reverseRecOn generalizing w p with
  | nil => simpa using hw
  | append_singleton a x ih =>
    have hne : w ≠ [] := by rw [he]; simp
    have hs : [x] ++ p <:+ w := ⟨a,by rw [he,append_assoc]⟩
    have hq := wrapEnd hs hp.1.1
    have hnew := wrapFresh (richFresh hw hp hne) (x := x)
    have he' : w ++ [x] = a ++ Wrap x p := by rw [he]; simp [Wrap,append_assoc]
    simpa [append_assoc] using ih (extendRich hw hq hnew) (freshLong hq (freshStep.mpr hnew)) he'

lemma closeWord (hw : rich w) (hp : Long w p) :
    ∃ u, rich u ∧ Pal u ∧ w <+: u ∧ u.length + p.length = 2 * w.length := by
  obtain ⟨a,ha⟩ := hp.1.2
  refine ⟨w ++ a.reverse,closeAux hw hp ha.symm,?_,prefix_append _ _,?_⟩
  · rw [← ha]
    simp [Pal,hp.1.1,append_assoc]
  · rw [← ha]
    simp
    omega

def Has (w u : List A) : Prop := u <:+: w ∨ u.reverse <:+: w

def Witness (u v w : List A) : Prop := rich w ∧ Has w u ∧ Has w v

lemma Has.trans (h : Has w u) (h' : w <:+: v) : Has v u :=
  h.imp (fun hu => hu.trans h') (fun hu => hu.trans h')

lemma Has.rev (h : Has w u) : Has w.reverse u :=
  h.elim (fun hu => Or.inr hu.reverse) (fun hu => Or.inl (by simpa using hu.reverse))

lemma Has.pal (h : Has w u) (hw : Pal w) : u <:+: w :=
  h.elim id (fun hu => by simpa [hw] using hu.reverse)

lemma Has.len (h : Has w u) : u.length ≤ w.length :=
  h.elim (fun hu => hu.length_le) (fun hu => by simpa using hu.length_le)

lemma Has.pre (h : Has w u) : ∃ g, g <+: w ∧ Has g u ∧
    (u <:+ g ∨ u.reverse <:+ g) := by
  rcases h with h|h
  · obtain ⟨g,hg,hp⟩ := infix_iff_suffix_prefix.mp h
    exact ⟨g,hp,Or.inl hg.isInfix,Or.inl hg⟩
  · obtain ⟨g,hg,hp⟩ := infix_iff_suffix_prefix.mp h
    exact ⟨g,hp,Or.inr hg.isInfix,Or.inr hg⟩

def Edge (u w : List A) : Prop := u <+: w ∨ u.reverse <+: w

lemma forceEnd (hs : ∀ z, Witness u v z → w.length ≤ z.length)
    (hw : Witness u v w) (hm : max u.length v.length < w.length)
    (hp : Edge u w) : v <:+ w ∨ v.reverse <:+ w := by
  obtain ⟨b,hb,hv,hvb⟩ := hw.2.2.pre
  have hlen : u.length ≤ b.length := by
    by_contra! hn
    have hi : Has u v := by
      rcases hp with h|h
      · exact hv.trans (prefix_of_prefix_length_le hb h hn.le).isInfix
      · have hh := hv.trans (prefix_of_prefix_length_le hb h (by simpa using hn.le)).isInfix
        simpa using hh.rev
    exact (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hm))
      (hs u ⟨by
        rcases hp with h|h
        · exact richPrefix hw.1 h
        · simpa using (richReverse (richPrefix hw.1 h)),Or.inl (suffix_refl _).isInfix,hi⟩)
  have hi : Has b u := by
    rcases hp with h|h
    · exact Or.inl (prefix_of_prefix_length_le h hb hlen).isInfix
    · exact Or.inr (prefix_of_prefix_length_le h hb (by simpa using hlen)).isInfix
  have e := hb.eq_of_length_le (hs _ ⟨richPrefix hw.1 hb,hi,hv⟩)
  rw [← e]
  exact hvb

lemma minimalEdges (hs : ∀ z, Witness u v z → w.length ≤ z.length)
    (hw : Witness u v w) (hm : max u.length v.length < w.length) :
    (Edge u w ∧ (v <:+ w ∨ v.reverse <:+ w)) ∨
    (Edge v w ∧ (u <:+ w ∨ u.reverse <:+ w)) := by
  obtain ⟨a,ha,hu,hua⟩ := hw.2.1.rev.pre
  obtain ⟨b,hb,hv,hvb⟩ := hw.2.2.rev.pre
  have hr := richReverse hw.1
  rcases prefix_or_prefix_of_prefix ha hb with h|h
  · have e := hb.eq_of_length_le (by
      simpa using hs _ ⟨richReverse (richPrefix hr hb),(hu.trans h.isInfix).rev,hv.rev⟩)
    rw [e] at hvb
    have hv' : Edge v w := hvb.symm.imp (fun e => by simpa using e.reverse) (fun e => by simpa using e.reverse)
    exact Or.inr ⟨hv',forceEnd (fun z hz => hs z ⟨hz.1,hz.2.2,hz.2.1⟩)
      ⟨hw.1,hw.2.2,hw.2.1⟩ (by rw [max_comm]; exact hm) hv'⟩
  · have e := ha.eq_of_length_le (by
      simpa using hs _ ⟨richReverse (richPrefix hr ha),hu.rev,(hv.trans h.isInfix).rev⟩)
    rw [e] at hua
    have hu' : Edge u w := hua.symm.imp (fun e => by simpa using e.reverse) (fun e => by simpa using e.reverse)
    exact Or.inl ⟨hu',forceEnd hs hw hm hu'⟩

lemma palLimit (hs : ∀ z, Witness u v z → w.length ≤ z.length)
    (hw : Witness u v w) (hm : max u.length v.length < w.length)
    (hp : Edge u w) (hv : v <:+ w ∨ v.reverse <:+ w)
    (hf : f <+: w) (he : Pal f) : f.length ≤ u.length := by
  by_contra! h
  have hsu : u <:+ f ∨ u.reverse <:+ f := by
    rcases hp with hp|hp
    · exact Or.inr (by simpa [he] using (prefix_of_prefix_length_le hp hf h.le).reverse)
    · exact Or.inl (by simpa [he] using (prefix_of_prefix_length_le hp hf (by simpa using h.le)).reverse)
  obtain ⟨b,hb⟩ := hf
  have hz : ∃ a, a <:+ w ∧ Has a u ∧ a.length < w.length := by
    rcases hsu with hsu|hsu
    · exact ⟨u ++ b,by rw [← hb]; exact addSuffix hsu _,Or.inl (prefix_append _ _).isInfix,
        by rw [← hb]; simp; omega⟩
    · exact ⟨u.reverse ++ b,by rw [← hb]; exact addSuffix hsu _,Or.inr (prefix_append _ _).isInfix,
        by rw [← hb]; simp; omega⟩
  obtain ⟨a,ha,hu,hl⟩ := hz
  have le : v.length ≤ a.length := by
    by_contra! hlt
    have hi' : Has v u := by
      rcases hv with hv|hv
      · exact hu.trans (suffix_of_suffix_length_le ha hv hlt.le).isInfix
      · have e := hu.trans (suffix_of_suffix_length_le ha hv (by simpa using hlt.le)).isInfix
        simpa using e.rev
    exact (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hm))
      (hs v ⟨by
        rcases hv with h|h
        · exact richFactor hw.1 h.isInfix
        · simpa using richReverse (richFactor hw.1 h.isInfix),hi',Or.inl (suffix_refl _).isInfix⟩)
  have hv' : Has a v := by
    rcases hv with hv|hv
    · exact Or.inl (suffix_of_suffix_length_le hv ha le).isInfix
    · exact Or.inr (suffix_of_suffix_length_le hv ha (by simpa using le)).isInfix
  exact hl.not_ge (hs a ⟨richFactor hw.1 ha.isInfix,hu,hv'⟩)

lemma Edge.move {k : ℕ} (hp : Edge u w) (h : Ends k w v) (hk : u.length ≤ k) :
    Has v u := by
  have aux : ∀ p : List A, p.length ≤ k → p <+: w → p <+: v := by
    intro p hl hp'
    have he := prefix_of_prefix_length_le hp' (take_prefix k w)
      (by rw [length_take]; exact le_min hl hp'.length_le)
    rw [← h.2.1] at he
    exact he.trans (take_prefix _ _)
  exact hp.imp (fun e => (aux _ hk e).isInfix) (fun e => (aux _ (by simpa using hk) e).isInfix)

lemma minimalFlex (hs : ∀ z, Witness u v z → w.length ≤ z.length)
    (hw : Witness u v w) {m : ℕ} (hm : max u.length v.length ≤ m)
    (hn : 2 ≤ m) (hl : m < w.length) :
    (∀ f, f <+: w → Pal f → f.length ≤ m) ∧ (∀ q, Flexed w q → q.length ≤ m) := by
  have hlt := lt_of_le_of_lt hm hl
  have he := minimalEdges hs hw hlt
  have hpal : ∀ f, f <+: w → Pal f → f.length ≤ m := by
    intro f hf hp
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact (palLimit hs hw hlt h1 h2 hf hp).trans ((le_max_left _ _).trans hm)
    · exact (palLimit (fun z hz => hs z ⟨hz.1,hz.2.2,hz.2.1⟩) ⟨hw.1,hw.2.2,hw.2.1⟩
        (by rw [max_comm]; exact hlt) h1 h2 hf hp).trans ((le_max_right _ _).trans hm)
  refine ⟨hpal,fun q hq => ?_⟩
  by_contra! hq'
  classical
  let s := (factors w).filter (Flexed w)
  have mem : ∀ p, Flexed w p → p ∈ s := by
    rintro p hp
    have hex := hp
    obtain ⟨f,x,hf,_,hl⟩ := hex
    exact Finset.mem_filter.mpr ⟨memFactors.mpr (hl.1.2.isInfix.trans hf.isInfix),
      hp⟩
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image s List.length ⟨q,mem _ hq⟩
  have hlen := hmax q (mem _ hq)
  have hbig : m < r.length := hq'.trans_le hlen
  obtain ⟨z,hz,hlz,hends⟩ := shorten hw.1 (Finset.mem_filter.mp hr).2
    (fun b hb => hmax b (mem _ hb)) (by omega)
    (fun f hf hi hpal' => hbig.not_ge (hi.length_le.trans (hpal f hf hpal')))
  have hu : u.length ≤ r.length - 1 := by have := le_max_left u.length v.length; omega
  have hv : v.length ≤ r.length - 1 := by have := le_max_right u.length v.length; omega
  have hrev : Ends (r.length - 1) w.reverse z.reverse := by
    exact ⟨by simpa using hends.1,hends.2.2,by simpa using hends.2.1⟩
  have hmove : ∀ a : List A, a.length ≤ r.length - 1 → (a <:+ w ∨ a.reverse <:+ w) → Has z a := by
    intro a ha hh
    have e : Edge a w.reverse := hh.symm.imp (fun h => by simpa using h.reverse) (fun h => h.reverse)
    simpa using (e.move hrev ha).rev
  apply hlz.not_ge
  rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact hs z ⟨hz,h1.move hends hu,hmove v hv h2⟩
  · exact hs z ⟨hz,hmove u hu h2,h1.move hends hv⟩

-- Count all short nonempty palindromes, even those which did not arise at a flex.
def shortSet (m : ℕ) (w : List A) : Finset (List A) :=
  (palFactors w).filter (fun q => 1 ≤ q.length ∧ q.length ≤ m)

lemma shortMono {m : ℕ} (hf : f <+: w) : shortSet m f ⊆ shortSet m w := by
  intro q hq
  obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hq
  obtain ⟨hi,hpal⟩ := memPal.mp hp
  exact Finset.mem_filter.mpr ⟨memPal.mpr ⟨hi.trans hf.isInfix,hpal⟩,hl⟩

lemma shortCount [Fintype A] (m : ℕ) (w : List A) :
    (shortSet m w).card ≤ ∑ i ∈ Finset.Icc 1 m, (Fintype.card A) ^ i := by
  let s (i : ℕ) := (Finset.univ : Finset (Fin i → A)).image List.ofFn
  have h : shortSet m w ⊆ (Finset.Icc 1 m).biUnion s := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨q.length,Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2,
      Finset.mem_image.mpr ⟨q.get,Finset.mem_univ _,List.ofFn_get q⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro i _
  exact Finset.card_image_le.trans (by simp [Fintype.card_fun])

lemma budget {m : ℕ} (hn : 2 ≤ m) (hw : rich w)
    (hp : ∀ f, f <+: w → Pal f → f.length ≤ m)
    (hf : ∀ q, Flexed w q → q.length ≤ m)
    (hl : Long w p) :
    2 * w.length ≤ 2 * m * 2 ^ (shortSet m w).card + p.length := by
  induction w using List.reverseRecOn generalizing p with
  | nil => simp
  | append_singleton f x ih =>
    let B := 2 * m * 2 ^ (shortSet m f).card
    have bm : 2*m ≤ B := by
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have b' : B ≤ 2 * m * 2 ^ (shortSet m (f ++ [x])).card := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Finset.card_le_card (shortMono (prefix_append _ _))))
    by_cases hs : f.length < m
    · simp only [length_append,length_singleton]
      omega
    obtain ⟨q,hq⟩ := hasLong f
    have hi : 2 * f.length ≤ B + q.length := ih ((richStep hl).mp hw).1
      (fun g hg => hp g (hg.trans (prefix_append f [x])))
      (fun r h => by
        obtain ⟨g,y,hg,he,hlg⟩ := h
        exact hf r ⟨g,y,hg.trans (prefix_append f [x]),he,hlg⟩) hq
    by_cases hstd : Standard f x
    · by_cases hpal : Pal f
      · have hm := hp f (prefix_append _ _) hpal
        obtain ⟨r,hr,hx⟩ := hstd
        rw [hl.unique (standardLong hr hx)]
        simp only [length_append,length_singleton,Wrap]
        omega
      have hbest := longBest hq hpal
      rw [hl.unique (standardLong hbest (stdIdentify hbest hstd))]
      simp only [Wrap,length_append,length_singleton]
      omega
    have hfl : Flexed (f ++ [x]) p := ⟨f,x,prefix_refl _,⟨by omega,hstd⟩,hl⟩
    have hlen := hf p hfl
    have lp := hl.2 [x] ⟨rfl,suffix_append _ _⟩
    have hin : p ∈ shortSet m (f ++ [x]) := Finset.mem_filter.mpr
      ⟨memPal.mpr ⟨hl.1.2.isInfix,hl.1.1⟩,lp,hlen⟩
    have hout : p ∉ shortSet m f := fun hmem =>
      freshStep.mp ((richStep hl).mp hw).2 (memPal.mp (Finset.mem_filter.mp hmem).1).1
    have hcard := Finset.card_le_card (Finset.insert_subset hin (shortMono (prefix_append f [x])))
    rw [Finset.card_insert_of_notMem hout] at hcard
    have hb := Nat.mul_le_mul_left (2*m) (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)
    rw [pow_succ,← mul_assoc] at hb
    change B * 2 ≤ _ at hb
    have lt : f.length < B := by
      by_cases hpal : Pal f
      · have := hp f (prefix_append _ _) hpal
        omega
      · have := (longBest hq hpal).1.2
        omega
    simp only [length_append,length_singleton] at lp ⊢
    omega

lemma bounded [Fintype A] (hw : Witness u v w) (hs : ∀ z, Witness u v z → w.length ≤ z.length) :
    ∃ z, joins u v z ∧ z.length ≤ limit u v := by
  let m := max 2 (max u.length v.length)
  have hn : 2 ≤ m := le_max_left _ _
  have hm : max u.length v.length ≤ m := le_max_right _ _
  obtain ⟨p,hp⟩ := hasLong w
  obtain ⟨z,hz,hpal,hpre,hlen⟩ := closeWord hw.1 hp
  refine ⟨z,⟨hz,memFactors.mpr ((hw.2.1.trans hpre.isInfix).pal hpal),
    memFactors.mpr ((hw.2.2.trans hpre.isInfix).pal hpal)⟩,?_⟩
  have h : 2 * w.length ≤ 2 * m * 2 ^ (shortSet m w).card + p.length := by
    by_cases he : w.length ≤ m
    · have : 2 * m ≤ 2 * m * 2 ^ (shortSet m w).card := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    obtain ⟨h1,h2⟩ := minimalFlex hs hw hm hn (not_le.mp he)
    exact budget hn hw.1 h1 h2 hp
  have he : 2 * m * 2 ^ (shortSet m w).card ≤ limit u v :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (shortCount m w))
  omega

lemma decision [Fintype A] (u v : List A) :
    (∃ w, joins u v w) ↔ (∃ w, joins u v w ∧ w.length ≤ limit u v) := by
  constructor
  · rintro ⟨w,hw,hu,hv⟩
    have hex : ∃ n, ∃ z, Witness u v z ∧ z.length = n :=
      ⟨w.length,w,⟨hw,Or.inl (memFactors.mp hu),Or.inl (memFactors.mp hv)⟩,rfl⟩
    classical
    obtain ⟨z,hz,he⟩ := Nat.find_spec hex
    exact bounded hz (fun b hb => he.trans_le (Nat.find_min' hex ⟨b,hb,rfl⟩))
  · rintro ⟨w,h,_⟩
    exact ⟨w,h⟩

end OMA.S_arxiv_1904_10202_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10202_c2.main := by
  intro A _ _ u v _ _
  exact OMA.S_arxiv_1904_10202_c2.decision u v
