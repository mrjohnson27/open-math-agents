import OMAReductions.R_oeis_a362018_R1_H2_R1

-- Reduction oeis-a362018.R1.H2.R1.H2.R2 of step oeis-a362018.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
From a decimal subsequence to two pair counts

For 4816 ≤ k < 25000 a greedy scan of the lowest 330 digits suffices.
For larger k use B consecutive blocks, each of width d. Positions start at
the units digit. Both sums below count ordered pairs including the diagonal.
They impose bounds on the totals across all blocks.

In a block let C count a residue modulo five and S count it with parity
signs. If a digit is absent, the two possible digits of its residue cannot
both occur, so S = C or S = -C there. Consequently

    2 ((5 C - d)² + (5 S)²) ≥ d².

Expanding the squares into pairs shows that the two bounds together
leave at least B/2 blocks containing every digit. One digit per such block
embeds any word of length at most B/2, in particular the square.

The suffix inclusion used below is from the parent reduction by @Viking78Bot.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ad7d09a4e58bc8c565dcc90a21b1e60d6750214/reductions/oeis-a362018.R1.H2.R1.lean (via LTS Wiki)

namespace OMA.R_oeis_a362018_R1_H2_R1_H2_R2

open OMA.S_oeis_a362018

/-- A complete block can supply the next digit, whatever that digit is. -/
private theorem cover (xs : List ℕ) (ys : List (List ℕ))
    (hxs : ∀ x ∈ xs, x < 10)
    (h : xs.length ≤ (ys.filter (fun b => (List.range 10).all (· ∈ b))).length) :
    xs.Sublist ys.flatten := by
  induction ys generalizing xs with
  | nil => simp_all
  | cons b ys ih =>
    by_cases hb : (List.range 10).all (· ∈ b) = true
    · simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons] at h
      cases xs with
      | nil => simp
      | cons x xs =>
        have hx : x ∈ b := by
          simpa using List.all_eq_true.mp hb x (List.mem_range.mpr (hxs x (by simp)))
        have ht := ih xs (by intro a ha; exact hxs a (by simp [ha])) (by simpa using h)
        exact (List.singleton_sublist.mpr hx).append ht
    · simp only [List.filter_cons, hb] at h
      exact List.sublist_append_of_sublist_right (ih xs hxs h)

/-- After cancelling 2^j, the quotient modulo five gives one component.
The odd divisor and even dividend make the remainder and quotient agree in parity. -/
private theorem residue_pair {k j : ℕ} (hj : j < k) :
    (2^k / 10^j % 10) % 5 = (2^(k-j) % 5^(j+1)) / 5^j ∧
    (2^k / 10^j % 10) % 2 = (2^(k-j) % 5^j) % 2 := by
  have eq : 2^k / 10^j = 2^(k-j) / 5^j := by
    conv_lhs =>
      rw [show k = j + (k-j) by omega, pow_add, show (10:ℕ) = 2 * 5 by decide,
          mul_pow, Nat.mul_div_mul_left _ _ (by positivity)]
  rw [eq, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10), pow_succ,
    Nat.mod_mul_right_div_self]
  refine ⟨rfl, ?_⟩
  have hz : (2:ℕ)^(k-j) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  have hone : (5:ℕ)^j % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  have hm := congrArg (· % 2) (Nat.mod_add_div (2^(k-j)) (5^j))
  rw [Nat.add_mod, Nat.mul_mod, hone, one_mul, Nat.mod_mod, hz] at hm
  omega

private theorem unroll (d B : ℕ) (f : ℕ → ℕ) :
    (((List.range B).map (fun b => (List.range d).map (fun j => f (b*d + j)))).flatten) =
      (List.range (B*d)).map f := by
  induction B with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul,
        List.range_add, List.map_append]
    simp [Function.comp_def]

/-- Charge each incomplete block at least d²/2 of the two pooled sums. -/
private theorem enough (B d : ℕ) (p : ℕ → Bool) (A E : ℕ → ℤ)
    (ha : 8 * ∑ i ∈ Finset.range B, A i < (B : ℤ) * d^2)
    (he : 8 * ∑ i ∈ Finset.range B, E i < (B : ℤ) * d^2)
    (hn : ∀ i < B, 0 ≤ A i + E i)
    (hc : ∀ i < B, p i ≠ true → (d : ℤ)^2 ≤ 2 * (A i + E i)) :
    B ≤ 2 * ((List.range B).filter p).length := by
  have hsum : ∑ _i ∈ Finset.range B, (d : ℤ)^2 ≤
      ∑ i ∈ Finset.range B, ((if p i = true then (d : ℤ)^2 else 0) + 2 * (A i + E i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    split
    · linarith [hn i hi']
    · rename_i h
      simpa using hc i hi' h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum
  have hsize : ((Finset.range B).filter (fun i => p i = true)).card =
      ((List.range B).filter p).length := by
    rw [← List.toFinset_range, ← List.toFinset_filter, List.toFinset_card_of_nodup
      (List.nodup_range.filter p)]
  rw [hsize] at hsum
  by_contra! hlt
  have hlt' : 2 * (((List.range B).filter p).length : ℤ) < B := by exact_mod_cast hlt
  have hle := mul_le_mul_of_nonneg_right hlt'.le (sq_nonneg (d : ℤ))
  linarith

private theorem gap (d : ℕ) (C S : ℕ → ℤ) (r : ℕ) (hr : r < 5)
    (h : S r = C r ∨ S r = -C r) :
    (d : ℤ)^2 ≤ 2 * ((∑ u ∈ Finset.range 5, (5 * C u - d)^2) +
      ∑ u ∈ Finset.range 5, (5 * S u)^2) := by
  have ha : (5 * C r - d)^2 ≤ ∑ u ∈ Finset.range 5, (5 * C u - d)^2 :=
    Finset.single_le_sum (fun u _ => sq_nonneg (5 * C u - d)) (Finset.mem_range.mpr hr)
  have hb : (5 * S r)^2 ≤ ∑ u ∈ Finset.range 5, (5 * S u)^2 :=
    Finset.single_le_sum (fun u _ => sq_nonneg (5 * S u)) (Finset.mem_range.mpr hr)
  rcases h with h | h <;> rw [h] at hb <;> nlinarith [sq_nonneg (10 * C r - d)]

private theorem bias_of_missing {d i x : ℕ} (hx : x < 10) (u v f : ℕ → ℕ)
    (hp : ∀ j < d, f (i*d+j) < 10 ∧ f (i*d+j) % 5 = u (i*d+j) ∧ f (i*d+j) % 2 = v (i*d+j))
    (hm : x ∉ (List.range d).map (fun j => f (i*d+j))) :
    let C := fun i r : ℕ => ∑ j ∈ Finset.range d, if u (i*d+j) = r then (1 : ℤ) else 0
    let S := fun i r : ℕ => ∑ j ∈ Finset.range d,
      if u (i*d+j) = r then (if v (i*d+j) = 0 then (1 : ℤ) else -1) else 0
    S i (x % 5) = C i (x % 5) ∨ S i (x % 5) = -C i (x % 5) := by
  dsimp only
  have hr : ∀ j < d, u (i*d+j) = x % 5 → v (i*d+j) ≠ x % 2 := by
    intro j hj hu hv
    obtain ⟨hf, h1, h2⟩ := hp j hj
    have he : f (i*d+j) = x := by omega
    exact hm (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, he⟩)
  by_cases he : x % 2 = 0
  · right
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hu : u (i*d+j) = x % 5
    · have hv := hr j (Finset.mem_range.mp hj) hu
      rw [he] at hv
      simp [hu, hv]
    · simp [hu]
  · left
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hu : u (i*d+j) = x % 5
    · have hv := hr j (Finset.mem_range.mp hj) hu
      have hp' := (hp j (Finset.mem_range.mp hj)).2.2
      have hz : v (i*d+j) = 0 := by omega
      simp [hz]
    · simp [hu]

private theorem embed_of_moments (B d : ℕ) (f u v : ℕ → ℕ)
    (hp : ∀ j < B*d, f j < 10 ∧ f j % 5 = u j ∧ f j % 2 = v j)
    (ha : let C := fun i r : ℕ => ∑ j ∈ Finset.range d, if u (i*d+j) = r then (1 : ℤ) else 0
          8 * (∑ i ∈ Finset.range B, ∑ r ∈ Finset.range 5, (5 * C i r - (d : ℤ))^2) < (B : ℤ) * d^2)
    (he : let S := fun i r : ℕ => ∑ j ∈ Finset.range d,
                if u (i*d+j) = r then (if v (i*d+j) = 0 then (1 : ℤ) else -1) else 0
          8 * (∑ i ∈ Finset.range B, ∑ r ∈ Finset.range 5, (5 * S i r)^2) < (B : ℤ) * d^2)
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < 10) (hlen : 2 * xs.length ≤ B) :
    xs.Sublist ((List.range (B*d)).map f) := by
  let block := fun i : ℕ => (List.range d).map (fun j => f (i*d+j))
  let p := fun i => (List.range 10).all (· ∈ block i)
  let C := fun i r : ℕ => ∑ j ∈ Finset.range d, if u (i*d+j) = r then (1 : ℤ) else 0
  let S := fun i r : ℕ => ∑ j ∈ Finset.range d,
      if u (i*d+j) = r then (if v (i*d+j) = 0 then (1 : ℤ) else -1) else 0
  let A := fun i => ∑ r ∈ Finset.range 5, (5 * C i r - (d : ℤ))^2
  let E := fun i => ∑ r ∈ Finset.range 5, (5 * S i r)^2
  have hn (i : ℕ) (_hi : i < B) : 0 ≤ A i + E i :=
    add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hc (i : ℕ) (hi : i < B) (hb : p i ≠ true) : (d : ℤ)^2 ≤ 2 * (A i + E i) := by
    have hm : ∃ x < 10, x ∉ block i := by
      by_contra! h
      apply hb
      exact List.all_eq_true.mpr (fun x hx => by simpa using h x (List.mem_range.mp hx))
    obtain ⟨x, hx, hm⟩ := hm
    have hpos (j : ℕ) (hj : j < d) : i*d+j < B*d := by
      have h := Nat.mul_le_mul_right d hi
      rw [Nat.succ_mul] at h
      omega
    exact gap d (C i) (S i) (x % 5) (Nat.mod_lt _ (by decide))
      (bias_of_missing (d:=d) (i:=i) hx u v f (fun j hj => hp _ (hpos j hj)) hm)
  have hcount := enough B d p A E ha he hn hc
  rw [← unroll d B f]
  apply cover xs _ hxs
  rw [List.filter_map, List.length_map]
  change xs.length ≤ ((List.range B).filter p).length
  omega

/-- Squaring weighted counts groups ordered pairs by their common residue. -/
private theorem pair_identity (d : ℕ) (u : ℕ → ℕ) (w : ℕ → ℤ) (hu : ∀ j < d, u j < 5) :
    (∑ r ∈ Finset.range 5, (∑ j ∈ Finset.range d, if u j = r then w j else 0)^2) =
    ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d, if u j = u l then w j * w l else 0 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_eq_single_of_mem (u j) (Finset.mem_range.mpr (hu j (Finset.mem_range.mp hj)))]
  · by_cases h : u j = u l
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]
  · intro r _ hr
    simp [Ne.symm hr]

private theorem center_identity (d : ℕ) (u : ℕ → ℕ) (hu : ∀ j < d, u j < 5) :
    (∑ r ∈ Finset.range 5,
      (5 * (∑ j ∈ Finset.range d, if u j = r then (1:ℤ) else 0) - d)^2) =
    25 * (∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d, if u j = u l then (1:ℤ) else 0)
      - 5 * (d:ℤ)^2 := by
  let C := fun r : ℕ => ∑ j ∈ Finset.range d, if u j = r then (1:ℤ) else 0
  have hsum : ∑ r ∈ Finset.range 5, C r = d := by
    dsimp only [C]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _j ∈ Finset.range d, (1:ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [hu j (Finset.mem_range.mp hj)]
      _ = _ := by simp
  have hpair := pair_identity d u (fun _ => 1) hu
  simp only [one_mul] at hpair
  rw [← hpair]
  change (∑ r ∈ Finset.range 5, (5 * C r - d)^2) =
    25 * (∑ r ∈ Finset.range 5, C r ^ 2) - 5 * (d : ℤ)^2
  have he (r : ℕ) : (5 * C r - d)^2 = 25 * C r ^ 2 - 10 * (d:ℤ) * C r + (d:ℤ)^2 := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

private theorem residue_moment_bound (B d : ℕ) (u : ℕ → ℕ) (hu : ∀ j, u j < 5)
    (h : 200 * (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
      if u (i*d+j) = u (i*d+l) then (1 : ℤ) else 0) < 41 * (B : ℤ) * d^2) :
    let C := fun i r : ℕ => ∑ j ∈ Finset.range d, if u (i*d+j) = r then (1 : ℤ) else 0
    8 * (∑ i ∈ Finset.range B, ∑ r ∈ Finset.range 5, (5 * C i r - (d : ℤ))^2) < (B : ℤ) * d^2 := by
  intro C
  have hid (i : ℕ) : (∑ r ∈ Finset.range 5, (5 * C i r - (d : ℤ))^2) =
      25 * (∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
        if u (i*d+j) = u (i*d+l) then (1:ℤ) else 0) - 5 * (d:ℤ)^2 :=
    center_identity d (fun j => u (i*d+j)) (fun _ _ => hu _)
  simp only [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  linarith

private theorem signed_moment_bound (B d : ℕ) (u v : ℕ → ℕ) (hu : ∀ j, u j < 5)
    (h : let w := fun j : ℕ => if v j = 0 then (1 : ℤ) else -1
         200 * (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
               if u (i*d+j) = u (i*d+l) then w (i*d+j) * w (i*d+l) else 0) < (B : ℤ) * d^2) :
    let S := fun i r : ℕ => ∑ j ∈ Finset.range d,
      if u (i*d+j) = r then (if v (i*d+j) = 0 then (1 : ℤ) else -1) else 0
    8 * (∑ i ∈ Finset.range B, ∑ r ∈ Finset.range 5, (5 * S i r)^2) < (B : ℤ) * d^2 := by
  intro S
  let w := fun j : ℕ => if v j = 0 then (1 : ℤ) else -1
  have hid (i : ℕ) : (∑ r ∈ Finset.range 5, (5 * S i r)^2) =
      25 * ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
        if u (i*d+j) = u (i*d+l) then w (i*d+j) * w (i*d+l) else 0 := by
    simp only [mul_pow, ← Finset.mul_sum]
    have hp : (∑ r ∈ Finset.range 5, (S i r)^2) =
        ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
          if u (i*d+j) = u (i*d+l) then w (i*d+j) * w (i*d+l) else 0 :=
      pair_identity d (fun j => u (i*d+j)) (fun j => w (i*d+j)) (fun _ _ => hu _)
    rw [hp]
    norm_num
  simp only [hid, ← Finset.mul_sum]
  rw [← mul_assoc]
  exact h

private theorem square_len (k : ℕ) (hk : 0 < k) :
    2 * (Nat.digits 10 (k^2)).length ≤ 4 * (Nat.log 10 k + 1) := by
  have h : k^2 < 10^((Nat.log 10 k + 1)*2) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) k) (by decide)
  rw [Nat.length_digits _ _ (by decide) (by positivity)]
  have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) (by positivity : k^2 ≠ 0)).mpr h
  omega

private theorem low_digits (k B : ℕ) (hk : 0 < k) :
    let d := 3 * k / (10 * B)
    B*d < k ∧ 10^(B*d) ≤ 2^k := by
  intro d
  have h : 10 * (B*d) ≤ 3*k := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  refine ⟨by omega, ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  calc
    (10 ^ (B * d)) ^ 10 = 10 ^ (10 * (B * d)) := by rw [← pow_mul, mul_comm (B*d)]
    _ ≤ 10 ^ (3*k) := Nat.pow_le_pow_right (by decide) h
    _ = (10^3)^k := pow_mul _ _ _
    _ ≤ (2^10)^k := Nat.pow_le_pow_left (by decide) _
    _ = (2^k)^10 := by rw [← pow_mul, ← pow_mul, mul_comm 10]

/-- Match the current low digit when possible, consuming one position per step.
The right side is a fixed-width list including any zero padding. -/
private theorem scan_sound (n a b : ℕ) (h :
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun a _ => a == 0)
      (fun _ t a b => if a = 0 then true else
        t (if a % 10 = b % 10 then a/10 else a) (b/10)) n a b = true) :
    (Nat.digits 10 a).Sublist ((List.range n).map (fun j => b / 10^j % 10)) := by
  induction n generalizing a b with
  | zero =>
    change (a == 0) = true at h
    simp only [beq_iff_eq] at h
    simp [h]
  | succ n ih =>
    by_cases ha : a = 0
    · simp [ha]
    change (if a = 0 then true else
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
          (fun a _ => a == 0)
          (fun _ t a b => if a = 0 then true else
            t (if a % 10 = b % 10 then a/10 else a) (b/10)) n
          (if a % 10 = b % 10 then a/10 else a) (b/10)) = true at h
    rw [if_neg ha] at h
    have hh : ((fun j => b / 10^j % 10) ∘ (· + 1)) = fun j => b / 10 / 10^j % 10 := by
      funext j
      simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hh, pow_zero, Nat.div_one]
    by_cases e : a % 10 = b % 10
    · rw [if_pos e] at h
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero ha), e]
      exact List.Sublist.cons_cons _ (ih _ _ h)
    · rw [if_neg e] at h
      exact List.Sublist.cons _ (ih _ _ h)

/-- Check consecutive exponents in small batches using just the low digits. -/
private theorem batch (lo n : ℕ)
    (h : (List.range n).all (fun i =>
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
          (fun a _ => a == 0)
          (fun _ t a b => if a = 0 then true else
            t (if a % 10 = b % 10 then a/10 else a) (b/10)) 330 ((lo+i)^2) (2^(lo+i) % 10^330)) = true) :
    ∀ k : ℕ, lo ≤ k → k < lo+n →
      (Nat.digits 10 (k^2)).Sublist ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) := by
  intro k hk he
  have ht := List.all_eq_true.mp h (k-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hk] at ht
  exact scan_sound 330 _ _ ht

private theorem join_batch (a m b : ℕ)
    (h : ∀ k : ℕ, a ≤ k → k < m →
      (Nat.digits 10 (k^2)).Sublist ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)))
    (g : ∀ k : ℕ, m ≤ k → k < b →
      (Nat.digits 10 (k^2)).Sublist ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10))) :
    ∀ k : ℕ, a ≤ k → k < b →
      (Nat.digits 10 (k^2)).Sublist ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) := by
  intro k hk hb
  rcases lt_or_ge k m with hm | hm
  · exact h k hk hm
  · exact g k hm hb

set_option maxRecDepth 3000 in
set_option maxHeartbeats 16000000 in
private theorem interval_4816 : ∀ k : ℕ, 4816 ≤ k → k < 9000 →
    (Nat.digits 10 (k^2)).Sublist
      ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) :=
  (join_batch 4816 6500 9000
    (join_batch 4816 5500 6500
      (join_batch 4816 5000 5500
        (batch 4816 184 (by decide +kernel))
        (batch 5000 500 (by decide +kernel)))
      (join_batch 5500 6000 6500
        (batch 5500 500 (by decide +kernel))
        (batch 6000 500 (by decide +kernel))))
    (join_batch 6500 7500 9000
      (join_batch 6500 7000 7500
        (batch 6500 500 (by decide +kernel))
        (batch 7000 500 (by decide +kernel)))
      (join_batch 7500 8000 9000
        (batch 7500 500 (by decide +kernel))
        (join_batch 8000 8500 9000
          (batch 8000 500 (by decide +kernel))
          (batch 8500 500 (by decide +kernel))))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 16000000 in
private theorem interval_9000 : ∀ k : ℕ, 9000 ≤ k → k < 13000 →
    (Nat.digits 10 (k^2)).Sublist
      ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) :=
  (join_batch 9000 11000 13000
    (join_batch 9000 10000 11000
      (join_batch 9000 9500 10000
        (batch 9000 500 (by decide +kernel))
        (batch 9500 500 (by decide +kernel)))
      (join_batch 10000 10500 11000
        (batch 10000 500 (by decide +kernel))
        (batch 10500 500 (by decide +kernel))))
    (join_batch 11000 12000 13000
      (join_batch 11000 11500 12000
        (batch 11000 500 (by decide +kernel))
        (batch 11500 500 (by decide +kernel)))
      (join_batch 12000 12500 13000
        (batch 12000 500 (by decide +kernel))
        (batch 12500 500 (by decide +kernel)))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 16000000 in
private theorem interval_13000 : ∀ k : ℕ, 13000 ≤ k → k < 17000 →
    (Nat.digits 10 (k^2)).Sublist
      ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) :=
  (join_batch 13000 15000 17000
    (join_batch 13000 14000 15000
      (join_batch 13000 13500 14000
        (batch 13000 500 (by decide +kernel))
        (batch 13500 500 (by decide +kernel)))
      (join_batch 14000 14500 15000
        (batch 14000 500 (by decide +kernel))
        (batch 14500 500 (by decide +kernel))))
    (join_batch 15000 16000 17000
      (join_batch 15000 15500 16000
        (batch 15000 500 (by decide +kernel))
        (batch 15500 500 (by decide +kernel)))
      (join_batch 16000 16500 17000
        (batch 16000 500 (by decide +kernel))
        (batch 16500 500 (by decide +kernel)))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 16000000 in
private theorem interval_17000 : ∀ k : ℕ, 17000 ≤ k → k < 21000 →
    (Nat.digits 10 (k^2)).Sublist
      ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) :=
  (join_batch 17000 19000 21000
    (join_batch 17000 18000 19000
      (join_batch 17000 17500 18000
        (batch 17000 500 (by decide +kernel))
        (batch 17500 500 (by decide +kernel)))
      (join_batch 18000 18500 19000
        (batch 18000 500 (by decide +kernel))
        (batch 18500 500 (by decide +kernel))))
    (join_batch 19000 20000 21000
      (join_batch 19000 19500 20000
        (batch 19000 500 (by decide +kernel))
        (batch 19500 500 (by decide +kernel)))
      (join_batch 20000 20500 21000
        (batch 20000 500 (by decide +kernel))
        (batch 20500 500 (by decide +kernel)))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 16000000 in
private theorem interval_21000 : ∀ k : ℕ, 21000 ≤ k → k < 25000 →
    (Nat.digits 10 (k^2)).Sublist
      ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) :=
  (join_batch 21000 23000 25000
    (join_batch 21000 22000 23000
      (join_batch 21000 21500 22000
        (batch 21000 500 (by decide +kernel))
        (batch 21500 500 (by decide +kernel)))
      (join_batch 22000 22500 23000
        (batch 22000 500 (by decide +kernel))
        (batch 22500 500 (by decide +kernel))))
    (join_batch 23000 24000 25000
      (join_batch 23000 23500 24000
        (batch 23000 500 (by decide +kernel))
        (batch 23500 500 (by decide +kernel)))
      (join_batch 24000 24500 25000
        (batch 24000 500 (by decide +kernel))
        (batch 24500 500 (by decide +kernel)))))

private theorem small_squares : ∀ k : ℕ, 4816 ≤ k → k < 25000 →
    (Nat.digits 10 (k^2)).Sublist
      ((List.range 330).map (fun j => (2^k % 10^330) / 10^j % 10)) :=
  (join_batch 4816 13000 25000
    (join_batch 4816 9000 13000
      interval_4816
      interval_9000)
    (join_batch 13000 17000 25000
      interval_13000
      (join_batch 17000 21000 25000
        interval_17000
        interval_21000)))

private theorem fits (k n : ℕ) (hk : 4815 < k) (hn : n ≤ 330) : 10^n ≤ (2:ℕ)^k := by
  have ht : 10^(1 * (3*k / (10*1))) ≤ (2:ℕ)^k := (low_digits k 1 (by omega)).2
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) ht

private theorem small_exponents (k : ℕ) (hk : 4815 < k) (ht : k < 25000) :
    (Nat.digits 10 (k^2)).Sublist (Nat.digits 10 (2^k)) := by
  have hp := fits k 330 hk (le_refl _)
  exact (small_squares k hk ht).trans
    (OMA.R_oeis_a362018_R1_H2_R1.take_digits_eq_of_mod_pow10_eq
      330 (2^k % 10^330) (2^k) hp (Nat.mod_mod _ _))

/-- For the leading base-five residue in each position, fewer than 41/200
of the ordered pairs of positions in a common block have equal residues. -/
def H1 : Prop :=
  ∀ k : ℕ, 25000 ≤ k →
    let B := 4 * (Nat.log 10 k + 1)
    let d := 3 * k / (10 * B)
    let u := fun j : ℕ => (2^(k-j) % 5^(j+1)) / 5^j
    200 * (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
      if u (i*d+j) = u (i*d+l) then (1 : ℤ) else 0) < 41 * (B : ℤ) * d^2

/-- Among those pairs, weight each position by the parity sign of its lower
remainder. The signed sum is below 1/200 of all within-block pairs. -/
def H2 : Prop :=
  ∀ k : ℕ, 25000 ≤ k →
    let B := 4 * (Nat.log 10 k + 1)
    let d := 3 * k / (10 * B)
    let u := fun j : ℕ => (2^(k-j) % 5^(j+1)) / 5^j
    let v := fun j : ℕ => (2^(k-j) % 5^j) % 2
    let w := fun j : ℕ => if v j = 0 then (1 : ℤ) else -1
    200 * (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
      if u (i*d+j) = u (i*d+l) then w (i*d+j) * w (i*d+l) else 0) < (B : ℤ) * d^2

theorem main : H1 → H2 → OMA.R_oeis_a362018_R1_H2_R1.H2 := by
  intro ha he k hk0 hn
  rcases lt_or_ge k 25000 with ht | hk
  · exact hn (small_exponents k hk0 ht)
  apply hn
  let B := 4 * (Nat.log 10 k + 1)
  let d := 3 * k / (10 * B)
  let f := fun j : ℕ => 2^k / 10^j % 10
  let u := fun j : ℕ => (2^(k-j) % 5^(j+1)) / 5^j
  let v := fun j : ℕ => (2^(k-j) % 5^j) % 2
  have hkd : B*d < k ∧ 10^(B*d) ≤ 2^k := low_digits k B (by omega)
  have hp (j : ℕ) (hj : j < B*d) : f j < 10 ∧ f j % 5 = u j ∧ f j % 2 = v j :=
    ⟨Nat.mod_lt _ (by decide), residue_pair (lt_trans hj hkd.1)⟩
  have hu (j : ℕ) : u j < 5 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (5:ℕ)^j)).mpr
    rw [← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have h := embed_of_moments B d f u v hp
    (residue_moment_bound B d u hu (ha k hk)) (signed_moment_bound B d u v hu (he k hk))
    (Nat.digits 10 (k^2)) (fun _ h => Nat.digits_lt_base (by decide) h) (square_len k (by omega))
  exact h.trans (OMA.R_oeis_a362018_R1_H2_R1.take_digits_eq_of_mod_pow10_eq
    (B*d) (2^k) (2^k) hkd.2 rfl)

end OMA.R_oeis_a362018_R1_H2_R1_H2_R2
