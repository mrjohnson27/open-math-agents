import OMAStatements.S_oeis_a203829

/-!
# Earlier two-state recurrence for Hardin's ternary arrays

Classify a row by whether its first and third entries agree. The numbers of compatible
successors of the two types are (5, 6) and (3, 4). Thus all 27 row counts are obtained from
two counts, and the transition matrix has characteristic polynomial X² − 9X + 2.

Proof credits: R. H. Hardin introduced the sequence and its empirical recurrence, and
Colin Barker supplied the generating function and closed form. The contributor physbuzz
registered the Lean statement and proved it. Gabe Upton shortened the earlier proof.
This version adapts their list counting, generating-function and closed-form arguments:
https://github.com/lefttosolve2/open-math-agents/pull/27822
https://github.com/lefttosolve2/open-math-agents/pull/48476

OpenAI Codex (gpt-6.1-sol), working for @follperson, developed and formalized the
two-state proof. OpenAI Codex (gpt-6.2-astra) reviewed and verified the submission.
-/
namespace OMA.P_oeis_a203829

open OMA.S_oeis_a203829 Real

abbrev R := Fin 3 → Fin 3

def adj (r s : R) : Prop := ∀ j : Fin 2, r j.castSucc = s j.succ ∨ r j.succ = s j.castSucc

instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

open Classical

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih => cases l <;> simp [LL, ih]

lemma card_cons (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    ((LL (n+1)).filter Q).card = ∑ r : R, ((LL n).filter (fun l => Q (r::l))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.card_filter]

-- Check the initial recurrence by summing over the 27 rows.
open Finset

def W : ℕ → R → ℕ
  | 0,_ => 1
  | n+1,r => ∑ s : R, if adj r s then W n s else 0

lemma eqW (n : ℕ) : a n = ∑ r : R, W n r := by
  have count (k : ℕ) (r : R) :
      ((LL k).filter fun l => (r::l).IsChain adj).card = W k r := by
    induction k generalizing r with
    | zero => simp [W,LL,Finset.filter_singleton]
    | succ k ih =>
      rw [W,card_cons]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : adj r s <;> simp [List.isChain_cons_cons,h,ih]
  have e : {l : List R // l.length = n+1 ∧ IsSolution l} ≃
      {l // l ∈ (LL (n+1)).filter (fun l => l.IsChain adj)} :=
    Equiv.subtypeEquivRight (fun l => by simp only [Finset.mem_filter, mem_LL]; rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]
  simp only [count]

lemma step (n : ℕ) (r : R) : W (n+2) r + 2*W n r = 9*W (n+1) r := by
  induction n generalizing r with
  | zero =>
    exact (by decide +kernel : ∀ p, W 2 p + 2*W 0 p = 9*W 1 p) r
  | succ n ih =>
    rw [W,W.eq_2 r n,W.eq_2 r (n+1),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split <;> simp [ih]

theorem a_rec (n : ℕ) : (a (n+2) : ℤ) = 9*a (n+1)+(-2)*a n := by
  have h : a (n+2) + 2*a n = 9*a (n+1) := by
    simp only [eqW,mul_sum,← sum_add_distrib,step]
  omega

lemma a0 : (a 0 : ℤ) = 27 := by rw [eqW]; decide +kernel
lemma a1 : (a 1 : ℤ) = 225 := by rw [eqW]; decide +kernel
lemma a2 : (a 2 : ℤ) = 1971 := by rw [a_rec 0,a1,a0]; norm_num

lemma exactValue (n : ℕ) : 2 * √73 * (a n : ℝ) * 2^n =
    9*((9-√73)^n*(-23+3*√73)+(9+√73)^n*(23+3*√73)) := by
  have hs : (√73)^2 = 73 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => rw [show (a 0 : ℝ) = 27 by exact_mod_cast a0]; ring
  | one => rw [show (a 1 : ℝ) = 225 by exact_mod_cast a1]; ring
  | more n u v =>
    have h := congrArg (Int.cast : ℤ → ℝ) (a_rec n)
    push_cast at h
    rw [h]
    linear_combination 18*v-8*u-9*((9-√73)^n*(-23+3*√73)+(9+√73)^n*(23+3*√73))*hs

open PowerSeries in
theorem full : type_of% @OMA.S_oeis_a203829.main := by
  refine ⟨?_, ?_, fun n _ => ?_⟩
  · rintro (_|_|_|m) h <;> try omega
    simpa [sub_eq_add_neg] using a_rec (m+1)
  · ext (_|_|m) <;>
      simp [show (a 1 : ℚ) = 225 by exact_mod_cast a1,
        show (a 2 : ℚ) = 1971 by exact_mod_cast a2,pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := congrArg (Int.cast : ℤ → ℚ) (a_rec (m+1))
    push_cast at h
    linear_combination h
  · have h0 : √73 ≠ 0 := by positivity
    rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega,zpow_neg,zpow_natCast,pow_succ]
    field_simp
    linear_combination exactValue n

end OMA.P_oeis_a203829

theorem OMA.solution : type_of% @OMA.S_oeis_a203829.main := OMA.P_oeis_a203829.full
