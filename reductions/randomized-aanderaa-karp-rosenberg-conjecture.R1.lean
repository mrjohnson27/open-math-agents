import OMAStatements.S_randomized_aanderaa_karp_rosenberg_conjecture
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: Sun and Wang, arXiv:2612.06110, introduction (randomized AKR).
-- The single-input test uses the randomized certificate viewpoint.
-- The multi-input inequalities implement the easy direction of Yao's principle.

-- Filter out properties admitting a hard distribution around a single input.
-- For what remains, it suffices to assign lower bounds on the mass of error
-- in each cell after a series of edge answers, with a decreasing query budget.
namespace OMA.R_randomized_aanderaa_karp_rosenberg_conjecture_R1

open OMA.S_randomized_aanderaa_karp_rosenberg_conjecture Finset
open scoped Classical


private theorem mean_bound {k m : ℕ} (w : Fin k → ℝ) (p : Fin m → ℝ)
    (out : Fin k → Fin m → Bool) (goal : Fin m → Bool) (hp : ∀ j, 0 ≤ p j)
    (one : ∑ j, p j = 1)
    (err : ∀ j, ∑ i ∈ univ.filter (fun i => out i j ≠ goal j), w i ≤ 1 / 3) :
    ∑ i, w i * ∑ j ∈ univ.filter (fun j => out i j ≠ goal j), p j ≤ 1 / 3 := by
  calc
    _ = ∑ j, (∑ i ∈ univ.filter (fun i => out i j ≠ goal j), w i) * p j := by
      simp only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      rw [sum_comm]
    _ ≤ ∑ j, 1 / 3 * p j := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (err j) (hp j)
    _ = 1 / 3 := by rw [← mul_sum, one, mul_one]

private lemma tree_lower {n d m : ℕ} (X : Fin m → SimpleGraph (Fin n))
    (p : Fin m → ℝ) (f : SimpleGraph (Fin n) → Bool) (V : ℕ → Finset (Fin m) → ℝ)
    (stop : ∀ t ≤ d, ∀ A b, V t A ≤ ∑ j ∈ A.filter (fun j => f (X j) ≠ b), p j)
    (split : ∀ t < d, ∀ (A : Finset (Fin m)) (u v : Fin n), V (t+1) A ≤
        V t (A.filter fun j => ¬ (X j).Adj u v) + V t (A.filter fun j => (X j).Adj u v))
    (T : DTree n) (t : ℕ) (ht : t ≤ d) (A : Finset (Fin m))
    (budget : ∀ j ∈ A, T.cost (X j) ≤ t) :
    V t A ≤ ∑ j ∈ A.filter (fun j => T.eval (X j) ≠ f (X j)), p j := by
  induction T generalizing A t with
  | leaf b =>
    have eq : A.filter (fun j => (DTree.leaf b).eval (X j) ≠ f (X j)) =
        A.filter (fun j => f (X j) ≠ b) := by
      ext
      rw [mem_filter,mem_filter,DTree.eval,ne_comm]
    rw [eq]
    exact stop t ht A b
  | query u v no yes hn hy =>
    cases t with
    | zero =>
      have empty : A = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have h := budget j hj
        rw [DTree.cost] at h
        omega
      subst A
      simpa using stop 0 ht ∅ false
    | succ t =>
      let B := A.filter fun j => ¬ (X j).Adj u v
      let C := A.filter fun j => (X j).Adj u v
      have nle := hn t (by omega) B (by
        intro j hj
        obtain ⟨ha,h⟩ := mem_filter.mp hj
        have b := budget j ha
        rw [DTree.cost, if_neg h] at b
        omega)
      have yle := hy t (by omega) C (by
        intro j hj
        obtain ⟨ha,h⟩ := mem_filter.mp hj
        have b := budget j ha
        rw [DTree.cost, if_pos h] at b
        omega)
      apply (split t ht A u v).trans
      apply (add_le_add nle yle).trans
      simp only [B,C,filter_filter,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      by_cases a : (X j).Adj u v <;> simp [DTree.eval,a]

/-- A query set on a single input must separate at least half the opposite mass. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : SimpleGraph (Fin n) → Bool) (d : ℕ),
    ∀ (k : ℕ) (w : Fin k → ℝ) (T : Fin k → DTree n),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ G, ∑ i ∈ univ.filter (fun i => (T i).eval G ≠ f G), w i ≤ 1 / 3) →
    (∀ G, ∀ i, 0 < w i → (T i).cost G ≤ d) →
    ∀ (G : SimpleGraph (Fin n)) (m : ℕ) (X : Fin m → SimpleGraph (Fin n)) (p : Fin m → ℝ),
      (∀ j, f (X j) ≠ f G) → (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
      ∃ E : Finset (Fin n × Fin n), E.card ≤ d ∧
        ∑ j ∈ univ.filter (fun j => ∀ e ∈ E, (X j).Adj e.1 e.2 ↔ G.Adj e.1 e.2), p j ≤ 1 / 2
/-- Only properties passing all local tests need a multi-input certificate.
The inequalities have finitely many relevant entries for any fixed d, m, X.
They involve no trees or random algorithms. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : SimpleGraph (Fin n) → Bool,
    IsNontrivialMonotone f → ∀ d : ℕ, (d : ℝ) < c * (n : ℝ) ^ 2 →
    (
    ∀ (G : SimpleGraph (Fin n)) (m : ℕ) (X : Fin m → SimpleGraph (Fin n)) (p : Fin m → ℝ),
      (∀ j, f (X j) ≠ f G) → (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
      ∃ E : Finset (Fin n × Fin n), E.card ≤ d ∧
        ∑ j ∈ univ.filter (fun j => ∀ e ∈ E, (X j).Adj e.1 e.2 ↔ G.Adj e.1 e.2), p j ≤ 1 / 2) →
    ∃ (m : ℕ) (X : Fin m → SimpleGraph (Fin n)) (p : Fin m → ℝ)
      (V : ℕ → Finset (Fin m) → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ 1 / 3 < V d univ ∧
      (∀ t ≤ d, ∀ A b, V t A ≤ ∑ j ∈ A.filter (fun j => f (X j) ≠ b), p j) ∧
      ∀ t < d, ∀ (A : Finset (Fin m)) (u v : Fin n), V (t+1) A ≤
        V t (A.filter fun j => ¬ (X j).Adj u v) + V t (A.filter fun j => (X j).Adj u v)
theorem main : H1 → H2 → type_of% @OMA.S_randomized_aanderaa_karp_rosenberg_conjecture.main := by
  intro single dual
  obtain ⟨c,hc,hard⟩ := dual
  refine ⟨c,hc,?_⟩
  intro n hn f hf k w T hw one err
  by_contra! bounded
  let z := c * (n : ℝ) ^ 2
  have pos : 0 < z := by
    unfold z
    have : 0 < n := by omega
    positivity
  let d := ⌈z⌉₊ - 1
  have hceil : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr pos
  have small : (d : ℝ) < z := by
    have := Nat.ceil_lt_add_one pos.le
    unfold d
    rw [Nat.cast_sub hceil, Nat.cast_one]
    linarith
  have cost (G) (i) (hi : 0 < w i) : (T i).cost G ≤ d := by
    have e : (T i).cost G < ⌈z⌉₊ := by
      exact_mod_cast (lt_of_lt_of_le (bounded G i hi) (Nat.le_ceil z))
    unfold d
    omega
  obtain ⟨m,X,p,V,hp,unit,strict,stop,split⟩ :=
    hard n hn f hf d small (single n f d k w T hw one err cost)
  have avg := mean_bound w p (fun i j => (T i).eval (X j)) (fun j => f (X j))
    hp unit (fun j => err (X j))
  apply strict.not_ge
  calc
    V d univ = ∑ i, w i * V d univ := by rw [← sum_mul,one,one_mul]
    _ ≤ _ := le_trans (sum_le_sum ?_) avg
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact tree_lower X p f V stop split (T i) d le_rfl univ
    (fun j _ => cost (X j) i ((hw i).lt_of_ne (Ne.symm hi)))


end OMA.R_randomized_aanderaa_karp_rosenberg_conjecture_R1
