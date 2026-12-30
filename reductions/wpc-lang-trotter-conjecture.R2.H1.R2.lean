import OMAReductions.R_wpc_lang_trotter_conjecture_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace OMA.R_wpc_lang_trotter_conjecture_R2_H1_R2

open Filter Matrix OMA.S_wpc_lang_trotter_conjecture

/-- Arithmetic input. Find just the two opposite elementary shears with
one fixed nonzero parameter at cofinally many factorial levels. The last
condition is the cyclotomic determinant assertion over the rationals.
There is no index, equidistribution or limiting assertion here. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∃ m : ℕ, 0 < m ∧ ∃ᶠ n : ℕ in atTop,
      ∃ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
        !![1, (m : ZMod n.factorial); 0, 1] ∈ galoisImage c ∧
        !![1, 0; (m : ZMod n.factorial), 1] ∈ galoisImage c ∧
        ∀ u : ZMod n.factorial, IsUnit u → ∃ M ∈ galoisImage c, M.det = u

/-- Generation at squared level. A row operation first produces a unit
pivot even at a composite modulus, then a four-shear word gives the
diagonal part. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (r : ZMod n) (S : Set (Matrix (Fin 2) (Fin 2) (ZMod n))),
    (∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S) →
    (∀ t : ZMod n, !![1, r * t; 0, 1] ∈ S ∧ !![1, 0; r * t, 1] ∈ S) →
    ∀ M : Matrix (Fin 2) (Fin 2) (ZMod n), M.det = 1 →
      (∀ i j, r ^ 2 ∣ (M - 1) i j) → M ∈ S

/-- Each invertible matrix can be encoded by an element of S and
four residues modulo q. This costs a factor q^4, independent of n. -/
def H3 : Prop :=
  ∀ (n q : ℕ) [NeZero n] [NeZero q], q ∣ n →
    ∀ S : Set (Matrix (Fin 2) (Fin 2) (ZMod n)),
    (∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S) →
    (∀ u : ZMod n, IsUnit u → ∃ M ∈ S, M.det = u) →
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod n), M.det = 1 →
      (∀ i j, (q : ZMod n) ∣ (M - 1) i j) → M ∈ S) →
    {M : Matrix (Fin 2) (Fin 2) (ZMod n) | IsUnit M.det}.ncard ≤ S.ncard * q ^ 4

/-- Verify closure and passage from each single shear to its whole
additive line directly on the given torsion coordinates. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (n : ℕ) [NeZero n]
    (c : torsion E n ≃+ (Fin 2 → ZMod n)) (r : ZMod n),
    !![1, r; 0, 1] ∈ galoisImage c → !![1, 0; r, 1] ∈ galoisImage c →
    (∀ X ∈ galoisImage c, ∀ Y ∈ galoisImage c, X * Y ∈ galoisImage c) ∧
    ∀ t : ZMod n, !![1, r * t; 0, 1] ∈ galoisImage c ∧ !![1, 0; r * t, 1] ∈ galoisImage c

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_lang_trotter_conjecture_R2.H1 := by
  intro shear word encoding act E _ hE
  obtain ⟨m, hm, hf⟩ := shear E hE
  have pos : 0 < m ^ 2 := pow_pos hm _
  have : NeZero (m ^ 2) := ⟨pos.ne'⟩
  refine ⟨(m ^ 2) ^ 4, ?_⟩
  apply (hf.and_eventually (eventually_ge_atTop (m ^ 2))).mono
  rintro n ⟨⟨c, hu, hl, hd⟩, hn⟩
  have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  obtain ⟨mul, lines⟩ := act E n.factorial c (m : ZMod n.factorial) hu hl
  refine ⟨c, encoding n.factorial (m ^ 2) (Nat.dvd_factorial pos hn)
    (galoisImage c) mul hd (fun M det h => word n.factorial _ _ mul lines M det ?_)⟩
  simpa only [Nat.cast_pow] using h

end OMA.R_wpc_lang_trotter_conjecture_R2_H1_R2
