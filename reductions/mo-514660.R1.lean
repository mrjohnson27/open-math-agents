import OMAStatements.S_mo_514660
import Mathlib

/-!
# Two Shimura formulae and descent at an even discriminant
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

For odd D, apply Li and Zemel, arXiv:1511.09018v2, Theorem 6.2
and the cuspidality discussion following its proof. In their notation
t = |D|, epsilon = (-1/t) = (-1)^k, N = M and omega_chi is induced
from chi for the even character. An odd character forces f = 0 by
the transformation under minus the identity. No constant term arises.

For D divisible by four, H2 is the ordinary Shimura-Niwa lift at
t = |D|/4, with no plus condition. The Kronecker character at D
removes even divisors. H3 shows that the ordinary lift is precisely
the requested lift evaluated at twice the argument. H4 removes that
factor from the level for any cusp form with only even indices.
Compare H. Cohen, arXiv:2608.29439, Definitions 3.1 and 3.6.
-/

namespace OMA.R_mo_514660_R1
open UpperHalfPlane CongruenceSubgroup OMA.S_mo_514660
open scoped Manifold MatrixGroups

/-- Odd squarefree index with its full character, including at 2. -/
def H1 : Prop :=
  ∀ k M : ℕ, 2 ≤ k → 0 < M →
  ∀ χ : DirichletCharacter ℂ M, χ^2 = 1 →
  ∀ f : ℍ → ℂ, IsHalfIntegralCuspForm k M χ f →
  ∀ a : ℕ → ℂ, IsFourierExpansion f a → InPlusSpace k a →
  ∀ D : ℤ, D % 4 = 1 → Squarefree D → 0 < (-1:ℤ)^k * D →
    ∃ F : CuspForm (Gamma0 M) (2*k : ℤ), IsFourierExpansion F (liftCoeff k M χ D a)

/-- Classical lift at |D|/4, in level 2M. -/
def H2 : Prop :=
  ∀ k M : ℕ, 2 ≤ k → 0 < M →
  ∀ χ : DirichletCharacter ℂ M, χ^2 = 1 →
  ∀ f : ℍ → ℂ, IsHalfIntegralCuspForm k M χ f →
  ∀ a : ℕ → ℂ, IsFourierExpansion f a →
  ∀ D : ℤ, 4 ∣ D → ((D / 4)%4 = 2 ∨ (D / 4)%4 = 3) →
    Squarefree (D / 4) → 0 < (-1:ℤ)^k * D →
    ∃ A : CuspForm (Gamma0 (2*M)) (2*k : ℤ), IsFourierExpansion A (fun n =>
      ∑ d ∈ n.divisors, χ (d : ZMod M) * (kronecker D d : ℂ) * (d : ℂ)^(k-1) *
        a ((D/4).natAbs * (n/d)^2))

/-- The two-index identity for arbitrary coefficient sequences. -/
def H3 : Prop :=
  ∀ k M : ℕ, ∀ χ : DirichletCharacter ℂ M,
  ∀ a : ℕ → ℂ, InPlusSpace k a →
  ∀ D : ℤ, 4 ∣ D → ((D / 4)%4 = 2 ∨ (D / 4)%4 = 3) →
    0 < (-1:ℤ)^k * D →
    let b := fun n : ℕ =>
      ∑ d ∈ n.divisors, χ (d : ZMod M) * (kronecker D d : ℂ) * (d : ℂ)^(k-1) *
        a ((D/4).natAbs * (n/d)^2)
    ∀ n : ℕ, b (2*n+1) = 0 ∧ b (2*n) = liftCoeff k M χ D a n

/-- Oldform descent at 2 with no restriction on the 2-part of M. -/
def H4 : Prop :=
  ∀ M : ℕ, 0 < M → ∀ w : ℤ,
  ∀ A : CuspForm (Gamma0 (2*M)) w, ∀ b : ℕ → ℂ, IsFourierExpansion A b →
    (∀ n : ℕ, b (2*n+1) = 0) →
    ∃ F : CuspForm (Gamma0 M) w, IsFourierExpansion F (fun n => b (2*n))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_514660.main := by
  intro odd even coefficients descent k M hk hM χ hχ f hf a ha hp D hD hd
  rcases hD with ⟨h1,h2⟩|⟨h1,h2,h3⟩
  · exact odd k M hk hM χ hχ f hf a ha hp D h1 h2 hd
  · have h4 : 4 ∣ D := by omega
    obtain ⟨A,hA⟩ := even k M hk hM χ hχ f hf a ha D h4 h2 h3 hd
    have eq := coefficients k M χ a hp D h4 h2 hd
    obtain ⟨F,hF⟩ := descent M hM (2*k) A _ hA (fun n => (eq n).1)
    refine ⟨F,?_⟩
    change IsFourierExpansion F (liftCoeff k M χ D a)
    rw [← show _ = liftCoeff k M χ D a from funext (fun n => (eq n).2)]
    exact hF

end OMA.R_mo_514660_R1
