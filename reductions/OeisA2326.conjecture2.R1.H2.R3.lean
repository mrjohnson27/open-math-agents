import OMAReductions.R_OeisA2326_conjecture2_R1

/-!
A cubic Wieferich prime can be detected by summing the reciprocals of the odd integers below it modulo its square. The transfer uses the product of the doubled residues and the vanishing of the odd reciprocal-square sum modulo the prime. The remaining arithmetic question concerns a single additive sum.

Credit: @para1lel
-/
namespace OMA.R_OeisA2326_conjecture2_R1_H2_R3

/-- For primes at least five, the harmonic sum detects the cubic congruence in both directions. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  (p^3 ∣ 2^(p-1)-1 ↔ (∑ i ∈ Finset.range (p/2), (((2*i+1:ℕ):ZMod (p^2))⁻¹)) = 0)

/-- Nonvanishing of the odd harmonic sum in the ring modulo the prime square. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  (∑ i ∈ Finset.range (p/2), (((2*i+1:ℕ):ZMod (p^2))⁻¹)) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1.H2 := by
  intro transfer nonzero p hp _ cube
  by_cases large : 5 ≤ p
  · exact nonzero p hp large ((transfer p hp large).mp cube)
  · have small : ∀ q ∈ Finset.range 5, q.Prime → ¬q^3 ∣ 2^(q-1)-1 := by decide
    exact small p (Finset.mem_range.mpr (by omega)) hp cube

end OMA.R_OeisA2326_conjecture2_R1_H2_R3
