import ScaledSeedCount

/-! The four possible half-exponents obtained by using the 17 odd
primes below 64 to count prime factors of the binary seed. -/
namespace Erdos1052.SeedPrimePadding
open Finset

abbrev correction := ScaledSeedCount.correction 6

theorem correction_le (z : ℕ) : correction z ≤ 36 :=
  (ScaledSeedCount.correction_le 6 z).trans (by decide +kernel)

theorem four_cases {u : ℕ} (pos : 0<u)
    (needed : u+1 ≤ 2*(2^u+1:ℕ).primeFactors.card+(2^(2*u)+1:ℕ).primeFactors.card) :
    u=1 ∨ u=2 ∨ u=3 ∨ u=5 := by
  have first := ScaledSeedCount.count 6 u pos
  have second := ScaledSeedCount.count 6 (2*u) (by omega)
  have total : 2*u+6 ≤ correction (2*u)+2*correction u := by
    unfold correction
    omega
  have upper : u≤51 := by have := correction_le (2*u); have := correction_le u; omega
  have candidates : ∀ i ∈ Icc 1 51, 2*i+6 ≤ correction (2*i)+2*correction i →
      i=1 ∨ i=2 ∨ i=3 ∨ i=5 := by decide +kernel
  exact candidates u (mem_Icc.mpr ⟨pos,upper⟩) total

#print axioms four_cases
end Erdos1052.SeedPrimePadding
