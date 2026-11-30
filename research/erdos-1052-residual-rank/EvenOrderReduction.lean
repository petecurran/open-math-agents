import EvenPeriodWeight
import SeedPrimePadding

/-! Reduce the even-exponent order-divisibility problem to four small exponents. -/
namespace Erdos1052.EvenOrderReduction
open Finset EvenPeriodWeight

theorem four_exponents {n u : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (pos : 0<u)
    (exp : n.factorization 2=2*u)
    (cover : ∀ p ∈ n.primeFactors.erase 2, p ∣ 2^(2*(2*u))-1) :
    u=1 ∨ u=2 ∨ u=3 ∨ u=5 := by
  have period (p : ℕ) (hp : p∈n.primeFactors.erase 2) (away : ¬p∣2^(2*u)+1) :
      p∣2^(2*u)-1 := by
    have dv := cover p hp
    rw [split_square (2*u)] at dv
    exact ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).dvd_mul.mp dv).resolve_right away
  have needed := budget up (by omega : 0<2*u) pos exp period
  have even : weightFactor (2*u)=1 := by simp [weightFactor,Nat.mul_mod]
  have factor : weightFactor u ≤ 2 := by unfold weightFactor; split <;> omega
  have upper := Nat.mul_le_mul_right (2^u+1:ℕ).primeFactors.card factor
  rw [even,one_mul] at needed
  apply SeedPrimePadding.four_cases pos
  omega

#print axioms four_exponents
end Erdos1052.EvenOrderReduction
