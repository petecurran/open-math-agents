import VerifiedUnitaryExamples
import EvenOrderReduction
import MaximumAbundancy
import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-! Classification of unitary perfect numbers with even binary exponent a
whose odd prime factors all have multiplicative order dividing 2a. -/
namespace Erdos1052.EvenOrderClassification
open Finset MaximumAbundancy

private theorem order_test (m p : ℕ) :
    orderOf (2 : ZMod p) ∣ m ↔ p ∣ 2^m-1 := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1≤2^m)]
  exact sub_eq_zero.symm

theorem classify_divisors_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ Even (n.factorization 2) ∧
      ∀ p ∈ n.primeFactors.erase 2, p∣2^(2*n.factorization 2)-1) ↔ n=60 ∨ n=87360 := by
  constructor
  · rintro ⟨up,⟨u,ueq⟩,period⟩
    have positive := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.even_of_unitary_perfect up
    have exp : n.factorization 2 = 2*u := by omega
    rw [exp] at period
    have cases := EvenOrderReduction.four_exponents up (by omega) exp period
    rcases cases with rfl | rfl | rfl | rfl
    · have row := for_period up (by decide) exp period (by decide +kernel)
      exact Or.inl (row.1.trans (by decide +kernel))
    · have row := for_period up (by decide) exp period (by decide +kernel)
      exact ((by decide +kernel : ¬(∏ p∈allowed 4,(1+1/(leastPower 4 p:ℚ)))=2) row.2).elim
    · have row := for_period up (by decide) exp period (by decide +kernel)
      exact Or.inr (row.1.trans (by decide +kernel))
    · have row := for_period up (by decide) exp period (by decide +kernel)
      exact ((by decide +kernel : ¬(∏ p∈allowed 10,(1+1/(leastPower 10 p:ℚ)))=2) row.2).elim
  · rintro (rfl|rfl)
    · exact ⟨Erdos1052.isUnitaryPerfect_60,by decide +kernel,by decide +kernel⟩
    · exact ⟨Erdos1052.VerifiedUnitaryExamples.perfect87360,by decide +kernel,by decide +kernel⟩

theorem classify_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ Even (n.factorization 2) ∧
      ∀ p ∈ n.primeFactors.erase 2, orderOf (2 : ZMod p) ∣ 2*n.factorization 2) ↔
      n=60 ∨ n=87360 := by
  simpa only [order_test] using classify_divisors_iff n

#print axioms classify_divisors_iff
#print axioms classify_iff
end Erdos1052.EvenOrderClassification
