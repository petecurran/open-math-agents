import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Verify positive examples using the event's product formula for unitary
divisors, proved in R2 by @ubuwaits with divisor-sum lemmas by @adammcarter. -/
namespace Erdos1052.VerifiedUnitaryExamples
open OMA.R_Erdos1052_erdos_1052_R2

theorem of_balance {n : ℕ} (hp : 0<n)
    (balance : (∏ p∈n.primeFactors, (1+p^n.factorization p))=2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  rw [←sum_udiv_eq_prod hp.ne',sum_udiv_eq_sum_proper_add hp.ne'] at balance
  exact ⟨by omega,hp⟩

theorem perfect87360 : Erdos1052.IsUnitaryPerfect 87360 :=
  of_balance (by decide) (by decide +kernel)

#print axioms perfect87360
end Erdos1052.VerifiedUnitaryExamples
