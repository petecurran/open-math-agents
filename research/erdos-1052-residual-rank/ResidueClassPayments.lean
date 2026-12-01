import DyadicSupplierCut
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Exact divisibility of component powers outside a fixed dyadic residue class. -/

namespace Erdos1052.ResidueClassPayments
open OMA.R_Erdos1052_erdos_1052_R1

/-- Recipients outside the dyadic order class must receive all their prime
powers from components outside the specified set of high-exponent donors. -/
theorem receipt_product {n j : ℕ} (hn : IsUnitaryPerfect n) (T H : Finset ℕ)
    (ht : T ⊆ n.primeFactors) (hh : H ⊆ n.primeFactors)
    (nonresidue : ∀ q ∈ T, 2 < q ∧ ¬ 2^(j+1) ∣ q-1)
    (high : ∀ p ∈ H, 2^j ∣ n.factorization p) :
    (∏ q ∈ T, q^n.factorization q) ∣
      ∏ p ∈ n.primeFactors \ H, (1+p^n.factorization p) := by
  have cop : Nat.Coprime (∏ q ∈ T, q^n.factorization q)
      (∏ p ∈ H, (1+p^n.factorization p)) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors (ht hq)
    apply prime.coprime_iff_not_dvd.mpr
    intro divides
    exact (nonresidue q hq).2 (DyadicSupplierCut.high_divisor prime (nonresidue q hq).1
      ((Nat.prime_of_mem_primeFactors (hh hp)).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (hh hp))) (high p hp) (by simpa [Nat.add_comm] using divides))
  have paid : (∏ q ∈ T, q^n.factorization q) ∣ n := by
    calc
      (∏ q ∈ T, q^n.factorization q) ∣ ∏ q ∈ n.primeFactors, q^n.factorization q :=
        Finset.prod_dvd_prod_of_subset T n.primeFactors (fun q => q^n.factorization q) ht
      _ = n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have balance := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have whole := paid.trans (dvd_mul_left n 2)
  rw [←balance, ← Finset.prod_sdiff hh (f := fun p => 1+p^n.factorization p)] at whole
  exact cop.dvd_of_dvd_mul_right whole

end Erdos1052.ResidueClassPayments
#print axioms Erdos1052.ResidueClassPayments.receipt_product
