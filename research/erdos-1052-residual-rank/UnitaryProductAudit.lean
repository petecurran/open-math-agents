import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Audit of the live team product criterion, including zero, one and partial prime powers. -/

namespace Erdos1052.UnitaryProductAudit
open OMA.R_Erdos1052_erdos_1052_R1

/-- The exact product criterion for every natural number, including zero and one. -/
theorem product_iff (n : ℕ) :
    (n.factorization.prod fun p e => p^e + 1) = 2*n ↔ IsUnitaryPerfect n := by
  by_cases hn : n = 0
  · subst n
    simp [IsUnitaryPerfect]
  · change (∏ p ∈ n.factorization.support, (p^n.factorization p+1)) = 2*n ↔ _
    simp_rw [Nat.support_factorization, Nat.add_comm (_^_) 1]
    rw [←sum_udiv_eq_prod hn, sum_udiv_eq_sum_proper_add hn]
    constructor
    · intro h
      exact ⟨by omega, Nat.pos_of_ne_zero hn⟩
    · rintro ⟨h, _⟩
      omega

theorem one_case : properUnitaryDivisors 1 = ∅ ∧ ¬ IsUnitaryPerfect 1 := by
  simp [properUnitaryDivisors, IsUnitaryPerfect]

/-- A prime dividing a successor of a full component divides the original number. -/
theorem supply {n p q : ℕ} (hn : IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q.Prime) (hd : q ∣ p^n.factorization p+1) : q ∣ n ∧ q ≠ p := by
  have bal := (product_iff n).mpr hn
  change (∏ z ∈ n.factorization.support, (z^n.factorization z+1)) = 2*n at bal
  rw [Nat.support_factorization] at bal
  have hprod : q ∣ 2*n := by
    rw [←bal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z^n.factorization z+1) hp)
  constructor
  · rcases hq.dvd_mul.mp hprod with h | h
    · have := (Nat.dvd_prime Nat.prime_two).mp h
      rcases this with h | rfl
      · exact False.elim (hq.ne_one h)
      · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
    · exact h
  · rintro rfl
    have hpos : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    have hpow : q ∣ q^n.factorization q := dvd_pow_self q hpos
    exact hq.not_dvd_one ((Nat.dvd_add_right hpow).mp hd)

/-- A positive subexponent cannot replace the complete exponent in the supply lemma. -/
theorem partial_power_counterexample :
    IsUnitaryPerfect 87360 ∧ 2^4 ∣ (87360:ℕ) ∧ 17 ∣ (2^4+1:ℕ) ∧ ¬17 ∣ (87360:ℕ) := by
  refine ⟨(product_iff _).mp (by decide +kernel), by decide, by decide, by decide⟩

end Erdos1052.UnitaryProductAudit

#print axioms Erdos1052.UnitaryProductAudit.product_iff
#print axioms Erdos1052.UnitaryProductAudit.one_case
#print axioms Erdos1052.UnitaryProductAudit.supply
#print axioms Erdos1052.UnitaryProductAudit.partial_power_counterexample
