import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Counting odd-prime valuations spent by successors of full prime-power components. -/

namespace Erdos1052.SuccessorPayments
open OMA.R_Erdos1052_erdos_1052_R1

theorem successor_valuation {n q : ℕ} (hn : IsUnitaryPerfect n) (hq : q ≠ 2) :
    (∑ p ∈ n.primeFactors, (1 + p^n.factorization p).factorization q) = n.factorization q := by
  have bal := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  rw [←Nat.factorization_prod_apply (fun p _ => by omega : ∀ p ∈ n.primeFactors, 1+p^n.factorization p ≠ 0),
      bal, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
  simp [Nat.prime_two.factorization, Ne.symm hq]

theorem recipient_capacity {n q : ℕ} (hn : IsUnitaryPerfect n) (hq : q.Prime) (hodd : q ≠ 2) :
    (n.primeFactors.filter fun p => q ∣ 1+p^n.factorization p).card ≤ n.factorization q := by
  rw [←successor_valuation hn hodd, Finset.card_eq_sum_ones]
  apply le_trans (b := ∑ p ∈ n.primeFactors.filter (fun p => q ∣ 1+p^n.factorization p),
    (1+p^n.factorization p).factorization q)
  · apply Finset.sum_le_sum
    intro p hp
    exact (hq.dvd_iff_one_le_factorization (by omega)).mp (Finset.mem_filter.mp hp).2
  · exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

theorem total_payments {n : ℕ} (hn : IsUnitaryPerfect n) (sources recipients : Finset ℕ)
    (charge : ℕ → ℕ) (hsrc : sources ⊆ n.primeFactors)
    (hrec : ∀ q ∈ recipients, q.Prime ∧ q ≠ 2)
    (hmap : ∀ p ∈ sources, charge p ∈ recipients)
    (hpays : ∀ p ∈ sources, charge p ∣ 1+p^n.factorization p) :
    sources.card ≤ ∑ q ∈ recipients, n.factorization q := by
  rw [Finset.card_eq_sum_card_fiberwise (show (sources : Set ℕ).MapsTo charge recipients from hmap)]
  apply Finset.sum_le_sum
  intro q hq
  apply le_trans _ (recipient_capacity hn (hrec q hq).1 (hrec q hq).2)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hsrc hs, he ▸ hpays p hs⟩

end Erdos1052.SuccessorPayments

#print axioms Erdos1052.SuccessorPayments.successor_valuation
#print axioms Erdos1052.SuccessorPayments.recipient_capacity
#print axioms Erdos1052.SuccessorPayments.total_payments
