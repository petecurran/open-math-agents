import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Finite abundance budgets for simple primes and charges assigned to distinct recipients. -/

namespace Erdos1052.SharedAbundanceBudget

theorem linear_terms_le_product {ι : Type*} (s : Finset ι) (r : ι → ℚ)
    (hn : ∀ i, 0 ≤ r i) : 1 + ∑ i ∈ s, r i ≤ ∏ i ∈ s, (1+r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hs : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg fun i _ => hn i
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+r j by linarith [hn j])
    nlinarith [mul_nonneg (hn j) hs]

theorem simple_reciprocal_budget {ι : Type*} (s : Finset ι) (r : ι → ℚ)
    (hn : ∀ i, 0 ≤ r i) (prod_cap : ∏ i ∈ s, (1+r i) ≤ 2) : ∑ i ∈ s, r i ≤ 1 := by
  linarith [linear_terms_le_product s r hn]

theorem charged_cofactor_budget {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (recipients : Finset κ) (f : ι → κ)
    (w : ι → ℚ) (r : κ → ℚ) (K : ℚ) (hK : 0 < K)
    (hi : Set.InjOn f ↑s) (hm : s.image f ⊆ recipients) (hn : ∀ q, 0 ≤ r q)
    (charge : ∀ i ∈ s, K * w i ≤ r (f i))
    (cap : ∑ q ∈ recipients, r q ≤ 1) : ∑ i ∈ s, w i ≤ 1/K := by
  apply (le_div_iff₀ hK).2
  calc
    (∑ i ∈ s, w i) * K = ∑ i ∈ s, K * w i := by rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, r (f i) := Finset.sum_le_sum charge
    _ = ∑ q ∈ s.image f, r q := (Finset.sum_image hi).symm
    _ ≤ ∑ q ∈ recipients, r q :=
      Finset.sum_le_sum_of_subset_of_nonneg hm (fun q _ _ => hn q)
    _ ≤ 1 := cap

end Erdos1052.SharedAbundanceBudget

#print axioms Erdos1052.SharedAbundanceBudget.simple_reciprocal_budget
#print axioms Erdos1052.SharedAbundanceBudget.charged_cofactor_budget
