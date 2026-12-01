import Mathlib.Tactic

namespace Erdos1052.SeedOrderRestrictions

/-- An assigned prime with its specified order cannot pay for two different indices. -/
theorem order_budget (indices simple : Finset ℕ) (witness order : ℕ → ℕ)
    (simple_mem : ∀ i ∈ indices, witness i ∈ simple)
    (exact_order : ∀ i ∈ indices, order (witness i) = i) :
    indices.card ≤ simple.card := by
  apply Finset.card_le_card_of_injOn witness simple_mem
  intro i hi j hj heq
  calc
    i = order (witness i) := (exact_order i hi).symm
    _ = order (witness j) := congrArg order heq
    _ = j := exact_order j hj

/-- Once both factors exceed the entire known cofactor, the quotient cannot be prime. -/
theorem quotient_not_prime {a b f q : ℕ} (product : a*b=f*q)
    (ha : f<a) (hb : f<b) : ¬ q.Prime := by
  intro hq
  have hdiv : q ∣ a*b := ⟨f, by simpa [Nat.mul_comm] using product⟩
  rcases hq.dvd_mul.mp hdiv with qa | qb
  · obtain ⟨j, rfl⟩ := qa
    have : 1≤j := by
      by_contra! h
      have : j=0 := by omega
      simp_all
    have pos := hq.pos
    have eq : q*(j*b) = q*f := by simpa [Nat.mul_assoc, Nat.mul_comm f q] using product
    have small := Nat.eq_of_mul_eq_mul_left pos eq
    have bound := Nat.mul_le_mul_right b this
    simp at bound
    omega
  · obtain ⟨j, rfl⟩ := qb
    have : 1≤j := by
      by_contra! h
      have : j=0 := by omega
      simp_all
    have pos := hq.pos
    have eq : q*(a*j) = q*f := by simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm f q] using product
    have small := Nat.eq_of_mul_eq_mul_left pos eq
    have bound := Nat.mul_le_mul_left a this
    simp at bound
    omega

/-- The two factors of 2^(2p)+1 at odd p, written using z=2^((p-1)/2). -/
theorem odd_square_split (z : ℤ) :
    (2*z^2-2*z+1)*(2*z^2+2*z+1)=(2*z^2)^2+1 := by ring

end Erdos1052.SeedOrderRestrictions

#print axioms Erdos1052.SeedOrderRestrictions.order_budget
#print axioms Erdos1052.SeedOrderRestrictions.quotient_not_prime
#print axioms Erdos1052.SeedOrderRestrictions.odd_square_split
