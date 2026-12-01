import Mathlib.Tactic

namespace Erdos1052.OutsideSupportCensus

/-- The two exceptional small seed primes cost less than a three-bit allowance. -/
theorem seed_square_ceiling {a w : ℕ} (ha : 6 ≤ a)
    (estimate : 33*2^(2*w) ≤ 256*(2^a+1)) : 2*w ≤ a+2 := by
  have h64 : 64 ≤ 2^a := by
    calc 64 = 2^6 := by norm_num
         _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
  by_contra! small
  have mono : 2^(a+3) ≤ 2^(2*w) := Nat.pow_le_pow_right (by norm_num) small
  rw [pow_add] at mono
  norm_num at mono
  omega

/-- Converting the seed-weight estimate into an absolute binary exponent bound. -/
theorem nonseed_covers_half {a w h : ℕ} (total : w+h=a+1)
    (small : 2*w ≤ a+2) : a ≤ 2*h := by omega

/-- A seed-supplied prime needs enough binary weight from other nonseed primes. -/
theorem single_supplier_bound {a w h u : ℕ} (balance : a+1=h+w+u)
    (cofactor : 2^(2*w)<2^(h+w+7)) (path : u ≤ h+w+1) : a ≤ 4*h+12 := by
  have size : 2*w < h+w+7 := by
    by_contra! contra
    have bad := Nat.pow_le_pow_right (by norm_num : 0<2) contra
    omega
  omega

/-- Account for the two unknown odd bases before inserting the binary power. -/
theorem large_free_weight {a h x y b : ℕ} (budget : a+1 ≤ h+x+y)
    (large : h+2*b ≤ a) : b < x ∨ b < y := by omega

/-- Exact rational test bounding the combined abundancy of omitted primes. -/
theorem tail_product {ι : Type*} (s : Finset ι) (q : ι → ℕ) {k : ℕ}
    (lower : ∀ i∈s, k≤q i) :
    (∏ i∈s, (q i+1))*k^s.card ≤ (∏ i∈s, q i)*(k+1)^s.card := by
  have step : ∀ i∈s, (q i+1)*k ≤ q i*(k+1) := by
    intro i hi
    have h := lower i hi
    nlinarith
  have h := Finset.prod_le_prod' step
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using h

end Erdos1052.OutsideSupportCensus

#print axioms Erdos1052.OutsideSupportCensus.seed_square_ceiling
#print axioms Erdos1052.OutsideSupportCensus.nonseed_covers_half
#print axioms Erdos1052.OutsideSupportCensus.single_supplier_bound
#print axioms Erdos1052.OutsideSupportCensus.large_free_weight
#print axioms Erdos1052.OutsideSupportCensus.tail_product
