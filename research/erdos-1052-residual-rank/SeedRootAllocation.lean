import Mathlib.Tactic

namespace Erdos1052.SeedRootAllocation

/-- Each new geometric factor at an odd step of at least three is no smaller than the seed. -/
theorem geometric_minimum {x e q : ℕ} (hx : 2≤x) (he : 3≤e)
    (factor : (x+1)*q=x^e+1) : x+1 ≤ q := by
  have inc : x^3≤x^e := Nat.pow_le_pow_right (by omega) he
  have square : (x+1)*(x+1)≤x^3+1 := by
    have z := Nat.mul_le_mul_left (x*(x+1)) hx
    nlinarith
  by_contra! small
  have bad := Nat.mul_lt_mul_of_pos_left small (show 0<x+1 by omega)
  omega

/-- With fewer simple prime occurrences than blocks, some block uses none. -/
theorem empty_block {ι : Type*} (s : Finset ι) (cost : ι → ℕ)
    (budget : ∑ i∈s, cost i < s.card) : ∃ i∈s, cost i=0 := by
  by_contra! none
  have lb : ∑ i∈s, 1 ≤ ∑ i∈s, cost i := by
    apply Finset.sum_le_sum
    intro i hi
    have nz := none i hi
    omega
  simp at lb
  omega

/-- The smallest removed odd factors are each bounded by the odd factor still retained. -/
theorem restored_exponent {ι : Type*} (s : Finset ι) (primeFactor : ι → ℕ)
    {u : ℕ} (small : ∀ i∈s, primeFactor i≤u) :
    u*(∏ i∈s, primeFactor i) ≤ u^(s.card+1) := by
  have bound : (∏ i∈s, primeFactor i) ≤ ∏ _i∈s, u := Finset.prod_le_prod' small
  simp only [Finset.prod_const] at bound
  calc
    _ ≤ u*u^s.card := Nat.mul_le_mul_left u bound
    _ = _ := by rw [pow_succ, Nat.mul_comm]

end Erdos1052.SeedRootAllocation

#print axioms Erdos1052.SeedRootAllocation.geometric_minimum
#print axioms Erdos1052.SeedRootAllocation.empty_block
#print axioms Erdos1052.SeedRootAllocation.restored_exponent
